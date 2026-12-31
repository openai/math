module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stitch.TallThread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stitch.Stitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove

/-!
# Changing to pocket variables

Helpers for ADS demit. We transfer tensor fields supported at
shallow depth between Cartesian and pocket charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open Rotate Geo Geo.Spring Ultra Set
open scoped Matrix ComplexConjugate

/-- Which chart transformation (covariant metric or contravariant density). -/
inductive Case
| cov
| den

variable [Zoom]

namespace Case

open Pouch

/-- A congruence with possible scalar factor. -/
def act (s : KC) (L : KM) : KM →ₗ[KC] KM where
  toFun m := s • (L * m * Lᵀ)
  map_add' := by intros; rw [mul_add, add_mul, smul_add]
  map_smul' a m := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

private theorem act_apply (s : KC) (L m : KM) : act s L m = s • (L * m * Lᵀ) := rfl

variable (k : Case) (b : Ann K)

/-- Pull to pocket coordinates. -/
def fwd (u : K4) : KM →ₗ[KC] KM :=
  match k with
  | .cov => act (((b.pocketUnit : KC)^2)⁻¹) (matrix b u)ᵀ
  | .den => act (volJac b u) (matrix b u)⁻¹

/-- Back to Cartesian. -/
def back (u : K4) : KM →ₗ[KC] KM :=
  match k with
  | .cov => act ((b.pocketUnit : KC)^2) ((matrix b u)⁻¹)ᵀ
  | .den => act (volJac b u)⁻¹ (matrix b u)

theorem fwd_cov (u m) : Case.cov.fwd b u m = Pouch.cov b u m := rfl
theorem fwd_den (u m) : Case.den.fwd b u m = Pouch.den b u m := rfl

variable {b} {u v : K4} {m : KM} {w p : ℝ}

private theorem act_inv {s t : KC} {L M : KM}
    (hs : s*t = 1) (h : L*M = 1) : act s L (act t M m) = m := by
  rw [act_apply, act_apply, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs, one_smul,
    ← mul_assoc L, ← mul_assoc L, h, one_mul, mul_assoc, ← Matrix.transpose_mul, h,
    Matrix.transpose_one, mul_one]

section

variable [PouchTheory] (r : b.Regular w) (hu : u ∈ b.pocketBand)
include r hu

theorem fwd_back (m) : k.fwd b u (k.back b u m) = m := by
  have t := Pouch.sound r hu
  have hd := isUnit_iff_ne_zero.mpr t.det_ne
  have hn : (b.pocketUnit : KC) ≠ 0 := by exact_mod_cast r.pocketUnit_pos.ne'
  cases k
  · exact act_inv (inv_mul_cancel₀ (pow_ne_zero _ hn))
      (by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hd, Matrix.transpose_one])
  · exact act_inv (mul_inv_cancel₀ t.volJac_ne) (Matrix.nonsing_inv_mul _ hd)

theorem back_fwd (m) : k.back b u (k.fwd b u m) = m := by
  have t := Pouch.sound r hu
  have hd := isUnit_iff_ne_zero.mpr t.det_ne
  have hn : (b.pocketUnit : KC) ≠ 0 := by exact_mod_cast r.pocketUnit_pos.ne'
  cases k
  · exact act_inv (mul_inv_cancel₀ (pow_ne_zero _ hn))
      (by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hd, Matrix.transpose_one])
  · exact act_inv (inv_mul_cancel₀ t.volJac_ne) (Matrix.mul_nonsing_inv _ hd)

theorem fwd_injective : Function.Injective (k.fwd b u) :=
  Function.LeftInverse.injective (k.back_fwd r hu)

end

private theorem conjugate_matrix : (matrix b u).map conj = matrix b u :=
  Matrix.ext fun _ _ => KC.conj_ofK _

private theorem conjugate_inv : ((matrix b u)⁻¹).map conj = (matrix b u)⁻¹ := by
  change (((matrix b u)⁻¹)ᴴ)ᵀ = _
  rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]
  change ((matrix b u).map conj)⁻¹ = _
  rw [conjugate_matrix]

private theorem conj_act {s : KC} {L : KM} (hs : conj s = s) (hL : L.map conj = L) :
    act s L (m.map conj) = (act s L m).map conj := by
  rw [act_apply, act_apply, Matrix.map_smul, Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, hL]
  intro a
  rw [smul_eq_mul, map_mul, hs]; rfl

variable (b u)

theorem fwd_transpose (m) : k.fwd b u mᵀ = (k.fwd b u m)ᵀ := by
  cases k <;> simp [fwd, act_apply, mul_assoc]

theorem fwd_symm (h : m.IsSymm) : (k.fwd b u m).IsSymm := by
  rw [Matrix.IsSymm, ← fwd_transpose, h]

theorem fwd_conj (m) : k.fwd b u (m.map conj) = (k.fwd b u m).map conj := by
  cases k
  · exact conj_act (by simp) (by rw [Matrix.transpose_map, conjugate_matrix])
  · exact conj_act (by simp [volJac]) conjugate_inv

theorem back_transpose (m) : k.back b u mᵀ = (k.back b u m)ᵀ := by
  cases k <;> simp [back, act_apply, mul_assoc]

theorem back_symm (h : m.IsSymm) : (k.back b u m).IsSymm := by
  rw [Matrix.IsSymm, ← back_transpose, h]

theorem back_conj (m) : k.back b u (m.map conj) = (k.back b u m).map conj := by
  cases k
  · exact conj_act (by simp) (by rw [Matrix.transpose_map, conjugate_inv])
  · exact conj_act (by simp [volJac]) conjugate_matrix

variable {b u}

/-! ## Regularity -/

private theorem price_act {p q r : ℝ} {s : KC} {L : KM} (hs : Price p s)
    (hL : Price q L) (hm : Price r m) :
    Price (p + (q+r+q)) (act s L m) :=
  hs.smul ((hL.matMul hm).matMul hL.transposeZ)

private theorem transpose {A R : Type} [Reps A R] {S : Set A} {L : A → KM}
    (hL : LiftsOn L S) : LiftsOn (fun a => (L a)ᵀ) S :=
  .matrix fun i j => hL.entry j i

private theorem lifts_act {A R : Type} [Reps A R] {S : Set A} {s : A → KC} {L M : A → KM}
    (hs : LiftsOn s S) (hL : LiftsOn L S) (hm : LiftsOn M S) :
    LiftsOn (fun a => act (s a) (L a) (M a)) S :=
  hs.smul ((hL.matMul hm).matMul (transpose hL))

private theorem hol_act {A : Type} [Arcs A] {S : Set A} {s : A → KC} {L M : A → KM}
    (hs : Hol s S) (hL : Hol L S) (hm : Hol M S) :
    Hol (fun a => act (s a) (L a) (M a)) S :=
  hs.smul' ((hL.matMulZ hm).matMulZ hL.transposeZ)

section

variable [PouchTheory] (r : b.Regular w)
include r

theorem price_fwd (hu : u ∈ domain b) (hm : Price p m) :
    Price (p - 1e4*w) (k.fwd b u m) := by
  have h := Pouch.rates r
  cases k
  · have s := h.unit.inv.ofK.pow 2
    rw [KC.ofK_inv, inv_pow] at s
    exact (price_act s ((h.matrix_rate.val u hu u mem_disc_self).transposeZ) hm).mono
      (by push_cast; linarith only [r.width])
  · exact (price_act (h.volJac_rate.val u hu u mem_disc_self)
      (h.minv_rate.val u hu u mem_disc_self) hm).mono (by linarith only [r.width])

theorem lifts_fwd {A R : Type} [Reps A R] {S : Set A} {L : A → K4} {M : A → KM}
    (hL : LiftsOn L S) (d : MapsTo L S (domain b)) (hm : LiftsOn M S) :
    LiftsOn (fun a => k.fwd b (L a) (M a)) S := by
  have h := Pouch.rates r
  cases k
  · exact lifts_act (.const _) (transpose (h.matrix_rate.lifts.comp hL d)) hm
  · exact lifts_act (h.volJac_rate.lifts.comp hL d) (h.minv_rate.lifts.comp hL d) hm

theorem price_back (hu : u ∈ domain b) (hm : Price p m) :
    Price (p - 1e4*w) (k.back b u m) := by
  have h := Pouch.rates r
  cases k
  · have s := h.unit.val.ofK.pow 2
    exact (price_act s ((h.minv_rate.val u hu u mem_disc_self).transposeZ) hm).mono
      (by push_cast; linarith only [r.width])
  · exact (price_act (h.vinv_rate.val u hu u mem_disc_self)
      (h.matrix_rate.val u hu u mem_disc_self) hm).mono (by linarith only [r.width])

theorem lifts_back {A R : Type} [Reps A R] {S : Set A} {L : A → K4} {M : A → KM}
    (hL : LiftsOn L S) (d : MapsTo L S (domain b)) (hm : LiftsOn M S) :
    LiftsOn (fun a => k.back b (L a) (M a)) S := by
  have h := Pouch.rates r
  cases k
  · exact lifts_act (.const _) (transpose (h.minv_rate.lifts.comp hL d)) hm
  · exact lifts_act (h.vinv_rate.lifts.comp hL d) (h.matrix_rate.lifts.comp hL d) hm

theorem hol_fwd {A : Type} [Arcs A] {S : Set A} {L : A → K4} {M : A → KM}
    (hu : u ∈ domain b) (hL : Hol L S) (d : MapsTo L S (disc (1e3*w) u)) (hm : Hol M S) :
    Hol (fun a => k.fwd b (L a) (M a)) S := by
  have h := Pouch.rates r
  cases k
  · exact hol_act (.const _) ((h.matrix_rate.hol u hu).comp hL d).transposeZ hm
  · exact hol_act ((h.volJac_rate.hol u hu).comp hL d) ((h.minv_rate.hol u hu).comp hL d) hm

theorem hol_back {A : Type} [Arcs A] {S : Set A} {L : A → K4} {M : A → KM}
    (hu : u ∈ domain b) (hL : Hol L S) (d : MapsTo L S (disc (1e3*w) u)) (hm : Hol M S) :
    Hol (fun a => k.back b (L a) (M a)) S := by
  have h := Pouch.rates r
  cases k
  · exact hol_act (.const _) ((h.minv_rate.hol u hu).comp hL d).transposeZ hm
  · exact hol_act ((h.vinv_rate.hol u hu).comp hL d) ((h.matrix_rate.hol u hu).comp hL d) hm

end

/-! ## Equivariance -/

private theorem fwd_rotate (i : Iso)
    (hj : T.Glide.jac b.pocketChart v = i.m * T.Glide.jac b.pocketChart u) (m) :
    k.fwd b v m = k.fwd b u (i.unmat m) := by
  have hc : matrix b v = i.mc * matrix b u := by
    unfold Pouch.matrix
    rw [hj]
    exact map_mul (algebraMap K KC).mapMatrix _ _
  have hd : volJac b v = volJac b u := by
    have e := congrArg Matrix.det i.orth
    rw [Matrix.det_one, Matrix.det_mul, Matrix.det_transpose] at e
    have a : |i.m.det| = 1 := by
      rcases sq_eq_one_iff.mp (show i.m.det ^ 2 = 1 by rw [sq, e]) with h | h <;> simp [h]
    rw [volJac, volJac, hj, Matrix.det_mul, abs_mul, a, one_mul]
  cases k
  · simp only [fwd_cov, Pouch.cov, Iso.unmat, hc, Matrix.transpose_mul, mul_assoc]
  · simp only [fwd_den, Pouch.den, Iso.unmat, hd, hc, Matrix.mul_inv_rev,
      Matrix.inv_eq_left_inv i.orth_mc, Matrix.transpose_mul, Matrix.transpose_transpose,
      mul_assoc]

section

variable [StaffTheory] (r : b.Regular w)
include r

/-- Includes both deck and slides. -/
theorem fwd_wheel (hu : u ∈ b.pocketBand) (hv : v ∈ b.pocketBand) {t z : K}
    (e : b.pocketChart v = (wheel b t z).pos (b.pocketChart u)) (m) :
    k.fwd b v m = k.fwd b u ((wheel b t z).unmat m) := by
  rw [← slide_chart r hu] at e
  apply fwd_rotate
  have p := StaffTheory.line r
  have hj := (p.bars hv).deck ((Peer.of_slide ..).mem hu) e
  rw [(p.bars hu).slide] at hj
  unfold Mer.N at hj
  rw [Matrix.mul_smul] at hj
  rw [wheel_m]
  exact smul_right_injective _ (inv_ne_zero r.pocketUnit_pos.ne') hj

theorem fwd_deck (hu : u ∈ b.pocketBand) (hv : v ∈ b.pocketBand)
    (e : b.pocketChart u = b.pocketChart v) :
    k.fwd b u = k.fwd b v := by
  refine LinearMap.ext (fun m => ?_)
  simpa only [wheel_zero, Iso.unmat_ident] using
    k.fwd_wheel r hv hu (t := 0) (z := 0) (by rw [wheel_zero, Iso.pos_ident, e]) m

theorem fwd_slide (hu : u ∈ b.pocketBand) (t z m) :
    k.fwd b (slide t z u) m = k.fwd b u ((wheel b t z).unmat m) :=
  k.fwd_wheel r hu ((Peer.of_slide ..).mem hu) (slide_chart r hu t z) m

end

/-! ## Descending a tensor -/

variable {A : Type} {G : A × K4 → KM} {X : K4}

section

variable (r : b.Regular w)
include r

theorem quiet_of_high {z : K} (h : High (2*w) (b.x z)) : b.Quiet z := by
  have low := ((Cove.pos_low r.a).mul (Cove.pos_low r.quiet)).div (Price.ofNat 2) (by norm_num)
  rw [sub_zero, ← two_mul] at low
  apply Door.quiet r
  have e := h.abs_lt low
  rw [abs_of_pos (div_pos (mul_pos r.a.pos r.quiet.pos) (by norm_num))] at e
  exact e.le

theorem of_high (h : High (2*w) (u 2)) : u ∈ domain b := by
  apply r.quiet_near
  apply quiet_of_high r
  rwa [b.x_atDepth r.a.pos.ne']

theorem band (h : u ∈ domain b) : u ∈ b.pocketBand := r.near_wide h

variable [PouchTheory]

/-- Global lifts with spectators. -/
theorem lifts_of_fwd [Locate] {R : Type} [Reps A R]
    (supp : ∀ t, G t ≠ 0 → High (2*w) (b.level t.2))
    (h : LiftsOn (fun z => k.fwd b z.2 (G (z.1, b.pocketChart z.2))) (univ ×ˢ domain b)) :
    Lifts G := by
  apply Stitch.desc r _ (fun t n => r.quiet_near (quiet_of_high r (supp t n)))
  have l : LiftsOn (fun t : A × K4 => |b.atDepth (t.2 2) - b.p₀|) (univ ×ˢ b.pocketBand) := by
    simp only [Ann.atDepth, div_eq_mul_inv]
    exact (((LiftsOn.const _).add ((LiftsOn.id.snd.apply 2).mul (.const _))).sub (.const _)).abs
  refine LiftsOn.glue₂ (DetectOn.lt l (.const b.near))
    (DetectOn.lt (.const b.quiet) l) ?_ ?_ ?_
  · intro t _
    have e : b.quiet < b.near := by linarith only [r.quiet_small, r.quiet.pos]
    exact or_iff_not_imp_left.mpr (fun n => e.trans_le (le_of_not_gt n))
  · refine (k.lifts_back r LiftsOn.id.snd (fun _ ht => ht.2)
      (h.mono fun _ ht => ⟨trivial, ht.2⟩)).congr ?_
    exact fun _ ht => k.back_fwd r ht.1.2 _
  · refine (LiftsOn.const 0).congr fun t ht => Eq.symm ?_
    by_contra n
    have a := supp _ n
    rw [Door.level_chart r ht.1.2] at a
    apply ht.2.not_ge
    apply le_of_lt
    apply quiet_of_high r
    rwa [b.x_atDepth r.a.pos.ne']

variable [ArcTheory] [Arcs A] {S : Set A}
variable (hp : 1003*w ≤ p)
include hp

theorem hol_center (hu : High (2*w) (u 2))
    (h : Hol (fun z => k.fwd b z.2 (G (z.1, b.pocketChart z.2))) (S ×ˢ disc (p - 3*w) u)) :
    Hol G (S ×ˢ disc p (b.pocketChart u)) := by
  apply Stitch.through r (by linarith only [r.width, hp]) (hu.mono (by linarith only [r.width]))
  refine (k.hol_back r (of_high r hu) Hol.id.snd ?_
    (h.mono fun _ ht => ⟨ht.1, ht.2.1⟩)).congr ?_
  · exact fun _ ht => disc_anti (by linarith only [hp]) ht.2.1
  · exact fun _ ht => k.back_fwd r ht.2.2 _

theorem hol_of_fwd (supp : ∀ t, t.1 ∈ S → G t ≠ 0 → High (2*w) (b.level t.2))
    (h : ∀ u : K4, High (2*w) (u 2) →
      Hol (fun z => k.fwd b z.2 (G (z.1, b.pocketChart z.2))) (S ×ˢ disc (p - 3*w) u))
    (X) : Hol G (S ×ˢ disc p X) := by
  by_cases c : ∃ t ∈ S ×ˢ disc p X, G t ≠ 0
  · obtain ⟨⟨a, Y⟩, ⟨ha, hY⟩, n⟩ := c
    have s : High (2*w) (b.level Y) := supp (_, _) ha n
    rw [← disc_eq hY]
    obtain ⟨u, m, rfl⟩ := Door.exists_pocket r
      (Cove.tube r (s.mono (by linarith only [r.width])))
    rw [Door.level_chart r m] at s
    exact k.hol_center r hp s (h u s)
  · push Not at c
    exact (Hol.const 0).congr fun _ hz => (c _ hz).symm

end

/-! ## Constructing the Cartesian tensor -/

open Classical in
/-- Choose one point of the pocket band over the Cartesian point and apply
the inverse transformation to the value of the pocket field there. -/
@[no_expose] def cart (b : Ann K) (f : MF) (X : K4) : KM :=
  if h : ∃ u ∈ b.pocketBand, b.pocketChart u = X then
    k.back b h.choose (f h.choose)
  else 0

variable (r : b.Regular w)
include r

theorem cart_out (h : X ∉ b.tube) (f) : k.cart b f X = 0 := by
  rw [cart, dite_eq_right]
  rintro ⟨u, hu, rfl⟩
  exact h (r.toCharted.into hu)

/-- At X there is one preimage that works for all tensors. -/
theorem cart_at (h : X ∈ b.tube) :
    ∃ u ∈ b.pocketBand, b.pocketChart u = X ∧ ∀ k : Case, ∀ f, k.cart b f X = k.back b u (f u) := by
  have a := Door.exists_pocket r h
  exact ⟨_, a.choose_spec.1, a.choose_spec.2, by intros; rw [cart, dite_eq_left a]⟩

variable {f : MF}

theorem cart_supp (n : k.cart b f X ≠ 0) :
    ∃ u ∈ b.pocketBand, b.pocketChart u = X ∧ f u ≠ 0 := by
  have h : X ∈ b.tube := by_contra fun e => n (k.cart_out r e f)
  obtain ⟨u, hu, hX, c⟩ := cart_at r h
  exact ⟨_, hu, hX, fun e => n (by rw [c, e, map_zero])⟩

theorem fwd_cart [PouchTheory] [StaffTheory] (hu : u ∈ b.pocketBand)
    (deck : ∀ v ∈ b.pocketBand, b.pocketChart v = b.pocketChart u → f v = f u) :
    k.fwd b u (k.cart b f (b.pocketChart u)) = f u := by
  have h : b.pocketChart u ∈ b.tube := r.toCharted.into hu
  obtain ⟨v, hv, hX, c⟩ := cart_at r h
  rw [c, k.fwd_deck r hu hv hX.symm, k.fwd_back r hv, deck v hv hX]

end Case

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
