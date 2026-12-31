module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Shuttle.RestoreShuttle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.RestoreRecover

/-!
# Recovering the missing symbol slots

On any nonempty ticket, a normalized gauge vector `v` has large pairing
with the fast divergence covector `p`. The station test sees the projection
off this line (on each index); the missing components are then determined
by the divergence. Conversely one can complete an arbitrary defect in
the divergence, changing only these missing components.

* `Jumper`: pointwise linear algebra and symbol estimates
* `Axle`: envelope divergence
* `Hem.Sea.complete`: completion with joint support, lifts and widths
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool Pict
open scoped Matrix ComplexConjugate FastAdd

variable [Request] [Design] [Forecast] [Zoom]

namespace Jumper

/-! ## Linear algebra -/

section
omit [Request] [Design] [Forecast] [Zoom]
variable {R : Type} [CommRing R]
open SW
open Matrix

def patch (p w y : Vec R) : SW.Mat R :=
  vecMulVec w y + vecMulVec y w - (p ⬝ᵥ y) • vecMulVec w w

theorem symm (p w y : Vec R) : (patch p w y).IsSymm := by
  rw [Matrix.IsSymm, patch, transpose_sub, transpose_add, transpose_smul]
  simp only [transpose_vecMulVec]
  rw [add_comm]

private theorem contract (u v w : Vec R) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  ext; exact mul_comm ..

variable {p w v a : Vec R}

theorem right (pw : p ⬝ᵥ w = 1) (y) : patch p w y *ᵥ p = y := by
  rw [patch, sub_mulVec, add_mulVec, smul_mulVec,
    contract, contract, contract, dotProduct_comm w, pw, one_smul, one_smul,
    dotProduct_comm p y, add_sub_cancel_left]

theorem mute (z : SW.proj a v *ᵥ w = 0) (p y) :
    SW.proj a v * patch p w y * (SW.proj a v)ᵀ = 0 := by
  rw [patch, mul_sub, mul_add, mul_smul_comm,
    mul_vecMulVec, mul_vecMulVec, mul_vecMulVec, z]
  simp [vecMulVec_mul, vecMul_transpose, z]

theorem annihilate (pw : p ⬝ᵥ w = 1) : SW.proj p w *ᵥ w = 0 := by
  rw [SW.proj, sub_mulVec, one_mulVec, contract, pw, one_smul, sub_self]

private theorem compose (z : SW.proj p w *ᵥ v = 0) (a) : SW.proj p w * SW.proj a v = SW.proj p w := by
  change SW.proj p w * (1 - vecMulVec v a) = _
  rw [mul_sub, mul_one, mul_vecMulVec, z, zero_vecMulVec, sub_zero]

theorem split (z : SW.proj p w *ᵥ v = 0) (a) {h : SW.Mat R} (hs : h.IsSymm) :
    patch p w (h *ᵥ p) + SW.proj p w * (SW.proj a v * h * (SW.proj a v)ᵀ) * (SW.proj p w)ᵀ = h := by
  rw [← mul_assoc (SW.proj p w), mul_assoc _ (SW.proj a v)ᵀ,
    ← transpose_mul, ← mul_assoc (SW.proj p w), compose z a]
  rw [SW.proj, transpose_sub, transpose_one, transpose_vecMulVec, mul_sub, mul_one,
    mul_vecMulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, contract,
    sub_vecMulVec, smul_vecMulVec, sub_mul, one_mul, vecMulVec_mul,
    ← mulVec_transpose, hs.eq, patch]
  abel

end

/-! ## At a station -/

abbrev CVec := SW.Vec KC

variable (f : Gateway) (ℓ : f.register.Label)

def freq (z : Place) : CVec := KC.I • ED.mom f.road ℓ z

open Classical in
def axis (z : Place) : CVec :=
  if ℓ.Hard then Pit.back (ED.gauge f.c ℓ.side z).E else Pi.single 1 1

def key (z : Place) : KC := freq f ℓ z ⬝ᵥ axis f ℓ z
def lever (z : Place) : CVec := (key f ℓ z)⁻¹ • axis f ℓ z

/-- Complete the divergence component, preserving the test. -/
def fix (z : Place) (y : CVec) : KM := patch (freq f ℓ z) (lever f ℓ z) y

variable {f ℓ} {z : Place} {m : KM}

private theorem E_price (u : f.Usable) (hz : z ∈ f.c.rock) (d) :
    Price 0 (ED.gauge f.c d z).E :=
  fun i j => ((u.rig.rock.frame d).price hz i j).ofK

private theorem axis_price (u : f.Usable) (hz : z ∈ f.c.rock) (ℓ) : Price 0 (axis f ℓ z) := by
  rw [axis]; split
  · exact Pit.price_back (E_price u hz _)
  · intro i; rw [Pi.single_apply]; split
    · exact .one
    · exact .zero

theorem listen_price (u : f.Usable) (hz : z ∈ f.c.rock) (ℓ) {q} (h : Price q m) :
    Price q (listen f ℓ z m) := by
  rw [listen]; split
  · intro i j; rw [Soft.tt, Matrix.of_apply]; split
    · exact .zero
    · exact h i j
  split
  · exact Pit.price_test
      (Pit.price_pivot (u.rig.rock.met.price hz) (E_price u hz _))
      (Pit.price_back (E_price u hz _)) h
  · intro i j; rw [Glider.lightTest, Matrix.of_apply]; split
    · exact .zero
    · exact h i j

private theorem ear [Geo.MeridianTheory] (u : f.Usable) (hz : z ∈ f.c.rock) (hℓ : ℓ ≠ 0) :
    ∃ a : CVec, a ⬝ᵥ axis f ℓ z = 1 ∧ ∀ m : KM, m.IsSymm →
      listen f ℓ z m = SW.proj a (axis f ℓ z) * m * (SW.proj a (axis f ℓ z))ᵀ := by
  by_cases h : ℓ.Hard
  · let b := ED.gauge f.c ℓ.side z
    refine ⟨Pit.pivot b.g b.E, ?_, ?_⟩
    · rw [axis, ite_eq_left h]
      exact (Pit.gram_frame (u.rig.rock.close hz) _).pivot_dot
    · intro m hm
      have r : SW.symm m = m := by
        rw [SW.symm, hm.eq, ← two_smul KC m, smul_smul, mul_comm, EE.two_mul_half, one_smul]
      rw [listen, ite_eq_right hℓ, ite_eq_left h, axis, ite_eq_left h, ED.Gauge.test, SW.test, r]
  · let e : CVec := Pi.single 1 1
    rw [axis, ite_eq_right h]
    refine ⟨e, by simp [e], ?_⟩
    intro m hm
    rw [listen, ite_eq_right hℓ, ite_eq_right h]
    have r : SW.proj e e = Matrix.diagonal (fun i => if i = 1 then 0 else 1) := by
      ext i j : 1
      by_cases a : i = 1 <;> by_cases b : j = 1
      all_goals simp [Matrix.vecMulVec, SW.proj, e, Matrix.one_apply, Matrix.diagonal_apply,
        Pi.single_apply, a, b, eq_comm]
    rw [r, Matrix.diagonal_transpose]
    ext i j : 1
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Glider.lightTest, Matrix.of_apply]
    by_cases a : i = 1 <;> simp [a]

/-- One price, for the gliding frequencies, need not be exact. The
loss can be taken far below the room in the recovery estimate. -/
abbrev loss (f : Gateway) : ℝ := 0.0001 * f.c.ω

/-- Extra clearance at live gliding frequencies (a geometric input). -/
def Clear (f : Gateway) : Prop :=
  ∀ ℓ z, f.RigStage ℓ z → ℓ.Gliding →
    Low (-f.c.ω + f.c.gleamFee) (f.road.momentum ℓ z 1) ∧
    Price (-f.c.ω - 2 * f.c.gleamFee) (f.road.momentum ℓ z)

theorem rock (h : f.RigStage ℓ z) : z ∈ f.c.rock :=
  h.radial.mono (by eprice [f.c.y.pos])

private theorem hard_key (ha : ℓ.Hard) :
    key f ℓ z = KC.I * (f.c.gain ℓ.side (f.road.momentum ℓ) z : KC) := by
  rw [key, freq, smul_dotProduct, smul_eq_mul, axis, ite_eq_left ha]
  congr 1
  rw [Chance.gain, dotProduct, dotProduct, KC.ofK_sum]
  simp only [KC.ofK_mul]; rfl

private theorem pay {q} (h : Price q (f.road.momentum ℓ z)) :
    Price q (freq f ℓ z) :=
  (Price.I.smul (show Price q (ED.mom f.road ℓ z) from fun i => (h i).ofK)).mono (by simp)

structure Safe (f : Gateway) (ℓ : f.register.Label) (z : Place) : Prop where
  use : f.Usable
  rock : z ∈ f.c.rock
  ne : ℓ ≠ 0
  cash : ∃ q, -f.c.Hfreq ≤ q ∧ q ≤ -0.99 * f.c.ω ∧
    Price q (freq f ℓ z) ∧ Low (q + loss f) (key f ℓ z)

private theorem hard_cash (u : f.Usable) (h : f.RigStage ℓ z) (ha : ℓ.Hard) :
    ∃ q, -f.c.Hfreq ≤ q ∧ q ≤ -0.99 * f.c.ω ∧
      ∀ x ∈ f.road.hood .glow z, f.c.RigBase ℓ.side (f.road.momentum ℓ) q x := by
  have r := u.rig.here h
  by_cases d : ℓ.D ≠ 0
  · obtain ⟨q, qm, -, b⟩ := (r.d d).base
    rw [show ℓ.side = true from by simp [Register.Label.side, d]]
    exact ⟨_, qm.1, qm.2.trans (by eprice [f.c.y.pos]), b _ rfl⟩
  · obtain ⟨q, qm, b⟩ := r.e (not_not.mp d) (ha.resolve_left d)
    rw [show ℓ.side = false from by simp [Register.Label.side, not_not.mp d]]
    exact ⟨_, le_trans (by eprice [f.c.y.pos]) qm.1, qm.2.trans (by eprice [f.c.y.pos]), b⟩
theorem safe (u : f.Usable) (clear : Clear f) (h : f.RigStage ℓ z) (n : ℓ ≠ 0) :
    Safe f ℓ z := by
  refine ⟨u, rock h, n, ?_⟩
  by_cases ha : ℓ.Hard
  · have hz : z ∈ f.road.hood .glow z := ⟨mem_disc_self, mem_disc_self, mem_disc_self⟩
    obtain ⟨q, lo, hi, b⟩ := hard_cash u h ha
    specialize b z hz
    rw [hard_key ha]
    exact ⟨q, lo, hi, pay b.price, (ExactPrice.I.low.mul b.gain.low.ofK).mono (by eprice [f.c.y.pos])⟩
  · have gl : ℓ.Gliding := by
      rw [Register.Label.Hard, not_or, not_not, not_not] at ha
      exact ⟨ha.1, ha.2, fun g => n (Register.Label.ext ha.1 ha.2 g)⟩
    obtain ⟨lo, p⟩ := clear ℓ z h gl
    refine ⟨_, by eprice [f.c.y.pos], by eprice [f.c.y.pos], pay p, ?_⟩
    rw [key, axis, ite_eq_right ha, dotProduct_single, mul_one]
    exact (ExactPrice.I.low.mul lo.ofK).mono (by eprice [f.c.y.pos])

namespace Safe
variable (s : Safe f ℓ z)
include s

theorem coarse : Price (-f.c.Hfreq) (freq f ℓ z) := by
  obtain ⟨_, lo, -, p, -⟩ := s.cash; exact p.mono lo

theorem key_low : Low (-0.9 * f.c.ω) (key f ℓ z) := by
  obtain ⟨_, -, hi, -, k⟩ := s.cash; exact k.mono (by eprice [hi, f.c.y.pos])

theorem pair : freq f ℓ z ⬝ᵥ lever f ℓ z = 1 := by
  rw [lever, dotProduct_smul, smul_eq_mul]
  exact inv_mul_cancel₀ s.key_low.ne_zero

theorem repaired (y) : fix f ℓ z y *ᵥ freq f ℓ z = y := right s.pair _

omit s [Request] [Design] [Forecast] in
private theorem rank {p q} {u v : CVec} (a : Price p u) (b : Price q v) :
    Price (p+q) (Matrix.vecMulVec u v) := fun i j => (a i).mul (b j)

theorem save {p} {y : CVec} (h : Price p y) :
    Price (p + 0.9 * f.c.ω) (fix f ℓ z y) := by
  obtain ⟨q, -, hi, p', k⟩ := s.cash
  have w : Price (-(q + loss f) + 0) (lever f ℓ z) := k.inv.smul (axis_price s.use s.rock ℓ)
  have d : Price (q+p) (freq f ℓ z ⬝ᵥ y) := Price.sum fun i _ => (p' i).mul (h i)
  exact (((rank w h).mono (by eprice [hi, f.c.y.pos])).add
    ((rank h w).mono (by eprice [hi, f.c.y.pos]))).sub
    ((d.smul (rank w w)).mono (by eprice [hi, f.c.y.pos]))

private theorem pr : Price (-loss f) (SW.proj (freq f ℓ z) (lever f ℓ z)) := by
  obtain ⟨q, -, -, p', k⟩ := s.cash
  have i : Price 0 (1 : KM) := by
    intro i j; rw [Matrix.one_apply]; split
    · exact .one
    · exact .zero
  exact (i.mono (by eprice [f.c.y.pos])).sub
    ((rank (k.inv.smul (axis_price s.use s.rock ℓ)) p').mono (by eprice []))

variable [Geo.MeridianTheory]

theorem silent (y) : listen f ℓ z (fix f ℓ z y) = 0 := by
  obtain ⟨a, h, e⟩ := ear s.use s.rock s.ne
  rw [fix, e _ (symm ..)]
  apply mute
  rw [lever, Matrix.mulVec_smul, annihilate h, smul_zero]

theorem recover {p} (hs : m.IsSymm) (sound : Price (p + 0.001 * f.c.ω) (listen f ℓ z m))
    (div : Price (p - 0.9 * f.c.ω) (m *ᵥ freq f ℓ z)) : Price p m := by
  obtain ⟨a, -, e⟩ := ear s.use s.rock s.ne
  have k : SW.proj (freq f ℓ z) (lever f ℓ z) *ᵥ axis f ℓ z = 0 := by
    rw [SW.proj, Matrix.sub_mulVec, Matrix.one_mulVec, contract, lever, ← key,
      smul_smul, mul_inv_cancel₀ s.key_low.ne_zero, one_smul, sub_self]
  rw [← split k a hs, ← e _ hs]
  exact ((s.save div).mono (by eprice [])).add
    (((s.pr.matMul sound).matMul (fun i j => s.pr j i)).mono (by eprice [f.c.y.pos]))

end Safe

@[simp] theorem fix_zero (f : Gateway) (ℓ z) : fix f ℓ z 0 = 0 := by simp [fix, patch]

theorem lever_price (s : Safe f ℓ z) : Price (0.9 * f.c.ω) (lever f ℓ z) :=
  (s.key_low.inv.smul (axis_price s.use s.rock ℓ)).mono (by eprice [])

/-! ## Regularity of the coefficients -/

theorem freq_neg (f : Gateway) (ℓ z) : freq f (-ℓ) z = star (freq f ℓ z) := by
  funext i
  unfold freq ED.mom; rw [Road.momentum_neg]; simp

private theorem axis_neg (f : Gateway) (ℓ z) : axis f (-ℓ) z = star (axis f ℓ z) := by
  rw [axis, axis]
  by_cases h : ℓ.Hard
  · rw [ite_eq_left (Register.Label.hard_neg.mpr h), ite_eq_left h, Register.Label.side_neg]
    funext i; rw [Pi.star_apply]
    exact (KC.conj_ofK _).symm
  · rw [ite_eq_right (mt Register.Label.hard_neg.mp h), ite_eq_right h]
    funext i; rw [Pi.star_apply, Pi.single_apply]; split <;> simp

theorem lever_neg (f : Gateway) (ℓ z) : lever f (-ℓ) z = star (lever f ℓ z) := by
  simp only [lever, key, axis_neg, freq_neg, star_smul, star_inv₀, dotProduct,
    star_sum, star_mul', Pi.star_apply]

theorem fix_neg (f : Gateway) (ℓ z y) :
    fix f (-ℓ) z (star y) = (fix f ℓ z y).map conj := by
  ext i j : 1
  simp only [fix, patch, freq_neg, lever_neg, dotProduct, Matrix.vecMulVec, Matrix.add_apply,
    Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
    starRingEnd_apply, star_sum, star_mul', star_add, star_sub, Matrix.of_apply]

theorem freq_deck (u : f.Usable) (h : f.RigStage ℓ z) {q y} (d : f.c.DeckY y) :
    freq f ℓ (z + (q, 0, y)) = freq f ℓ z := by
  have e : f.road.momentum ℓ (z + (q, 0, y)) = f.road.momentum ℓ z := by
    calc
      _ = f.road.momentum ℓ (z + (0, 0, y)) := by
        simp only [Road.momentum, Chance.momentum, Prod.snd_add]
      _ = _ := (u.rig.here h).deck d
  unfold freq ED.mom; rw [e]

theorem fix_deck (u : f.Usable) (h : f.RigStage ℓ z) {q y} (d : f.c.DeckY y) :
    fix f ℓ (z + (q, 0, y)) = fix f ℓ z := by
  have a : axis f ℓ (z + (q, 0, y)) = axis f ℓ z := by
    have e : Geo.frame (f.c.gp (z + (q, 0, y))) ℓ.side = Geo.frame (f.c.gp z) ℓ.side := calc
        _ = Geo.frame (f.c.gp (z + (0, 0, y))) ℓ.side := by simp only [Chance.gp, mid, Prod.snd_add]
        _ = Geo.frame (f.c.gp z) ℓ.side := (u.rig.rock.frame ℓ.side).deck (rock h) d
    unfold axis; dsimp only [ED.gauge]
    rw [e]
  unfold fix lever key; rw [freq_deck u h d, a]

theorem hol_freq (u : f.Usable) (h : f.RigStage ℓ z) :
    Hol (freq f ℓ) (f.road.hood .glow z) :=
  hol_pi_iff.mpr fun i => (Hol.const KC.I).mul
    (((u.rig.here h).hol.apply i).linear (Algebra.linearMap K KC))

theorem hol_lever [ArcTheory] (u : f.Usable) (h : f.RigStage ℓ z) {U}
    (hU : U ⊆ f.road.hood .glow z)
    (hU' : U ⊆ Set.univ ×ˢ disc f.c.flagFee z.2) :
    Hol (lever f ℓ) U := by
  by_cases ha : ℓ.Hard
  · have ax : Hol (axis f ℓ) U := by
      have r := ((u.rig.rock.frame ℓ.side).wide (rock h)).mono hU'
      unfold axis; simp only [ite_eq_left ha]
      exact hol_pi_iff.mpr fun i => ((hol_pi_iff.mp (hol_pi_iff.mp r i)) 1).linear
        (Algebra.linearMap K KC)
    have k : Hol (key f ℓ) U :=
      Hol.sum (s := Finset.univ) fun i _ => (((hol_freq u h).mono hU).apply i).mul (ax.apply i)
    obtain ⟨q, -, -, r⟩ := hard_cash u h ha
    have i := k.inv (p := 0 + q) fun z hz => by
      rw [hard_key ha]
      exact ExactPrice.I.mul (r z (hU hz)).gain.ofK
    exact hol_pi_iff.mpr fun j => i.mul (ax.apply j)
  · unfold lever key axis
    simp only [ite_eq_right ha, dotProduct_single]
    simp only [freq, ED.mom, Pi.smul_apply, Road.momentum, Chance.momentum,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    apply Hol.const

omit [Request] [Design] [Forecast] in
theorem hol_patch {A : Type} [Arcs A] {U : Set A} {p w y : A → CVec}
    (ph : Hol p U) (wh : Hol w U) (yh : Hol y U) :
    Hol (fun a => patch (p a) (w a) (y a)) U := by
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
  have d : Hol (fun a => p a ⬝ᵥ y a) U :=
    Hol.sum fun k _ => (ph.apply k).mul (yh.apply k)
  exact (((wh.apply i).mul (yh.apply j)).add ((yh.apply i).mul (wh.apply j))).sub
    (d.mul ((wh.apply i).mul (wh.apply j)))

section
variable {A R : Type} [Reps A R] {U : Set A} {l : A → f.register.Label} {p : A → Place}

theorem lifts_freq (u : f.Usable) (h : ∀ a ∈ U, f.RigStage (l a) (p a))
    (hl : LiftsOn l U) (hp : LiftsOn p U) :
    LiftsOn (fun a => freq f (l a) (p a)) U :=
  LiftsOn.pi fun i => (LiftsOn.const KC.I).mul
    ((u.rig.lift.comp (hl.pair hp) (fun a => h a)).apply i).ofK

private theorem lifts_axis (u : f.Usable) (h : ∀ a ∈ U, f.RigStage (l a) (p a))
    (hl : LiftsOn l U) (hp : LiftsOn p U) :
    LiftsOn (fun a => axis f (l a) (p a)) U := by
  have r (d) : LiftsOn (fun a => Pit.back (ED.gauge f.c d (p a)).E) U :=
    LiftsOn.pi fun i =>
      (((u.rig.rock.frame d).lifts.comp hp (fun a ha => rock (h a ha))).entry i 1).ofK
  have d := hl.labelD.ne (.const 0)
  refine LiftsOn.split (P := fun a => (l a).Hard) (d.or (hl.labelE.ne (.const 0))) ?_ ?_
  · refine LiftsOn.split (d.mono fun _ ha => ha.1) ?_ ?_
    · refine ((r true).mono fun _ ha => ha.1.1).congr fun a ha => ?_
      simp [axis, ha.1.2, Register.Label.side, ha.2]
    · refine ((r false).mono fun _ ha => ha.1.1).congr fun a ha => ?_
      simp [axis, ha.1.2, Register.Label.side, not_not.mp ha.2]
  · exact (LiftsOn.const (Pi.single 1 1 : CVec)).congr fun a ha => by rw [axis, ite_eq_right ha.2]

theorem lifts_lever (u : f.Usable) (clear : Clear f) (h : ∀ a ∈ U, f.RigStage (l a) (p a))
    (ne : ∀ a ∈ U, l a ≠ 0)
    (hl : LiftsOn l U) (hp : LiftsOn p U) :
    LiftsOn (fun a => lever f (l a) (p a)) U := by
  have ax := lifts_axis u h hl hp
  have k : LiftsOn (fun a => key f (l a) (p a)) U :=
    LiftsOn.sum (f := fun i a => freq f (l a) (p a) i * axis f (l a) (p a) i)
      (s := Finset.univ) fun i _ => ((lifts_freq u h hl hp).apply i).mul (ax.apply i)
  exact .pi fun i =>
    (k.inv fun a ha => (safe u clear (h a ha) (ne a ha)).key_low.ne_zero).mul (ax.apply i)

end

/-! ## Limited-locus substitution for liftability -/

open Ultra in
omit [Request] [Design] [Forecast] in
/-- Substitute a vector of coefficients `g a` into `r a`. They only need
to be liftable and have a price bound on `S`, where they affect the result.
No sharp test of membership in `S` is needed. -/
theorem substitute {A R B T C D : Type} [Reps A R] [Reps C D]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps B T] [RepsCart B T]
    {S U : Set A} {g : A → B} (L : LiftsOn g S) {q : ℝ} (P : ∀ a ∈ S, Price q (g a))
    (r : A → B → C) (H : LiftsOn (Function.uncurry r) (U ×ˢ Set.univ))
    (E : ∀ a ∈ U, a ∉ S → ∀ b, r a b = r a (g a)) :
    LiftsOn (fun a => r a (g a)) U := by
  obtain ⟨p, pq⟩ := exists_lt q
  let clip : Hy (R → T) := fun x => if ‖L.model x‖ < stepR p then L.model x else 0
  refine ⟨fun x => H.model (x, clip x), fun a ha x hx => ?_⟩
  by_cases h : a ∈ S
  · have u := L.models h hx
    have k : Reads (g a) (clip x) := u.congr
      ((u.price_norm_raw_iff.mp (P a h) _ pq).mono fun t => (ite_eq_left t).symm)
    exact H.models ⟨ha, trivial⟩ (hx.pair k)
  · have k : Moderate ‖clip x‖ := by
      refine moderate_iff.mpr ⟨p, .of_forall fun {_} => ?_⟩
      rw [abs_norm]
      unfold clip; split
      · exact le_of_lt ‹_›
      · exact norm_zero.trans_le (stepR_pos p).le
    obtain ⟨b, w⟩ := k.exists_norm_value (A := B)
    change Reads (r a (g a)) _
    rw [← E _ ha h b]
    exact H.models ⟨ha, trivial⟩ (hx.pair w)

omit [Request] [Design] [Forecast] in
private theorem lifts_patch {A R : Type} [Reps A R] {U : Set A} {p w y : A → CVec}
    (ph : LiftsOn p U) (wh : LiftsOn w U) (yh : LiftsOn y U) :
    LiftsOn (fun a => patch (p a) (w a) (y a)) U := by
  refine .matrix fun i j => ?_
  have d : LiftsOn (fun a => p a ⬝ᵥ y a) U :=
    LiftsOn.sum (f := fun k a => p a k * y a k) (s := Finset.univ)
      fun k _ => (ph.apply k).mul (yh.apply k)
  exact (((wh.apply i).mul (yh.apply j)).add ((yh.apply i).mul (wh.apply j))).sub
    (d.mul ((wh.apply i).mul (wh.apply j)))

theorem lifts_fix {A R : Type} [Reps A R] {U : Set A} {l : A → f.register.Label} {p : A → Place}
    (u : f.Usable) (clear : Clear f) {y : A → CVec}
    (h : ∀ a ∈ U, y a ≠ 0 → f.RigStage (l a) (p a) ∧ l a ≠ 0)
    (hl : LiftsOn l U) (hp : LiftsOn p U) (hy : LiftsOn y U) :
    LiftsOn (fun a => fix f (l a) (p a) (y a)) U := by
  let S := {a ∈ U | y a ≠ 0}
  have t : S ⊆ U := fun _ ha => ha.1
  have stage (a) (ha : a ∈ S) := (h a ha.1 ha.2).1
  have n (a) (ha : a ∈ S) := (h a ha.1 ha.2).2
  refine substitute
    ((lifts_freq u stage (hl.mono t) (hp.mono t)).pair
      (lifts_lever u clear stage n (hl.mono t) (hp.mono t)))
    (q := -f.c.Hfreq) ?_ (fun a b => patch b.1 b.2 (y a)) ?_ ?_
  · intro a ha
    have s := safe u clear (stage a ha) (n a ha)
    exact ⟨s.coarse, (lever_price s).mono (by eprice [f.c.y.pos])⟩
  · exact lifts_patch LiftsOn.id.snd.fst LiftsOn.id.snd.snd
      (hy.comp LiftsOn.id.fst (fun _ h => h.1))
  · intro a ha h b
    have e : y a = 0 := by_contra fun ne => h ⟨ha, ne⟩
    simp [e, patch]

end Jumper

/-! ## Envelope divergence

After removing the carrier, use `flux`, split into the fast symbol
and `slow` (ordinary first-order covariant divergence per the pocket
metric). All estimates on coefficients come from the rig.
-/

namespace Axle

open Jumper Filter

abbrev Christ := Fin 4 → Fin 4 → Fin 4 → KC

def conn (c : Chance) (z : Place) : Christ :=
  EE.christ (c.met z)⁻¹ (c.spot z).2.1

def slow (c : Chance) (b : Place → KM) (z : Place) : CVec :=
  EE.divDen (conn c z) (b z) (fun i => c.dp i b z)

def flux (f : Gateway) (ℓ : f.register.Label) (b : Place → KM) (z : Place) : CVec :=
  (b z *ᵥ freq f ℓ z) + slow f.c b z

variable {c : Chance} {z : Place}

private theorem first (c : Chance) (z) :
    (c.spot z).2.1 = fun i => c.dp i c.met z := by
  simp [Chance.spot, Chance.pack]

theorem conn_price [ArcTheory] (r : c.Rock) (hz : z ∈ c.rock) :
    Price (-c.flagFee) (conn c z) := by
  have h (i) : Price (0 - c.flagFee) (c.dp i c.met z) :=
    price_difZ (r.met.wide hz) (fun _ h => r.met.price (c.floorBox_rock hz h))
      (c.floorBox_line (c.mem_floorBox z) i)
  rw [conn, first]
  intro i j k
  have q (a) := ((h j k a).add (h k j a)).sub (h a j k)
  exact (Pit.price_half.mul (.sum fun a _ => (r.met_inv.price hz i a).mul (q a))).mono (by simp)

theorem conn_deck (r : c.Rock) (hz : z ∈ c.rock) {q y} (d : c.DeckY y) :
    conn c (z + (q, 0, y)) = conn c z := by
  have e : c.spot (z + (q, 0, y)) = c.spot z :=
    (c.spot_eq (p := z + (q, 0, y)) (q := z + (0, 0, y)) rfl).trans (r.deck hz d)
  rw [conn, conn, show c.met (z + (q, 0, y)) = c.met z from congrArg Prod.fst e, e]

theorem conn_real (c : Chance) (z i j k) : conj (conn c z i j k) = conn c z i j k := by
  have h : (fun x => (c.met x).map conj) = c.met := by
    funext x; ext _ _ : 1; exact KC.conj_ofK _
  have d (i j k) : conj (c.dp i c.met z j k) = c.dp i c.met z j k := by
    change (difZ c.met z (c.velocity i)).map conj j k = c.dp i c.met z j k
    rw [← Chance.difZ_conj, h]; rfl
  have v (i j) : conj ((c.met z)⁻¹ i j) = (c.met z)⁻¹ i j := by
    have e : (c.met z)ᴴᵀ = c.met z := congrFun h z
    change (c.met z)⁻¹ᴴᵀ i j = _
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv, e]
  rw [conn, first]
  simp only [EE.christ, map_mul, EE.map_half, map_sum, map_sub, map_add, d, v]

theorem hol_conn [ArcTheory] (r : c.Rock) (hz : z ∈ c.rock) :
    Hol (conn c) (c.floorBox z) := by
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => hol_pi_iff.mpr fun k => ?_
  have d a b g : Hol (fun x => (c.spot x).2.1 a b g) _ :=
    ((((r.spot hz).snd.fst.apply a).apply b).apply g)
  unfold conn EE.christ
  exact (Hol.const EE.half).mul (Hol.sum fun a _ =>
    (((r.met_inv.wide hz).apply i).apply a).mul (((d j k a).add (d k j a)).sub (d a j k)))

theorem lift_conn [TransferTheory] [FilterTheory] [ArcTheory] (r : c.Rock) :
    LiftsOn (conn c) c.rock := by
  refine .pi fun i => .pi fun j => .pi fun k => ?_
  have d a b g : LiftsOn (fun x => (c.spot x).2.1 a b g) _ :=
    (r.lift_spot.snd.fst.apply a).entry b g
  unfold conn EE.christ
  refine (LiftsOn.const EE.half).mul (.sum fun a _ => ?_)
  exact (r.met_inv.lifts.entry i a).mul (((d j k a).add (d k j a)).sub (d a j k))

variable {f : Gateway} {ℓ : f.register.Label} {b b' : Place → KM}

/-- Loose common rate of slow differentiation. -/
abbrev drag (c : Chance) := 0.8 * c.ω

theorem slow_price [ArcTheory] (r : c.Rock) (hz : z ∈ c.rock)
    {p} (h : Price p (b z)) (d : ∀ i, Price (p - drag c) (c.dp i b z)) :
    Price (p - drag c) (slow c b z) :=
  fun i => (Price.sum (fun a _ => d a a i)).add (.sum fun a _ => .sum fun k _ =>
    ((conn_price r hz i a k).mul (h a k)).mono (by eprice [c.y.pos]))

theorem slow_sub [ArcTheory] (c : Chance) (h : HolAt b z) (h' : HolAt b' z) :
    slow c (b - b') z = slow c b z - slow c b' z := by
  have d (i) : c.dp i (b - b') z = c.dp i b z - c.dp i b' z := h.difZ_sub h' _
  funext i
  simp only [slow, EE.divDen, d, Pi.sub_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  abel

theorem flux_conj (f : Gateway) (ℓ b z) :
    flux f (-ℓ) (ED.barLane b) z = star (flux f ℓ b z) := by
  rw [flux, flux, star_add, freq_neg]
  congr 1
  · funext i
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
    rfl
  · funext i
    rw [Pi.star_apply, ← starRingEnd_apply]
    unfold ED.barLane
    simp only [slow, EE.divDen, Chance.dp, Chance.difZ_conj, map_add, map_sum, map_mul,
      conn_real, Matrix.map_apply]

theorem flux_deck (u : f.Usable) (h : b z ≠ 0 → f.RigStage ℓ z) {q y} (d : f.c.DeckY y)
    (e : ∀ z, b (z + (q, 0, y)) = b z) :
    flux f ℓ b (z + (q, 0, y)) = flux f ℓ b z := by
  simp only [flux, slow, e, f.c.dp_period e]
  by_cases hz : b z ≠ 0
  · rw [freq_deck u (h hz) d, conn_deck u.rig.rock (rock (h hz)) d]
  · rw [not_not.mp hz]
    funext; simp [EE.divDen]

theorem flux_void (h : b =ᶠ[nhdsZ z] 0) : flux f ℓ b z = 0 := by
  have d (i) : f.c.dp i b z = 0 := (difZ_congr h _).trans (difZ_const ..)
  rw [flux, slow, (show b z = 0 by obtain ⟨_, h⟩ := h; exact h mem_disc_self)]
  funext i; simp [EE.divDen, d]

omit [Request] [Design] [Forecast] in
private theorem hol_form {A : Type} [Arcs A] {U : Set A}
    {b : A → KM} {d : Fin 4 → A → KM} {p : A → CVec} {g : A → Christ}
    (hb : Hol b U) (hd : ∀ i, Hol (d i) U)
    (hp : Hol p U) (hg : Hol g U) :
    Hol (fun a => b a *ᵥ p a + EE.divDen (g a) (b a) (fun i => d i a)) U := by
  refine hol_pi_iff.mpr fun i => ?_
  simp only [Pi.add_apply, EE.divDen, Matrix.mulVec, dotProduct]
  refine Hol.add (Hol.sum ?_) (.add (.sum ?_) (.sum fun j _ => .sum fun k _ => ?_))
  · exact fun k _ => ((hb.apply i).apply k).mul (hp.apply k)
  · exact fun k _ => ((hd k).apply k).apply i
  exact (((hg.apply i).apply j).apply k).mul ((hb.apply j).apply k)

theorem hol_flux [ArcTheory] (u : f.Usable) (h : f.RigStage ℓ z)
    {U} (w : WideZ U) (hU : U ⊆ f.road.hood .glow z) (hU' : U ⊆ f.c.floorBox z)
    (hb : Hol b U) : Hol (flux f ℓ b) U :=
  hol_form hb (fun _ => hb.hol_difZ_const w _) ((hol_freq u h).mono hU)
    ((hol_conn u.rig.rock (rock h)).mono hU')

/-- Through a control-parameter disc. -/
theorem flux_family [ArcTheory] (f : Gateway) (ℓ)
    {b : K → Place → KM} {x : K} {r} {U : Set Place} (hz : z ∈ U) (w : WideZ U)
    (hb : ∀ t ∈ disc r x, Hol (b t) U)
    (hv : ∀ z ∈ U, Hol (fun t => b t z) (disc r x)) :
    Hol (fun t => flux f ℓ (b t) z) (disc r x) := by
  refine hol_form (hv z hz) (d := fun i t => f.c.dp i (b t) z)
    (p := fun _ => freq f ℓ z) (g := fun _ => conn f.c z) (fun i => ?_) (.const _) (.const _)
  have h : Hol (Function.uncurry b) (disc r x ×ˢ U) := hol_prod hb hv
  refine ((h.hol_difZ_const ((WideZ.disc ..).prod w) (0, f.c.velocity i)).comp
    (Hol.id.pair (.const z)) (fun _ t => ⟨t, hz⟩)).congr (fun t _ => ?_)
  apply difZ_congr_line
  filter_upwards with s
  simp

omit [Request] [Design] [Forecast] in
private theorem lift_form {A R : Type} [Reps A R] {U : Set A}
    {b : A → KM} {d : Fin 4 → A → KM} {p : A → CVec} {g : A → Christ}
    (hb : LiftsOn b U) (hd : ∀ i, LiftsOn (d i) U)
    (hp : LiftsOn p U) (hg : LiftsOn g U) :
    LiftsOn (fun a => b a *ᵥ p a + EE.divDen (g a) (b a) (fun i => d i a)) U := by
  refine LiftsOn.pi fun i => ?_
  simp only [Pi.add_apply, EE.divDen, Matrix.mulVec, dotProduct]
  refine LiftsOn.add (LiftsOn.sum ?_) (.add (.sum ?_) (.sum fun j _ => .sum fun k _ => ?_))
  · exact fun k _ => (hb.entry i k).mul (hp.apply k)
  · exact fun k _ => (hd k).entry k i
  exact (((hg.apply i).apply j).apply k).mul (hb.entry j k)

theorem lift_flux [TransferTheory] [FilterTheory] [ArcTheory]
    {A R : Type} [Reps A R] {U : Set A} {b : A → Place → KM}
    {l : A → f.register.Label} {p : A → Place}
    (u : f.Usable) (cl : Clear f)
    (hb : LiftsOn (fun a => b a (p a)) U)
    (hd : ∀ i, LiftsOn (fun a => f.c.dp i (b a) (p a)) U)
    (hl : LiftsOn l U) (hp : LiftsOn p U)
    (h : ∀ a ∈ U, b a (p a) ≠ 0 → f.RigStage (l a) (p a) ∧ l a ≠ 0) :
    LiftsOn (fun a => flux f (l a) (b a) (p a)) U := by
  let S := {a ∈ U | b a (p a) ≠ 0}
  have t : S ⊆ U := fun _ ha => ha.1
  have stage a (ha : a ∈ S) := (h a ha.1 ha.2).1
  refine substitute
    ((lifts_freq u stage (hl.mono t) (hp.mono t)).pair
      ((lift_conn u.rig.rock).comp (hp.mono t) fun a ha => rock (stage a ha)))
    (q := -f.c.Hfreq) ?_
    (fun a c => b a (p a) *ᵥ c.1 + EE.divDen c.2 (b a (p a)) (fun i => f.c.dp i (b a) (p a))) ?_ ?_
  · intro a ha
    exact ⟨(safe u cl (stage a ha) (h a ha.1 ha.2).2).coarse,
      (conn_price u.rig.rock (rock (stage a ha))).mono (by eprice [f.c.y.pos])⟩
  · exact lift_form (hb.comp (.fst .id) (fun _ h => h.1))
      (fun i => (hd i).comp (.fst .id) (fun _ h => h.1))
      LiftsOn.id.snd.fst LiftsOn.id.snd.snd
  · intro a ha h c
    have e : b a (p a) = 0 := by_contra fun ne => h ⟨ha, ne⟩
    rw [e, Matrix.zero_mulVec, Matrix.zero_mulVec]
    funext; simp [EE.divDen]

/-! ## Relation to pocket-coordinate divergence -/

theorem hol_eval {A : Type} [Arcs A] {U : Set A} (c : Chance)
    {θ : A → K} {a : A → KV 3} {u : A → K4}
    (hθ : Hol θ U) (ha : Hol a U) (hu : Hol u U) :
    Hol (fun x => eval c (θ x) (a x) (u x)) U := by
  simp only [eval, Chance.place, Ann.pocket, Matrix.cons_val_one, Matrix.cons_val_zero,
    div_eq_mul_inv]
  refine hθ.pair (.pair (.add (.mul (.mul (hu.apply _) (.const _)) (.const _)) (ha.apply _))
    (.pair (.pair ?_ (ha.apply _)) (.pair (hu.apply _) (hu.apply _))))
  exact (((hu.apply _).mul (.const _)).mul (.const _)).add (ha.apply _)

theorem holAt_eval (c : Chance) (θ a u) : HolAt (eval c θ a) u :=
  ⟨0, hol_eval c (.const _) (.const _) .id⟩

section
variable [ArcTheory]

/-- First jet of a field expressed on the cylinder. -/
theorem dm {g : MF} {F : Cyl → KM} {u θ a}
    (e : g =ᶠ[nhdsZ u] F ∘ eval c θ a)
    (h : HolAt F (eval c θ a u)) (i) :
    EE.Spot.dm g u i = Spool.dx c i F (eval c θ a u) := by
  rw [dx_eval]
  have h := h.comp (holAt_eval c θ a u)
  ext j k : 1
  have e' : (fun u => g u j k) =ᶠ[nhdsZ u] (fun u => F (eval c θ a u) j k) :=
    e.mono fun _ e => congrArg (· j k) e
  exact ((difZ_congr e' (Pi.single i 1)).trans ((h.apply j).difZ_apply k _)).trans
    (congrFun (h.difZ_apply j _) k)

theorem christ {g : MF} {u a}
    (e : g =ᶠ[nhdsZ u] c.met ∘ c.place a) (r : c.Rock) (hz : c.place a u ∈ c.rock) :
    EE.Spot.christ g u = conn c (c.place a u) := by
  have h : HolAt c.met (eval c 0 a u).2.2 :=
    ⟨_, (r.met.wide hz).mono (Chance.Rock.disc_floorBox c _)⟩
  have g0 : g u = c.met (c.place a u) := by obtain ⟨_, h⟩ := e; exact h mem_disc_self
  rw [conn, first, EE.Spot.christ, g0]
  congr 1
  funext i
  exact (dm (c := c) (θ := 0) (a := a) (F := fun z => c.met z.2.2)
    e (h.comp (f := fun z : Cyl => z.2.2) (x := eval c 0 a u) HolAt.id.snd.snd) i).trans (dx_place ..)

omit [Request] [Design] [Forecast] [ArcTheory] in
/-- Algebra of shifting the first derivatives and factoring out the phase. -/
private theorem factoring (g : Christ) (s : KC) {m : KM} (hm : m.IsSymm) (p : CVec)
    (d : Fin 4 → KM) :
    EE.divDen g (s • m) (fun i => s • (d i + p i • m)) =
      s • (m *ᵥ p + EE.divDen g m d) := by
  funext i
  have t (k) : p k * m k i = m i k * p k := by rw [mul_comm, hm.apply]
  simp only [EE.divDen, Matrix.smul_apply, Matrix.add_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, t, mul_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_left_comm (g i _ _) s]
  abel

variable [ElemTheory]

/-- Divergence of one label, in the metric before exciting waves. -/
theorem div_stage (r : f.c.Rock) {θ a u} {g F : MF}
    (e : g =ᶠ[nhdsZ u] f.c.met ∘ f.c.place a)
    (hz : f.c.place a u ∈ f.c.rock)
    (s : F =ᶠ[nhdsZ u] f.road.stage ℓ b ∘ eval f.c θ a)
    (hb : HolAt b (f.c.place a u))
    (ha : HolAt (f.road.space ℓ) (f.c.place a u).2)
    (hm : (b (f.c.place a u)).IsSymm) :
    Raw.div g F u = f.road.stage ℓ (flux f ℓ b) (eval f.c θ a u) := by
  let z := eval f.c θ a u
  let t := KC.phase (f.road.arg ℓ z)
  have e0 : F u = t • b z.2.2 := by obtain ⟨_, h⟩ := s; exact h mem_disc_self
  have d : EE.Spot.dm F u = fun i =>
      t • (f.c.dp i b z.2.2 + freq f ℓ z.2.2 i • b z.2.2) := by
    funext i
    exact (dm s ((f.road.chirp ℓ).holAt_wave (z := z) (f.road.stamp ℓ) ha hb) i).trans
      ((f.road.chirp ℓ).dx_wave (z := z) f.c (f.road.stamp ℓ) ha hb i)
  rw [Raw.div, EE.Spot.divDen, christ e r hz, e0, d]
  exact factoring _ _ hm _ _

end

end Axle

/-! ## Completion of missing divergence components

We use an arbitrary patch locus in label × place, satisfying regularity
properties of the rescue seals. Starting from an assigned seal supported
there, iterate: fix up its divergence, then again on the (cheaper)
remainder, etc. At each spot the lever clears the symbol and the actual
current sees only a strictly slower derivative.

All along the support (also in the cylinder's slow coordinates), tests,
widths and joint liftability in the label and control angle are preserved.
The goal can be arbitrarily high; only standard finite iteration.

No smallness assumptions on the incoming test.
-/

namespace Hem

open Axle Jumper Shuttle

variable (f : Gateway)

abbrev hood (z : Place) := f.road.hood .regular z

/-- Patch locus. -/
structure Field (n : ℕ) where
  permits : f.register.Label → Place → Prop
  stage {ℓ z} : permits ℓ z → f.RigStage ℓ z
  lane {ℓ z} : permits ℓ z →
    f.c.Bed z.2.1 ∧ f.road.LiveAt n ℓ z.1.1 z.2.1 z.2.2 ∧ f.road.Dorm ℓ z.2.1
  moves {z x} : x ∈ hood f z → ∀ ℓ, permits ℓ x ↔ permits ℓ z

/-- Width assumptions on the environment. -/
structure Sea : Prop where
  good : f.Usable
  clear : Clear f
  glow (z) : hood f z ⊆ f.road.hood .glow z
  floor (z) : hood f z ⊆ f.c.floorBox z
  lower (z : Place) : f.c.Bed z.2.1 → disc f.brush z ⊆ hood f z
  line (z : Place) : f.c.Bed z.2.1 → ∀ i (t : K), High (drag f.c) t → z + t • f.c.velocity i ∈ hood f z

variable {f} {n : ℕ}

structure Holds (L : Field f n) (G : Fleet f) : Prop where
  stock : Stock f n G
  real : Mates f G G
  supp {ℓ} : ℓ ∈ slots f → ∀ t z, G ℓ t z ≠ 0 → L.permits ℓ z

def CheapAt (q : ℝ) (G : Fleet f) : Prop :=
  ∀ ℓ ∈ slots f, ∀ t, Price q (flux f ℓ (G ℓ t))

def stitch (G : Fleet f) : Fleet f :=
  fun ℓ t z => fix f ℓ z (flux f ℓ (G ℓ t) z)

theorem wide (f : Gateway) (z) : WideZ (hood f z) :=
  .prod (.disc ..) (.prod (.disc ..) (.disc ..))

abbrev zone (f : Gateway) := slots f ×ˢ (@Set.univ (K × Place))

variable {L : Field f n} {G J : Fleet f}

namespace Holds

theorem build
    (supp : ∀ ℓ ∈ slots f, ∀ t z, G ℓ t z ≠ 0 → L.permits ℓ z)
    (sym : ∀ ℓ ∈ slots f, ∀ t z, (G ℓ t z).IsSymm)
    (real : Mates f G G)
    (hol : ∀ ℓ ∈ slots f, ∀ t z, L.permits ℓ z → Hol (G ℓ t) (hood f z))
    (ctrl : ∀ ℓ ∈ slots f, ∀ t z, Hol (fun r => G ℓ r z) (disc 0 t))
    (period : ∀ ℓ ∈ slots f, ∀ t {q y}, f.c.Loop q → f.c.DeckY y →
      ∀ z, G ℓ t (z + (q, 0, y)) = G ℓ t z)
    (lifts : LiftsOn (fun x => G x.1 x.2.1 x.2.2) (zone f)) :
    Holds L G := by
  refine ⟨⟨?_, lifts⟩, real, supp _⟩
  intro ℓ h
  refine ⟨fun t => ⟨?_, sym ℓ h t, ?_⟩,
    fun t z e => (L.lane (supp _ h t z e)).2.2, ctrl ℓ h⟩
  · exact lifts.comp (f := fun z => (ℓ, t, z)) (.pair (.const _) (.pair (.const _) .id))
      (fun _ _ => ⟨h, trivial⟩)
  · refine ⟨fun e => (L.lane (supp _ h t _ e)).1,
      fun e => (L.lane (supp _ h t _ e)).2.1, fun {z} _ => ?_, period ℓ h t⟩
    by_cases hz : L.permits ℓ z
    · exact hol ℓ h t z hz
    exact (Hol.const 0).congr fun _ hx => Eq.symm (by_contra fun ne =>
      hz ((L.moves hx _).mp (supp _ h t _ ne)))

variable (g : Holds L G) {ℓ : f.register.Label}

theorem sub (g : Holds L G) (j : Holds L J) : Holds L (G - J) := by
  refine build ?_ ?_ ?_ ?_ ?_ ?_ (g.stock.lifts.sub j.stock.lifts)
  · intro ℓ h t z ne
    by_contra a
    have e : G ℓ t z = 0 := by_contra fun b => a (g.supp h _ _ b)
    have e' : J ℓ t z = 0 := by_contra fun b => a (j.supp h _ _ b)
    exact ne (by simp [e,e'])
  · exact fun _ h t z => ((g.stock.fit h).lane t |>.symm z).sub
      ((j.stock.fit h).lane t |>.symm z)
  · intro ℓ h t
    funext z
    simp only [Pi.sub_apply, g.real ℓ h, j.real ℓ h, ED.barLane]
    ext _ _ : 1; simp
  · exact fun _ h t _ e => (((g.stock.fit h).lane t).lane.hol (L.lane e).1).sub
      (((j.stock.fit h).lane t).lane.hol (L.lane e).1)
  · exact fun _ h t z => ((g.stock.fit h).ctrl t z).sub ((j.stock.fit h).ctrl t z)
  · intro ℓ h t _ _ a b z
    simp only [Pi.sub_apply, ((g.stock.fit h).lane t).lane.period a b,
      ((j.stock.fit h).lane t).lane.period a b]

include g

private theorem void (h : ℓ ∈ slots f) (t : K) {z} (hz : ¬ L.permits ℓ z) :
    Set.EqOn (G ℓ t) 0 (hood f z) := fun _ hx => by_contra fun ne =>
  hz ((L.moves hx _).mp (g.supp h t _ ne))

theorem hol (h : ℓ ∈ slots f) (t z) : Hol (G ℓ t) (hood f z) := by
  by_cases hz : L.permits ℓ z
  · exact ((g.stock.fit h).lane t).lane.hol (L.lane hz).1
  exact (Hol.const 0).congr (g.void h _ hz).symm

theorem disc_wide (w : Sea f) (h : ℓ ∈ slots f) (t z) : Hol (G ℓ t) (disc f.brush z) := by
  by_cases hz : f.c.Bed z.2.1
  · exact (g.hol h t z).mono (w.lower z hz)
  refine (Hol.const 0).congr fun x hx => Eq.symm (by_contra fun ne => ?_)
  have p := g.supp h t x ne
  exact hz (L.lane ((L.moves (w.lower x (L.lane p).1 (by rw [disc_eq hx]; exact mem_disc_self)) _).mpr p)).1

theorem holAt (w : Sea f) (h : ℓ ∈ slots f) (t z) : HolAt (G ℓ t) z :=
  ⟨_, g.disc_wide w h t z⟩

theorem where_flux (_w : Sea f) (h : ℓ ∈ slots f) (t z)
    (ne : flux f ℓ (G ℓ t) z ≠ 0) : L.permits ℓ z := by
  by_contra hz
  exact ne (flux_void ((mem_nhdsZ.mpr Road.Stage.hood_near).mono fun _ h' => g.void h _ hz h'))

variable [TransferTheory] [FilterTheory] [ArcTheory]

omit [ArcTheory] in
theorem dp_lifts (w : Sea f) (i : Fin 4) :
    LiftsOn (fun x => f.c.dp i (G x.1 x.2.1) x.2.2) (zone f) := by
  unfold Chance.dp
  have d := LiftsOn.difZ_family (U := zone f) (r := f.brush) (f := fun x => G x.1 x.2.1)
    (a := fun x => x.2.2) (v := fun _ => f.c.velocity i)
  refine d ?_ (fun x h => g.disc_wide w h.1 x.2.1 _)
    (.snd (.snd .id)) (.const _)
  exact g.stock.lifts.comp
    (U := {x : (f.register.Label × K × Place) × Place |
      x.1 ∈ zone f ∧ x.2 ∈ disc f.brush x.1.2.2}) (f := fun x => (x.1.1, x.1.2.1, x.2))
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair (.snd .id)))
    (fun _ h => ⟨h.1.1, trivial⟩)

theorem stitch_holds (w : Sea f) : Holds L (stitch G) := by
  refine build ?_ (fun _ _ _ _ => symm _ _ _) ?_ ?_ ?_ ?_ ?_
  · intro ℓ h t z ne
    exact g.where_flux w h _ _ fun e => ne (by rw [stitch, e, fix_zero])
  · intro ℓ h t
    funext z
    simp only [stitch, g.real ℓ h, flux_conj, fix_neg]
    rfl
  · intro ℓ h t z hz
    have r := L.stage hz
    exact hol_patch ((hol_freq w.good r).mono (w.glow z))
      (hol_lever w.good r (w.glow z) (w.floor z))
      (hol_flux w.good r (wide f z) (w.glow z) (w.floor z) (g.hol h t z))
  · intro ℓ h t z
    exact hol_patch (.const (freq f ℓ z)) (.const (lever f ℓ z))
      (flux_family f ℓ (b := G ℓ) Road.Stage.self_mem (wide f z)
        (fun _ _ => g.hol h _ _) (fun _ _ => (g.stock.fit h).ctrl _ _))
  · intro ℓ h t q y a d z
    have e := ((g.stock.fit h).lane t).lane.period a d
    rw [stitch, stitch, flux_deck w.good (fun ne => L.stage (g.supp h t z ne)) d e]
    by_cases n : flux f ℓ (G ℓ t) z ≠ 0
    · rw [fix_deck w.good (L.stage (g.where_flux w h _ _ n)) d]
    · rw [not_not.mp n, fix_zero, fix_zero]
  · exact lifts_fix (U := zone f) w.good w.clear (l := Prod.fst) (p := fun x => x.2.2)
      (y := fun x => flux f x.1 (G x.1 x.2.1) x.2.2)
      (fun x h ne => ⟨L.stage (g.where_flux w h.1 _ _ ne), h.1.2⟩)
      (.fst .id) (.snd (.snd .id))
      (lift_flux (U := zone f) (l := Prod.fst) (p := fun x => x.2.2)
       (b := fun x => G x.1 x.2.1) w.good w.clear g.stock.lifts (g.dp_lifts w)
        (.fst .id) (.snd (.snd .id)) (fun x h ne => ⟨L.stage (g.supp h.1 _ _ ne), h.1.2⟩))

end Holds

def Fee (p : ℝ) (G : Fleet f) : Prop :=
  ∀ ℓ ∈ slots f, Price p (G ℓ)

namespace Sea

variable (w : Sea f)
include w

theorem safe (g : Holds L G) {ℓ} (h : ℓ ∈ slots f) (t z)
    (ne : flux f ℓ (G ℓ t) z ≠ 0) : Safe f ℓ z :=
  Jumper.safe w.good w.clear (L.stage (g.where_flux w h t z ne)) h.2

variable {p : ℝ}

theorem stitched (g : Holds L G) (ca : CheapAt p G) :
    Fee (p + 0.9 * f.c.ω) (stitch G) := by
  intro ℓ h t z
  by_cases ne : flux f ℓ (G ℓ t) z ≠ 0
  · exact (w.safe g h t z ne).save (ca _ h t z)
  · rw [stitch, not_not.mp ne, fix_zero]; exact .zero

theorem test [Geo.MeridianTheory] (g : Holds L G) {ℓ} (h : ℓ ∈ slots f) (t z) :
    listen f ℓ z ((G - stitch G) ℓ t z) = listen f ℓ z (G ℓ t z) := by
  simp only [Pi.sub_apply, stitch, listen_sub]
  by_cases ne : flux f ℓ (G ℓ t) z ≠ 0
  · rw [(w.safe g h t z ne).silent, sub_zero]
  · rw [not_not.mp ne, fix_zero, listen_zero, sub_zero]

variable [ArcTheory]

theorem slow (g : Holds L G) (pg : Fee p G) {ℓ} (h : ℓ ∈ slots f) (t z)
    (bed : f.c.Bed z.2.1) (hz : z ∈ f.c.rock) :
    Price (p - drag f.c) (Axle.slow f.c (G ℓ t) z) :=
  slow_price w.good.rig.rock hz (pg ℓ h t z) fun i =>
    price_difZ (g.hol h t z) (fun x _ => pg ℓ h t x) (w.line z bed i)

theorem cost (g : Holds L G) (pg : Fee p G) : CheapAt (p - f.c.Hfreq) G := by
  intro ℓ h t z
  by_cases ne : flux f ℓ (G ℓ t) z ≠ 0
  · have s := w.safe g h t z ne
    exact ((pg ℓ h t z).mulVec s.coarse).add ((w.slow g pg h t z
      (L.lane (g.where_flux w h t z ne)).1 s.rock).mono
      (by eprice [f.c.y.pos]))
  · rw [not_not.mp ne]; exact .zero

variable [TransferTheory] [FilterTheory]

theorem step (g : Holds L G) (ca : CheapAt p G) :
    CheapAt (p + 0.1 * f.c.ω) (G - stitch G) := by
  have st := g.stitch_holds w
  intro ℓ h t z
  by_cases ne : flux f ℓ ((G - stitch G) ℓ t) z ≠ 0
  · have s := w.safe (g.sub st) h t z ne
    have eq : stitch G ℓ t z *ᵥ freq f ℓ z = flux f ℓ (G ℓ t) z := s.repaired _
    change Price _ (flux f ℓ (G ℓ t - stitch G ℓ t) z)
    rw [flux, slow_sub _ (g.holAt w h t z) (st.holAt w h t z), Pi.sub_apply,
      Matrix.sub_mulVec, eq, flux, sub_add_eq_add_sub, ← add_sub_assoc, sub_right_comm,
      sub_self, zero_sub]
    exact (w.slow st (w.stitched g ca) h t z (L.lane
      ((g.sub st).where_flux w h t z ne)).1 s.rock).neg.mono (by eprice [])
  · rw [not_not.mp ne]; exact .zero

/-- Complete all lanes of the seal so pocket-coordinate divergence
reaches any prescribed target price. -/
theorem complete [Geo.MeridianTheory] (g : Holds L G) (pg : Fee p G) (target : ℝ) :
    ∃ J, Holds L J ∧ Fee (p - f.c.Hfreq) J ∧
      (∀ ℓ ∈ slots f, ∀ t z, listen f ℓ z (J ℓ t z) = listen f ℓ z (G ℓ t z)) ∧
      CheapAt target J := by
  let base := p - f.c.Hfreq
  let rate := 0.1 * f.c.ω
  have rr : 0 < rate := by unfold rate; eprice [f.c.y.pos]
  obtain ⟨k, hk⟩ := exists_nat_gt ((target - base) / rate)
  rw [div_lt_iff₀ rr, sub_lt_iff_lt_add'] at hk
  suffices ∀ n : ℕ, ∃ J, Holds L J ∧ Fee base J ∧
      (∀ ℓ ∈ slots f, ∀ t z, listen f ℓ z (J ℓ t z) = listen f ℓ z (G ℓ t z)) ∧
      CheapAt (base + n * rate) J by
    obtain ⟨J, j, pj, e, tj⟩ := this k
    exact ⟨_, j, pj, e, fun _ h t => (tj _ h t).mono hk.le⟩
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact ⟨G, g, fun _ h => (pg _ h).mono (by unfold base; eprice [f.c.y.pos]),
      fun _ _ _ _ => rfl, w.cost g pg⟩
  | succ n ih =>
    obtain ⟨J, j, pj, e, tj⟩ := ih
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    refine ⟨_, j.sub (j.stitch_holds w), ?_,
      fun _ h t z => (w.test j h t z).trans (e _ h t z), w.step j tj⟩
    intro ℓ h
    exact (pj _ h).sub ((w.stitched j tj _ h).mono
      ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) rr.le)).trans
        (le_add_of_nonneg_right (by eprice [f.c.y.pos]))))

end Sea
end Hem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
