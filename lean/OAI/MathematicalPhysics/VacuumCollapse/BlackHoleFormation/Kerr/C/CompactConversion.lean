module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactJetsRaw
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCap

/-!
# Jet conversion and transfer of far prices
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter
open Jet

/-!
## Shifting between covariant and coordinate derivatives

Consider a tower `J j` of covariant curvature jets or, crucially,
*differences* of such jets. On the one hand we have the values themselves;
on the other the coordinate derivatives (`Ps`) of `J 0`.
Assume we can pay for the error in the naive jet recurrence,
`P i (J j) = pull θ (J (j+1)) - conn Γ (J j) + error`.

This file compares estimates at a hyperpoint, with a fixed rate (`≲{b} s`).
`edge` shifts a single derivative at the principal level, provided lower
estimates hold. Hence inductively to pay for all expressions with total
order `j + number of derivatives ≤ n`, it suffices to do so on either edge
of this triangle (values, or coordinate derivatives of the base).

The frame coefficients need not be uniformly bounded in high derivatives;
one only has to estimate product terms of the appropriate total order.
-/

section

structure Ladder (z : Zone) where
  fr : FrameFields z
  J : ∀ j, Jet z (Tensor j)

namespace Ladder
open SmoothBranching
section

variable {z : Zone}

section

variable (t : Ladder z) (y : ∀ [UIdx], z.Loc) (n : ℕ) (b : Bool) (s : Hy ℝ)

def residual (j : ℕ) (i : Fin 4) : Jet z (Tensor j) :=
  P i (t.J j) - bilin (pullAt j i) t.fr.θ (t.J (j+1)) +
    bilin (connAt j i) t.fr.Γ (t.J j)

def Triangle : Prop :=
  ∀ j (l : List (Fin 4)), j + l.length ≤ n → ‖Ps l (t.J j) y‖ ≲{b} s

def Cross {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : Jet z E) : Prop :=
  ∀ j (p q : List (Fin 4)), p.length < n → j + p.length + q.length ≤ n →
    ‖Ps q (t.J j) y‖ ≲{b} s →
    ‖Ps p c y‖ * ‖Ps q (t.J j) y‖ ≲{b} s

structure Fit : Prop where
  inv : Ev (t.fr.θ y * t.fr.e y = 1)
  theta : ‖t.fr.θ y‖ ≲ 1
  frame : ‖t.fr.e y‖ ≲ 1
  crossTheta : t.Cross y n b s t.fr.θ
  crossGamma : t.Cross y n b s t.fr.Γ
  residue {j k} (h : j + k < n) (i) : PCap y k b (t.residual j i) s

end

variable {t : Ladder z} {y : ∀ [UIdx], z.Loc} {n k : ℕ} {b : Bool} {s : Hy ℝ}

theorem Triangle.cap (h : t.Triangle y n b s) {j : ℕ} (hjk : j + k ≤ n) :
    PCap y k b (t.J j) s :=
  fun l hl ↦ h j l (by omega)

theorem Triangle.base (h : t.Triangle y n b s) : PCap y n b (t.J 0) s :=
  h.cap (by omega)

theorem Triangle.values (h : t.Triangle y n b s) (j : ℕ) (hj : j ≤ n) :
    ‖t.J j y‖ ≲{b} s :=
  h j [] (by simpa)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Jet z E}

lemma cross_uniform (hc : PCap y (n-1) false c 1) :
    t.Cross y n b s c :=
  fun _ p _ hp _ h ↦ Rel.mul_unit (hc p (by omega)) h

lemma boost {r a : Hy ℝ} (hr : r ≲ 1 + |s|)
    (ha : a ≲{b} s) (hsmall : a ≺₀ 1) : r*a ≲{b} s := by
  refine Rel.pre (hr.mul (Bound.refl a)) ?_
  simp only [add_mul, one_mul]
  refine Rel.add ha ?_
  simpa only [mul_one] using Rel.mul_right (abs_same s).1 (Rel.of_little (b := b) hsmall)

lemma cross_split {d : ℕ} (half : n ≤ 2*d+1)
    (low : t.Triangle y d true 1)
    (hc : PCap y d false c 1) (hc' : PCap y (n-1) false c (1 + |s|)) :
    t.Cross y n b s c := by
  intro j p q hp htot h
  by_cases hpd : p.length ≤ d
  · exact Rel.mul_unit (hc p hpd) h
  exact boost (hc' p (by omega)) h (low j q (by omega))

end

namespace Fit

variable (h : t.Fit y n b s)
include h

/-- Move the innermost coordinate derivative onto the curvature tower.

Here total order ≤ k+1, and we assume estimates through order k. -/
theorem edge (hk : k < n) (low : t.Triangle y k b s)
    (l : List (Fin 4)) (i : Fin 4) {j : ℕ} (hj : j + l.length ≤ k) :
    ‖Ps (l ++ [i]) (t.J j) y -
      pullAt j i (t.fr.θ y) (Ps l (t.J (j+1)) y)‖ ≲{b} s := by
  -- The principal term arises only when no derivative hits θ.
  let lead := bilin (pullAt j i) t.fr.θ (t.J (j+1))
  let conn := bilin (connAt j i) t.fr.Γ (t.J j)
  have hc : ‖Ps l conn y‖ ≲{b} s :=
    Ds_bilin_bound (Z := cart z) (connAt j i) l fun p q hpq ↦
      h.crossGamma j p q (by omega) (by omega) (low j q (by omega))
  have hr : ‖Ps l (P i (t.J j) - lead + conn) y‖ ≲{b} s :=
    h.residue (hj.trans_lt hk) i l (le_refl _)
  have hsub : ‖Ps l (P i (t.J j) - lead) y‖ ≲{b} s := by
    simpa only [Ps, Ds_add, run_add, add_sub_cancel_right] using Rel.norm_sub hr hc
  refine Rel.gap_trans (y := Ps l lead y) ?_ ?_
  · simpa only [Ps, P, Ds_snoc, Ds_sub, run_sub] using hsub
  · exact Ds_bilin_principal (Z := cart z) (pullAt j i) l fun p q hpq hp ↦
      h.crossTheta (j+1) p q (by omega) (by omega) (low (j+1) q (by omega))

theorem recover {j : ℕ} {v : Hy (Tensor (j+1))}
    (hv : ∀ i, ‖pullAt j i (t.fr.θ y) v‖ ≲{b} s) : ‖v‖ ≲{b} s := by
  have hp : ‖pullJet j (t.fr.θ y) v‖ ≲{b} s :=
    Rel.norm_pi hv
  have hc := Rel.norm_bilin (pushJet j) (Rel.mul_unit h.frame hp)
  exact Rel.norm_evEq (h.inv.mono (fun hi ↦ (push_pullJet hi _).symm)) hc

theorem of_base (hk : k ≤ n) (base : PCap y k b (t.J 0) s) :
    t.Triangle y k b s := by
  induction k with
  | zero =>
    intro j l hj
    obtain rfl : j = 0 := by omega
    exact base l (by omega)
  | succ k ik =>
    have low := ik (by omega) (base.mono (by omega))
    intro j
    induction j with
    | zero => exact fun l hj ↦ base l (by omega)
    | succ j ij =>
      intro l hj
      exact h.recover fun i ↦ Rel.of_gap
        (Rel.gap_symm (h.edge (by omega) low l i (j := j) (by omega)))
        (ij (l ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega))

theorem of_values (hk : k ≤ n) (val : ∀ j ≤ k, ‖t.J j y‖ ≲{b} s) :
    t.Triangle y k b s := by
  induction k with
  | zero =>
    intro j l hj
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (by omega)
    exact val j (by omega)
  | succ k ik =>
    have low := ik (by omega) (fun j hj ↦ val j (by omega))
    intro j l
    induction l using List.reverseRecOn generalizing j with
    | nil => exact fun hj ↦ val j (by omega)
    | append_singleton l i il =>
      intro hj
      rw [List.length_append, List.length_singleton] at hj
      exact Rel.of_gap (h.edge (by omega) low l i (by omega))
        (Rel.norm_bilin _ (Rel.mul_unit h.theta (il (j+1) (by omega))))

theorem base_iff (hk : k ≤ n) :
    PCap y k b (t.J 0) s ↔ ∀ j ≤ k, ‖t.J j y‖ ≲{b} s :=
  ⟨fun H ↦ (h.of_base hk H).values, fun H ↦ (h.of_values hk H).base⟩

end Fit
end

/-!
### Principal conversion for vector field derivatives

An order-`n` derivative of the base jet in vector field directions is obtained,
at principal level, by plugging these vectors into the order-`n` covariant jet.
We quantify this at a hyperpoint assuming the same hypotheses as for the ladder
comparison, with the direction fields regular there. Used for conormal derivatives
on each fixed annulus.
-/

lemma plug_step (θ : Mat 4 4) (Y : Axis → V 4) (a : Axis)
    (l : Word) (v : Tensor (l.length+1)) :
    plug (a :: l) (fun i ↦ θ *ᵥ Y i) v =
    ∑ j, Y a j • plug l (fun i ↦ θ *ᵥ Y i) (pullAt _ j θ v) := by
  have e : θ *ᵥ Y a = ∑ j, Y a j • θ.col j := by
    funext i
    rw [Finset.sum_apply]
    change ∑ j, θ i j * Y a j = ∑ j, Y a j * θ i j
    exact Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _)
  rw [plug_cons, e]
  simp only [map_sum, map_smul, sum_apply, smul_apply, pullAt_apply]

variable {s : Hy ℝ} {b : Bool}
variable {z : Zone} {t : Ladder z} {y : ∀ [UIdx], z.Loc} {n : ℕ}
variable {Y : Axis → Jet z (V 4)}

def vec (t : Ladder z) (Y : Axis → Jet z (V 4)) [UIdx] (y : z.Loc)
    (a : Axis) : V 4 :=
  t.fr.θ y *ᵥ Y a y

lemma vec_step (t : Ladder z) (Y : Axis → Jet z (V 4)) [UIdx] (y : z.Loc)
    (a : Axis) (l : Word) (v : Tensor (a :: l).length) :
    plug (a :: l) (vec t Y y) v =
    ∑ j, Y a y j • plug l (vec t Y y) (pullAt _ j (t.fr.θ y) v) :=
  plug_step _ (fun i ↦ Y i y) a l v

namespace Fit

variable (h : t.Fit y n b s)
variable (hy : ∀ i, PCap y (n-1) false (Y i) 1)
include h hy

lemma plug_bound (l : Word) {v : Hy (Tensor l.length)}
    (hv : ‖v‖ ≲{b} s) : ‖plug l (vec t Y y) v‖ ≲{b} s := by
  induction l with
  | nil => exact Rel.norm_map spin hv
  | cons a l ih =>
    simp only [vec_step]
    exact Rel.norm_sum fun j _ ↦ Rel.norm_smul
      (Rel.mul_unit ((hy a).get j).val
        (ih (Rel.norm_bilin _ (Rel.mul_unit h.theta hv))))

lemma plug_gap (l : Word) {u v : Hy (Tensor l.length)}
    (hg : ‖u - v‖ ≲{b} s) :
    ‖plug l (vec t Y y) u - plug l (vec t Y y) v‖ ≲{b} s := by
  simpa only [map_sub] using h.plug_bound hy l hg

omit h in
lemma freeze {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Jet z E} (hf : PCap y (n-1) b f s)
    (a : Axis) (l : Word) (p : List (Fin 4)) (hlen : l.length + p.length < n)
    (j : Fin 4) :
    ‖Ps p ((Y a).get j • P j (Ds Y l f)) y -
      Y a y j • Ps (p ++ [j]) (Ds Y l f) y‖ ≲{b} s := by
  simp only [Ps, Ds_snoc]
  refine Ds_bilin_principal (Z := cart z) (f := (Y a).get j)
    (g := P j (Ds Y l f)) (.lsmul ℝ ℝ) p ?_
  intro r q hrq hr
  have hm : PCap y (q.length + 1) b (Ds Y l f) s :=
    hf.vecs (fun i ↦ (hy i).mono (by omega)) l (by omega)
  exact Rel.mul_unit (((hy a).get j) r (by omega)) (hm.P j q le_rfl)

lemma principal_aux (low : t.Triangle y (n-1) b s)
    (l : Word) (p : List (Fin 4)) (hlen : l.length + p.length ≤ n) :
    ‖Ps p (Ds Y l (map spin (t.J 0))) y -
      plug l (vec t Y y) (Ps p (t.J l.length) y)‖ ≲{b} s := by
  induction l generalizing p with
  | nil =>
    simp only [Ds_nil, Ps, Ds_map]
    exact Rel.gap_self (x := spin (Ps p (t.J 0) y))
  | cons a l ih =>
    rw [List.length_cons] at hlen
    simp only [Ds_cons, D_eq_sum_P, Ps, Ds_sum, run_sum, vec_step]
    refine Rel.gap_sum fun j _ ↦ ?_
    -- Freeze the outermost direction. This extends the Cartesian word.
    refine Rel.gap_trans
      (freeze hy (low.base.map spin) a l p (by omega) j)
      (Rel.gap_smul ((hy a).get j).val ?_)
    -- Plug in all the inner directions, then shift the new Cartesian
    -- derivative onto the remaining slot.
    refine Rel.gap_trans (ih (p ++ [j])
      (by rw [List.length_append, List.length_singleton]; omega)) ?_
    exact h.plug_gap hy l (h.edge (by omega) low p j (by omega))

theorem principal (low : PCap y (n-1) b (t.J 0) s)
    (l : Word) (hlen : l.length ≤ n) :
    ‖plug l (fun a ↦ t.fr.θ y *ᵥ Y a y) (t.J l.length y) -
      Ds Y l (map spin (t.J 0)) y‖ ≲{b} s :=
  Rel.gap_symm (h.principal_aux hy (h.of_base (by omega) low) l [] (by simpa))

end Fit
end Ladder
end

/-!
## Conversion estimates

Verifies the abstract ladder hypotheses in the four-world comparison and
implements conversion and the transfer of far prices.
-/

open C

namespace Conversion

/-! ### The base curvature field in two encodings -/

section

lemma decode_encode {w} (h : IsWeyl w) : decode (encode w) = w :=
  Spin.toTwo_ofTwo h

variable {d : Drum}

lemma decode_sheet [CartanAPI] (s : Sheet d) [UIdx] (y : d.zone.Loc) :
    decode (encode (s.err.w y)) = s.err.w y := by
  rw [s.err_w, map_sub, map_sub]
  have hu := CartanAPI.isWeyl (s.valid.vac y.property)
  have hm := CartanAPI.isWeyl (s.valid.frozen y.property)
  exact congrArg₂ (·-·) (decode_encode hu) (decode_encode hm)

lemma decode_ctx [CartanAPI] (c : Ctx) :
    map decode (map encode c.err.w) = c.err.w := by
  refine Jet.ext fun y ↦ ?_
  change decode (encode (c.s.err.w y - c.s'.err.w y)) = _
  rw [map_sub, map_sub, decode_sheet, decode_sheet]
  rfl

lemma sheet_zero (s : Sheet d) :
    s.errJ 0 = (d.jx^3) • map encode s.err.w := by
  refine Jet.ext fun y ↦ ?_
  change encode (pweyl (s.u y)) - encode (pweyl (s.model y)) =
    (x y.val)^3 • encode (s.err.w y)
  rw [pweyl, pweyl, s.I, s.I_model, s.err_w, map_smul, map_smul, map_sub, smul_sub]
  rfl

lemma ctx_zero (c : Ctx) :
    c.errJ 0 = (c.d.jx^3) • map encode c.err.w := by
  change c.s.errJ 0 - c.s'.errJ 0 =
    _ • map encode (c.s.err.w - c.s'.err.w)
  rw [sheet_zero, sheet_zero]
  refine Jet.ext fun y ↦ ?_
  simp only [run_sub, run_smul, run_map, map_sub, smul_sub]

variable {k : ℕ} {b : Bool} {r : Hy ℝ}

lemma pcap_sheet {s : Sheet d} {y : ∀ [UIdx], d.zone.Loc}
    (hw : PCap y k b s.err.w r) :
    PCap y k b (s.errJ 0) r := by
  rw [sheet_zero]
  exact ((d.jx_pcap y _).pow_unit 3).smul_unit (hw.map encode)

variable {c : Ctx} {y : ∀ [UIdx], c.d.zone.Loc}

lemma pcap_ctx (hw : PCap y k b c.err.w r) :
    PCap y k b (c.errJ 0) r := by
  rw [ctx_zero]
  exact ((c.d.jx_pcap y _).pow_unit 3).smul_unit (hw.map encode)

lemma pcap_ctx_iff [CartanAPI] (hu : 1 ≲ x y.val) :
    PCap y k b c.err.w r ↔ PCap y k b (c.errJ 0) r := by
  have hu3 : 1 ≲ (c.d.jx^3) y := by
    simpa only [run_pow, Drum.jx_apply, one_pow] using hu.pow 3
  rw [ctx_zero, PCap, PCap, cap_smul_iff hu3 ((c.d.jx_pcap y _).pow_unit 3)]
  constructor
  · exact fun h ↦ h.map encode
  · intro h
    rw [← decode_ctx c]
    exact h.map decode

end

/-!
### The ladder hypotheses for difference towers

First treat the second solution alone, with extra derivatives. Then use its
bounds to pay residuals in the four-way difference. For low orders here the
frame coefficient bounds suffice; for high orders we use a split and require
an estimate for the Cartan connection through one below the top.
-/

section

def tower (c : Ctx) : Ladder c.d.zone := ⟨c.s.frame, c.errJ⟩

variable {c : Ctx} {y : ∀ [UIdx], c.d.zone.Loc}
variable {b : Bool} {A : Hy ℝ} {l : Level}

lemma weight_ne (c : Ctx) (y : ∀ [UIdx], c.d.zone.Loc) (l : Level) :
    Ev (l.weight (y.val 0) ≠ 0) :=
  .of_forall (fun [_] ↦ (l.weight_pos y.property.1.1).ne')

lemma factor_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Hy E} :
    ‖c.factor l y • v‖ ≲{b} A ↔ ‖v‖ ≲{b} c.ε*A / l.weight (y.val 0) := by
  simp only [c.factor_apply]
  exact Rel.ratio_smul_iff (weight_ne ..) c.ne

end

section

def tower' (c : Ctx) : Ladder c.d.zone := ⟨c.s'.frame, c.s'.errJ⟩

variable {c : Ctx} {y : ∀ [UIdx], c.d.zone.Loc} {r : Hy ℝ}

lemma fit' (h : c.Tame y r) :
    (tower' c).Fit y (c.N + 5) true r where
  inv := Ev.of_forall (c.s'.frame_inv y)
  theta := h.frame'.θ.val
  frame := h.frame'.e.val
  crossTheta := Ladder.cross_uniform (h.frame'.θ.mono (Nat.sub_le ..))
  crossGamma := Ladder.cross_uniform (h.frame'.Γ.mono (Nat.sub_le ..))
  residue hjk i := (h.rem' _ i).mono (by omega)

lemma triangle' (h : c.Tame y r) :
    (tower' c).Triangle y (c.N + 5) true r :=
  (fit' h).of_base le_rfl (pcap_sheet h.cost'.w)

variable {m : ℕ} {b : Bool}

lemma fit_of_cross (h : c.Tame y r) (hm : m ≤ c.N + 5)
    (ha : PCap y (m-1) b c.err.a (c.ε*r))
    (ht : (tower c).Cross y m b (c.ε*r) c.s.frame.θ)
    (hg : (tower c).Cross y m b (c.ε*r) c.s.frame.Γ) :
    (tower c).Fit y m b (c.ε*r) where
  inv := Ev.of_forall (c.s.frame_inv y)
  theta := h.frame.θ.val
  frame := h.frame.e.val
  crossTheta := ht
  crossGamma := hg
  residue hjk i := h.rem (by omega) (ha.mono (by omega))
    ((triangle' h).cap (by omega)) ((triangle' h.one).cap (by omega))
    ((triangle' h).cap (by omega)) ((triangle' h.one).cap (by omega)) i

lemma fit_low (h : c.Tame y r) :
    (tower c).Fit y (c.N - 25) true (c.ε*r) :=
  fit_of_cross h (by omega) (h.cost.a.mono (Nat.sub_le ..))
    (Ladder.cross_uniform (h.frame.θ.mono (Nat.sub_le ..)))
    (Ladder.cross_uniform (h.frame.Γ.mono (Nat.sub_le ..)))

lemma triangle (h : c.Tame y r) :
    (tower c).Triangle y (c.N - 25) true (c.ε*r) :=
  (fit_low h).of_base le_rfl (pcap_ctx h.cost.w)

lemma fit (h : c.Tame y r) (hm : m ≤ c.N + 5)
    (ha : PCap y (m-1) b c.err.a (c.ε*r)) :
    (tower c).Fit y m b (c.ε*r) := by
  have he : c.ε*1 ≲ 1 := by simpa only [mul_one] using c.tiny.bound
  have low : (tower c).Triangle y (c.N - 25) true 1 :=
    fun j p hj ↦ (triangle h.one j p hj).trans he
  have half : m ≤ 2*(c.N-25)+1 := by have := c.large; omega
  have hk := (Nat.sub_le m 1).trans hm
  exact fit_of_cross h hm ha
    (Ladder.cross_split half low h.frame.θ (h.θ_high hk ha.bound))
    (Ladder.cross_split half low h.frame.Γ (h.Γ_high hk ha.bound))

lemma fit_weight {A : Hy ℝ} {l : Level}
    (h : c.Tame y (A/l.weight (y.val 0))) (hm : m ≤ c.N + 5)
    (ha : PCap y (m-1) b c.err.a (c.ε*A/l.weight (y.val 0))) :
    (tower c).Fit y m b (c.ε*A/l.weight (y.val 0)) := by
  simp only [mul_div_assoc] at ha ⊢
  exact fit h hm ha

end

public theorem conversionAPI [CartanAPI] : ConversionAPI where
  errJ'_cap h _ _ hjk := (triangle' h).cap hjk
  errJ_cap h _ _ hjk := (triangle h).cap hjk
  convertF _ h _ _ hm ha := (pcap_ctx_iff h.far).trans (((fit_weight h hm ha).base_iff le_rfl).trans
    (forall_congr' fun _ ↦ forall_congr' fun _ ↦ factor_iff.symm))

/-!
### Conormal principal part

Given pricing on the lower triangle, the conormal components of the top
covariant field are (to leading order) top conormal derivatives of the
CEFE Weyl field times the normalization factor, converted to physical
Weyl spinor as at order zero.

We also incorporate here the generous weight used at large radius.
-/

section

variable {c : Ctx} {y : ∀ [UIdx], c.d.zone.Loc}
variable {b : Bool} {A r : Hy ℝ} {l : Level}

lemma x_unit (c : Ctx) (y : ∀ [UIdx], c.d.zone.Loc) (n : ℕ) :
    ‖x y.val ^ n‖ ≲ 1 :=
  ((c.d.jx_pcap y 0).pow_unit n).val

lemma principal (v : Word)
    (h : (tower c).Fit y v.length b r)
    (hw : PCap y (v.length-1) b c.err.w r) :
    ‖plug v (fun a ↦ c.s.frame.θ y *ᵥ a.vec y.val) (c.errJ _ y) -
      spin (x y.val ^ 3 • encode (c.err.w.Zs v y))‖ ≲{b} r := by
  refine Rel.gap_trans (h.principal (c.d.vec_pcap y _) (pcap_ctx hw) v le_rfl) ?_
  rw [Ds_map]
  refine Rel.gap_map spin ?_
  change ‖Ds c.d.vec v (c.errJ 0) y - _‖ ≲{b} r
  rw [ctx_zero]
  simpa only [Ds_map, run_pow, run_map, Drum.jx_apply, Jet.Zs] using
    Ds_smul_principal v ((c.d.jx_pcap y _).pow_unit 3).zcap (hw.map encode).zcap

def surrogate (c : Ctx) (l : Level) (q : ℕ) (v : Word) : Jet c.d.zone Spin :=
  c.factor l • ((c.d.jx^q) • map spin ((c.d.jx^3) • map encode (c.err.w.Zs v)))

lemma plug_gap (q : ℕ) (v : Word)
    (h : (tower c).Fit y v.length b (c.ε*A / l.weight (y.val 0)))
    (hw : PCap y (v.length-1) b c.err.w (c.ε*A / l.weight (y.val 0))) :
    ‖x y.val ^ q • plug v (fun a ↦ c.s.frame.θ y *ᵥ a.vec y.val) (c.F l _ y) -
      surrogate c l q v y‖ ≲{b} A := by
  have p := Rel.gap_smul (x_unit c y q) (principal v h hw)
  refine Rel.norm_evEq (.of_forall ?_) (factor_iff.mpr p)
  intro _
  simp only [surrogate, Ctx.F, run_smul, run_pow, Drum.jx_apply, run_map, map_smul]
  rw [smul_comm (x y.val ^ q) (c.factor l y), smul_sub]

lemma surrogate_bound (q : ℕ) (v : Word)
    (h : x y.val ^ q * l.weight (y.val 0) * ‖c.err.w.Zs v y‖ ≲ c.ε*A) :
    ‖surrogate c l q v y‖ ≲ A := by
  have p : ‖x y.val ^ q • c.err.w.Zs v y‖ ≲{false} c.ε*A / l.weight (y.val 0) := by
    rw [← Rel.mul_iff_div (weight_ne ..)]
    refine (Bound.of_ev_eq (.of_forall ?_)).trans h
    intro _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (c.d.good.x_pos y.property) q),
      ← mul_assoc, mul_comm (l.weight (y.val 0))]
  have p' := Rel.norm_map spin
    (Rel.norm_smul (Rel.mul_unit (x_unit c y 3) (Rel.norm_map encode p)))
  refine Rel.norm_evEq (.of_forall ?_) (factor_iff.mpr p')
  intro _
  simp only [surrogate, run_smul, run_pow, Drum.jx_apply, run_map, map_smul]
  rw [smul_comm (x y.val ^ q) (x y.val ^ 3)]

end

/-! ### Uniform far bound: proof -/

/-- Transport the far-end bound on conormal derivatives into
a corresponding bound in the curvature scene. At one step in the
order induction, we already have recovery through the previous order. -/
public theorem rim {c : Ctx} {l : Level} {t : c.d.Time} {m : ℕ} (hi : 999 ≤ m)
    (hm : m < l.order c.N) (low : c.Soft t) (remote : c.err.Remote c.N c.ε t l)
    (prev : c.Recovered l t m) :
    (c.trunc l m hi).Rim t.bulk := by
  intro v hv
  change v.length = m+1 at hv
  have hle : v.length ≤ l.order c.N := hv.le.trans hm
  refine ⟨surrogate c l 11 v, ?_⟩
  filter_upwards [remote, prev.bulk, low.bulk l] with p g b h
  constructor
  · intro hr
    have hlt : p.rad < 1/8 := by rw [hr]; norm_num
    exact surrogate_bound _ _ (g ((p.near_rad.ev_lt (.const _) hlt).mono fun h' ↦ h'.le) v hle)
  · intro hp
    specialize b (p.rad_pos.mp hp) (.inl hm)
    rw [show m = v.length - 1 by omega] at b
    have hn := hle.trans ((l.order_le _).trans (Nat.le_add_right c.N 5))
    exact plug_gap _ _ (fit_weight (h (p.rad_pos.mp hp)) hn b.a) b.w

end Conversion

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C
