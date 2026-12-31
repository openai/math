module

public import OAI.NumberTheory.Langlands.Digit.Proof.FiberSlope
import OAI.NumberTheory.Langlands.Digit.Proof.FiberComplete
import OAI.ArithmeticGeometry.Langlands.BracketInclusion
import OAI.ArithmeticGeometry.Langlands.RectangleBoundedModules

/-!
# Box length on lattices

Across a rationally shifted standard lattice window, the length is
finite by box bounds and finite generation. This lets us import all the
formal length calculus actually needed for lattice geometry: in particular,
exactness (also for a nonnested pair) along exact sequences, and the
"move" lemma that small length implies actual inclusion up to a shift.
The rank approximation by fg lattices is just directed continuity.

This discharges the remaining hypotheses to the fiber slope and
completeness results. Yields FiberAPI.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.Proof

open ArithmeticGeometry.Langlands

open Function
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {U V : Raw p M}

lemma out_qshift (U V : Raw p M) (q : ℚ) :
    boxOut p (qshift q U) (qshift q V) = boxOut p U V := by
  apply boxOut_map_eq
  rw [LinearMap.ker_eq_bot.mpr (qmul_bijective p M q).1]
  exact bot_le

lemma killed_loc {k : ℕ} (hk : ∀ x : M, p^k • x = 0) (x : Loc p M) :
    (p : AinfC p)^k • x = 0 := by
  obtain ⟨n, y, hy⟩ := exists_denom x
  apply (qmul_bijective p M n).1
  rw [map_smul, qmul_of_nonneg (Nat.cast_nonneg _), hy, ← map_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, hk, map_zero, map_zero]

variable [Module.Finite (AinfC p) M] [PPower p M]

variable (p M) in
lemma finite_std (q : ℚ) : boxOut p (std p M) (qshift q (std p M)) ≠ ∞ := by
  rcases le_total q 0 with h|h
  · have hu : std p M ≤ qshift q (std p M) := le_trans (qshift_zero _).symm.le (qshift_anti h)
    rw [boxOut_zero hu]
    exact ENNReal.zero_ne_top
  obtain ⟨k, hk⟩ := PPower.exists_kill (p := p) (D := M)
  have : Module.Finite (AinfC p) (std p M) := Module.Finite.iff_fg.mpr fg_std
  rw [boxOut_eq_boxLen]
  refine BoxBound.len_ne_top (n := k) (r := q) ⟨?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [← map_smul]
    rw [show (_ • x) = 0 from Subtype.ext (killed_loc hk x), map_zero]
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, x.property, qmul_of_nonneg h _⟩

lemma finite_out (hU : IsLat U) (hV : IsLat V) : boxOut p U V ≠ ∞ := by
  obtain ⟨r, _, _, u⟩ := isLat_iff.mp hU
  obtain ⟨_, q, v, _⟩ := isLat_iff.mp hV
  refine (boxOut_mono u v).trans_lt ?_ |>.ne
  rw [← out_qshift _ _ (-r), qshift_neg_left, ← qshift_add]
  exact lt_top_iff_ne_top.mpr (finite_std p M _)

variable (p M) in
lemma lengthLaws : LengthLaws p M where
  zero h := by rw [boxGap, boxOut_zero h, ENNReal.toReal_zero]
  chain hU hV hW w v := by
    rw [boxGap, ← boxOut_add v w, ENNReal.toReal_add (finite_out hU hV) (finite_out hV hW)]
    rfl
  triangle hU hV hW := by
    unfold boxGap
    rw [← ENNReal.toReal_add (finite_out hU hV) (finite_out hV hW)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite_out hU hV, finite_out hV hW⟩)
      (boxOut_triangle ..)
  sup U V := congrArg ENNReal.toReal (boxOut_sup_left U V)
  inf U V := congrArg ENNReal.toReal (boxOut_inf_right U V)
  q q U V := congrArg ENNReal.toReal (out_qshift U V q)

lemma move {s : ℝ} (hU : IsLat U) (hV : IsLat V) (h : boxGap p U V < s) : shift s U ≤ V := by
  obtain ⟨k, hk⟩ := PPower.exists_kill (p := p) (D := M)
  rw [shift_le_iff]
  rintro q hq _ ⟨x, hx, rfl⟩
  have hq' := h.trans_le hq
  have pos := ENNReal.toReal_nonneg.trans_lt hq'
  rw [qmul_of_nonneg (Rat.cast_nonneg.mp (nonneg_of_mul_nonneg_left pos.le (logP_pos p)))]
  refine boxBracket_smul_mem k hx (by rw [killed_loc hk]; exact V.zero_mem) ?_
  exact (ENNReal.lt_ofReal_iff_toReal_lt (finite_out hU hV)).mpr hq'

lemma approx_fg (hU : IsLat U) (hV : IsLat V) (v : V.FG) (le : V ≤ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ W, V ≤ W ∧ W ≤ U ∧ W.FG ∧ (fiber p M).rank W U < ε := by
  let I := {W : Raw p M // V ≤ W ∧ W ≤ U ∧ W.FG}
  let F : I → Raw p M := Subtype.val
  have dir : Directed (· ≤ ·) F :=
    fun i j => ⟨⟨F i ⊔ F j, le_sup_of_le_left i.property.1,
      sup_le i.property.2.1 j.property.2.1, i.property.2.2.sup j.property.2.2⟩,
      le_sup_left, le_sup_right⟩
  have eq : ⨆ i, F i = U := by
    apply le_antisymm (iSup_le fun i => i.property.2.1)
    intro x hx
    let i : I := ⟨V ⊔ Submodule.span _ {x}, le_sup_left,
      sup_le le ((Submodule.span_singleton_le_iff_mem ..).mpr hx),
      v.sup (Submodule.fg_span_singleton x)⟩
    exact le_iSup F i (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  by_contra! bad
  suffices boxOut p U V + ENNReal.ofReal ε ≤ boxOut p U V from
    (ENNReal.lt_add_right (finite_out hU hV) (ENNReal.ofReal_pos.mpr hε).ne').not_ge this
  calc
    _ = ⨆ i, boxOut p (F i) V + ENNReal.ofReal ε := by
      have : Nonempty I := ⟨⟨V, le_rfl, le, v⟩⟩
      rw [← ENNReal.iSup_add, ← boxOut_iSup F dir, eq]
    _ ≤ _ := by
      refine iSup_le fun i => ?_
      have h := bad _ i.property.1 i.property.2.1 i.property.2.2
      change ε ≤ boxGap p (F i) U + boxGap p U (F i) at h
      rw [(lengthLaws ..).zero i.property.2.1, zero_add] at h
      rw [← boxOut_add i.property.2.1 i.property.1, add_comm]
      exact add_le_add_left ((ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le) _

lemma gap_exact
    {N P : Type} [AddCommGroup N] [Module (AinfC p) N] [AddCommGroup P] [Module (AinfC p) P]
    {f : Loc p N →ₗ[AinfC p] Loc p M} {g : Loc p M →ₗ[AinfC p] Loc p P}
    (e : Exact f g) (hU : IsLat U) (hV : IsLat V) :
    boxGap p U V =
      boxGap p ((U ⊔ V).comap f) (V.comap f) + boxGap p (U.map g) (V.map g) := by
  let X := U ⊔ V
  have eq : boxOut p U V =
      boxOut p (X.comap f) (V.comap f) + boxOut p (U.map g) (V.map g) := by
    have er : LinearMap.range f = LinearMap.ker g :=
      Submodule.ext fun x => (e x).symm
    have sub : f.ker ≤ V.comap f :=
      fun x hx => by rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]; exact V.zero_mem
    rw [← boxOut_map_eq f _ sub, Submodule.map_comap_eq, Submodule.map_comap_eq, er,
      inf_comm _ X, inf_comm _ V, add_comm, ← boxOut_sup_left (U.map g), ← Submodule.map_sup,
      boxOut_map_add_ker g (show V ≤ X from le_sup_right)]
    exact (boxOut_sup_left U V).symm
  have fin := finite_out hU hV
  rw [eq] at fin
  obtain ⟨a, b⟩ := ENNReal.add_ne_top.mp fin
  rw [boxGap, eq, ENNReal.toReal_add a b]; rfl

variable (p M) in
theorem facts : FiberFacts p M where
  laws := (lengthLaws p M).laws
  complete := by
    let := (lengthLaws p M).laws
    exact fiber_complete move
  finite := finite_out
  shift_le_of_gap_lt := move
  approx_fg := approx_fg
  gap_map hU hV f := ENNReal.toReal_mono (finite_out hU hV) (boxOut_map_le f ..)
  gap_comap hU hV f := ENNReal.toReal_mono (finite_out hU hV) (boxOut_comap_le f ..)
  gap_exact := gap_exact

theorem fiberAPI : FiberAPI where
  fiberFacts := facts

end OAI.NumberTheory.Langlands.Digit.Proof
