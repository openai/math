module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormUpper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! Metric and direct sums. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {P Q U : R.G} {L L' I : Form P} {M M' J : Form Q}

theorem Integral.to_glb' {T : Form U} {f : Mor U P} (h : IsGLB {L, L'} I)
    (hl : T.Integral L f) (hl' : T.Integral L' f) : T.Integral I f := by
  obtain ⟨S, hs, hs'⟩ := exists_upper_of_edist_lt
    (edist_lt_top.mpr (domain_aid_iff.mpr h).pole_lt)
  exact Integral.to_glb hs hs' h hl hl'

theorem glb_bip (hi : IsGLB {L, L'} I) (hj : IsGLB {M, M'} J) :
    IsGLB {L.bip M, L'.bip M'} (I.bip J) := by
  constructor
  · rintro _ (rfl | rfl) <;>
      exact bip_mono (hi.1 (by simp)) (hj.1 (by simp))
  · intro X hx
    obtain ⟨a, b⟩ := (le_bip_iff L M X).mp (hx (by simp))
    obtain ⟨a', b'⟩ := (le_bip_iff L' M' X).mp (hx (by simp))
    exact (le_bip_iff ..).mpr ⟨.to_glb' hi a a', .to_glb' hj b b'⟩

variable {V : R.G}

theorem pole_comp_le {A : Form U} {B : Form V}
    {i : Mor U P} (hi : A.Integral L i) (f : Mor P Q)
    {p : Mor Q V} (hp : M.Integral B p) :
    A.pole B (i ≫ₐ f ≫ₐ p) ≤ L.pole M f :=
  calc
    _ ≤ A.pole L i + (L.pole M f + M.pole B p) :=
      (pole_seq A L B i _).trans (add_le_add le_rfl (pole_seq ..))
    _ = _ := by rw [pole_eq_zero.mpr hi, pole_eq_zero.mpr hp, add_zero, zero_add]

variable (L M L' M')

@[simp] theorem pole_aid_bip :
    (L.bip M).pole (L'.bip M') (aid _) = L.pole L' (aid P) + M.pole M' (aid Q) := by
  rcases lt_or_eq_of_le (le_top (a := L.pole L' (aid P))) with hl | hl
  swap
  · rw [hl, top_add]
    apply top_unique
    simpa [hl] using pole_comp_le (L.integral_inl M) (aid _) (L'.integral_fst M')
  rcases lt_or_eq_of_le (le_top (a := M.pole M' (aid Q))) with hm | hm
  swap
  · rw [hm, add_top]
    apply top_unique
    simpa [hm] using pole_comp_le (L.integral_inr M) (aid _) (L'.integral_snd M')
  obtain ⟨I, hi⟩ := exists_domain hl
  obtain ⟨J, hj⟩ := exists_domain hm
  have h := domain_aid_iff.mpr (glb_bip (domain_aid_iff.mp hi) (domain_aid_iff.mp hj))
  rw [h.pole_eq, hi.pole_eq, hj.pole_eq, deg_bip, deg_bip, add_sub_add_comm,
    ENNReal.ofReal_add (sub_nonneg.mpr (deg_mono hi.le)) (sub_nonneg.mpr (deg_mono hj.le))]

@[simp] theorem edist_bip :
    edist (L.bip M) (L'.bip M') = edist L L' + edist M M' := by
  rw [edist_eq, edist_eq, edist_eq, pole_aid_bip, pole_aid_bip, add_add_add_comm]

theorem uniformContinuous_bip :
    UniformContinuous (fun t : Form P × Form Q => t.1.bip t.2) := by
  apply LipschitzWith.uniformContinuous (K := 2)
  intro x y
  rw [edist_bip, Prod.edist_eq, ENNReal.coe_ofNat, two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
