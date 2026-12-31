module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import Mathlib.Tactic.Linarith

/-!
# Form metric
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {P Q U : R.G}

theorem pole_seq (L : Form P) (M : Form Q) (N : Form U)
    (f : Mor P Q) (g : Mor Q U) :
    L.pole N (f ≫ₐ g) ≤ L.pole M f + M.pole N g := by
  rcases lt_or_eq_of_le (le_top (a := L.pole M f)) with hf | hf
  swap; · simp [hf]
  rcases lt_or_eq_of_le (le_top (a := M.pole N g)) with hg | hg
  swap; · simp [hg]
  obtain ⟨A, ha⟩ := exists_domain hf
  obtain ⟨B, hb⟩ := exists_domain hg
  -- Tighten the target of f to where g is integral. Cost at most g's pole.
  have hle : L.bip B ≤ L.bip M := bip_mono le_rfl hb.le
  obtain ⟨I, hi⟩ := exists_domain (pole_lt_top.mpr <|
    (rational_iff_of_le hle _).mpr (pole_lt_top.mp hf))
  have h := d_le_add hle f.graph
  rw [ha.d_graph, hi.d_graph, deg_bip, deg_bip, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [ha.pole_eq, hb.pole_eq]
  refine (pole_le hi.le (hi.integral.seq hb.integral)).trans ?_
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ENNReal.ofReal_add_le ..)

theorem pole_aid_triangle (L M N : Form P) :
    L.pole N (aid P) ≤ L.pole M (aid P) + M.pole N (aid P) := by
  simpa using pole_seq L M N (aid P) (aid P)

@[instance_reducible]
private def metric (X : R.G) : EMetricSpace (Form X) where
  edist L M := L.pole M (aid X) + M.pole L (aid X)
  edist_self := by simp
  edist_comm _ _ := add_comm _ _
  edist_triangle L M N := by
    refine (add_le_add (pole_aid_triangle L M N) (pole_aid_triangle N M L)).trans_eq ?_
    ac_rfl
  eq_of_edist_eq_zero := by
    intro L M h
    obtain ⟨h₁, h₂⟩ := (add_eq_zero (a := L.pole M (aid X)) (b := M.pole L (aid X))).mp h
    exact le_antisymm (pole_aid_eq_zero.mp h₁) (pole_aid_eq_zero.mp h₂)

theorem edist_eq (L M : Form P) :
    edist L M = L.pole M (aid P) + M.pole L (aid P) := by
  classical
  have h : ∃ s : EMetricSpace (Form P), ∀ L M,
      s.edist L M = L.pole M (aid P) + M.pole L (aid P) :=
    ⟨metric P, fun _ _ => rfl⟩
  rw [instEMetricSpace, dite_eq_left h]
  exact h.choose_spec L M

theorem pole_aid_le_edist (L M : Form P) : L.pole M (aid P) ≤ edist L M := by
  rw [edist_eq]
  exact le_self_add

variable {L M K : Form P}

theorem domain_aid_iff : L.IsDomain M (aid P) K ↔ IsGLB {L, M} K := by
  constructor
  · intro h
    refine ⟨by simpa [lowerBounds] using And.intro h.le ((le_iff _ _).mpr h.integral), ?_⟩
    intro I hi
    exact h.greatest (hi (by simp)) ((le_iff _ _).mp (hi (by simp)))
  · intro h
    refine ⟨h.1 (by simp), (le_iff _ _).mp (h.1 (by simp)), ?_⟩
    intro I hl hm
    exact h.2 (by simpa [lowerBounds] using And.intro hl ((le_iff _ _).mpr hm))

theorem IsDomain.flip (h : L.IsDomain M (aid P) K) : M.IsDomain L (aid P) K := by
  rwa [domain_aid_iff, Set.pair_comm, ← domain_aid_iff]

theorem edist_lt_top : edist L M < ⊤ ↔ L.pole M (aid P) < ⊤ := by
  rw [edist_eq, ENNReal.add_lt_top]
  refine and_iff_left_of_imp fun hp => ?_
  obtain ⟨K, h⟩ := exists_domain hp
  exact h.flip.pole_lt

theorem exists_glb_of_edist_lt (h : edist L M < ⊤) : ∃ K, IsGLB {L, M} K :=
  (exists_domain (edist_lt_top.mp h)).imp fun _ => domain_aid_iff.mp

theorem edist_of_le (h : L ≤ M) : edist L M = ENNReal.ofReal (M.deg - L.deg) := by
  rw [edist_eq, pole_aid_eq_zero.mpr h, zero_add]
  exact ((le_iff _ _).mp h).isDomain.flip.pole_eq

theorem edist_lt_of_le (h : L ≤ M) : edist L M < ⊤ := by
  simp [edist_of_le h]

theorem edist_lt_of_common_lower (hl : K ≤ L) (hm : K ≤ M) :
    edist L M < ⊤ :=
  edist_lt_top.mpr (pole_lt_of_integral hl ((le_iff _ _).mp hm))

theorem edist_lt_of_common_upper (hl : L ≤ K) (hm : M ≤ K) :
    edist L M < ⊤ :=
  lt_of_le_of_lt (edist_triangle_right L M K)
    (ENNReal.add_lt_top.mpr ⟨edist_lt_of_le hl, edist_lt_of_le hm⟩)

theorem edist_glb (h : IsGLB {L, M} K) :
    edist L M = edist K L + edist K M := by
  obtain h := domain_aid_iff.mpr h
  rw [edist_eq, h.pole_eq, h.flip.pole_eq, edist_of_le h.le, edist_of_le h.flip.le]

theorem pole_aid_glb (h : IsGLB {L, M} K) :
    L.pole M (aid P) = edist K L := by
  obtain h := domain_aid_iff.mpr h
  rw [h.pole_eq, edist_of_le h.le]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
