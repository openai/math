module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab

/-!
# Span and central brackets of literal stars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

namespace StarPower

abbrev polar (col : Col → c.Color) (F : Face) :=
  c.polar (fun a : F => col a.1)

omit [Fintype Leg] in
lemma extends_map (col : Col → c.Color) {F G : Face} (le : F ⊆ G) (x : F → ℝ) :
    polar col G ((F.route G).vec x) = polar col F x := by
  rw [Face.route_vec]
  ext k
  change (∑ a : G, (F.extendTo G x) a * c.len (col a) k) =
    ∑ a : F, x a * c.len (col a) k
  symm
  let e : F → G := fun a => ⟨_, le a.2⟩
  refine Fintype.sum_of_injective e ?_ _ _ ?_ ?_
  · exact fun _ _ h => Subtype.ext (congrArg (fun a : G => a.val) h)
  · intro i hi
    have : i.val ∉ F := fun h => hi ⟨⟨_, h⟩, rfl⟩
    rw [Face.extendTo_apply, Face.extend_apply, dite_eq_right this, zero_mul]
  · intro i
    rw [Face.extendTo_apply, Face.extend_apply, dite_eq_left (show (e i).val ∈ F from i.2)]

def coord (s : c.Star) (i : ℕ) : (s.face i : Type) ≃ Option c.Jump where
  toFun a := s.idx a.1.2
  invFun j := ⟨_, s.name_mem_face i j⟩
  right_inv j := s.idx_name j
  left_inv a := by
    rcases s.mem_face.mp a.2 with ⟨e, h⟩
    exact Subtype.ext (Prod.ext e.symm (s.name_idx h))

structure Has (col : Col → c.Color) (s : c.Star) (i : ℕ) (t : c.Color) : Prop where
  color (j) : col (i, s.name j) = s.color t j

namespace Has

variable {col : Col → c.Color} {s : c.Star} {i : ℕ} {t : c.Color}
  (h : Has col s i t)
include h

lemma eval (x : Option c.Jump → ℝ) :
    polar col (s.face i) (x ∘ coord s i) = c.polar (s.color t) x := by
  ext k
  symm
  refine Fintype.sum_equiv (coord s i).symm _ _ ?_
  intro j
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  rw [← h.color]
  rfl

lemma spokes (x : c.Jump → ℝ) :
    polar col (s.face i) (s.correction (x / c.len t) ∘ coord s i) = x := by
  rw [h.eval]
  ext j
  rw [s.polar_correction]
  exact div_mul_cancel₀ _ (Real.exp_pos _).ne'

lemma spans {F G : Face} (f : s.face i ⊆ F) (g : F ⊆ G) :
    Function.Surjective ((polar col G).comp (F.route G).vec) := by
  intro x
  refine ⟨((s.face i).route F).vec (s.correction (x / c.len t) ∘ coord s i), ?_⟩
  rw [LinearMap.comp_apply, extends_map _ g, extends_map _ f]
  exact h.spokes x

lemma one :
    polar col (s.face i) 1 = (s.scale : ℝ) • c.len t := by
  rw [show (1 : (s.face i) → ℝ) = (1 : Option c.Jump → ℝ) ∘ coord s i from rfl,
      h.eval]
  exact funext (s.polar_one t)

set_option backward.isDefEq.respectTransparency.types false in
lemma hub :
    let F : Face := {(i, s.hub)}
    polar col (s.face i) ((F.route (s.face i)).vec (fun _ => s.scale)) =
      polar col (s.face i) 1 := by
  intro F
  rw [extends_map, h.one]
  · ext k
    change ∑ a : F, (s.scale : ℝ) * c.len (col a) k = _
    simp [F, Pi.smul_apply, ClockData.Star.hub, h.color]
  · exact Finset.singleton_subset_iff.mpr (s.hub_mem_face _)

end Has
end StarPower
end OAI.NumberTheory.Langlands.ArithmeticShtukas
