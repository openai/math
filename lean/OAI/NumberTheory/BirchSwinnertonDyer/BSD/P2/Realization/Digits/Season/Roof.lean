module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Season.Assign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalRank

/-!
# The tame-rational support algebra
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

namespace Season

variable {R} (b : Season R) {S T : Set ℝ}

/-- Membership predicate among the tame words. -/
def chosenΛ (S : Set ℝ) : Set R.W.Λ := R.W.act ⁻¹' (b.assign S).2

/-- Prime and tame generators. -/
def display (S : Set ℝ) : Subalgebra ℚ (Word R) :=
  screen b.w (first (b.assign S).1) (R.W.act '' b.chosenΛ S)

theorem criterion {f : R.W.Λ} :
    f ∈ b.chosenΛ S ↔ R.W.act f ∈ b.display S := by
  constructor
  · intro hf
    exact subset_screen b.w (Set.mem_image_of_mem _ hf)
  · intro hf
    exact (b.firm S).test (screen_mono b.w le_rfl (Set.image_preimage_subset _ _) hf)

/-- The tame-rational support algebra. -/
def rational (S : Set ℝ) : Subalgebra ℚ R.W.Λ :=
  (b.display S).comap R.W.actAlg

lemma mem_rational {f : R.W.Λ} :
    f ∈ b.rational S ↔ R.W.act f ∈ (b.assign S).2 :=
  b.criterion.symm

/-- Criterion (v) with both kinds of inputs. -/
theorem screen_iff {f : R.W.Λ} :
    R.W.act f ∈ screen b.w (first (b.assign S).1)
      (R.W.act '' (b.rational S : Set R.W.Λ)) ↔ f ∈ b.rational S := by
  have e : (b.rational S : Set R.W.Λ) = b.chosenΛ S := Set.ext fun _ => b.mem_rational
  rw [e]
  rfl

theorem rank_closed (S) :
    (R.W.logRank R.W_dim).Closed (b.rational S : Set R.W.Λ) := by
  intro f s hs t
  apply b.screen_iff.mp
  apply screen_sealed b.w (fun n => R.W.act (s n)) (fun n => b.screen_iff.mpr (hs n))
  simpa only [← map_sub,← Lat.logRank_scalar _ R.W_dim] using t

theorem rational_mono : Monotone b.rational :=
  fun _ _ le _ hf => b.mem_rational.mpr ((b.mono le).2 (b.mem_rational.mp hf))

theorem rational_full (S) : b.rational S ≤ b.full.rational S :=
  fun _ hf => b.full.mem_rational.mpr ((b.le_full S).2 (b.mem_rational.mp hf))

theorem rational_small {f : R.W.Λ} (h : f ∈ b.rational S) :
    OnCountable S (fun T => f ∈ b.rational T) :=
  (b.rat_small (b.mem_rational.mp h)).imp fun _ _ => b.mem_rational.mpr

-- Pass to countable subsets of S and T so that `Fixed.inter` applies.
lemma intersect (R : Realization) {X : Type*} {act : R.Γ →* Equiv.Perm X} {x : X}
    (p : Set ℝ → Prop)
    (mono : Monotone p)
    (small : ∀ U, p U → OnCountable U p)
    (fixed : ∀ U, p U → Fixed R.axis act U x)
    (test : ∀ U, U.Countable → p Set.univ → Fixed R.axis act U x → p U)
    (hs : p S) (ht : p T) : p (S ∩ T) := by
  obtain ⟨_,cu,hu,pu⟩ := small S hs
  obtain ⟨_,cv,hv,pv⟩ := small T ht
  exact mono (Set.inter_subset_inter hu hv)
    (test _ (cu.mono Set.inter_subset_left) (mono (Set.subset_univ S) hs)
      (Fixed.inter R.axis_surjective cu cv (fixed _ pu) (fixed _ pv)))

lemma rat_inter {f : Word R} (hs : f ∈ (b.assign S).2) (ht : f ∈ (b.assign T).2) :
    f ∈ (b.assign (S ∩ T)).2 :=
  intersect R (fun S => f ∈ (b.assign S).2)
    (fun _ _ h hf => (b.mono h).2 hf) (fun _ => b.rat_small)
    (fun U hf => (b.fixed U).2 hf) (fun _ => b.rat_of_fixed) hs ht

theorem rational_inter (S T) : b.rational (S ∩ T) = b.rational S ⊓ b.rational T :=
  le_antisymm
    (le_inf (b.rational_mono Set.inter_subset_left) (b.rational_mono Set.inter_subset_right))
    fun _ h => b.mem_rational.mpr (b.rat_inter (b.mem_rational.mp h.1) (b.mem_rational.mp h.2))

theorem rational_comm (d : Disjoint S T) {f g : R.W.Λ}
    (hf : f ∈ b.rational S) (hg : g ∈ b.rational T) : Commute f g := by
  apply R.W.act_injective
  rw [map_mul,map_mul]
  exact (b.cross d).comm (b.mem_rational.mp hf) (b.mem_rational.mp hg)

theorem rational_move (γ : R.Γ) {f : R.W.Λ} (hf : f ∈ b.rational S) :
    ∃ g ∈ b.rational (R.axis γ '' S), moveWord γ (R.W.act f) = R.W.act g :=
  ⟨R.W.mkΛ _ (Word.tame_move γ (f := R.W.act f) (R.W.isTame_act _)),
   b.mem_rational.mpr ((b.move S γ).2 (b.mem_rational.mp hf)), rfl⟩

/-! ## Archimedean hull of the tame support -/

abbrev real (S : Set ℝ) := hut (b.assign S).2

theorem real_mono : Monotone b.real :=
  fun _ _ h => hut_mono (b.mono h).2

theorem in_real {f : R.W.Λ} (hf : f ∈ b.rational S) :
    R.W.actArch f ∈ b.real S :=
  mem_hut (b.mem_rational.mp hf) (R.W.isTame_act _)

theorem of_real {f : R.W.Λ} (i : Integral (R.W.act f))
    (hf : R.W.actArch f ∈ b.real S) : f ∈ b.rational S :=
  b.mem_rational.mpr ((b.firm S).hearth i hf)

theorem real_le {A : Subalgebra ℝ (End R.W.arch)}
    (c : IsClosed (A : Set (End R.W.arch)))
    (h : ∀ f ∈ b.rational S, R.W.actArch f ∈ A) : b.real S ≤ A :=
  hut_le c fun _ hf ht => h (R.W.mkΛ _ ht) (b.mem_rational.mpr hf)

variable {x y : End R.W.arch}

theorem real_comm (d : Disjoint S T) (hx : x ∈ b.real S) (hy : y ∈ b.real T) :
    Commute x y :=
  hut_comm_hut hx hy (fun _ hf _ hg => (b.cross d).comm hf hg)

theorem real_move (γ : R.Γ) (hx : x ∈ b.real S) :
    R.archAction.oper γ x ∈ b.real (R.axis γ '' S) :=
  hut_move γ hx (fun _ hf => (b.move S γ).2 hf)

theorem real_paint (hx : x ∈ b.real S) : R.paint.Operator x :=
  hut_paint hx (fun _ hf => (b.paint S).2 hf)

theorem real_fixed (hx : x ∈ b.real S) :
    Fixed R.axis R.archAction.operPerm S x :=
  fun γ h => hut_fixed γ hx fun _ hf => (b.fixed S).2 hf γ h

end Season

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
