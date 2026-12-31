module

public import OAI.NumberTheory.Langlands.FRep.Extension
public import OAI.NumberTheory.Langlands.FRep.Trivialized
import Mathlib.RingTheory.Flat.Basic

/-!
# Trivialization criterion via invariant lifts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {k E G : Type} [Field k] [Field E] [Algebra k E] [Group G]
    {X Y Z : FRep E G} {A : Type} [AddCommGroup A] [Module k A]

private lemma pt_eq (f : X.Hom Y) :
    PT.map f.toLinearMap LinearMap.id = f.toLinearMap.lTensor (E ⊗[k] A) := by
  simp [PT.map, LinearMap.lTensor]

private lemma commute (f : X.Hom Y) (σ : Representation k G A) (g : G) (z) :
    Y.diag σ g (PT.map f.toLinearMap LinearMap.id z) =
      PT.map f.toLinearMap LinearMap.id (X.diag σ g z) := by
  induction z using PT.induction_on with
  | zero => simp
  | add _ _ ih ih' => simp only [map_add, ih, ih']
  | tmul x s =>
    rw [PT.map_tmul, diag_tmul, diag_tmul, PT.map_tmul]
    exact congrArg (fun x => PT.tmul k E x (σ g s)) (f.isIntertwining _ _ g x).symm

variable [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalRing E]
    (σ : Representation k G A) {a : A}

/-- For an invariant in the quotient, membership of its connecting class
amounts to existence of an invariant lift after tensoring. -/
lemma ShortExact.mem_trivialized_iff_lift (ha : ∀ g, σ g a = a)
    {i : X.Hom Y} {p : Y.Hom Z} (h : ShortExact i p)
    (c : X.Z1) (y : Y) (hy : ∀ g, Y.ρ g y = i (c g) + y) :
    X.mkH1 c ∈ X.trivialized σ a ↔
      ∃ w ∈ Y.periods σ, PT.map p.toLinearMap LinearMap.id w = PT.tmul k E (p y) a := by
  let ι : PT k E X A →ₗ[E] PT k E Y A := PT.map i.toLinearMap LinearMap.id
  let π : PT k E Y A →ₗ[E] PT k E Z A := PT.map p.toLinearMap LinearMap.id
  let v := PT.tmul k E y a
  have inj : Function.Injective ι := by
    unfold ι; rw [pt_eq]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ h.injective
  have ex : Function.Exact ι π := by
    unfold ι π; rw [pt_eq, pt_eq]
    exact Module.Flat.lTensor_exact _ h.exact
  have hv (g) : Y.diag σ g v = ι (PT.tmul k E (c g) a) + v := by
    unfold ι v
    rw [diag_tmul, ha, hy, map_add]
    rfl
  have key (x) : v - ι x ∈ Y.periods σ ↔
      ∀ g, PT.tmul k E (c g) a = X.diag σ g x - x := by
    rw [mem_periods]
    refine forall_congr' fun g => ?_
    have e : Y.diag σ g (ι x) = ι (X.diag σ g x) := commute ..
    rw [map_sub, hv, e, add_comm _ v]
    rw [sub_eq_sub_iff_add_eq_add, add_assoc, add_right_inj, ← map_add, inj.eq_iff,
      eq_sub_iff_add_eq]
  rw [mkH1_mem_trivialized _ _ ha]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨v - ι x, (key x).mpr hx, ?_⟩
    change π _ = π v
    rw [map_sub, ex.apply_apply_eq_zero, sub_zero]
  · rintro ⟨w, hw, hw'⟩
    obtain ⟨x, hx⟩ := (ex (v - w)).mp (by rw [map_sub, sub_eq_zero]; exact hw'.symm)
    exact ⟨x, (key x).mp (by rw [hx, sub_sub_cancel]; exact hw)⟩

lemma Z1.mem_trivialized_iff_lift (ha : ∀ g, σ g a = a) (c : X.Z1) :
    X.mkH1 c ∈ X.trivialized σ a ↔
      ∃ w ∈ c.extension.periods σ,
        PT.map c.proj.toLinearMap LinearMap.id w = PT.tmul k E (1 : E) a := by
  obtain ⟨y, hp, hy⟩ := (c.represents_iff c.shortExact).mp c.represents_self
  rw [c.shortExact.mem_trivialized_iff_lift σ ha c y hy, hp]

end OAI.NumberTheory.Langlands.FRep
