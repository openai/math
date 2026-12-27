module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Honest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Sums

/-! # Products of honest objects -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct
open ExtQ Mesh Function

variable {ι : Type} [Finite ι]

namespace ExtQ
variable {k : Type} [Field k] [CharZero k]
  {V W : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)]
  (a : ∀ i, k ⊗[ℚ] V i →ₗ[k] k ⊗[ℚ] W i)

/-- Product on scalar extensions. -/
def stack : k ⊗[ℚ] (∀ i, V i) →ₗ[k] k ⊗[ℚ] (∀ i, W i) :=
  (BC.pi ℚ k W).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun i => a i ∘ₗ (LinearMap.proj i).baseChange k)

theorem proj_stack (i x) :
    (LinearMap.proj i).baseChange k (stack a x) =
      a i ((LinearMap.proj i).baseChange k x) := by
  simp [stack, BC.proj_pi_symm]

private theorem proj_changeL_stack (σ : k →+* ℂ) (i x) :
    (LinearMap.proj i).baseChange ℂ (changeL σ (stack a) x) =
      changeL σ (a i) ((LinearMap.proj i).baseChange ℂ x) := by
  have e : (LinearMap.proj i).baseChange k ∘ₗ stack a =
      a i ∘ₗ (LinearMap.proj i).baseChange k :=
    LinearMap.ext (proj_stack a i)
  have h := congrArg (changeL σ) e
  simp only [changeL_comp, changeL_baseChange] at h
  exact DFunLike.congr_fun h x

end ExtQ

namespace Hodge

variable {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
  (H : ∀ i, Hodge (ℂ ⊗[ℚ] V i))

def stack : Hodge (ℂ ⊗[ℚ] (∀ i, V i)) :=
  (pi H).comap (BC.pi ℚ ℂ V).toLinearMap

theorem stack_proj (i) :
    (stack H).Filtered (H i) ((LinearMap.proj i).baseChange ℂ) where
  w _ _ h := h i trivial
  f _ _ h := h i trivial
  g _ _ h := h i trivial

theorem stack_good (h : ∀ i, (H i).Good) : (stack H).Good := by
  have hp : (pi H).Good := Good.pi h
  exact hp.comap _ (BC.pi ℚ ℂ V).bijective

end Hodge

namespace Cord

section
variable {R V : Type} [CommRing R] {b : V → R →+* Qbar}
  {X : ι → Cord (geo b)} {v w : V}

theorem mh_pi {H} (hx : ∀ i, (X i).MH v (H i)) :
    (pi X).MH v (Hodge.stack H) := by
  have hg := Hodge.stack_good H fun i => (hx i).good
  refine ⟨hg, fun p => LinearMap.ext fun x => BC.proj_ext fun i => ?_⟩
  erw [LinearEquiv.coe_coe, (hom_proj X i).comm,
    (Hodge.stack_proj H i).pulse hg (hx i).good, (hx i).loop_apply]
  rfl

theorem flight_pi {ℓ g a} (h : Joins b v w g)
    (hx : ∀ i, (X i).Flight v w ℓ g (a i)) :
    (pi X).Flight v w ℓ g (stack a) where
  joins := h
  gal := by
    refine LinearMap.ext fun x => BC.proj_ext fun i => ?_
    refine ((hom_proj X i).comm (.gal ℓ g h) x).trans ?_
    exact ((hx i).gal_apply _).trans (proj_changeL_stack a (padArch ℓ) i x).symm

end

private theorem cont_pi {k : Type} [Field k] [CharZero k] [TopologicalSpace k]
    [IsTopologicalRing k] {T : Type} [TopologicalSpace T]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (x : T → k ⊗[ℚ] (∀ i, V i)) (e : Module.Dual k (k ⊗[ℚ] (∀ i, V i)))
    (h : ∀ i (d : Module.Dual k (k ⊗[ℚ] V i)),
      Continuous (fun t => d ((LinearMap.proj i).baseChange k (x t)))) :
    Continuous (fun t => e (x t)) := by
  classical
  let := Fintype.ofFinite ι
  let L := BC.pi ℚ k V
  let e' := e ∘ₗ L.symm.toLinearMap
  have eq (t) : e (x t) = ∑ i, e' (Pi.single i (L (x t) i)) := by
    rw [← map_sum, Finset.univ_sum_single (L (x t))]
    simp [e']
  simp_rw [eq]
  exact continuous_finsetSum _ fun i _ => h i (e' ∘ₗ LinearMap.single k (fun i => k ⊗[ℚ] V i) i)

theorem honest_pi {X : ι → Cord meshQ} (hx : ∀ i, (X i).Honest) :
    (pi X).Honest := by
  let c : Module.End ℚ (∀ i, (X i).space) :=
    LinearMap.pi fun i => (X i).real ∘ₗ LinearMap.proj i
  have hc (k : Type) [Field k] [CharZero k] (i x) :
      (LinearMap.proj i).baseChange k (c.baseChange k x) =
      (X i).real.baseChange k ((LinearMap.proj i).baseChange k x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp]
    rfl
  refine honest_mk (mh_pi fun i => (hx i).mh)
    (fun ℓ g => flight_pi (joinsQ g) fun i => (hx i).flight ℓ g)
    c ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> intro n x hm i _ <;>
      change (LinearMap.proj i).baseChange ℂ (changeV (starRingEnd ℂ) x) ∈ _ <;>
      erw [← changeV_baseChange]
    · exact (hx i).bar.w n (hm i trivial)
    · exact (hx i).bar.f n (hm i trivial)
    · exact (hx i).bar.g n (hm i trivial)
  · intro ℓ
    refine LinearMap.ext fun x => BC.proj_ext fun i => ?_
    rw [proj_stack, (hx i).one]; rfl
  · intro ℓ g h
    refine LinearMap.ext fun x => BC.proj_ext fun i => ?_
    rw [proj_stack, Module.End.mul_apply, proj_stack, proj_stack, (hx i).mul]; rfl
  · intro ℓ x e
    refine cont_pi _ e fun i d => ?_
    refine ((hx i).cont ℓ ((LinearMap.proj i).baseChange _ x) d).congr fun g => ?_
    exact congrArg d (proj_stack (fun j => (X j).gal ℓ g) i x).symm
  · intro ℓ
    refine LinearMap.ext fun x => BC.proj_ext fun i => ?_
    refine (hc ℚ_[ℓ] i x).trans ?_
    rw [(hx i).real.gal]
    exact (proj_stack (fun j => (X j).gal ℓ qbarConj) i x).symm
  · intro n x hm i _
    change (LinearMap.proj i).baseChange ℂ (c.baseChange ℂ _) ∈ _
    erw [hc, ← changeV_baseChange]
    exact (hx i).real.filtration n (hm i trivial)

/-- A finite family of maps to honest systems, jointly injective. -/
theorem honest_of_family {X : ι → Cord meshQ} (hx : ∀ i, (X i).Honest)
    {Y : Cord meshQ} {f : ∀ i, Y.space →ₗ[ℚ] (X i).space}
    (hf : ∀ i, Y.HomQ (X i) (f i))
    (hi : ∀ x y, (∀ i, f i x = f i y) → x = y) :
    Y.Honest :=
  (honest_pi hx).of_injective (f := LinearMap.pi f)
    (hom_pi X hf) (fun _ _ h => hi _ _ (congrFun h))

theorem Honest.prod {X Y : Cord meshQ} (hx : X.Honest) (hy : Y.Honest) :
    (X.prod Y).Honest := by
  let W : Bool → Cord meshQ
    | false => X
    | true => Y
  let f : ∀ b, (X.prod Y).space →ₗ[ℚ] (W b).space
    | false => LinearMap.fst ..
    | true => LinearMap.snd ..
  apply honest_of_family (X := W) (f := f)
  · rintro (_|_)
    · exact hx
    · exact hy
  · rintro (_|_)
    · exact hom_fst X Y
    · exact hom_snd X Y
  · exact fun _ _ h => Prod.ext (h false) (h true)

end Cord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
