module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.Sheets
public import Mathlib.Algebra.Exact.Basic

/-!
Working with a model of a fiber. Transport of cohomology classes
between fibers.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing Function Set _root_.Topology Topology TopologicalSpace

@[expose] public noncomputable section

variable {X B F F' : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace F] [TopologicalSpace F']
  {p : X → B} {j : F → X} {b : B}

/-- The embedding `j` realizes the fiber at `b`. -/
structure IsFiber (p : X → B) (b : B) (j : F → X) : Prop where
  embedding : IsEmbedding j
  range_eq : range j = p ⁻¹' {b}

namespace IsFiber

variable (h : IsFiber p b j)
section
omit [TopologicalSpace B]
include h

lemma continuous : Continuous j := h.embedding.continuous

lemma over (x) : p (j x) = b :=
  (h.range_eq.subset (mem_range_self x))

def homeo : F ≃ₜ (p ⁻¹' {b}) :=
  h.embedding.toHomeomorph.trans (Homeomorph.setCongr h.range_eq)

lemma coe_homeo (x) : (h.homeo x).val = j x := rfl

lemma surjective_bPull_iff (M : Type) [AddCommGroup M] :
    Surjective (bPull h.continuous M) ↔ Surjective (bRes (p ⁻¹' {b}) M) := by
  have f := bPull_homeo h.homeo M
  rw [show (bPull h.continuous M : _ → _) =
      bPull h.homeo.continuous M ∘ bRes (p ⁻¹' {b}) M by
        funext x; symm; exact bPull_bPull ..]
  refine ⟨fun g x ↦ ?_, f.surjective.comp⟩
  obtain ⟨y,hy⟩ := g (bPull h.homeo.continuous M x)
  exact ⟨y,f.injective hy⟩


variable {s : Set B}

/-- Inclusion of the modeled fiber into the preimage of `s`. -/
def sub (hs : b ∈ s) (x : F) : p ⁻¹' s :=
  ⟨j x, show p (j x) ∈ s from (h.over x).symm ▸ hs⟩

lemma continuous_sub (hs : b ∈ s) : Continuous (h.sub hs) :=
  h.continuous.subtype_mk _

end
variable {s : Set B}

lemma bijective_sub [MetrizableSpace B] [ContractibleSpace s] (hs : b ∈ s)
    (hp : IsBundle p) (M : Type) [AddCommGroup M] :
    Bijective (bPull (h.continuous_sub hs) M) := by
  rw [show (bPull (h.continuous_sub hs) M : _ → _) =
      bPull h.homeo.continuous M ∘ bInc (preimage_single_subset p hs) M by
        funext x; symm; exact bPull_bPull ..]
  exact (bPull_homeo h.homeo M).comp (hp.bijective_bInc_single hs M)

end IsFiber

omit [TopologicalSpace B] in
lemma IsFiber.val (p : X → B) (b) :
    IsFiber p b (Subtype.val : (p ⁻¹' {b}) → X) :=
  ⟨.subtypeVal, Subtype.range_val⟩


variable {D : Type} [TopologicalSpace D]

lemma TopPB.isFiber [Subsingleton D] [Nonempty D] {d : F → D} {f : D → B}
    (h : TopPB j d p f) (e : ∀ x, f x = b) :
    IsFiber p b j :=
  ⟨h.isEmbedding_fst (.of_subsingleton _), by
    rw [h.range_fst, show f = fun _ ↦ b from funext e, range_const]⟩



variable {j' : F' → X} {b' : B}

/-- For modeled fibers of a bundle, an isomorphism preserving restriction
of total classes simultaneously for all coefficients. -/
lemma IsBundle.exists_carry (hp : IsBundle p)
    (h : IsFiber p b j) (h' : IsFiber p b' j') (w : Joined b b') :
    ∃ e : F' ≃ₜ F, ∀ (M : Type) (_ : AddCommGroup M) a,
      bPull e.continuous M (bPull h.continuous M a) = bPull h'.continuous M a := by
  obtain ⟨γ⟩ := w
  obtain ⟨v,hv⟩ := hp.exists_homeo (.mk γ)
  let e := h'.homeo.trans (v.trans h.homeo.symm)
  refine ⟨e, fun M _ a ↦ ?_⟩
  have r := hp.flat_bRes a (.mk γ)
  rw [hv] at r
  dsimp only at r
  rw [← show bPull h'.homeo.continuous M (bRes _ M a) = bPull h'.continuous M a
    from bPull_bPull .., ← r]
  rw [bPull_bPull,bPull_bPull,bPull_bPull]
  congr 1
  exact bPull_congr _ _ _ (fun x ↦
    congrArg Subtype.val (h.homeo.apply_symm_apply (v (h'.homeo x))))


lemma IsBundle.surjective_bPull_of_joined (hp : IsBundle p)
    (h : IsFiber p b j) (h' : IsFiber p b' j') (w : Joined b b')
    {M : Type} [AddCommGroup M] (hs : Surjective (bPull h.continuous M)) :
    Surjective (bPull h'.continuous M) := by
  obtain ⟨e,he⟩ := hp.exists_carry h h' w
  intro x
  obtain ⟨y,rfl⟩ := (bPull_homeo e M).surjective x
  obtain ⟨a,rfl⟩ := hs y
  exact ⟨a,(he _ _ _).symm⟩


namespace IsBundle

def kernel (hp : IsBundle p) (M : Type) [AddCommGroup M] (b) :
    Subgroup (FundamentalGroup B b) :=
  ((hp.hSys M).monodromy b).ker

lemma mem_kernel (hp : IsBundle p) (M : Type) [AddCommGroup M] (γ : FundamentalGroup B b) :
    γ ∈ hp.kernel M b ↔ ∀ a, (hp.hSys M).along γ a = a := by
  change (hp.hSys M).monodromy b γ = 1 ↔ _
  exact Equiv.ext_iff

variable {Y : Type} [TopologicalSpace Y] {f : X → Y} {q : Y → D}
  {g : B → D} {d : D}


lemma loopPush_mem_kernel (sq : TopPB f p q g) (hq : IsBundle q) (hd : g b = d)
    (M : Type) [AddCommGroup M] (γ : FundamentalGroup B b) :
    loopPush sq.continuous_bottom hd γ ∈ hq.kernel M d ↔
      γ ∈ (hq.pull sq).kernel M b := by
  subst d
  rw [mem_kernel, mem_kernel, loopPush_rfl]
  have e := (hq.pull sq).maps_topPB sq hq M γ
  simp only [PathSys.comap_along] at e
  constructor
  · intro h a
    obtain ⟨a,rfl⟩ := (bPull_homeo (sq.fiber b) M).surjective a
    rw [← e, h]
  · intro h a
    apply (bPull_homeo (sq.fiber b) M).injective
    rw [e,h]

/-- Kernel inclusion as surjectivity on cohomology. -/
lemma surjective_pull_iff [MetrizableSpace B] (hB : IsBouquet B)
    (sq : TopPB f p q g) (hq : IsBundle q)
    (hj : IsFiber p b j) (hd : g b = d)
    (M : Type) [AddCommGroup M] :
    Surjective (bPull hj.continuous M) ↔
      loopSub sq.continuous_bottom hd ≤ hq.kernel M d := by
  rw [hj.surjective_bPull_iff]
  constructor
  · rintro h _ ⟨γ,rfl⟩
    rw [loopPush_mem_kernel sq, mem_kernel]
    intro a
    obtain ⟨a,rfl⟩ := h a
    exact (hq.pull sq).flat_bRes a γ
  · intro h a
    apply (hq.pull sq).exists_bRes_fixed hB
    intro γ
    have hv := h (show loopPush sq.continuous_bottom hd γ ∈ _ from ⟨γ,rfl⟩)
    rw [loopPush_mem_kernel sq, mem_kernel] at hv
    exact hv a


variable (hp : IsBundle p)

instance (M : Type) [AddCommGroup M] (b : B) :
    (hp.kernel M b).Normal :=
  MonoidHom.normal_ker _

lemma kernel_finiteIndex (M : Type) [AddCommGroup M] (b : B)
    [Finite (Betti (p ⁻¹' {b}) M)] :
    (hp.kernel M b).FiniteIndex :=
  Subgroup.finiteIndex_ker _

/-- If a loop acts trivially for the two ends of a coefficient SES,
a power acts trivially for the middle coefficient. -/
lemma pow_mem_kernel {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    (f : M →+ N) (g : N →+ L)
    (ex : Exact (bCoeff (p ⁻¹' {b}) f) (bCoeff (p ⁻¹' {b}) g))
    (n : ℕ) (hn : ∀ x : Betti (p ⁻¹' {b}) M, n • x = 0)
    {γ : FundamentalGroup B b} (hm : γ ∈ hp.kernel M b) (hl : γ ∈ hp.kernel L b) :
    γ ^ n ∈ hp.kernel N b := by
  rw [mem_kernel] at hm hl ⊢
  intro y
  obtain ⟨x,hx⟩ := (ex ((hp.hSys N).along γ y - y)).mp (by
    rw [map_sub, ← hp.hSys_coeff γ g, hl, sub_self])
  have step (i : ℕ) :
      (hp.hSys N).along (γ ^ i : FundamentalGroup B b) y = bCoeff _ f (i • x) + y := by
    induction i with
    | zero =>
      rw [pow_zero, zero_smul, map_zero, zero_add]
      exact PathSys.along_refl ..
    | succ i ih =>
      rw [pow_succ', succ_nsmul, map_add, add_assoc, hx, sub_add_cancel]
      let q : PathQ b b := (γ ^ i : FundamentalGroup B b)
      change (hp.hSys N).along (q.trans γ) y = _
      change (hp.hSys N).along q y = _ at ih
      rw [PathSys.along_trans,ih,(hp.hSys_isLinear N ℤ).map_add,
        hp.hSys_coeff γ f,hm]
  rw [step, hn, map_zero, zero_add]

end IsBundle
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
