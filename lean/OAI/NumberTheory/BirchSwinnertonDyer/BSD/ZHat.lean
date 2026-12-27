module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Profinite integers
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

abbrev ZHat.Compatible (x : (n : ℕ+) → ZMod n) : Prop :=
  ∀ {m n : ℕ+} (h : (m : ℕ) ∣ n), ZMod.castHom h _ (x n) = x m

def ZHat.compatible : Subring ((n : ℕ+) → ZMod n) where
  carrier := _root_.Set.ofPred Compatible
  zero_mem' := by intro m n h; exact map_zero _
  one_mem' := by intro m n h; exact map_one _
  add_mem' hx hy := by intro m n h; simp only [Pi.add_apply, map_add, hx h, hy h]
  neg_mem' hx := by intro m n h; simp only [Pi.neg_apply, map_neg, hx h]
  mul_mem' hx hy := by intro m n h; simp only [Pi.mul_apply, map_mul, hx h, hy h]

/-- Profinite integers as compatible residues. -/
def ZHat : Type := ZHat.compatible
deriving CommRing, TopologicalSpace, T2Space, TotallyDisconnectedSpace,
  IsTopologicalRing


namespace ZHat

instance : SecondCountableTopology ZHat :=
  (show Topology.IsInducing (fun x : ZHat => x.1) from ⟨rfl⟩).secondCountableTopology

lemma isClosed_compatible : IsClosed (compatible : Set ((n : ℕ+) → ZMod n)) := by
  change IsClosed {x | Compatible x}
  simp only [Compatible, _root_.Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun h =>
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m)

instance : CompactSpace ZHat :=
  isCompact_iff_compactSpace.mp isClosed_compatible.isCompact

def eval (n : ℕ+) : ZHat →+* ZMod n :=
  (Pi.evalRingHom _ n).comp compatible.subtype

lemma compat (x : ZHat) {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    ZMod.castHom h _ (eval n x) = eval m x :=
  x.2 h

@[ext]
lemma ext {x y : ZHat} (h : ∀ n, eval n x = eval n y) : x = y :=
  Subtype.ext (funext h)

@[fun_prop]
lemma continuous_eval (n : ℕ+) : Continuous (eval n) :=
  (continuous_apply n).comp continuous_subtype_val

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ZHat} :
    Continuous f ↔ ∀ n, Continuous (fun x => eval n (f x)) :=
  continuous_induced_rng.trans continuous_pi_iff

def mk (x : (n : ℕ+) → ZMod n) (h : Compatible x) : ZHat := ⟨x, h⟩

@[simp]
lemma eval_mk (x) (h) (n) : eval n (mk x h) = x n := rfl

lemma basis {U : Set ZHat} (hU : IsOpen U) {x} (hx : x ∈ U) :
    ∃ n, ∀ y, eval n y = eval n x → y ∈ U := by
  obtain ⟨V,hV, rfl⟩ := (isOpen_induced_iff (f := fun x : ZHat => x.1)).mp hU
  obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp hV x.1 hx
  refine ⟨∏ m ∈ I, m, fun y hy => hsub ?_⟩
  intro m hm
  obtain ⟨d,e⟩ := Finset.dvd_prod_of_mem (fun i => i) (show m ∈ I from hm)
  have hd : (m : ℕ) ∣ ((∏ m ∈ I, m : ℕ+) : ℕ) := ⟨_, congrArg Subtype.val e⟩
  change eval m y ∈ _
  rw [← compat y hd, hy, compat]
  exact (hu m hm).2

lemma denseRange_natCast : DenseRange (fun n : ℕ => (n : ZHat)) := by
  intro x
  rw [mem_closure_iff]
  intro U hU hx
  obtain ⟨n,h⟩ := basis hU hx
  exact ⟨(eval n x).val, h _ (by rw [map_natCast, ZMod.natCast_zmod_val]), _, rfl⟩

lemma denseRange_intCast : DenseRange (fun n : ℤ => (n : ZHat)) :=
  denseRange_natCast.mono (by rintro _ ⟨n,rfl⟩; exact ⟨n, Int.cast_natCast _⟩)

lemma eval_surjective (n : ℕ+) : Function.Surjective (eval n) := by
  intro x
  exact ⟨x.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩

instance : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)
instance : SecondCountableTopology (Multiplicative ZHat) :=
  inferInstanceAs (SecondCountableTopology ZHat)

def evalMul (n : ℕ+) : Multiplicative ZHat →ₜ* Multiplicative (ZMod n) :=
  ⟨AddMonoidHom.toMultiplicative (eval n).toAddMonoidHom,
    continuous_ofAdd.comp ((continuous_eval n).comp continuous_toAdd)⟩

abbrev gen : Multiplicative ZHat := Multiplicative.ofAdd 1

lemma denseRange_pow_gen : DenseRange (fun n : ℕ => gen ^ n) := by
  have h : (fun n : ℕ => gen ^ n) =
      Multiplicative.ofAdd ∘ fun n : ℕ => (n : ZHat) := by
    ext n
    simp [gen, ← ofAdd_nsmul]
  rw [h]
  exact Multiplicative.ofAdd.surjective.denseRange.comp denseRange_natCast continuous_ofAdd

lemma hom_ext {G : Type*} [Monoid G] [TopologicalSpace G] [T2Space G]
    {f g : Multiplicative ZHat →ₜ* G} (h : f gen = g gen) : f = g :=
  DFunLike.coe_injective <|
    denseRange_pow_gen.equalizer f.continuous g.continuous (by ext; simp [h])

end ZHat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
