module

public import OAI.NumberTheory.BSD.RADCOM.ST.Z

/-!
# Compact-range phase sequences

`ZSeq G ι` is the group of sequences in `Z G` whose range is contained
in a compact set. Used in translation and alignment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Set Filter Topology

structure ZSeq (G : QGroup) (ι : Type*) where
  toFun : ι → Z G
  compact : ∃ K, IsCompact K ∧ ∀ i, toFun i ∈ K

namespace ZSeq

variable {G : QGroup} {ι κ : Type*}

instance : FunLike (ZSeq G ι) ι (Z G) where
  coe := toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

@[ext]
theorem ext {x y : ZSeq G ι} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext _ _ h

theorem exists_compact (x : ZSeq G ι) : ∃ K, IsCompact K ∧ ∀ i, x i ∈ K :=
  x.compact

def const (z : Z G) : ZSeq G ι :=
  ⟨fun _ => z, {z}, isCompact_singleton, fun _ => rfl⟩

@[simp] lemma const_apply (z : Z G) (i : ι) : const z i = z := rfl

def comp (x : ZSeq G ι) (f : κ → ι) : ZSeq G κ :=
  ⟨x ∘ f, let ⟨K, hK, h⟩ := x.compact; ⟨K, hK, fun _ => h _⟩⟩

@[simp] lemma comp_apply (x : ZSeq G ι) (f : κ → ι) (i : κ) :
    x.comp f i = x (f i) := rfl


instance : One (ZSeq G ι) := ⟨const 1⟩

instance : Mul (ZSeq G ι) where
  mul x y := ⟨fun i => x i * y i, by
    obtain ⟨K, hK, h⟩ := x.exists_compact
    obtain ⟨L, hL, k⟩ := y.exists_compact
    exact ⟨_, (hK.prod hL).image continuous_mul, fun i => ⟨(x i, y i), ⟨h i, k i⟩, rfl⟩⟩⟩

instance : Inv (ZSeq G ι) where
  inv x := ⟨fun i => (x i)⁻¹, by
    obtain ⟨K, hK, h⟩ := x.exists_compact
    exact ⟨_, hK.image continuous_inv, fun i => ⟨_, h i, rfl⟩⟩⟩

@[simp] lemma one_apply (i : ι) : (1 : ZSeq G ι) i = 1 := rfl
@[simp] lemma mul_apply (x y : ZSeq G ι) (i : ι) : (x * y) i = x i * y i := rfl
@[simp] lemma inv_apply (x : ZSeq G ι) (i : ι) : x⁻¹ i = (x i)⁻¹ := rfl

instance : Group (ZSeq G ι) where
  mul_assoc x y z := ext fun i => mul_assoc (x i) (y i) (z i)
  mul_one x := ext fun i => mul_one (x i)
  one_mul x := ext fun i => one_mul (x i)
  inv_mul_cancel x := ext fun i => inv_mul_cancel (x i)

instance : Inhabited (ZSeq G ι) := ⟨1⟩


/-- Compact-range ultralimit. -/
def lim (x : ZSeq G ι) (U : Ultrafilter ι) : Z G := limUnder U x

lemma tendsto (x : ZSeq G ι) (U : Ultrafilter ι) :
    Tendsto x U (𝓝 (x.lim U)) := by
  obtain ⟨K, hK, h⟩ := x.exists_compact
  have he : K ∈ U.map x := show ∀ᶠ i in (U : Filter ι), x i ∈ K from .of_forall h
  obtain ⟨z, _, hz⟩ := hK.ultrafilter_le_nhds' _ he
  exact tendsto_nhds_limUnder ⟨z, hz⟩

variable (U : Ultrafilter ι)

@[simp] lemma lim_const (z : Z G) : (const z).lim U = z :=
  tendsto_nhds_unique ((const z).tendsto U) tendsto_const_nhds

@[simp] lemma lim_one : (1 : ZSeq G ι).lim U = 1 := lim_const U _

@[simp] lemma lim_mul (x y : ZSeq G ι) : (x * y).lim U = x.lim U * y.lim U :=
  tendsto_nhds_unique ((x * y).tendsto U) ((x.tendsto U).mul (y.tendsto U))

@[simp] lemma lim_inv (x : ZSeq G ι) : (x⁻¹).lim U = (x.lim U)⁻¹ :=
  tendsto_nhds_unique ((x⁻¹).tendsto U) (x.tendsto U).inv

lemma tendsto_R (x : ZSeq G ι) :
    Tendsto (fun i => (x i).R) U (𝓝 (x.lim U).R) :=
  Z.continuous_R.continuousAt.tendsto.comp (x.tendsto U)

end ZSeq
end OAI.NumberTheory.BSD.RADCOM
