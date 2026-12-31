module

public import OAI.GroupTheory.Langlands.GC.GMod.Discrete
public import OAI.NumberTheory.Langlands.GaloisMap
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# p-power roots of unity module
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable (K : Type) [Field K] (p : ℕ)

private def torsion : Subgroup (AlgClosure K)ˣ where
  carrier := {x | ∃ n : ℕ, x ^ p ^ n = 1}
  one_mem' := ⟨0,one_pow _⟩
  inv_mem' := by
    rintro x ⟨n,h⟩
    exact ⟨n,by rw [inv_pow,h,inv_one]⟩
  mul_mem' := by
    rintro x y ⟨m,h⟩ ⟨n,k⟩
    exact ⟨m+n,by rw [mul_pow,pow_add,pow_mul,h,one_pow, mul_comm (p^m),pow_mul,k,one_pow,mul_one]⟩

/-- p-power roots of unity in the chosen algebraic closure; additive notation. -/
def Mu : Type := Additive (torsion K p)

namespace Mu

@[no_expose] instance : AddCommGroup (Mu K p) := by unfold Mu; infer_instance

@[no_expose] instance : TopologicalSpace (Mu K p) := ⊥
instance : DiscreteTopology (Mu K p) := ⟨rfl⟩

variable {K p}

def val (x : Mu K p) : AlgClosure K := x.toMul.1

@[ext] theorem ext {x y : Mu K p} (h : val x = val y) : x = y :=
  Additive.toMul.injective (Subtype.ext (Units.ext h))

theorem val_ne_zero (x : Mu K p) : val x ≠ 0 := Units.ne_zero _

@[simp] theorem val_zero : val (0 : Mu K p) = 1 := by rfl
@[simp] theorem val_add (x y : Mu K p) : val (x+y) = val x * val y := by rfl

@[simp] theorem val_neg (x : Mu K p) : val (-x) = (val x)⁻¹ := Units.val_inv_eq_inv_val _

@[simp] theorem val_sub (x y : Mu K p) : val (x-y) = val x / val y := by
  rw [sub_eq_add_neg, div_eq_mul_inv, val_add, val_neg]

@[simp] theorem val_nsmul (n : ℕ) (x : Mu K p) : val (n • x) = val x ^ n :=
  Units.val_pow_eq_pow_val _ _

theorem primary (x : Mu K p) : ∃ n : ℕ, p ^ n • x = 0 := by
  obtain ⟨n,h⟩ := x.toMul.2
  exact ⟨n, Additive.toMul.injective (Subtype.ext h)⟩

theorem root (x : Mu K p) : ∃ n : ℕ, val x ^ p ^ n = 1 := by
  obtain ⟨n,h⟩ := primary x
  exact ⟨n,by rw [← val_nsmul,h,val_zero]⟩

theorem exists_val' (z : AlgClosure K) (hne : z ≠ 0) (hz : ∃ n : ℕ, z ^ p ^ n = 1) :
    ∃ x : Mu K p, val x = z := by
  obtain ⟨n,h⟩ := hz
  have ht : Units.mk0 z hne ∈ torsion K p :=
    ⟨n, Units.ext ((Units.val_pow_eq_pow_val _ _).trans h)⟩
  exact ⟨Additive.ofMul ⟨_,ht⟩,rfl⟩

theorem exists_val [NeZero p] {z : AlgClosure K} {n : ℕ} (hz : z ^ p ^ n = 1) :
    ∃ x : Mu K p, val x = z :=
  exists_val' z (by rintro rfl; rw [zero_pow (NeZero.ne _)] at hz; exact zero_ne_one hz)
    ⟨n,hz⟩

variable {L : Type} [Field L]

private theorem exists_map (f : AlgClosure K →+* AlgClosure L) (x : Mu K p) :
    ∃ y : Mu L p, val y = f (val x) := by
  obtain ⟨n,h⟩ := root x
  exact exists_val' _ ((map_ne_zero f).mpr (val_ne_zero x)) ⟨n,by rw [← map_pow,h,map_one]⟩

def map (f : AlgClosure K →+* AlgClosure L) : Mu K p →+ Mu L p :=
  AddMonoidHom.mk' (fun x ↦ (exists_map f x).choose) fun x y ↦ ext (by
    rw [(exists_map f _).choose_spec,val_add,val_add,
      (exists_map f _).choose_spec,(exists_map f _).choose_spec,map_mul])

@[simp] theorem val_map (f : AlgClosure K →+* AlgClosure L) (x : Mu K p) :
    val (map f x) = f (val x) :=
  (exists_map f x).choose_spec

theorem map_injective (f : AlgClosure K →+* AlgClosure L) :
    Function.Injective (map (p := p) f) :=
  fun _ _ h ↦ ext (f.injective (by rw [← val_map,← val_map,h]))

theorem map_bijective [CharZero K] [NeZero p] (f : AlgClosure K →+* AlgClosure L) :
    Function.Bijective (map (p := p) f) := by
  refine ⟨map_injective _, fun y ↦ ?_⟩
  obtain ⟨n,h⟩ := root y
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure K) (p ^ n)
  obtain ⟨x,rfl⟩ := exists_val hζ.pow_eq_one
  obtain ⟨i,_,hi⟩ := (hζ.map_of_injective f.injective).eq_pow_of_pow_eq_one h
  exact ⟨i • x, ext (by rw [val_map,val_nsmul,map_pow,hi])⟩

end Mu

open Filter Topology

/-- p-power roots as discrete module. -/
abbrev roots : GMod (AbsGal K) :=
  GMod.ofDiscrete (M := Mu K p) (fun g ↦ Mu.map g.toRingEquiv.toRingHom)
    (fun x ↦ Mu.ext (Mu.val_map _ x))
    (fun g h x ↦ Mu.ext (by rw [Mu.val_map,Mu.val_map,Mu.val_map]; rfl))
    (fun x ↦ by
      have h : ∀ᶠ g : AbsGal K in 𝓝 1, g (Mu.val x) = Mu.val x :=
        (stabilizer_isOpen_of_isIntegral (K := K) (Mu.val x)).mem_nhds (Subgroup.one_mem _)
      exact h.mono fun _ hg ↦ Mu.ext ((Mu.val_map _ _).trans hg))

variable {K} {L : Type} [Field L]

@[simp] theorem Mu.val_act (g : AbsGal K) (x) :
    val ((roots K p).ρ g x) = g (val x) :=
  val_map _ _

/-- Map of roots along chosen embedding. -/
@[expose] def rootsMap (f : ClosureHom K L) :
    GMod.Hom ((roots K p).res f.galMap) (roots L p) where
  f := Mu.map f.bar
  cont := continuous_of_discreteTopology
  comm g x := Mu.ext <| by
    rw [GMod.res_act, Mu.val_map, Mu.val_act, f.bar_galMap, Mu.val_act, Mu.val_map]

theorem rootsMap_val (f : ClosureHom K L) (x) :
    Mu.val ((rootsMap p f).f x) = f.bar (Mu.val x) :=
  Mu.val_map _ _

theorem rootsMap_bijective [CharZero K] [NeZero p] (f : ClosureHom K L) :
    Function.Bijective (rootsMap p f).f :=
  Mu.map_bijective _

end OAI.GroupTheory.Langlands.GC
