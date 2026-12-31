module

public import OAI.GroupTheory.Langlands.GC.Fields
public import OAI.GroupTheory.Langlands.GC.GMod.LowMap
public import OAI.NumberTheory.Langlands.CFT.Brauer
import OAI.NumberTheory.Langlands.CFT.Hilbert90
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Multiplicative coefficients

Discrete absolute Galois module of multiplicative group of algebraic closure.
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Topology Filter

variable (K : Type) [Field K]

/-- Multiplicative group, additive notation and discrete topology. -/
def GM := Additive (AlgClosure K)ˣ

namespace GM

@[no_expose] instance : AddCommGroup (GM K) := by unfold GM; infer_instance

instance : TopologicalSpace (GM K) := ⊥

instance : DiscreteTopology (GM K) := ⟨rfl⟩

variable {K}

def val (x : GM K) : AlgClosure K := x.toMul.val

theorem ne_zero (x : GM K) : val x ≠ 0 := x.toMul.ne_zero

@[ext] theorem ext {x y : GM K} (h : val x = val y) : x = y :=
  Additive.toMul.injective (Units.ext h)

def mk (a : AlgClosure K) (ha : a ≠ 0) : GM K := Additive.ofMul (Units.mk0 a ha)

@[simp] theorem val_mk (a : AlgClosure K) (ha) : val (mk a ha) = a := by rfl

@[simp] theorem val_zero : val (0 : GM K) = 1 := by rfl
@[simp] theorem val_add (x y : GM K) : val (x+y) = val x * val y := by rfl

@[simp] theorem val_nsmul (n : ℕ) (x : GM K) : val (n • x) = val x ^ n :=
  Units.val_pow_eq_pow_val ..

@[simp] theorem val_neg (x : GM K) : val (-x) = (val x)⁻¹ := Units.val_inv_eq_inv_val _

@[simp] theorem val_sub (x y : GM K) : val (x-y) = val x / val y := by
  rw [sub_eq_add_neg,val_add,val_neg,div_eq_mul_inv]

variable {L : Type} [Field L]

def map (f : AlgClosure K →+* AlgClosure L) : GM K →+ GM L :=
  (Units.map f.toMonoidHom).toAdditive

@[simp] theorem val_map (f : AlgClosure K →+* AlgClosure L) (x) :
    val (map f x) = f (val x) := by rfl

theorem smooth (x : GM K) :
    ∀ᶠ g : AbsGal K in 𝓝 1, map g.toRingEquiv.toRingHom x = x := by
  have h : ∀ᶠ g : AbsGal K in 𝓝 1, g (val x) = val x :=
    (stabilizer_isOpen_of_isIntegral (K := K) (val x)).mem_nhds (Subgroup.one_mem _)
  exact h.mono fun _ hg ↦ ext hg

end GM

abbrev gm : GMod (AbsGal K) :=
  GMod.ofDiscrete (fun g ↦ GM.map g.toRingEquiv.toRingHom)
    (fun x ↦ GM.ext (by rw [GM.val_map]; rfl))
    (fun g h x ↦ GM.ext (by rw [GM.val_map,GM.val_map,GM.val_map]; rfl))
    GM.smooth

abbrev Br := (gm K).H 2

variable {K} {L : Type} [Field L]

namespace GM

@[simp] theorem val_act (g : AbsGal K) (x) : val ((gm K).ρ g x) = g (val x) := by rfl

@[expose] def push (r : ClosureHom K L) : GMod.Hom ((gm K).res r.galMap) (gm L) where
  f := map r.bar
  cont := continuous_of_discreteTopology
  comm g x := ext (by rw [GMod.res_act,val_map,val_act,val_act,val_map,r.bar_galMap])

theorem val_push (r : ClosureHom K L) (x) :
    val ((push r).f x) = r.bar (val x) :=
  val_map _ x

def base : Additive Kˣ →+ GM K :=
  (Units.map (algebraMap K (AlgClosure K)).toMonoidHom).toAdditive

@[simp] theorem val_base (x : Additive Kˣ) :
    val (base x) = algebraMap K _ x.toMul := by rfl

theorem base_inv (x : Additive Kˣ) : (gm K).Inv (base x) :=
  fun g ↦ ext (by rw [val_act,val_base,g.commutes])

theorem base_inj : Function.Injective (base (K := K)) :=
  fun _ _ h ↦ Additive.toMul.injective (Units.ext ((algebraMap K (AlgClosure K)).injective
    (by rw [← val_base,← val_base,h])))

theorem of_inv [CharZero K] {x} (hx : (gm K).Inv x) :
    ∃ a : Additive Kˣ, base a = x := by
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (k := K) (val x)).mpr (fun g ↦ by rw [← val_act,hx])
  have hn : a ≠ 0 := (map_ne_zero _).mp (ha.symm ▸ ne_zero x)
  exact ⟨Additive.ofMul (Units.mk0 a hn),ext ((val_base _).trans ha)⟩

end GM

namespace Layer

variable (f : Layer K L)

/-- A multiplicative element as absolute coefficient. -/
def elem (x : Lˣ) : GM K := Additive.ofMul (Units.map f.emb.toMonoidHom x)

theorem val_elem (x) : GM.val (f.elem x) = f.emb x := by rfl

theorem elem_inj : Function.Injective f.elem :=
  fun _ _ h ↦ Units.ext (f.emb.injective (congrArg GM.val h))

theorem elem_mul (x y) : f.elem (x*y) = f.elem x + f.elem y :=
  congrArg Additive.ofMul (map_mul (Units.map _) x y)

theorem elem_div (x y) : f.elem (x/y) = f.elem x - f.elem y :=
  congrArg Additive.ofMul (map_div (Units.map _) x y)

theorem elem_zpow (x) (n : ℤ) : f.elem (x^n) = n • f.elem x :=
  congrArg Additive.ofMul (map_zpow (Units.map _) x n)

theorem elem_act (g x) :
    f.elem (CFT.unitAct f.base (f.q g) x) = (gm K).ρ g (f.elem x) :=
  GM.ext (f.emb_q g _)

theorem elem_base (x : Kˣ) :
    f.elem (Units.map f.base.toMonoidHom x) = GM.base (Additive.ofMul x) :=
  GM.ext (f.emb_base _)

theorem exists_elem [CharZero K] {x} (hx : ∀ g ∈ f.kernel, (gm K).ρ g x = x) :
    ∃ y, f.elem y = x := by
  obtain ⟨y,hy⟩ := f.fixed (x := GM.val x) (fun g hg ↦ by rw [← GM.val_act, hx g hg])
  have hn : y ≠ 0 := (map_ne_zero _).mp (hy.symm ▸ GM.ne_zero x)
  exact ⟨Units.mk0 y hn, GM.ext ((f.val_elem _).trans hy)⟩

end Layer

namespace GM

open Layer

variable [CharZero K]

theorem descend_one {x : AbsGal K → GM K} (h : Continuous x) :
    ∃ U ∈ 𝓝 (1 : AbsGal K), ∀ {L : Type} [Field L] (f : Layer K L),
      (f.kernel : Set (AbsGal K)) ⊆ U →
        ∃ y : f.Δ → Lˣ, ∀ g, f.elem (y (f.q g)) = x g := by
  refine ⟨_, (uniform_translate h).and (GMod.uniform_fixed (A := gm K) h), ?_⟩
  intro L _ f hf
  choose y hy using fun g ↦ f.exists_elem (fun k hk ↦ (hf hk).2 g)
  refine ⟨fun s ↦ y (f.cover.lift s), fun g ↦ ?_⟩
  have e := f.cover.lift_q (f.q g)
  have he : g⁻¹ * f.cover.lift (f.q g) ∈ f.kernel := f.mem.mpr
    (by rw [map_mul,map_inv,show f.q _ = _ from e,inv_mul_cancel])
  rw [hy]
  simpa only [mul_inv_cancel_left] using (hf he).1 g

theorem descend_two {x : AbsGal K → AbsGal K → GM K}
    (h : Continuous (Function.uncurry x)) :
    ∃ U ∈ 𝓝 (1 : AbsGal K), ∀ {L : Type} [Field L] (f : Layer K L),
      (f.kernel : Set (AbsGal K)) ⊆ U →
        ∃ y : f.Δ → f.Δ → Lˣ, ∀ g k, f.elem (y (f.q g) (f.q k)) = x g k := by
  refine ⟨_, (uniform_translate₂ h).and (GMod.uniform_fixed (A := gm K) h), ?_⟩
  intro L _ f hf
  choose y hy using fun g k ↦ f.exists_elem (x := x g k) (fun z hz ↦ (hf hz).2 (g,k))
  refine ⟨fun s t ↦ y (f.cover.lift s) (f.cover.lift t), fun g k ↦ ?_⟩
  have he (g) : g⁻¹ * f.cover.lift (f.q g) ∈ f.kernel := f.mem.mpr
    (by rw [map_mul,map_inv, show f.q _ = _ from f.cover.lift_q (f.q g),inv_mul_cancel])
  rw [hy,← (hf (he g)).1.1 g k, ← (hf (he k)).1.2 _ k, mul_inv_cancel_left,mul_inv_cancel_left]

theorem hilbert (x : (gm K).H 1) : x = 0 := by
  let A := gm K
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  obtain ⟨U,hU,d⟩ := descend_one (A.continuous_eval1 x)
  obtain ⟨N,hN⟩ := exists_small hU
  obtain ⟨L,_,f,hf⟩ := Layer.exists N
  obtain ⟨y,hy⟩ := d f (hf.symm ▸ hN)
  have h : CFT.IsCrossed (CFT.unitAct f.base) y := by
    intro g k
    obtain ⟨g,rfl⟩ := f.surj g
    obtain ⟨k,rfl⟩ := f.surj k
    exact f.elem_inj (by rw [← map_mul,f.elem_mul,f.elem_act,hy,hy,hy,(A.d1_zero x).mp hx])
  obtain ⟨a,ha⟩ := CFT.hilbert90 f.fin _ h
  exact (A.cls1_eq_zero hx).mpr ⟨f.elem a, fun g ↦ by rw [← hy,ha,f.elem_div,f.elem_act]⟩

end GM

end OAI.GroupTheory.Langlands.GC
