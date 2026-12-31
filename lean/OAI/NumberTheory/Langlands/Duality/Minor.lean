module

public import OAI.NumberTheory.Langlands.Duality.Vectors
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting bounded function spaces via reduction

A vector space detected by bounded coordinates. If its lattice of integral
elements has finite mod-p image, this counts the dimension (in particular the
dimension is finite). Elementary pivot argument.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open Function

variable {p : ℕ} [Fact p.Prime] {I B V : Type} [AddCommGroup V] [Module ℚ_[p] V]
variable (ev : V →ₗ[ℚ_[p]] (B → RatVec p I))

def post {X Y : Type} [AddGroup X] [AddGroup Y]
    (f : X →+ Y) : (B → X) →+ (B → Y) :=
  AddMonoidHom.mk' (fun x i => f (x i)) (fun _ _ => funext fun _ => map_add ..)

def Bounded : Prop :=
  ∀ v, ∃ (n : ℕ) (x : B → Vec p I), ev (p ^ n • v) = post (includeVec p I) x

def integral : AddSubgroup (B → Vec p I) :=
  ev.toAddMonoidHom.range.comap (post (includeVec p I))

def residue : AddSubgroup (B → Red p I 1) :=
  (integral ev).map (post (reduce p I 1))


theorem Bounded.comp {X : Type} [AddCommGroup X] [Module ℚ_[p] X]
    (h : Bounded ev) (f : X →ₗ[ℚ_[p]] V) :
    Bounded (ev.comp f) := by
  intro x
  obtain ⟨n,y,e⟩ := h (f x)
  exact ⟨n,y, by rw [LinearMap.comp_apply, map_nsmul, e]⟩

private theorem trivial_of_empty (hi : Injective ev) (hb : Bounded ev)
    (h : ∀ x ∈ residue ev, x = 0) : Subsingleton V := by
  have all (n : ℕ) (x : B → Vec p I) (hx : x ∈ integral ev) (b : B) :
      reduce p I n (x b) = 0 := by
    induction n generalizing x with
    | zero =>
      rw [reduce_zero, pow_zero]
      exact ⟨_, one_smul _ _⟩
    | succ n ih =>
      have this b : reduce p I 1 (x b) = 0 :=
        congrFun (h _ ⟨x,hx,rfl⟩) b
      simp only [reduce_zero, pow_one] at this
      choose y hy using this
      have xy : p • y = x := funext hy
      have ym : y ∈ integral ev := by
        obtain ⟨v,hv⟩ := hx
        change ev v = _ at hv
        refine ⟨(p:ℚ_[p])⁻¹ • v, ?_⟩
        change ev _ = _
        rw [map_smul, hv, ← xy, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p],
          inv_smul_smul₀ (by simp [NeZero.ne p])]
      rw [← hy b, ← raise_reduce, ih y ym, map_zero]
  constructor
  intro v w
  obtain ⟨n,x,hx⟩ := hb (v - w)
  have : x = 0 := funext fun b => ext_reduce fun m => by
    rw [all m x ⟨_,hx⟩ b]
    exact (map_zero _).symm
  rw [this, map_zero, ← ev.map_zero, hi.eq_iff,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_eq_zero, sub_eq_zero] at hx
  exact hx.resolve_left (by simp [NeZero.ne p])

theorem card_exact {X Y Z : Type} [AddGroup Y] [AddGroup Z]
    (f : X → Y) (g : Y →+ Z)
    (hf : Injective f) (he : Exact f g) (hg : Surjective g) :
    Nat.card Y = Nat.card Z * Nat.card X := by
  let e : X ≃ g.ker := Equiv.ofBijective (fun x => ⟨f x,(he _).mpr ⟨x,rfl⟩⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), by
      rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := (he y).mp hy
      exact ⟨x,rfl⟩⟩
  rw [g.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv,
    Nat.card_congr e]

private theorem smul_lift {x : B → Vec p I} {v : V}
    (hv : ev v = post (includeVec p I) x) (a : ℤ_[p]) :
    ev ((a : ℚ_[p]) • v) = post (includeVec p I) (a • x) := by
  rw [map_smul,hv]
  rfl

private theorem pivot (h : ¬∀ x ∈ residue ev, x = 0) :
    ∃ (b : B) (i : I) (z : B → Vec p I), z ∈ integral ev ∧ z b i = 1 := by
  push Not at h
  obtain ⟨_, ⟨x,⟨v,hv⟩,rfl⟩, hx⟩ := h
  obtain ⟨b,hx⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hx⟩ := Function.ne_iff.mp hx
  change PadicInt.toZModPow 1 (x b i) ≠ 0 at hx
  rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one,
    ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.notMem_maximalIdeal] at hx
  exact ⟨b,i, (↑hx.unit⁻¹ : ℤ_[p]) • x, ⟨_, smul_lift ev hv _⟩, hx.unit.inv_mul⟩

private def coord (b : B) (i : I) : V →ₗ[ℚ_[p]] ℚ_[p] :=
  (LinearMap.proj i).comp ((LinearMap.proj b).comp ev)

private theorem split (b : B) (i : I)
    (z : B → Vec p I) (hz : z ∈ integral ev) (hu : z b i = 1) :
    Surjective (coord ev b i) ∧
    Nat.card (residue ev) = p *
      Nat.card (residue (ev.comp (coord ev b i).ker.subtype)) := by
  obtain ⟨v,hv⟩ := hz
  change ev v = _ at hv
  have hv1 : coord ev b i v = 1 := by
    change ev v b i = _
    rw [hv]
    exact congrArg (fun a : ℤ_[p] => (a:ℚ_[p])) hu
  refine ⟨fun x => ⟨x • v, by rw [map_smul, hv1, smul_eq_mul, mul_one]⟩, ?_⟩
  let ev' := ev.comp (coord ev b i).ker.subtype
  let f : residue ev' → residue ev := fun x =>
    ⟨x, by obtain ⟨y,⟨w,h⟩,he⟩ := x.prop; exact ⟨y,⟨w.val,h⟩,he⟩⟩
  let g : residue ev →+ ZMod (p ^ 1) :=
    AddMonoidHom.mk' (fun x => x.val b i) (fun _ _ => rfl)
  rw [card_exact f g, Nat.card_eq_fintype_card (α := ZMod _), (ZMod.card _).trans (pow_one _)]
  · exact fun _ _ h => Subtype.ext (congrArg (fun x : residue ev => x.val) h)
  · intro x
    constructor
    · rcases x with ⟨_,y,⟨w,hw⟩,rfl⟩
      change ev w = post (includeVec p I) y at hw
      let a := y b i
      have e : coord ev b i w = (a : ℚ_[p]) := by
        change ev w b i = _
        rw [hw]
        rfl
      let u : (coord ev b i).ker :=
        ⟨w - (a : ℚ_[p]) • v, by simp [e,hv1]⟩
      intro (h : PadicInt.toZModPow 1 a = 0)
      refine ⟨⟨_, y - a • z, ⟨u, ?_⟩, rfl⟩, Subtype.ext ?_⟩
      · change ev (w - _) = _
        rw [map_sub, map_sub, hw, smul_lift ev hv]
      · funext b' i'
        change PadicInt.toZModPow 1 (_ - a * _) = _
        rw [map_sub, map_mul, h, zero_mul, sub_zero]
        rfl
    · rintro ⟨⟨_, y, ⟨w,hw⟩, rfl⟩, rfl⟩
      change ev w.val = post (includeVec p I) y at hw
      have e : y b i = 0 := by
        apply Subtype.ext
        change post (includeVec p I) y b i = 0
        rw [← hw]
        exact w.prop
      change PadicInt.toZModPow 1 (y b i) = 0
      simp [e]
  · intro x
    obtain ⟨a,rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow _) x
    refine ⟨⟨_, _, ⟨_, smul_lift ev hv a⟩, rfl⟩, ?_⟩
    change PadicInt.toZModPow 1 (a * z b i) = _
    rw [hu,mul_one]

theorem count_minor (hi : Injective ev) (hb : Bounded ev)
    (hp : 0 < Nat.card (residue ev)) :
    FiniteDimensional ℚ_[p] V ∧ Nat.card (residue ev) = p ^ Module.finrank ℚ_[p] V := by
  induction n : Nat.card (residue ev) using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases h : ∀ x ∈ residue ev, x = 0
    · have := trivial_of_empty ev hi hb h
      have : Subsingleton (residue ev) :=
        ⟨fun x y => Subtype.ext ((h x x.prop).trans (h y y.prop).symm)⟩
      constructor
      · infer_instance
      · simp [← n, Module.finrank_zero_of_subsingleton]
    obtain ⟨b,i,z,hz,hu⟩ := pivot ev h
    obtain ⟨hs,e⟩ := split ev b i z hz hu
    rw [e] at hp n
    have hpos := Nat.pos_of_mul_pos_left hp
    have hlt := (lt_mul_of_one_lt_left hpos (Fact.out : p.Prime).one_lt).trans_eq n
    let f := coord ev b i
    obtain ⟨_,he⟩ := ih _ hlt (ev.comp f.ker.subtype)
      (hi.comp f.ker.subtype_injective) (hb.comp ev _) hpos rfl
    have : FiniteDimensional ℚ_[p] V :=
      Module.Finite.of_exact (f := f.ker.subtype) (g := f)
        (fun x => by change _ ↔ x ∈ f.ker.subtype.range; rw [f.ker.range_subtype]; rfl) hs
    refine ⟨this, ?_⟩
    rw [← n, he, ← f.finrank_range_add_finrank_ker,
      LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
      pow_add, pow_one]
