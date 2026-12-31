module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Carpet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
public import Mathlib.Topology.Instances.ENNReal.Lemmas
/-!
# A PP carpet from costed substitutions

Good tuple sets are compact additive subgroups of finite length.
-/

@[expose] public section
noncomputable section
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

variable (E : Point) {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
variable [Module E.R X] [Module E.R Y]

def mass (s : Set X) := E.h s {0}
def price (s : Set X) := (mass E s).toReal

lemma mass_mono : Monotone (mass E (X := X)) := fun _ _ h => E.h_mono h le_rfl

lemma mass_module (s : Submodule E.R X) : mass E (s : Set X) = E.length s :=
  (E.length_submodule _).symm

structure Light (s : Set X) : Prop where
  zero : 0 ∈ s
  sub {x y} : x ∈ s → y ∈ s → x - y ∈ s
  compact : E.Compact s
  fin : mass E s ≠ ⊤

namespace Light
variable {E} {s t : Set X}

def module (h : Light E s) : Submodule E.R X :=
  h.compact.stable.submodule h.zero (fun _ hx _ hy => h.sub hx hy)

lemma ofReal (h : Light E s) : ENNReal.ofReal (price E s) = mass E s :=
  ENNReal.ofReal_toReal h.fin

lemma strict (hs : Light E s) (ht : Light E t) (hx : E.Stone X) (h : s ⊂ t) :
    price E s < price E t := by
  by_contra! hh
  replace hh := ENNReal.ofReal_le_ofReal hh
  rw [hs.ofReal, ht.ofReal] at hh
  have : hs.module = ht.module := hx.eq_of_length_le hs.compact
    (by rw [← mass_module]; exact hs.fin) h.1 (by rw [←mass_module, ←mass_module]; exact hh)
  exact h.2 this.ge

lemma image (hs : Light E s) (f : X →ₗ[E.R] Y) :
    Light E (f '' s) := by
  let u := hs.module.map f
  exact ⟨u.zero_mem, u.sub_mem, hs.compact.image (E.equivar_linearMap f), ne_top_of_le_ne_top hs.fin (by
    change mass E (u : Set Y) ≤ mass E (hs.module : Set X)
    rw [mass_module, mass_module]
    exact E.length_map_le _ _)⟩

lemma exact_image (hs : Light E s) (hx : E.Stone X) (hy : E.Stone Y)
    (f : X →ₗ[E.R] Y) :
    Light E (f '' s) ∧ Light E (s ∩ f.ker) ∧
      price E (f '' s) + price E (s ∩ f.ker) = price E s := by
  let u := hs.module ⊓ f.ker
  have hu : Light E (s ∩ f.ker) :=
    ⟨u.zero_mem, u.sub_mem, hx.inter hs.compact (hx.ker hy f),
      ne_top_of_le_ne_top hs.fin (mass_mono E Set.inter_subset_left)⟩
  refine ⟨hs.image f, hu, ?_⟩
  unfold price
  rw [←ENNReal.toReal_add (hs.image f).fin hu.fin]
  exact congrArg _ (by
    simpa only [←mass_module] using! E.length_map_add_length hs.module f)

end Light

lemma mass_image (f : X → Y) (hf : E.Equivar f) (hz : f 0 = 0)
    (hi : Function.Injective f) (s : Set X) :
    mass E (f '' s) = mass E s := by
  unfold mass
  rw [←hf.h_preimage, ←hz, show f ⁻¹' {f 0} = {0} from Set.ext fun _ => hi.eq_iff]

lemma light_zero : Light E ({0} : Set X) :=
  ⟨rfl, by simp, E.compact_zero, by rw [mass, E.compact_zero.stable.h_self]; simp⟩

variable {E}

lemma Light.bundle {A : Type} [Fintype A] {T : A → Type} [∀ i, Finite (T i)]
    {s : (i : A) → Set (T i → X)} (hs : ∀ i, Light E (s i)) (hx : E.Stone X) :
    Light E (bundleSet s) ∧ price E (bundleSet s) = ∑ i, price E (s i) := by
  let Y := (i : A) → (hs i).module
  let f : Y → (Σ i, T i) → X := fun y z => y z.1 |>.val z.2
  have hf : E.Equivar f := fun _ _ => rfl
  have hi : Function.Injective f := fun _ _ h =>
    funext fun i => Subtype.ext (funext fun t => congrFun h ⟨i, t⟩)
  have hy : E.Stone Y := Point.Stone.pi fun i =>
    (Point.Stone.pi (fun _ => hx)).submodule (hs i).compact
  have em : f '' Set.univ = bundleSet s := by
    ext z
    constructor
    · rintro ⟨y, -, rfl⟩ i; exact (y i).property
    · exact fun h => ⟨fun i => ⟨_, h i⟩, trivial, rfl⟩
  have eq : mass E (bundleSet s) = ∑ i, mass E (s i) := by
    rw [←em, mass_image E f hf rfl hi]
    change E.length Y = _
    simpa only [←mass_module] using! E.length_pi (fun i => (hs i).module)
  refine ⟨⟨fun i => (hs i).zero, fun h g i => (hs i).sub (h i) (g i),
    em ▸ hy.compact.image hf, ?_⟩, ?_⟩
  · rw [eq]
    exact ENNReal.sum_ne_top.mpr fun _ _ => (hs _).fin
  · unfold price
    rw [eq, ENNReal.toReal_sum (fun _ _ => (hs _).fin)]

variable {K : Type} [CommRing K] [Module K X]

/-- Compatibility for the carpet construction. -/
structure Soft (E : Point) (K X : Type) [CommRing K] [AddCommGroup X] [Module E.R X]
    [Module K X] : Prop where
  stone : E.Stone X
  smul (k : K) (m : E.M) (x : X) : m • (k • x) = k • (m • x)

namespace Soft
variable (h : Soft E K X)

def felt (h : Soft E K X) : Carpet K X where
  Good := Light E
  rank := price E
  zero_mem hs := hs.zero
  sub_mem hs := hs.sub
  strict hs ht := hs.strict ht (Point.Stone.pi fun _ => h.stone)
  good_zero := light_zero _
  bundle := by
    intro A _ T _ s hs
    let := Fintype.ofFinite A
    exact (Light.bundle hs h.stone).1
  bundle_rank hs := (Light.bundle hs h.stone).2
  exact_write := by
    intro I J _ _ s p hs
    let f : (I → X) →+ (J → X) :=
      { toFun := p.write, map_zero' := p.write_zero, map_add' := p.write_add }
    have hf : E.Equivar f := by
      intro m x
      let g : X →ₗ[K] X :=
        { toFun := (m • ·), map_add' := smul_add m, map_smul' := fun k => h.smul k m }
      exact funext (p.natural g x)
    exact hs.exact_image (Point.Stone.pi fun _ => h.stone) (Point.Stone.pi fun _ => h.stone)
      hf.linear

lemma size (A : AddSubgroup X) : h.felt.size A = price E (A : Set X) := by
  change price E _ = _
  unfold price
  have e : (fun x : Unit → X => x ()) '' solo (A : Set X) = A := by
    exact Set.ext fun _ => ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
      fun hx => ⟨fun _ => _, hx, rfl⟩⟩
  nth_rw 2 [←e]
  rw [mass_image E _ (fun _ _ => rfl) rfl (fun _ _ eq => funext fun _ => eq)]

lemma nice {A : AddSubgroup X} : h.felt.Nice A ↔ Light E (A : Set X) := by
  constructor
  · intro ha
    let f : (Unit → X) →ₗ[E.R] X :=
      { toFun := (· ()), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have e : f '' solo (A : Set X) = A :=
      Set.ext fun _ => ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hx => ⟨fun _ => _, hx, rfl⟩⟩
    rw [←e]
    exact Light.image ha f
  · intro ha
    let f : X →ₗ[E.R] (Unit → X) :=
      { toFun := fun x _ => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have e : f '' (A : Set X) = solo (A : Set X) :=
      Set.ext fun x => ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hx => ⟨x (), hx, rfl⟩⟩
    change Light E _
    exact e ▸ ha.image f

open Filter Topology

lemma nice_iInf {I : Type} [SemilatticeSup I] [OrderBot I] {A : I → AddSubgroup X}
    (ha : ∀ i, h.felt.Nice (A i)) (hm : Antitone A) :
    h.felt.Nice (⨅ i, A i) ∧
    Tendsto (fun i => h.felt.size (A i)) atTop (𝓝 (h.felt.size (⨅ i, A i))) := by
  simp_rw [h.nice, h.size] at *
  have hi : Light E ((⨅ i, A i : AddSubgroup X) : Set X) := by
    refine ⟨AddSubgroup.zero_mem _, AddSubgroup.sub_mem _, ?_,
      ne_top_of_le_ne_top (ha ⊥).fin (mass_mono E (show (⨅ i, A i) ≤ A ⊥ from iInf_le _ _))⟩
    rw [AddSubgroup.coe_iInf]
    exact h.stone.iInter fun i => (ha i).compact
  refine ⟨hi, (ENNReal.tendsto_toReal hi.fin).comp ?_⟩
  have hlen := h.stone.length_iInf (fun i => (ha i).module)
    (fun _ _ => ⟨_, hm le_sup_left, hm le_sup_right⟩)
    (fun i => (ha i).compact)
    (B := (ha ⊥).module) (fun _ => hm bot_le)
    (by rw [←mass_module]; exact (ha ⊥).fin)
  simp_rw [←mass_module] at hlen
  have e : ((⨅ i, A i : AddSubgroup X) : Set X) =
      ((⨅ i, (ha i).module : Submodule E.R X) : Set X) := by
    rw [AddSubgroup.coe_iInf, Submodule.coe_iInf]
    rfl
  rw [e, hlen]
  exact tendsto_atTop_iInf fun _ _ hp => mass_mono E (hm hp)

end Soft

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
