module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Complete

/-!
# Pasting and calculus of measurable countably valued functions against events

Informally, if `f : X → R` takes the values `aᵢ` on a measurable countable partition `sᵢ`,
its integral against `E : Events X R` is the piecewise action:

```
b = ∑' i, aᵢ * E(sᵢ)
b * E(sᵢ) = aᵢ * E(sᵢ)
```

In particular we do not require the values of `f` to commute with events (but a commutation
hypothesis is needed in the product rule).

Below we actually use a slightly more general definition, only requiring that the displayed
local property holds (on a countable measurable a.e. cover) with `aᵢ` replaced by `f x` for any
`x ∈ sᵢ`. This definition fits local/AE reasoning. For countably additive events with values
in a Hausdorff ring with separately continuous multiplication, it gives exactly the expected
value on countable partitions. Existence via `HasPasting`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

namespace BSD.SharedCat.Events

variable {X Y Z : Type*} {m : MeasurableSpace X} [MeasurableSpace Y] [MeasurableSpace Z]
variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
variable (E : Events X R) {s t : Set X}

/-- Local specification of a piecewise action. -/
def HasIntegral (f : X → R) (a : R) : Prop :=
  ∀ᶠ p in E.localFilter, a * E p.s = f p.x * E p.s

def Integrable (f : X → R) : Prop :=
  ∃ a, E.HasIntegral f a

open Classical in
/-- Piecewise action, 0 if not integrable; use `HasIntegral` for specification. -/
def integral (f : X → R) : R :=
  if h : E.Integrable f then h.choose else 0

variable {E} {a b : R} {f g : X → R} {ι : Type*} [Countable ι]

theorem HasIntegral.integrable (hf : E.HasIntegral f a) : E.Integrable f := ⟨_, hf⟩

theorem Integrable.hasIntegral (hf : E.Integrable f) : E.HasIntegral f (E.integral f) := by
  rw [integral, _root_.dite_eq_left hf]
  exact hf.choose_spec

theorem hasIntegral_of_cover {s : ι → Set X}
    (hs : ∀ i, MeasurableSet (s i)) (hu : (⋃ i, s i) ∈ E.ae)
    (h : ∀ i, ∀ x ∈ s i, a * E (s i) = f x * E (s i)) :
    E.HasIntegral f a := by
  refine E.eventually_local hs hu fun i p hp => ?_
  rw [← E.mul_of_subset' hp (hs i), ← mul_assoc, h i p.x (hp p.mem), mul_assoc]

theorem hasIntegral_const (E : Events X R) (a : R) : E.HasIntegral (fun _ => a) a :=
  Eventually.of_forall fun _ => rfl

theorem HasIntegral.congr (hf : E.HasIntegral f a) (h : f =ᶠ[E.ae] g) :
    E.HasIntegral g a := by
  filter_upwards [hf, E.local_x_iff.mpr h] with p hp hfg
  rw [hp, hfg]

theorem Integrable.congr (hf : E.Integrable f) (h : f =ᶠ[E.ae] g) : E.Integrable g :=
  (hf.hasIntegral.congr h).integrable

theorem HasIntegral.map (hf : E.HasIntegral f a) (φ : R →+* S) :
    (E.map φ).HasIntegral (φ ∘ f) (φ a) := by
  filter_upwards [show ∀ᶠ p in (E.map φ).localFilter, a * E p.s = f p.x * E p.s from
    E.local_map_le φ hf] with p hp
  simp only [map_apply, Function.comp_apply, ← map_mul, hp]

theorem HasIntegral.comp_push {u : X → Y} {hu : Measurable u} {f : Y → R}
    (hf : (E.push u hu).HasIntegral f a) :
    E.HasIntegral (f ∘ u) a := by
  filter_upwards [E.local_push hf] with p hp
  obtain ⟨q, hq, he, hm⟩ := hp
  rw [he, E.push_apply _ _ q.meas] at hq
  rw [Function.comp_apply,
    ← E.mul_of_subset' (show p.s ⊆ u ⁻¹' q.s from hm) (hu q.meas), ← mul_assoc, hq, mul_assoc]

theorem HasIntegral.add (hf : E.HasIntegral f a) (hg : E.HasIntegral g b) :
    E.HasIntegral (fun x => f x + g x) (a + b) := by
  filter_upwards [hf, hg] with p hp hq
  rw [add_mul, hp, hq, add_mul]

theorem HasIntegral.neg (hf : E.HasIntegral f a) :
    E.HasIntegral (fun x => - f x) (-a) := by
  filter_upwards [hf] with p hp
  rw [neg_mul, hp, neg_mul]

theorem HasIntegral.sub (hf : E.HasIntegral f a) (hg : E.HasIntegral g b) :
    E.HasIntegral (fun x => f x - g x) (a - b) := by
  filter_upwards [hf, hg] with p hp hq
  rw [sub_mul, hp, hq, sub_mul]

theorem HasIntegral.const_mul (hf : E.HasIntegral f b) (a : R) :
    E.HasIntegral (fun x => a * f x) (a * b) := by
  filter_upwards [hf] with p hp
  rw [mul_assoc, hp, mul_assoc]

/-- Product rule if the right integral carries local pieces into themselves. -/
theorem HasIntegral.mul_of_local (hf : E.HasIntegral f a) (hg : E.HasIntegral g b)
    (hc : ∀ᶠ p in E.localFilter, E p.s * (b * E p.s) = b * E p.s) :
    E.HasIntegral (fun x => f x * g x) (a * b) := by
  filter_upwards [hf, hg, hc] with p hp hq h
  rw [mul_assoc, ← h, ← mul_assoc, hp, mul_assoc, h, hq, mul_assoc]

theorem HasIntegral.mul (hf : E.HasIntegral f a) (hg : E.HasIntegral g b)
    (hc : E.CommutesWith b) :
    E.HasIntegral (fun x => f x * g x) (a * b) :=
  hf.mul_of_local hg (Eventually.of_forall fun p => by
    rw [← mul_assoc, (hc p.s).eq, mul_assoc, E.mul_self])

theorem HasIntegral.mul_of_ae (hf : E.HasIntegral f a) (hg : E.HasIntegral g b)
    (hc : ∀ᶠ x in E.ae, E.CommutesWith (g x)) :
    E.HasIntegral (fun x => f x * g x) (a * b) := by
  apply hf.mul_of_local hg
  filter_upwards [hg, E.local_x_iff.mpr hc] with p hp h
  rw [hp, ← mul_assoc, (h p.s).eq, mul_assoc, E.mul_self]

theorem HasIntegral.indicator (hf : E.HasIntegral f a) (hs : MeasurableSet s) :
    E.HasIntegral (s.indicator f) (a * E s) := by
  filter_upwards [hf, E.local_decides hs] with p hp h
  rw [mul_assoc]
  rcases h with h|h
  · rw [E.mul_of_subset' h hs, hp, indicator_of_mem (h p.mem)]
  · rw [E.mul_of_disjoint (disjoint_compl_right.mono_right h),
      indicator_of_notMem (h p.mem), zero_mul, mul_zero]

section Uniqueness

variable [TopologicalSpace R] [T2Space R] [SeparatelyContinuousMul R]

theorem HasIntegral.unique (hf : E.HasIntegral f a) (hg : E.HasIntegral f b)
    (hE : E.IsCountablyAdditive) : a = b := by
  apply hE.eq_of_local
  filter_upwards [hf, hg] with p hp hq
  rw [hp, hq]

theorem HasIntegral.integral_eq (hf : E.HasIntegral f a) (hE : E.IsCountablyAdditive) :
    E.integral f = a :=
  hf.integrable.hasIntegral.unique hf hE

/-- Value on any measurable piece where the function is a.e. constant. -/
theorem HasIntegral.mul_apply (hf : E.HasIntegral f a) (hE : E.IsCountablyAdditive)
    (hs : MeasurableSet s) (h : ∀ᶠ x in E.ae, x ∈ s → f x = b) :
    a * E s = b * E s := by
  apply hE.mul_eq_of_local hs
  filter_upwards [hf, E.local_x_iff.mpr h] with p hp hq
  intro hi
  rw [hp, hq (hi p.mem)]

theorem HasIntegral.commute (hf : E.HasIntegral f a) (hE : E.IsCountablyAdditive)
    (hb : E.CommutesWith b) (h : ∀ᶠ x in E.ae, Commute (f x) b) :
    Commute a b :=
  (hf.mul (E.hasIntegral_const b) hb).unique ((hf.const_mul b).congr (h.mono fun _ hc =>
    hc.symm.eq)) hE

theorem HasIntegral.commutesWith (hf : E.HasIntegral f a) (hE : E.IsCountablyAdditive)
    (hc : ∀ᶠ x in E.ae, E.CommutesWith (f x)) :
    E.CommutesWith a :=
  fun s => (hf.commute hE (E.commutesWith_apply s) (hc.mono fun _ h => (h s).symm)).symm

theorem IsCountablyAdditive.integral_congr (hE : E.IsCountablyAdditive) (h : f =ᶠ[E.ae] g) :
    E.integral f = E.integral g := by
  by_cases hf : E.Integrable f
  · exact ((hf.hasIntegral.congr h).integral_eq hE).symm
  · have hg : ¬ E.Integrable g := fun hg => hf (hg.congr h.symm)
    rw [integral, integral, _root_.dite_eq_right hf, _root_.dite_eq_right hg]

end Uniqueness

section Existence

theorem HasIntegral.local_agree (hf : E.HasIntegral f a) :
    ∀ᶠ p in E.localFilter, ∀ y ∈ p.s, f p.x * E p.s = f y * E p.s := by
  filter_upwards [E.local_refine hf] with p hp
  intro y hy
  exact (hp p Subset.rfl).symm.trans (hp ⟨p.s, y, p.meas, hy⟩ Subset.rfl)

variable [TopologicalSpace R] [HasPasting R]

private theorem integrable_nat {F : Events ℕ R} (hF : F.IsCountablyAdditive) (g : ℕ → R) :
    F.Integrable g := by
  obtain ⟨b, hb⟩ := HasPasting.exists_paste F hF g
  have hu : (⋃ i : ℕ, ({i} : Set ℕ)) = Set.univ := by ext; simp
  exact ⟨b, hasIntegral_of_cover measurableSet_singleton (hu.symm ▸ univ_mem)
    (fun i x h => by rw [mem_singleton_iff.mp h, hb])⟩

theorem IsCountablyAdditive.integrable_iff (hE : E.IsCountablyAdditive) :
    E.Integrable f ↔ ∀ᶠ p in E.localFilter, ∀ y ∈ p.s, f p.x * E p.s = f y * E p.s := by
  classical
  refine ⟨fun h => h.hasIntegral.local_agree, ?_⟩
  -- choose patches s, code g, representatives a. Eventually code agrees across p.s
  -- and p.s subset patch g.
  rintro ⟨s, hs, hu, hp⟩

  have ex : ∀ x, ∃ i, x ∈ s i ∪ (⋃ n, s n)ᶜ := by
    intro x
    by_cases hx : x ∈ ⋃ n, s n
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨i, .inl hi⟩
    · exact ⟨0, .inr hx⟩
  let g := fun x => Nat.find (ex x)
  have hg : Measurable g := measurable_find ex (fun i => (hs i).union (.compl (.iUnion hs)))
  let t := fun i => s i ∩ g ⁻¹' {i}
  have hv : (⋃ i, t i) ∈ E.ae := mem_of_superset hu (by
    intro x hx
    have hx' : x ∈ s (g x) := (Nat.find_spec (ex x)).resolve_right (fun h => h hx)
    exact mem_iUnion.mpr ⟨g x, hx', rfl⟩)
  let a := fun i => if h : (s i).Nonempty then f h.choose else 0
  obtain ⟨b, hb⟩ := integrable_nat (hE.push _ hg) a
  use b
  have ht : ∀ i, MeasurableSet (t i) := fun i => (hs i).inter (hg (.singleton i))
  filter_upwards [hb.comp_push, E.local_cover ht hv] with p hq hp'
  obtain ⟨i, hi⟩ := hp'

  have he : g p.x = i := (hi p.mem).2
  have hn : (s i).Nonempty := ⟨p.x, (hi p.mem).1⟩
  have ha : a i * E (s i) = f p.x * E (s i) := by
    rw [show a i = f hn.choose from _root_.dite_eq_left hn]
    exact hp i ⟨_, _, hs i, hn.choose_spec⟩ Subset.rfl _ (hi p.mem).1
  rw [hq, Function.comp_apply, he, ← E.mul_of_subset' (hi.trans inter_subset_left) (hs i),
    ← mul_assoc, ha, mul_assoc]

theorem IsCountablyAdditive.integrable_of_cover (hE : E.IsCountablyAdditive)
    {s : ι → Set X} (hs : ∀ i, MeasurableSet (s i)) (hu : (⋃ i, s i) ∈ E.ae)
    (h : ∀ i, ∀ x ∈ s i, ∀ y ∈ s i, f x = f y) :
    E.Integrable f := by
  rw [hE.integrable_iff]
  refine E.eventually_local hs hu fun i p hp y hy => ?_
  rw [h i _ (hp p.mem) _ (hp hy)]

theorem IsCountablyAdditive.integrable_of_countable (hE : E.IsCountablyAdditive)
    (hc : (range f).Countable) (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) :
    E.Integrable f := by
  have : Countable (range f) := hc
  apply hE.integrable_of_cover (fun a : range f => hf a)
  · apply mem_of_superset univ_mem
    exact fun x _ => mem_iUnion.mpr ⟨⟨_, mem_range_self x⟩, rfl⟩
  · exact fun _ _ hx _ hy => Eq.trans hx (Eq.symm hy)

theorem IsCountablyAdditive.integrable_glue [T2Space R] (hE : E.IsCountablyAdditive)
    {s : ι → Set X} (hs : ∀ i, MeasurableSet (s i)) (hu : (⋃ i, s i) ∈ E.ae)
    {g : ι → X → R} (hg : ∀ i, E.Integrable (g i))
    (h : ∀ i, ∀ᶠ x in E.ae, x ∈ s i → f x = g i x) :
    E.Integrable f := by
  rw [hE.integrable_iff]
  apply hE.local_glue hs hu
  intro i
  filter_upwards [(hE.integrable_iff.mp (hg i)), E.local_of_ae (h i)] with p hp he
  intro hsub y hy
  rw [he _ p.mem (hsub p.mem), he _ hy (hsub hy)]
  exact hp y hy

end Existence

namespace IsCountablyAdditive

variable [TopologicalSpace R] [T2Space R] [SeparatelyContinuousMul R]

theorem integral_const (hE : E.IsCountablyAdditive) (a : R) :
    E.integral (fun _ => a) = a :=
  (E.hasIntegral_const _).integral_eq hE

theorem integral_add (hE : E.IsCountablyAdditive)
    (hf : E.Integrable f) (hg : E.Integrable g) :
    E.integral (fun x => f x + g x) = E.integral f + E.integral g :=
  (hf.hasIntegral.add hg.hasIntegral).integral_eq hE

theorem integral_neg (hE : E.IsCountablyAdditive) (hf : E.Integrable f) :
    E.integral (fun x => - f x) = - E.integral f :=
  hf.hasIntegral.neg.integral_eq hE

theorem integral_mul (hE : E.IsCountablyAdditive)
    (hf : E.Integrable f) (hg : E.Integrable g)
    (hc : ∀ᶠ x in E.ae, E.CommutesWith (g x)) :
    E.integral (fun x => f x * g x) = E.integral f * E.integral g :=
  (hf.hasIntegral.mul_of_ae hg.hasIntegral hc).integral_eq hE

theorem integral_indicator (hE : E.IsCountablyAdditive) (hf : E.Integrable f)
    (hs : MeasurableSet s) :
    E.integral (s.indicator f) = E.integral f * E s :=
  (hf.hasIntegral.indicator hs).integral_eq hE

theorem integral_push (hE : E.IsCountablyAdditive)
    {u : X → Y} {hu : Measurable u} {f : Y → R} (hf : (E.push u hu).Integrable f) :
    E.integral (f ∘ u) = (E.push u hu).integral f :=
  hf.hasIntegral.comp_push.integral_eq hE

open scoped Function in
/-- Series formula on a measurable countable partition. -/
theorem hasSum_integral [HasPasting R] (hE : E.IsCountablyAdditive)
    {s : ι → Set X} (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (hu : (⋃ i, s i) = Set.univ)
    {a : ι → R} (h : ∀ i, ∀ x ∈ s i, f x = a i) :
    HasSum (fun i => a i * E (s i)) (E.integral f) := by
  have hf : E.Integrable f := hE.integrable_of_cover hs (hu.symm ▸ univ_mem)
    (fun i _ hx _ hy => (h i _ hx).trans (h i _ hy).symm)
  exact hE.hasSum_of_paste hs hd hu fun i => hf.hasIntegral.mul_apply hE (hs _) (.of_forall (h i))

/-- Integrate a family of ring homomorphisms pointwise. This conveniently packages an action
obtained by measurable countably valued functional calculus. -/
def integralRingHom (hE : E.IsCountablyAdditive) (φ : X → S →+* R)
    (hi : ∀ c, E.Integrable (fun x => φ x c))
    (hc : ∀ c, ∀ᶠ x in E.ae, E.CommutesWith (φ x c)) :
    S →+* R where
  toFun c := E.integral (fun x => φ x c)
  map_zero' := by simp only [map_zero, hE.integral_const]
  map_one' := by simp only [map_one, hE.integral_const]
  map_add' c d := by simp only [map_add]; exact hE.integral_add (hi c) (hi d)
  map_mul' c d := by simp only [map_mul]; exact hE.integral_mul (hi c) (hi d) (hc d)

theorem integralRingHom_apply (hE : E.IsCountablyAdditive) (φ : X → S →+* R) (hi hc) (c : S) :
    hE.integralRingHom φ hi hc c = E.integral (fun x => φ x c) := rfl

end IsCountablyAdditive

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
