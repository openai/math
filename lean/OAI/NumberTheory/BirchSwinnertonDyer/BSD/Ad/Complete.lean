module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.CCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Limit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Prod

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad

open _root_.Filter Filter Topology Set CAT

/-- Metric extension by continuity (data as a relation). -/
theorem extend_relation {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (R : X → Y → Prop) (hd : Dense {x | ∃ y, R x y})
    {C : NNReal} (h : ∀ {x y x' y'}, R x y → R x' y' → dist y y' ≤ C * dist x x') :
    ∃ f, LipschitzWith C f ∧ ∀ {x y}, R x y → f x = y := by
  let g : {x | ∃ y, R x y} → Y := fun x => x.prop.choose
  have spec (x : {x | ∃ y, R x y}) : R x (g x) := x.prop.choose_spec
  have lip : LipschitzWith C g :=
    LipschitzWith.of_dist_le_mul fun x y => h (spec x) (spec y)
  refine ⟨hd.extend g, hd.lipschitzWith_extend lip, ?_⟩
  intro x y he
  let z : {x | ∃ y, R x y} := ⟨x, y, he⟩
  refine (hd.extend_eq lip.continuous z).trans ?_
  simpa [z] using h (spec z) he

/-- Extension for nonexpanding data. -/
theorem extend_relation_one {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (R : X → Y → Prop) (hd : Dense {x | ∃ y, R x y})
    (h : ∀ {x y x' y'}, R x y → R x' y' → dist y y' ≤ dist x x') :
    ∃ f, LipschitzWith 1 f ∧ ∀ {x y}, R x y → f x = y := by
  apply extend_relation R hd
  intros
  simp only [NNReal.coe_one, one_mul]
  exact h ‹_› ‹_›

namespace W

universe u

variable {ι : Type} [Preorder ι] [IsDirectedOrder ι]
  {X : ι → Type u} [∀ i, MetricSpace (X i)] [∀ i, CAT0 (X i)]
  [∀ i, CompleteSpace (X i)] [∀ i, WSpace (X i)]
  (f : ∀ i j, X i → X j)

/-- Isometric direct limit of W spaces. -/
structure DirectLimit where
  carrier : Type u
  [metric : MetricSpace carrier]
  [complete : CompleteSpace carrier]
  [cat : CAT0 carrier]
  [ws : WSpace carrier]
  incl (i : ι) : X i → carrier
  iso (i : ι) : Isometry (incl i)
  pres (i : ι) : Preserves (incl i)
  comm {i j} : i ≤ j → ∀ x, incl j (f i j x) = incl i x
  dense : Dense {x | ∃ i, x ∈ range (incl i)}

attribute [instance] DirectLimit.metric DirectLimit.complete DirectLimit.cat DirectLimit.ws

variable {f}

lemma DirectLimit.lift {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (L : DirectLimit f) (a : ι)
    (g : ∀ i, X i → Y)
    (hl : ∀ i, a ≤ i → LipschitzWith 1 (g i))
    (h : ∀ {i j}, a ≤ i → i ≤ j → ∀ x, g j (f i j x) = g i x) :
    ∃ p : L.carrier → Y, LipschitzWith 1 p ∧ ∀ i, a ≤ i → ∀ x, p (L.incl i x) = g i x := by
  let R (x : L.carrier) (y : Y) := ∃ i, a ≤ i ∧ ∃ z, L.incl i z = x ∧ g i z = y
  have hd : Dense {x | ∃ y, R x y} := by
    apply L.dense.mono
    rintro _ ⟨i, x, rfl⟩
    obtain ⟨j,hj,hij⟩ := exists_ge_ge a i
    exact ⟨_,j,hj,_,L.comm hij x,rfl⟩
  obtain ⟨p,hp,he⟩ := extend_relation_one R hd (by
    rintro _ _ _ _ ⟨i,hi,x,rfl,rfl⟩ ⟨j,hj,y,rfl,rfl⟩
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    rw [← h hi hik, ← h hj hjk, ← L.comm hik, ← L.comm hjk, (L.iso k).dist_eq]
    simpa using (hl _ (hi.trans hik)).dist_le_mul (f i k x) (f j k y))
  exact ⟨p,hp,fun _ hi x => he ⟨_,hi,x,rfl,rfl⟩⟩

/-- Stable range for a directed system of W isometries. -/
private theorem package {Y : Type u} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y]
    [WSpace Y] [Nonempty ι] (p : ∀ i, X i → Y) (hp : ∀ i, Isometry (p i))
    (hw : ∀ i, Preserves (p i))
    (hc : ∀ {i j}, i ≤ j → ∀ x, p j (f i j x) = p i x) :
    Nonempty (DirectLimit f) := by
  let s := {y | ∃ i, y ∈ range (p i)}
  have hm : MixClosed s := by
    constructor
    rintro t ht _ _ ⟨i,x,rfl⟩ ⟨j,y,rfl⟩
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    rw [← hc hik, ← hc hjk]
    refine ⟨k, mix t (f i k x) (f j k y), IsMix.eq_mix ?_ ht⟩
    simpa only [IsMix, (hp k).dist_eq] using isMix_mix ht (f i k x) (f j k y)
  let t := closure s
  have ht : Stable t := by
    apply Stable.closure_of_solve hm
    intro _ _ _ _ _ _ _ _ _ H x hx z
    choose i y hy using hx
    obtain ⟨k,hk⟩ := Finite.exists_le i
    let q a := f _ k (y a)
    apply subset_closure
    exact ⟨k, solve H q z, (hw k).map_solve H q z |>.trans
      (congrArg (fun u => solve H u z) (funext fun a => (hc (hk a) _).trans (hy a)))⟩
  have : MixClosed t := ht.mix
  have : CompleteSpace t := ht.closed.completeSpace_coe
  let q i x : t := ⟨p i x, subset_closure ⟨i, x, rfl⟩⟩
  have hq i : Isometry (q i) := hp i
  refine ⟨{ carrier := t, incl := q, iso := hq, pres := ?_, comm := ?_, dense := ?_ }⟩
  · intro i
    apply Preserves.of_solve (hq i).continuous
    intro _ _ _ _ _ _ _ _ _ H x z
    apply Subtype.ext
    rw [solve_subtype]
    exact (hw i).map_solve H x z
  · intro i j hij x
    exact Subtype.ext (hc hij x)
  · intro x
    rw [closure_subtype]
    refine closure_mono ?_ x.prop
    rintro _ ⟨i,a,rfl⟩
    exact ⟨q i a, ⟨i,a,rfl⟩, rfl⟩

variable (f)

/-- Exists a complete W realization with dense union of a directed
system of isometric W embeddings (regularity constants uniform). -/
lemma exists_direct_limit [Uniform X]
    (h : ∀ {i j}, i ≤ j → Isometry (f i j))
    (hw : ∀ {i j}, i ≤ j → Preserves (f i j))
    (hc : ∀ {i j k}, i ≤ j → j ≤ k → ∀ x, f j k (f i j x) = f i k x)
    (a : ι) (x₀ : X a) :
    Nonempty (DirectLimit f) := by
  have : Nonempty ι := ⟨a⟩
  let l := Ultrafilter.of (atTop (α := ι))
  have evt i : ∀ᶠ j in (l : Filter ι), i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  let o i := f a i x₀
  let p i (x : X i) : UL l o := .mk _ _ fun j => f i j x
  have rep i x : (p i x).Rep (fun j => f i j x) := by
    apply UL.Bd.rep
    obtain ⟨k,hak,hik⟩ := exists_ge_ge a i
    refine ⟨dist (f i k x) (o k), ?_⟩
    filter_upwards [evt k] with j hj
    dsimp only [o]
    rw [← hc hik hj, ← hc hak hj, (h hj).dist_eq]
  have iso i : Isometry (p i) := by
    apply Isometry.of_dist_eq
    intro x y
    apply tendsto_nhds_unique ((rep i x).dist_lim (rep i y))
    apply tendsto_const_nhds.congr'
    filter_upwards [evt i] with j hj using ((h hj).dist_eq x y).symm
  apply package p iso
  · intro i
    apply Preserves.of_solve (iso i).continuous
    intro _ _ _ _ _ _ _ _ _ H x z
    refine UL.Rep.unique ?_ (ul_solve H (y := fun j => f i j ∘ x) (fun _ => rep _ _) z)
    refine (rep i _).congr ?_
    filter_upwards [evt i] with j hj using (hw hj).map_solve H x z
  · intro i j hij x
    refine UL.Rep.unique ((rep j _).congr ?_) (rep i x)
    filter_upwards [evt j] with k hk using hc hij hk x

end W
end BSD.Ad

namespace BSD.Ad.W

open _root_.Filter Filter Topology CAT

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]
variable {A : Type*} [MetricSpace A] [CAT0 A] [CompleteSpace A] [WSpace A]

lemma Preserves₂.unary {f : X → Y → Z} (h : Preserves₂ f)
    {p : A → X} {q : A → Y} (hp : Preserves p) (hq : Preserves q) :
    Preserves (fun x => f (p x) (q x)) :=
  ⟨h.continuous.comp (hp.continuous.prodMk hq.continuous),
    fun hd => h.disk (hp.disk hd) (hq.disk hd)⟩

lemma Preserves.comp₂ {f : X → Y → Z} {p : Z → A}
    (hp : Preserves p) (h : Preserves₂ f) :
    Preserves₂ (fun x y => p (f x y)) :=
  ⟨hp.continuous.comp h.continuous, fun hx hy => hp.disk (h.disk hx hy)⟩

lemma Preserves₂.pre {f : X → Y → Z} (h : Preserves₂ f)
    {B : Type*} [MetricSpace B] [CAT0 B] [CompleteSpace B] [WSpace B]
    {p : A → X} {q : B → Y} (hp : Preserves p) (hq : Preserves q) :
    Preserves₂ (fun x y => f (p x) (q y)) :=
  ⟨h.continuous.comp ((hp.continuous.comp continuous_fst).prodMk
    (hq.continuous.comp continuous_snd)), fun hx hy => h.disk (hp.disk hx) (hq.disk hy)⟩

lemma Preserves₂.of_emb {f : X → Y → Z} {p : Z → A}
    (hp : Preserves p) (hi : Isometry p) (h : Preserves₂ (fun x y => p (f x y))) :
    Preserves₂ f := by
  apply of_solve (hi.isEmbedding.continuous_iff.mpr h.continuous)
  intros
  apply hi.injective
  rw [hp.map_solve]
  exact h.map_solve ..

lemma Preserves.of_emb {f : X → Y} {p : Y → Z}
    (hp : Preserves p) (hi : Isometry p) (h : Preserves (p ∘ f)) :
    Preserves f := by
  apply of_solve (hi.isEmbedding.continuous_iff.mpr h.continuous)
  intros
  apply hi.injective
  rw [hp.map_solve]
  exact h.map_solve ..

lemma Preserves.of_limit {f : X → Y} (hc : Continuous f)
    {ι : Type*} {l : Filter ι} [l.NeBot] (g : ι → X → Y)
    (hp : ∀ᶠ i in l, Preserves (g i))
    (h : ∀ x, Tendsto (fun i => g i x) l (𝓝 (f x))) :
    Preserves f := by
  apply of_solve hc
  intro _ _ _ _ _ _ _ _ _ H x z
  refine tendsto_nhds_unique (h _) ((solve_tendsto H (x := fun i => g i ∘ x)
    (fun _ => h _) z).congr' ?_)
  filter_upwards [hp] with i hi using (hi.map_solve ..).symm

end BSD.Ad.W

namespace BSD.Ad

open Set

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem extend_isometry [CompleteSpace Y] (R : X → Y → Prop)
    (hd : Dense {x | ∃ y, R x y})
    (h : ∀ {x y x' y'}, R x y → R x' y' → dist y y' = dist x x') :
    ∃ f, Isometry f ∧ ∀ {x y}, R x y → f x = y := by
  obtain ⟨f,hf,he⟩ := extend_relation_one R hd (fun g g' => (h g g').le)
  refine ⟨f, Isometry.of_dist_eq ?_, he⟩
  intro x y
  induction x using Dense.induction hd with
  | isClosed => exact isClosed_eq (hf.continuous.dist continuous_const) (continuous_id'.dist continuous_const)
  | mem x hx =>
    induction y using Dense.induction hd with
    | isClosed => exact isClosed_eq (continuous_const.dist hf.continuous) (continuous_const.dist continuous_id')
    | mem y hy =>
      obtain ⟨_,hx⟩ := hx
      obtain ⟨_,hy⟩ := hy
      rw [he hx, he hy]
      exact h hx hy

open WithLp CAT

theorem extend_tensor [CompleteSpace Z] (R : X → Y → Z → Prop)
    (hd : Dense {p : X × Y | ∃ z, R p.1 p.2 z})
    (h : ∀ {x y z x' y' z'}, R x y z → R x' y' z' →
      dist z z'^2 = dist x x'^2 + dist y y'^2) :
    ∃ f, IsTensor f ∧ ∀ {x y z}, R x y z → f x y = z := by
  have hr : DenseRange (toLp 2 : X × Y → _) :=
    Function.Surjective.denseRange (fun p => ⟨p.ofLp,by simp⟩)
  obtain ⟨f,hf,he⟩ := extend_isometry
    (fun p : WithLp 2 (X × Y) => R p.fst p.snd) (by
      apply (hr.dense_image (by fun_prop) hd).mono
      rintro _ ⟨p,hp,rfl⟩
      exact hp) (by
        intro x y x' y' g g'
        apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
        rw [prod_dist_sq]
        exact h g g')
  refine ⟨fun x y => f (toLp 2 (x,y)), ⟨?_⟩, fun _ => he ‹_›⟩
  intros
  rw [hf.dist_eq, prod_dist_sq]
  rfl

end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
