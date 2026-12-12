import OAI.Geometry.Manifold.Collars.CornerSplitting
import OAI.Geometry.Manifold.Gluing.FlatRounding

/-!
A collar coordinate records depth and how to vary depth. These data describe the collar obtained by
rounding a pair of intersecting faces.
-/

namespace OAI.Geometry.Manifold.Collars.Rounding

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

variable {l : ℕ}

abbrev shortenCollar (M : Region l) (e : CollarRescaling) : Region l :=
  ⟨_, { M.overBoundary with manifold := M.manifold.rescale e }⟩

def collarChange (M : Region l) (e : CollarRescaling) :
    CollaredEquiv M.overBoundary (shortenCollar M e).overBoundary :=
  ⟨_, _, CollaredManifold.preservesGerm_rescale e⟩

variable (p : CollarRescaling)

lemma collarReparam_abs (t) :
    |(p.band t).val| = p.p |t.val| := by
  rcases Band.pos_or_neg t with ⟨s,rfl⟩|⟨s,rfl⟩
  · rw [p.band_pos]
    change |(p.half s).val| = p.p |s.val|
    rw [abs_of_nonneg s.prop.1, abs_of_nonneg (p.half s).prop.1]; rfl
  rw [p.band_neg]
  change |-(p.half s).val| = p.p |-s.val|
  rw [abs_neg, abs_neg, abs_of_nonneg s.prop.1, abs_of_nonneg (p.half s).prop.1]; rfl

lemma collarReparam_zero : p.band 0 = 0 := p.band_germ.eq_of_nhds

lemma half_strict : StrictMono p.half :=
  fun _ _ h => p.regular.strictMono h

lemma collarReparam_strict : StrictMono p.band := by
  intro x y h
  rcases Band.pos_or_neg x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases Band.pos_or_neg y with ⟨y,rfl⟩|⟨y,rfl⟩
  · rw [p.band_pos, p.band_pos]
    exact half_strict p (a := x) (b := y) h
  · change x.val < -y.val at h
    linarith [x.prop.1, y.prop.1]
  · change -x.val < y.val at h
    rw [p.band_neg, p.band_pos]
    change -p.p x.val < p.p y.val
    by_cases g : 0 < x.val
    · linarith [p.regular.strictMono g, p.regular.strictMono.monotone y.prop.1, p.zero]
    linarith [p.regular.strictMono (show 0 < y.val from by linarith),
      p.regular.strictMono.monotone x.prop.1, p.zero]
  rw [p.band_neg, p.band_neg]
  change -p.p x.val < -p.p y.val
  exact neg_lt_neg (p.regular.strictMono (neg_lt_neg_iff.mp h))

lemma collarReparam_compact (g : p.p 1 < 1) :
    ∃ K : Set Band, IsCompact K ∧ range p.band ⊆ K := by
  have h : Icc (-p.p 1) (p.p 1) ⊆ Band := Icc_subset_Ioo (neg_lt_neg g) g
  refine ⟨_, isCompact_range (continuous_inclusion h), ?_⟩
  rintro _ ⟨t, rfl⟩
  have b := p.regular.strictMono (abs_lt.mpr t.prop)
  rw [← collarReparam_abs] at b
  exact ⟨⟨_, abs_le.mp b.le⟩, rfl⟩

end

end OAI.Geometry.Manifold.Collars.Rounding

/-! ## `CollarCoordinate` comparison calculus -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

structure CollarCoordinate (X : Type) where
  depth : X → Half
  setDepth : X → Half → X

namespace CollarCoordinate
variable {X Y Z : Type}

abbrev IsZero (p : CollarCoordinate X) (x : X) : Prop := p.depth x = 0

def zeroSet (p : CollarCoordinate X) : Set X := {x | p.IsZero x}

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure ContinuousAtZero (p : CollarCoordinate X) : Prop where
  closed : IsClosed p.zeroSet
  tends {x} : p.IsZero x → Tendsto p.depth (𝓝 x) (𝓝 0)
  near {x} : p.IsZero x → Tendsto (uncurry p.setDepth) (𝓝 (x, 0)) (𝓝 x)

structure PreservesCollar (all : Prop) (p : CollarCoordinate X) (q : CollarCoordinate Y) (f : X → Y)
    (x : X) : Prop where
  cont : ContinuousAt f x
  zero_iff : q.IsZero (f x) ↔ p.IsZero x
  time : p.IsZero x → ∀ᶠ z in 𝓝 x, q.depth (f z) = p.depth z
  rescaling : all → p.IsZero x → ∀ᶠ z in 𝓝 (x, 0),
    q.setDepth (f z.1) z.2 = f (p.setDepth z.1 z.2)

namespace PreservesCollar
variable {w : Prop} {p : CollarCoordinate X} {q : CollarCoordinate Y} {r : CollarCoordinate Z}
  {f : X → Y} {g : Y → Z} {x : X}

lemma identity : PreservesCollar w p p id x :=
  ⟨continuousAt_id, Iff.rfl, fun _ => Eventually.of_forall fun _ => rfl,
    fun _ _ => Eventually.of_forall fun _ => rfl⟩

lemma ofGerm (c : ContinuousAt f x)
    (t : ∀ᶠ z in 𝓝 x, q.depth (f z) = p.depth z)
    (s : w → ∀ᶠ z in 𝓝 (x, 0), q.setDepth (f z.1) z.2 = f (p.setDepth z.1 z.2)) :
    PreservesCollar w p q f x :=
  ⟨c, by rw [IsZero, IsZero, t.self_of_nhds], fun _ => t, fun h _ => s h⟩

lemma away (c : ContinuousAt f x) (h : ¬ p.IsZero x) (k : ¬ q.IsZero (f x)) :
    PreservesCollar w p q f x :=
  ⟨c, iff_of_false k h, fun a => (h a).elim, fun _ a => (h a).elim⟩

lemma off (c : ContinuousAt f x) (l : ¬w)
    (t : ∀ᶠ z in 𝓝 x, q.depth (f z) = p.depth z) : PreservesCollar w p q f x :=
  ofGerm c t (fun a => (l a).elim)

lemma trans (h : PreservesCollar w p q f x) (k : PreservesCollar w q r g (f x)) :
    PreservesCollar w p r (g ∘ f) x := by
  refine ⟨k.cont.comp h.cont, k.zero_iff.trans h.zero_iff, fun a => ?_, fun b a => ?_⟩
  · filter_upwards [h.time a, h.cont.eventually (k.time (h.zero_iff.mpr a))]
      with z e d using d.trans e
  filter_upwards [h.rescaling b a,
    (h.cont.prodMap_nhds tendsto_id).eventually (k.rescaling b (h.zero_iff.mpr a))]
    with z e d using d.trans (congrArg _ e)

lemma leave (k : PreservesCollar w q r g (f x)) (c : ContinuousAt f x)
    (inj : Injective g) (h : PreservesCollar w p r (g ∘ f) x) : PreservesCollar w p q f x := by
  have s := k.zero_iff.symm.trans h.zero_iff
  refine ⟨c, s, fun a => ?_, fun b a => ?_⟩
  · filter_upwards [h.time a, c.eventually (k.time (s.mpr a))]
      with z e d using d.symm.trans e
  filter_upwards [h.rescaling b a,
    (c.prodMap_nhds tendsto_id).eventually (k.rescaling b (s.mpr a))]
    with z e d using inj (d.symm.trans e)

/-- Change comparison map in germ. -/
lemma cong (h : PreservesCollar w p q f x) {g} (e : f =ᶠ[𝓝 x] g)
    (l : ContinuousAtZero p) : PreservesCollar w p q g x := by
  refine ⟨h.cont.congr e, by rw [← e.eq_of_nhds]; exact h.zero_iff, fun a => ?_, fun b a => ?_⟩
  · filter_upwards [e, h.time a] with z ez t using ez ▸ t
  filter_upwards [continuousAt_fst.eventually e, (l.near a).eventually e, h.rescaling b a]
    with ⟨y, t⟩ ez es d
  exact (show f y = g y from ez) ▸ d.trans es

lemma flip {p q : CollarCoordinate X} (h : PreservesCollar w p q id x) :
    PreservesCollar w q p id x :=
  h.leave continuousAt_id injective_id identity

end PreservesCollar

end CollarCoordinate

def Rounding.collarCoord {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Collar Y X) : CollarCoordinate X := by
  classical
  exact {
    depth := fun x =>
      if h : x ∈ range a.map then h.choose.2 else ⟨1/2, by constructor <;> norm_num⟩
    setDepth := fun x t =>
      if h : x ∈ range a.map then a.map (h.choose.1, t) else x }

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (a : Collar Y X)

lemma Rounding.collarCoord_at (y t) : (Rounding.collarCoord a).depth (a.map (y, t)) = t := by
  simp only [Rounding.collarCoord, dite_eq_left (mem_range_self _)]
  rw [a.emb.injective (mem_range_self _).choose_spec]

lemma Rounding.collarCoord_set (y t u) :
    (Rounding.collarCoord a).setDepth (a.map (y, t)) u = a.map (y, u) := by
  simp only [Rounding.collarCoord, dite_eq_left (mem_range_self _)]
  rw [a.emb.injective (mem_range_self _).choose_spec]

lemma Rounding.collarCoord_zero_boundary (y) : (Rounding.collarCoord a).IsZero (a.boundary y) :=
  Rounding.collarCoord_at a y 0

lemma Rounding.collarCoord_set_boundary (y t) :
    (Rounding.collarCoord a).setDepth (a.boundary y) t = a.map (y, t) :=
  Rounding.collarCoord_set a y 0 t

lemma Rounding.collarCoord_hit (x) : (Rounding.collarCoord a).IsZero x ↔ x ∈ range a.boundary := by
  constructor
  · intro h
    by_cases g : x ∈ range a.map
    · obtain ⟨⟨y, t⟩, rfl⟩ := g
      obtain rfl : t = 0 := (Rounding.collarCoord_at a y t).symm.trans h
      exact ⟨y, rfl⟩
    have l := congrArg Subtype.val (show (Rounding.collarCoord a).depth x = _ from h)
    simp [Rounding.collarCoord, g] at l
  rintro ⟨y, rfl⟩; exact Rounding.collarCoord_zero_boundary a y

lemma Rounding.collarCoord_good : (Rounding.collarCoord a).ContinuousAtZero where
  closed := by
    rw [show (Rounding.collarCoord a).zeroSet = range a.boundary from Set.ext
        (Rounding.collarCoord_hit a)]
    exact a.isClosedEmbedding_boundary.isClosed_range
  tends := by
    intro x h
    obtain ⟨y, rfl⟩ := (Rounding.collarCoord_hit a _).mp h
    refine (tendsto_map'_iff.mpr ?_).mono_left
      (a.emb.isOpenMap.nhds_le (y, 0))
    rw [show (Rounding.collarCoord a).depth ∘ a.map =
        Prod.snd from funext fun _ => Rounding.collarCoord_at ..]
    exact continuousAt_snd
  near := by
    intro x h
    obtain ⟨y, rfl⟩ := (Rounding.collarCoord_hit a _).mp h
    refine (tendsto_map'_iff.mpr ?_).mono_left
      ((a.emb.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le ((y, 0), (0 : Half)))
    rw [show uncurry (Rounding.collarCoord a).setDepth ∘ Prod.map a.map id =
        a.map ∘ Prod.map Prod.fst id from funext fun _ => Rounding.collarCoord_set ..]
    exact (a.emb.continuous.comp (continuous_fst.prodMap continuous_id)).continuousAt

lemma Rounding.collarCoord_preservesCollar {X' Y' : Type} [TopologicalSpace X']
    [TopologicalSpace Y']
    (b : Collar Y' X') {y : Y} {f : X → X'} {w : Prop}
    (c : ContinuousAt f (a.boundary y))
    (h : ∀ᶠ z in 𝓝 (y, (0 : Half)), ∃ y',
      f (a.boundary z.1) = b.boundary y' ∧ f (a.map z) = b.map (y', z.2)) :
    CollarCoordinate.PreservesCollar w (Rounding.collarCoord a) (Rounding.collarCoord b) f
      (a.boundary y) := by
  refine .ofGerm c ?_ (fun _ => ?_)
  · apply a.emb.isOpenMap.nhds_le (y, 0)
    rw [mem_map]
    filter_upwards [h] with ⟨y, t⟩ h
    obtain ⟨z, -, e⟩ := h
    change (Rounding.collarCoord b).depth (f _) = _
    rw [e, Rounding.collarCoord_at, Rounding.collarCoord_at]
  apply (a.emb.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le ((y, 0), (0 : Half))
  rw [mem_map]
  have l : Tendsto (Prod.map Prod.fst id)
      (𝓝 ((y, (0 : Half)), (0 : Half))) (𝓝 (y, 0)) :=
    continuousAt_fst.prodMap_nhds tendsto_id
  filter_upwards [continuousAt_fst.eventually h, l.eventually h] with ⟨⟨y, t⟩, u⟩ h₁ h₂
  obtain ⟨z, e, t'⟩ := h₁
  obtain ⟨z', e', u'⟩ := h₂
  obtain rfl : z = z' := b.isClosedEmbedding_boundary.injective (e.symm.trans e')
  change (Rounding.collarCoord b).setDepth (f (a.map (y, t))) u =
    f ((Rounding.collarCoord a).setDepth (a.map (y, t)) u)
  rw [t', Rounding.collarCoord_set, Rounding.collarCoord_set]
  exact u'.symm

lemma Rounding.collarCoord_collarChange (e : CollarRescaling) (x) {w : Prop} :
    CollarCoordinate.PreservesCollar w (Rounding.collarCoord (a.rescale e))
      (Rounding.collarCoord a) id x := by
  by_cases h : (Rounding.collarCoord (a.rescale e)).IsZero x
  · obtain ⟨y, rfl⟩ := (Rounding.collarCoord_hit ..).mp h
    apply Rounding.collarCoord_preservesCollar _ _ continuousAt_id
    filter_upwards [continuousAt_snd.eventually e.half_germ] with ⟨z, t⟩ ht
    exact ⟨z, congrFun a.rescale_boundary z, congrArg a.map (Prod.ext rfl ht)⟩
  refine .away continuousAt_id h ?_
  rw [Rounding.collarCoord_hit]
  rw [Rounding.collarCoord_hit, Collar.rescale_boundary] at h
  exact h

end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Collars.CollarCoordinate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)
open Gluing.Rounding

abbrev height (u v : Half) := (standard.map (u, v)).2

def adjustDepth (p : Square) (t : Half) : Square :=
  standard.map.symm ((standard.map p).1, t)

lemma adjustDepth_eq (p t) : standard.map (adjustDepth p t) = ((standard.map p).1, t) :=
  standard.map.apply_symm_apply _

lemma adjustDepth_zero : adjustDepth (0, 0) 0 = (0, 0) := by
  apply standard.map.injective
  rw [adjustDepth_eq, standard.map_blue]

lemma adjustDepth_tends : Tendsto (uncurry adjustDepth) (𝓝 ((0, 0), 0)) (𝓝 (0, 0)) := by
  refine Tendsto.mono_right (y := 𝓝 (adjustDepth (0, 0) 0)) ?_ (by rw [adjustDepth_zero])
  exact (standard.map.symm.continuous.comp
      (standard.map.continuous.fst.prodMap continuous_id)).continuousAt

variable {X Y : Type}

def roundPair (p q : CollarCoordinate X) : CollarCoordinate X where
  depth x := height (p.depth x) (q.depth x)
  setDepth x t :=
    let a := adjustDepth (p.depth x, q.depth x) t
    q.setDepth (p.setDepth x a.1) a.2

variable [TopologicalSpace X] [TopologicalSpace Y]

lemma PreservesCollar.roundPair {w : Prop} {p q : CollarCoordinate X} {p' q' : CollarCoordinate Y}
    {x : X} {f : X → Y}
    (h : PreservesCollar w p p' f x) (k : PreservesCollar w q q' f x)
    (a : p.IsZero x) (b : q.IsZero x) (gp : p.ContinuousAtZero) (gq : q.ContinuousAtZero) :
    PreservesCollar w (roundPair p q) (roundPair p' q') f x := by
  refine .ofGerm h.cont ?_ (fun u => ?_)
  · filter_upwards [h.time a, k.time b] with z e d
    dsimp only [CollarCoordinate.roundPair]
    rw [e, d]
  let V (z : X × Half) := ((p.depth z.1, q.depth z.1), z.2)
  let l := uncurry adjustDepth ∘ V
  have hl : Tendsto l (𝓝 (x, 0)) (𝓝 (0, 0)) :=
    adjustDepth_tends.comp (((gp.tends a).prodMk_nhds (gq.tends b)).prodMap_nhds tendsto_id)
  rw [nhds_prod_eq (x := (0 : Half))] at hl
  have l₁ : Tendsto (fun z => (z.1, (l z).1)) (𝓝 (x, 0)) (𝓝 (x, 0)) :=
    (continuousAt_fst.tendsto.prodMk_nhds hl.fst)
  have l₂ : Tendsto (fun z => (p.setDepth z.1 (l z).1, (l z).2))
      (𝓝 (x, 0)) (𝓝 (x, 0)) :=
    ((gp.near a).comp l₁).prodMk_nhds hl.snd
  filter_upwards [continuousAt_fst.eventually (h.time a),
    continuousAt_fst.eventually (k.time b),
    l₁.eventually (h.rescaling u a), l₂.eventually (k.rescaling u b)] with z e d s t
  dsimp only [CollarCoordinate.roundPair]
  dsimp only [l, V, Function.comp, Function.uncurry] at s t
  rw [e, d, s]
  exact t

structure RoundsPair (p q z : CollarCoordinate X) : Prop where
  left_continuous : p.ContinuousAtZero
  right_continuous : q.ContinuousAtZero
  zero_iff (x) : z.IsZero x ↔ p.IsZero x ∨ q.IsZero x
  left_only {x} : ¬ q.IsZero x → ∀ {w}, PreservesCollar w p z id x
  right_only {x} : ¬ p.IsZero x → ∀ {w}, PreservesCollar w q z id x
  pair {x} : p.IsZero x → q.IsZero x → ∀ {w}, PreservesCollar w (roundPair p q) z id x
  pair' {x} : q.IsZero x → p.IsZero x → ∀ {w}, PreservesCollar w (roundPair q p) z id x

variable {w : Prop} {p q z : CollarCoordinate X} {p' q' z' : CollarCoordinate Y}
  {x : X} {f : X → Y}

lemma RoundsPair.swap (d : RoundsPair p q z) : RoundsPair q p z :=
  ⟨d.right_continuous, d.left_continuous, fun x => (d.zero_iff x).trans or_comm,
   d.right_only, d.left_only, d.pair', d.pair⟩

lemma RoundsPair.preservesCollar (d : RoundsPair p q z) (d' : RoundsPair p' q' z')
    (h : PreservesCollar w p p' f x) (k : PreservesCollar w q q' f x) :
    PreservesCollar w z z' f x := by
  by_cases a : p.IsZero x
  · by_cases b : q.IsZero x
    · exact (d.pair a b).flip.trans ((h.roundPair k a b d.left_continuous d.right_continuous).trans
        (d'.pair (h.zero_iff.mpr a) (k.zero_iff.mpr b)))
    exact (d.left_only b).flip.trans (h.trans (d'.left_only (mt k.zero_iff.mp b)))
  exact (d.right_only a).flip.trans (k.trans (d'.right_only (mt h.zero_iff.mp a)))

end

end OAI.Geometry.Manifold.Collars.CollarCoordinate

/-! ## Adding parameters -/

namespace OAI.Geometry.Manifold.Collars.CollarCoordinate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

variable {X Y : Type}

def param (p : CollarCoordinate X) (Y : Type) : CollarCoordinate (X × Y) where
  depth z := p.depth z.1
  setDepth z t := (p.setDepth z.1 t, z.2)

variable [TopologicalSpace X] [TopologicalSpace Y] {p q r : CollarCoordinate X}

lemma ContinuousAtZero.param (h : p.ContinuousAtZero) : (p.param Y).ContinuousAtZero where
  closed := h.closed.preimage continuous_fst
  tends a := (h.tends a).comp continuousAt_fst
  near := fun a => ((h.near a).comp (continuousAt_fst.prodMap_nhds tendsto_id)).prodMk_nhds
    continuous_fst.snd.continuousAt

lemma PreservesCollar.param_id {w : Prop} {z : X × Y} (h : PreservesCollar w p q id z.1) :
    PreservesCollar w (p.param Y) (q.param Y) id z where
  cont := continuousAt_id
  zero_iff := h.zero_iff
  time a := continuousAt_fst.eventually (h.time a)
  rescaling u a := by
    filter_upwards [(continuousAt_fst.prodMap_nhds tendsto_id).eventually
      (h.rescaling u a)] with _ e using Prod.ext e rfl

lemma RoundsPair.param (d : RoundsPair p q r) : RoundsPair (p.param Y) (q.param Y) (r.param Y) :=
  ⟨d.left_continuous.param, d.right_continuous.param, fun z => d.zero_iff z.1,
    fun h => (d.left_only h).param_id,
    fun h => (d.right_only h).param_id,
    fun a b => (d.pair a b).param_id,
    fun a b => (d.pair' a b).param_id⟩

end

end OAI.Geometry.Manifold.Collars.CollarCoordinate

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)
open Gluing.Rounding CollarCoordinate

variable {X Y Z M : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace M]
  {n : ℕ} {K : OpenManifold n} {R : CollaredManifold X K} {B : CollaredManifold Y K}
  (P : CollarGluing R.collar B.collar Z) (A : Corner M R B)

def Rounding.cornerCoords (p : K.X × Square) :=
  A.red.map (R.collar.map (p.1, p.2.1), p.2.2)

lemma Rounding.cornerCoordsOpen : IsOpenEmbedding (Rounding.cornerCoords A) :=
  A.red.emb.comp (R.collar.emb.prodMap IsOpenEmbedding.id |>.comp
    (Homeomorph.prodAssoc ..).symm.isOpenEmbedding)

lemma Rounding.cornerCoords_red (p) :
    Rounding.cornerCoords A p = A.red.map (R.collar.map (p.1, p.2.1), p.2.2) := rfl

lemma Rounding.cornerCoords_blue (p) :
    Rounding.cornerCoords A p = A.blue.map (B.collar.map (p.1, p.2.2), p.2.1) :=
  A.commutes ..

lemma Rounding.cornerCoords_red_set (z p t) :
    (Rounding.collarCoord A.red).setDepth (Rounding.cornerCoords A (z, p)) t =
      Rounding.cornerCoords A (z, (p.1, t)) :=
  Rounding.collarCoord_set _ _ _ _

lemma Rounding.cornerCoords_blue_set (z p t) :
    (Rounding.collarCoord A.blue).setDepth (Rounding.cornerCoords A (z, p)) t =
      Rounding.cornerCoords A (z, (t, p.2)) := by
  rw [Rounding.cornerCoords_blue, Rounding.collarCoord_set, Rounding.cornerCoords_blue]

lemma Rounding.roundPair_depth (z p) :
    (roundPair (Rounding.collarCoord A.blue) (Rounding.collarCoord A.red)).depth
      (Rounding.cornerCoords A (z, p)) =
      (standard.map p).2 := by
  dsimp only [roundPair]
  rw [show (Rounding.collarCoord A.red).depth (Rounding.cornerCoords A (z, p)) =
      p.2 from Rounding.collarCoord_at ..,
    Rounding.cornerCoords_blue, Rounding.collarCoord_at]

lemma Rounding.roundPair_adjust (z p t) :
    (roundPair (Rounding.collarCoord A.blue) (Rounding.collarCoord A.red)).setDepth
      (Rounding.cornerCoords A (z, p)) t =
      Rounding.cornerCoords A (z, adjustDepth p t) := by
  dsimp only [roundPair]
  rw [show (Rounding.collarCoord A.red).depth (Rounding.cornerCoords A (z, p)) =
      p.2 from Rounding.collarCoord_at ..,
    show (Rounding.collarCoord A.blue).depth (Rounding.cornerCoords A (z,p)) = p.1 by rw [Rounding.cornerCoords_blue,Rounding.collarCoord_at],
    Rounding.cornerCoords_blue_set, Rounding.cornerCoords_red_set]

structure RoundedCollar (S : Collar Z M) : Prop where
  either x : x ∈ range S.boundary ↔ x ∈ A.toCornerCollars.faces
  red (x) : S.map (P.tile standard x) = A.red.map x
  blue (x) : S.map (P.swap.tile standard x) = A.blue.map x

namespace RoundedCollar
variable {P A} {S : Collar Z M} (d : RoundedCollar P A S)
include d

lemma rev : RoundedCollar P.swap A.swap S :=
  ⟨fun x => (d.either x).trans or_comm, d.blue, d.red⟩

lemma hit (x) :
    (Rounding.collarCoord S).IsZero x ↔ (Rounding.collarCoord A.blue).IsZero x ∨
      (Rounding.collarCoord A.red).IsZero x := by
  rw [Rounding.collarCoord_hit, d.either, Rounding.collarCoord_hit, Rounding.collarCoord_hit]
  exact or_comm

lemma via (z p) :
    Rounding.cornerCoords A (z, p) = S.map (P.tube (z, (standard.map p).1),
        (standard.map p).2) := by
  rw [Rounding.cornerCoords_red, ← d.red, P.tile_collar]

lemma eq_cross (x) (h : x ∈ range (Rounding.cornerCoords A)) :
    (Rounding.collarCoord S).depth x = (roundPair (Rounding.collarCoord A.blue)
        (Rounding.collarCoord A.red)).depth x ∧
    ∀ t, (Rounding.collarCoord S).setDepth x t =
      (roundPair (Rounding.collarCoord A.blue) (Rounding.collarCoord A.red)).setDepth x t := by
  obtain ⟨⟨z, p⟩, rfl⟩ := h
  rw [Rounding.roundPair_depth]
  constructor
  · rw [d.via, Rounding.collarCoord_at]
  intro t
  rw [Rounding.roundPair_adjust, d.via, d.via, adjustDepth_eq, Rounding.collarCoord_set]

lemma pair {w : Prop} {x : M}
    (b : (Rounding.collarCoord A.blue).IsZero x) (r : (Rounding.collarCoord A.red).IsZero x) :
    PreservesCollar w (roundPair (Rounding.collarCoord A.blue) (Rounding.collarCoord A.red))
      (Rounding.collarCoord S) id x := by
  obtain ⟨y, rfl⟩ := (Rounding.collarCoord_hit ..).mp r
  obtain ⟨z, rfl⟩ := (A.mem_blue_iff y 0).mp ((Rounding.collarCoord_hit ..).mp b)
  have e := (Rounding.cornerCoordsOpen A).isOpen_range.mem_nhds (mem_range_self (z, (0, 0)))
  refine .ofGerm continuousAt_id
    (eventually_mem_set.mpr e |>.mono fun _ h => (d.eq_cross _ h).1) (fun _ => ?_)
  filter_upwards [continuousAt_fst e] with _ h using (d.eq_cross _ h).2 _

variable [T2Space X] [T2Space Y] [CompactSpace K.X]

omit [T2Space Y] in
lemma single {w : Prop} {x} (b : ¬ (Rounding.collarCoord A.blue).IsZero x) :
    PreservesCollar w (Rounding.collarCoord A.red) (Rounding.collarCoord S) id x := by
  by_cases r : (Rounding.collarCoord A.red).IsZero x
  · obtain ⟨x, rfl⟩ := (Rounding.collarCoord_hit ..).mp r
    have g := TripleGluing.Prism.tileGerm (P := P) (.inl rfl) x
      (mt (A.mem_blue_iff x 0).mpr (mt (Rounding.collarCoord_hit ..).mpr b))
    apply Rounding.collarCoord_preservesCollar _ _ continuousAt_id
    filter_upwards [g] with ⟨y, t⟩ h
    refine ⟨P.i y, ?_, ?_⟩
    · exact (d.red _).symm.trans (congrArg _ (P.tile_zero standard y))
    exact (d.red _).symm.trans (congrArg _ h)
  exact .away continuousAt_id r (mt (d.hit x).mp (not_or.mpr ⟨b, r⟩))

lemma roundsPair :
    RoundsPair (Rounding.collarCoord A.blue) (Rounding.collarCoord A.red)
      (Rounding.collarCoord S) :=
  ⟨Rounding.collarCoord_good _, Rounding.collarCoord_good _, d.hit, fun h => d.rev.single h,
      fun h => d.single h,
    fun h k => d.pair h k, fun h k => d.rev.pair h k⟩

end RoundedCollar

variable [T2Space X] [T2Space Y] [CompactSpace K.X]

lemma Rounding.round_roundsPair :
    RoundsPair (Rounding.collarCoord A.blue) (Rounding.collarCoord A.red)
      (Rounding.collarCoord (P.roundedCollar standard A)) :=
  RoundedCollar.roundsPair (P := P)
    ⟨Set.ext_iff.mp (P.range_boundary_rounding standard A),
     P.rounding_red standard A,
     fun x => by change P.rounding standard A _ = _; simpa only [Reflection.flip_standard] using P.rounding_blue standard A x⟩

end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Collars.CollarCoordinate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

open Gluing.Rounding

lemma height_con : Continuous (uncurry height) :=
  standard.map.continuous.snd

lemma height_zero (u v) : height u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    rcases Band.pos_or_neg (standard.map (u,v)).1 with ⟨t,g⟩|⟨t,g⟩
    · exact Or.inl (Prod.mk.inj (standard.map.injective
        ((Prod.ext g.symm h).trans (standard.map_blue t).symm))).1
    exact Or.inr (Prod.mk.inj (standard.map.injective
      ((Prod.ext g.symm h).trans (standard.map_red t).symm))).2
  rintro (rfl|rfl)
  · rw [height, standard.map_blue]
  rw [height, standard.map_red]

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure AgreeNearZero (h k : X → Half) (x : X) : Prop where
  zero_iff : h x = 0 ↔ k x = 0
  germ : h x = 0 → h =ᶠ[𝓝 x] k

namespace AgreeNearZero
variable {a b c : X → Half} {x : X}

lemma ofEq (e : a =ᶠ[𝓝 x] b) : AgreeNearZero a b x :=
  ⟨by rw [e.eq_of_nhds], fun _ => e⟩

lemma away (ha : a x ≠ 0) (hb : b x ≠ 0) : AgreeNearZero a b x :=
  ⟨iff_of_false ha hb, fun e => (ha e).elim⟩

lemma symm (h : AgreeNearZero a b x) : AgreeNearZero b a x :=
  ⟨h.zero_iff.symm, fun e => (h.germ (h.zero_iff.mpr e)).symm⟩

lemma trans (h : AgreeNearZero a b x) (k : AgreeNearZero b c x) : AgreeNearZero a c x :=
  ⟨h.zero_iff.trans k.zero_iff, fun e => (h.germ e).trans (k.germ (h.zero_iff.mp e))⟩

lemma comp {y : Y} {g : Y → X} (h : AgreeNearZero a b (g y)) (c : ContinuousAt g y) :
    AgreeNearZero (a ∘ g) (b ∘ g) y :=
  ⟨h.zero_iff, fun e => c.eventually (h.germ e)⟩

lemma of_comp {y : Y} {g : Y → X} (h : AgreeNearZero (a ∘ g) (b ∘ g) y)
    (o : 𝓝 (g y) ≤ (𝓝 y).map g) :
    AgreeNearZero a b (g y) := ⟨h.zero_iff, fun e => o (h.germ e)⟩

lemma single (ca : ContinuousAt a x) (cb : ContinuousAt b x) (h : b x ≠ 0) :
    AgreeNearZero (fun y => height (a y) (b y)) a x ∧
      AgreeNearZero (fun y => height (b y) (a y)) a x := by
  by_cases e : a x = 0
  swap
  · exact ⟨away (by simpa [height_zero, h]) e, away (by simpa [height_zero, h]) e⟩
  obtain ⟨t, t₀, t₁⟩ := exists_between (show (0 : ℝ) < (b x).val from
    lt_of_le_of_ne (b x).prop.1 (by exact fun g => h (Subtype.ext g.symm)))
  let u : Half := ⟨t, t₀.le, t₁.trans (b x).prop.2⟩
  have l : u ≠ 0 := ne_of_gt (show 0 < u from t₀)
  have eq : ∀ᶠ y in 𝓝 x, height (a y) (b y) = a y ∧ height (b y) (a y) = a y := by
    have t : Tendsto a (𝓝 x) (𝓝 0) := by rw [← e]; exact ca
    filter_upwards [t.eventually (standard_uniformlyFlat u l),
      cb (Ici_mem_nhds (show u < b x from t₁))] with y g hy
    exact ⟨congrArg Prod.snd (g _ hy).2, congrArg Prod.snd (g _ hy).1⟩
  exact ⟨ofEq (eq.mono fun _ h => h.1), ofEq (eq.mono fun _ h => h.2)⟩

end AgreeNearZero

lemma PreservesCollar.agreesNearZero {p : CollarCoordinate X} {q : CollarCoordinate Y} {w : Prop}
    {f : X → Y} {x : X}
    (h : PreservesCollar w p q f x) :
    AgreeNearZero (q.depth ∘ f) p.depth x :=
  ⟨h.zero_iff, fun a => h.time (h.zero_iff.mp a)⟩

lemma AgreeNearZero.preservesCollar {p : CollarCoordinate X} {q : CollarCoordinate Y} {w : Prop}
    {f : X → Y} {x : X}
    (h : AgreeNearZero (q.depth ∘ f) p.depth x) (c : ContinuousAt f x) (u : ¬ w) :
    PreservesCollar w p q f x :=
  ⟨c, h.zero_iff, fun a => h.germ (h.zero_iff.mpr a), fun v => (u v).elim⟩

lemma RoundsPair.agreesNearZero {p q z : CollarCoordinate Y} {f : X → Y} {x : X} {a b : X → Half}
    (d : RoundsPair p q z) (cf : ContinuousAt f x)
    (ca : ContinuousAt a x) (cb : ContinuousAt b x)
    (hp : AgreeNearZero (p.depth ∘ f) a x) (hq : AgreeNearZero (q.depth ∘ f) b x) :
    AgreeNearZero (z.depth ∘ f) (fun y => height (a y) (b y)) x := by
  by_cases h : a x = 0
  swap
  · exact ((d.right_only (mt hp.zero_iff.mp h) (w := False)).agreesNearZero.comp cf).trans
      (hq.trans (AgreeNearZero.single cb ca h).2.symm)
  by_cases k : b x = 0
  swap
  · exact ((d.left_only (mt hq.zero_iff.mp k) (w := False)).agreesNearZero.comp cf).trans
      (hp.trans (AgreeNearZero.single ca cb k).1.symm)
  refine ((d.pair (hp.zero_iff.mpr h) (hq.zero_iff.mpr k) (w := False)).agreesNearZero.comp
      cf).trans
    (AgreeNearZero.ofEq ?_)
  filter_upwards [hp.germ (hp.zero_iff.mpr h), hq.germ (hq.zero_iff.mpr k)]
    with y e u using congrArg₂ height e u

end

end OAI.Geometry.Manifold.Collars.CollarCoordinate
