import OAI.Geometry.Skein.Cylinder.InputRectangles

/-!
Phase logarithms on an interval are pushed forward by affine changes of time. Their endpoint values
and reversal are compatible with rescaling.
-/

/-! Band fields transported by a placement, with off default. -/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open LittleDisks

variable {X Y Z : Manifold.Collars.OrientedManifold 2} {α β γ : Type}

def inverseTime (b : LittleDisk ℝ) (t : ℝ) := b.toHomothety⁻¹.f t

def pushTime (f : Manifold.Collars.OrientedEmbedding X Y) (b : LittleDisk ℝ) (z : α)
    (u : X.X → ℝ → α)
    (y : Y.X) (t : ℝ) : α :=
  extendAlong f (fun _ => z) u y (inverseTime b t)

theorem inverseTime_one (t : ℝ) : inverseTime 1 t = t := by
  change (1 : Homothety ℝ)⁻¹.f t = _
  rw [inv_one, Homothety.one_f]

theorem inverseTime_mul (b c : LittleDisk ℝ) (t : ℝ) :
    inverseTime (c*b) t = inverseTime b (inverseTime c t) := by
  change (c.toHomothety * b.toHomothety)⁻¹.f _ = _
  rw [mul_inv_rev, Homothety.mul_f]
  rfl

theorem inverseTime_hi (b : LittleDisk ℝ) : 1 ≤ inverseTime b 1 := by
  rw [inverseTime, ← b.mono.le_iff_le, Homothety.f_inv]
  exact b.hi_le_one

theorem inverseTime_lo (b : LittleDisk ℝ) : inverseTime b (-1) ≤ -1 := by
  rw [inverseTime, ← b.mono.le_iff_le, Homothety.f_inv]
  exact b.neg_one_le_lo

theorem inverseTime_flip (b : LittleDisk ℝ) (t : ℝ) :
    inverseTime (flipLittleDisk b) t = -inverseTime b (-t) :=
  flipScale_inv_f ..

theorem pushTime_on (f : Manifold.Collars.OrientedEmbedding X Y) (b : LittleDisk ℝ) (z : α)
    (u : X.X → ℝ → α) (x : X.X) (t : ℝ) :
    pushTime f b z u (f.f x) t = u x (inverseTime b t) := by
  rw [pushTime, extendAlong_on]

theorem pushTime_off {f : Manifold.Collars.OrientedEmbedding X Y} {y : Y.X} (hy : y ∉ range f.f)
    (b : LittleDisk ℝ) (z : α) (u : X.X → ℝ → α) (t : ℝ) :
    pushTime f b z u y t = z := by
  rw [pushTime, extendAlong_off hy]

theorem pushTime_refl (z : α) (u : X.X → ℝ → α) : pushTime (.refl X) 1 z u = u := by
  funext x t
  rw [pushTime, extendAlong_refl, inverseTime_one]

theorem pushTime_seq (f : Manifold.Collars.OrientedEmbedding X Y)
    (g : Manifold.Collars.OrientedEmbedding Y Z) (b c : LittleDisk ℝ) (z : α)
    (u : X.X → ℝ → α) :
    pushTime (f.comp g) (c*b) z u = pushTime g c z (pushTime f b z u) := by
  funext y t
  rw [pushTime, extendAlong_seq, inverseTime_mul]
  by_cases h : y ∈ range g.f
  · rcases h with ⟨y, rfl⟩; rw [extendAlong_on, pushTime_on]; rfl
  · rw [extendAlong_off h, pushTime_off h]

theorem pushTime_const (f : Manifold.Collars.OrientedEmbedding X Y) (b : LittleDisk ℝ) (z : α) :
    pushTime f b z (fun _ _ => z) = (fun _ _ => z) := by
  funext _ _
  rw [pushTime, extendAlong_const]

theorem pushTime_map₂ (f : Manifold.Collars.OrientedEmbedding X Y) (b : LittleDisk ℝ) (z : α)
    (w : β)
    (m : α → β → γ) (u : X.X → ℝ → α) (v : X.X → ℝ → β) :
    pushTime f b (m z w) (fun x t => m (u x t) (v x t)) =
      fun y t => m (pushTime f b z u y t) (pushTime f b w v y t) := by
  funext y t
  by_cases h : y ∈ range f.f
  · rcases h with ⟨x, rfl⟩; rw [pushTime_on, pushTime_on, pushTime_on]
  · rw [pushTime_off h, pushTime_off h, pushTime_off h]

theorem pushTime_const_time (f : Manifold.Collars.OrientedEmbedding X Y) (b : LittleDisk ℝ) (z : α)
    (u : X.X → α) :
    pushTime f b z (fun x _ => u x) = fun y _ => extendAlong f z u y := by
  funext y t
  by_cases h : y ∈ range f.f
  · rcases h with ⟨x, rfl⟩; rw [pushTime_on, extendAlong_on]
  · rw [pushTime_off h, extendAlong_off h]

/-- Compactly supported continuous field. -/
structure ContinuousFamily {k : ℕ} (P : OpenManifold k) (s : Set P.X) [TopologicalSpace α]
    (z : α) (u : P.X → X.X → ℝ → α) : Prop where
  ct : ContinuousOn (fun q : P.X × X.X × ℝ => u q.1 q.2.1 q.2.2) (Prod.fst ⁻¹' s)
  small : UniformAtInfinity P s (fun p x => ∀ t, u p x t = z)

theorem ContinuousFamily.pushTime [TopologicalSpace α] {k : ℕ} {P : OpenManifold k} [T2Space P.X]
    {s : Set P.X} {z : α} {u : P.X → X.X → ℝ → α}
    (h : ContinuousFamily P s z u) (hs : IsCompact s)
    {f : P.X → Manifold.Collars.OrientedEmbedding X Y} (hf : PlacementFamily P s f)
    {b : P.X → LittleDisk ℝ} (hb : HeightFamily P s b) :
    ContinuousFamily P s z (fun p => pushTime (f p) (b p) z (u p)) := by
  let v p := Cylinder.pushTime (f p) (b p) z (u p)
  have hg :
      ControlledOffImage P s (fun p => DisjointPlacements.single (f p)) (fun p y => ∀ t,
          v p y t = z) := by
    refine DisjointPlacementsFamily.controlledOffImage (fun _ => hf) hs _ ?_ ?_
    · intro p _ y hy t
      exact pushTime_off (fun e => hy (mem_iUnion.mpr ⟨(), e⟩)) _ _ _ _
    · intro _
      exact h.small.mono fun x hx p hp _ => (pushTime_on ..).trans (hx p hp _)
  refine ⟨?_, hg.tail⟩

  rintro ⟨p, y, t⟩ hp
  let D : Set (P.X × Y.X × ℝ) := Prod.fst ⁻¹' s
  let F (q : P.X × Y.X × ℝ) := (q.1, q.2.1)
  have cF : ContinuousWithinAt F D (p, y, t) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousWithinAt
  have tF : Tendsto F (𝓝[D] (p, y, t)) (fiberNhds s (p, y)) :=
    cF.tendsto_nhdsWithin fun _ => id
  by_cases hy : y ∈ range (f p).f
  · obtain ⟨x, hx⟩ := hy
    obtain ⟨g, hg, -, e⟩ := (hf.fiber (z := (p, x)) hp).inverse
    have ey : «over» (fun q : P.X × X.X => (f q.1).f q.2) (p, x) = (p, y) :=
      Prod.ext rfl hx
    rw [ey] at hg e
    let G (q : P.X × Y.X × ℝ) :=
      (q.1, g (F q), inverseTime (b q.1) q.2.2)
    have cG : ContinuousWithinAt G D (p, y, t) := by
      refine continuous_fst.continuousWithinAt.prodMk
        (((hg.smoothGermWithin.continuous hp).comp (f := F) (x := (p, y, t)) cF (fun _ => id)).prodMk ?_)
      have cb := (hb p hp).inv hp
      have cf : ContinuousWithinAt Prod.fst D (p, y, t) :=
        continuous_fst.continuousWithinAt
      have cr : ContinuousWithinAt (fun q => (((b q).toHomothety⁻¹).r : ℝ)) s p :=
        cb.r.continuous hp
      exact ((cb.c.continuous hp).comp (f := Prod.fst) (x := (p, y, t)) cf (fun _ => id)).add
        ((cr.comp (f := Prod.fst) (x := (p, y, t)) cf (fun _ => id)).smul
          (continuous_snd.comp continuous_snd).continuousWithinAt)

    refine ((h.ct (G (p, y, t)) hp).comp cG (fun _ => id)).congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [tF.eventually e] with q hq
    have ey : (f q.1).f (g (F q)) = q.2.1 := congrArg Prod.snd hq
    exact (congrArg (fun y' => v q.1 y' q.2.2) ey.symm).trans (pushTime_on ..)
  · have he : y ∉ (DisjointPlacements.single (f p)).images := by
      intro hy'
      obtain ⟨_, h⟩ := mem_iUnion.mp hy'
      exact hy h
    refine (continuousWithinAt_const (b := z)).congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [tF.eventually (hg.off he)] with q hq using hq _

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open LittleDisks _root_.CategoryTheory

abbrev LogField (Y : Manifold.Collars.OrientedManifold 2) := Y.X → ℝ → ℝ

variable {X Y : Manifold.Collars.OrientedManifold 2} {k : ℕ} {h : PhaseMode} {m : Mode}

structure PhaseLogFamily (h : PhaseMode) (m : Mode) (P : OpenManifold k) (s : Set P.X)
    (K : P.X → LogField Y) : Prop extends ContinuousFamily P s (0 : ℝ) K where
  collar : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ s, ∀ y t,
    (t < -1 + ε → K p y t = K p y (-1)) ∧
    (1 - ε < t → K p y t = K p y 1)
  spaced : m = .spaced → ∀ p ∈ s, ∀ y, K p y (-1) = 0
  unspaced : m = .unspaced → ∀ p ∈ s, ∀ y t, K p y t = K p y 1
  bare : h = .bare → ∀ p ∈ s, ∀ y t, K p y t = 0

def LogField.rev (u : LogField Y) : LogField Y :=
  fun y t => u y (-t) - u y 1 - u y (-1)

def LogField.erase (u : LogField Y) : LogField Y :=
  fun y _ => u y 1

theorem LogField.rev_east (u : LogField Y) (y : Y.X) : u.rev y 1 = -(u y 1) := by
  unfold rev; ring

theorem LogField.rev_west (u : LogField Y) (y : Y.X) : u.rev y (-1) = -(u y (-1)) := by
  unfold rev; rw [neg_neg]; ring

theorem LogField.rev_rev (u : LogField Y) : u.rev.rev = u := by
  funext y t
  rw [rev, rev_east, rev_west, rev, neg_neg]
  ring

/-- End extension (pointwise). -/
structure ConstantOutside (u : LogField Y) : Prop where
  west {t} : t ≤ -1 → ∀ y, u y t = u y (-1)
  east {t} : 1 ≤ t → ∀ y, u y t = u y 1

namespace PhaseLogFamily
variable {P : OpenManifold k} {s : Set P.X} {K L : P.X → LogField Y}

theorem ends (hw : PhaseLogFamily h m P s K) {p : P.X} (hp : p ∈ s) :
    ConstantOutside (K p) := by
  obtain ⟨ε, hε, g⟩ := hw.collar
  exact ⟨fun ht y => (g p hp y _).1 (by linarith),
    fun ht y => (g p hp y _).2 (by linarith)⟩

theorem zero : PhaseLogFamily h m P s (0 : P.X → LogField Y) where
  ct := continuousOn_const
  small := Eventually.of_forall fun _ _ _ _ => rfl
  collar := ⟨1, one_pos, fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  spaced _ _ _ _ := rfl
  unspaced _ _ _ _ _ := rfl
  bare _ _ _ _ _ := rfl

theorem add (hk : PhaseLogFamily h m P s K) (hl : PhaseLogFamily h m P s L) :
    PhaseLogFamily h m P s (K+L) where
  ct := hk.ct.add hl.ct
  small := (hk.small.and hl.small).mono fun _ he p hp t =>
    (congrArg₂ (· + ·) (he.1 p hp t) (he.2 p hp t)).trans (add_zero _)
  collar := by
    obtain ⟨a, ha, g⟩ := hk.collar
    obtain ⟨b, hb, i⟩ := hl.collar
    refine ⟨min a b, lt_min ha hb, fun p hp y t => ?_⟩
    have ha' := min_le_left a b
    have hb' := min_le_right a b
    exact ⟨fun _ => congrArg₂ (· + ·) ((g p hp y t).1 (by linarith))
        ((i p hp y t).1 (by linarith)),
      fun _ => congrArg₂ (· + ·) ((g p hp y t).2 (by linarith))
        ((i p hp y t).2 (by linarith))⟩
  spaced e p hp y :=
    (congrArg₂ (· + ·) (hk.spaced e p hp y) (hl.spaced e p hp y)).trans (add_zero _)
  unspaced e p hp y t :=
    congrArg₂ (· + ·) (hk.unspaced e p hp y t) (hl.unspaced e p hp y t)
  bare e p hp y t :=
    (congrArg₂ (· + ·) (hk.bare e p hp y t) (hl.bare e p hp y t)).trans (add_zero _)

theorem time (hw : PhaseLogFamily h m P s K) {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun q : P.X × Y.X × ℝ => K q.1 q.2.1 (f q.2.2)) (Prod.fst ⁻¹' s) :=
  hw.ct.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (hf.comp (continuous_snd.comp continuous_snd)))).continuousOn (fun _ => id)

theorem erase (hw : PhaseLogFamily h m P s K) :
    PhaseLogFamily h .unspaced P s (fun p => (K p).erase) where
  ct := hw.time continuous_const
  small := hw.small.mono fun _ he p hp _ => he p hp 1
  collar := ⟨1, one_pos, fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  spaced e := by cases e
  unspaced _ _ _ _ _ := rfl
  bare e p hp y _ := hw.bare e p hp y 1

theorem rev (hw : PhaseLogFamily h m P s K) :
    PhaseLogFamily h m P s (fun p => (K p).rev) where
  ct := ((hw.time continuous_neg).sub (hw.time continuous_const)).sub (hw.time continuous_const)
  small := hw.small.mono fun _ he p hp _ => by simp [LogField.rev, he p hp]
  collar := by
    obtain ⟨ε, he, g⟩ := hw.collar
    refine ⟨ε, he, fun p hp y t => ⟨?_, ?_⟩⟩
    · intro ht
      rw [LogField.rev, LogField.rev, (g p hp y (-t)).2 (by linarith), neg_neg]
    · intro ht
      rw [LogField.rev, LogField.rev, (g p hp y (-t)).1 (by linarith)]

  spaced e p hp y := by rw [LogField.rev_west,hw.spaced e p hp, neg_zero]
  unspaced e p hp y t := by
    rw [LogField.rev, LogField.rev, hw.unspaced e p hp y (-t), hw.unspaced e p hp y (-1)]
  bare e p hp y _ := by simp [LogField.rev, hw.bare e p hp y]

theorem pushTime [T2Space P.X] (hw : PhaseLogFamily h m P s K) (hs : IsCompact s)
    {f : P.X → Manifold.Collars.OrientedEmbedding Y X} (hf : PlacementFamily P s f)
    {b : P.X → LittleDisk ℝ} (hb : HeightFamily P s b) :
    PhaseLogFamily h m P s (fun p => Cylinder.pushTime (f p) (b p) 0 (K p)) where
  toContinuousFamily := hw.toContinuousFamily.pushTime hs hf hb
  collar := by
    obtain ⟨ε, hε, g⟩ := hw.collar
    obtain ⟨δ, hδ, r⟩ := hb.collar hs hε
    refine ⟨δ, hδ, fun p hp y t => ?_⟩
    by_cases hy : y ∈ range (f p).f
    · obtain ⟨x, rfl⟩ := hy
      simp only [pushTime_on]
      rw [(hw.ends hp).west (inverseTime_lo _), (hw.ends hp).east (inverseTime_hi _)]
      exact ⟨fun ht => (g p hp x _).1 ((r p hp t).1 ht),
        fun ht => (g p hp x _).2 ((r p hp t).2 ht)⟩
    · simp [pushTime_off hy]

  spaced e p hp y := by
    by_cases hy : y ∈ range (f p).f
    · obtain ⟨x, rfl⟩ := hy
      rw [pushTime_on, (hw.ends hp).west (inverseTime_lo _), hw.spaced e p hp]
    rw [pushTime_off hy]
  unspaced e p hp y t := by
    by_cases hy : y ∈ range (f p).f
    · obtain ⟨x, rfl⟩ := hy
      rw [pushTime_on, pushTime_on, hw.unspaced e p hp, (hw.ends hp).east (inverseTime_hi _)]
    rw [pushTime_off hy, pushTime_off hy]
  bare e p hp y t := by
    by_cases hy : y ∈ range (f p).f
    · obtain ⟨x, rfl⟩ := hy
      rw [pushTime_on, hw.bare e p hp]
    rw [pushTime_off hy]

end PhaseLogFamily

variable {P Q : Topology.Prism}

def PhaseLogPiecewiseSmooth (h : PhaseMode) (m : Mode) (P : Topology.Prism) (K : P → LogField Y) :
    Prop :=
  ∀ᶠ p in plotFilter P.s, PhaseLogFamily h m p.P p.s (K ∘ p.r)

def pushLog (b : RectPrism P X Y) : (P → LogField X) →+ (P → LogField Y) where
  toFun K p := pushTime (b.placementPrism.atPt p) (b.height.get p) 0 (K p)
  map_zero' := funext fun _ => pushTime_const ..
  map_add' K L := funext fun p => by
    have := pushTime_map₂ (b.placementPrism.atPt p) (b.height.get p) 0 0 (· + ·) (K p) (L p)
    rw [add_zero] at this
    exact this

theorem pushLog_refl (K : P → LogField X) : pushLog (.refl ..) K = K :=
  funext fun _ => pushTime_refl ..

theorem pushLog_seq {Z : Manifold.Collars.OrientedManifold 2} (a : RectPrism P X Y)
    (b : RectPrism P Y Z) (K : P → LogField X) :
    pushLog (a.seq b) K = pushLog b (pushLog a K) :=
  funext fun _ => pushTime_seq ..

def reverseLog : (P → LogField X) →+ (P → LogField X) where
  toFun K p := (K p).rev
  map_zero' := by
    funext p y t
    simp [LogField.rev]
  map_add' := by
    intros; funext p y t
    simp only [LogField.rev, Pi.add_apply]
    ring

def endValue : (P → LogField X) →+ (P → LogField X) where
  toFun K p := (K p).erase
  map_zero' := rfl
  map_add' _ _ := rfl

def pullLog (r : Q ⟶ P) : (P → LogField X) →+ (Q → LogField X) where
  toFun K q := K (r q)
  map_zero' := rfl
  map_add' _ _ := rfl

namespace PhaseLogPiecewiseSmooth

variable {K L : P → LogField Y}

theorem zero : PhaseLogPiecewiseSmooth h m P (0 : P → LogField Y) :=
  Eventually.of_forall fun _ => .zero

theorem add (hk : PhaseLogPiecewiseSmooth h m P K) (hl : PhaseLogPiecewiseSmooth h m P L) :
    PhaseLogPiecewiseSmooth h m P (K+L) :=
  (hk.and hl).mono fun _ he => he.1.add he.2

theorem rev (hk : PhaseLogPiecewiseSmooth h m P K) : PhaseLogPiecewiseSmooth h m P (reverseLog K) :=
  hk.mono fun _ g => g.rev

theorem erase (hk : PhaseLogPiecewiseSmooth h m P K) :
    PhaseLogPiecewiseSmooth h .unspaced P (endValue K) :=
  hk.mono fun _ g => g.erase

theorem pull (hk : PhaseLogPiecewiseSmooth h m P K) (r : Q ⟶ P) :
    PhaseLogPiecewiseSmooth h m Q (pullLog r K) :=
  (plotFilter_reindex (Topology.Prism.piecewiseLinear r)).eventually hk

theorem pushLog (hk : PhaseLogPiecewiseSmooth h m P K) (b : RectPrism P Y X) :
    PhaseLogPiecewiseSmooth h m P (Cylinder.pushLog b K) := by
  unfold PhaseLogPiecewiseSmooth
  filter_upwards [hk, b.placementPrism.piecewiseSmooth, height_plotFilter b.height] with p hw hf hb
  exact hw.pushTime p.cp hf hb

theorem ends (hk : PhaseLogPiecewiseSmooth h m P K) (p : P) : ConstantOutside (K p) :=
  (at_plotFilter p hk).ends (show (0 : ℝ) ∈ (atTestPlot p).s from rfl)

theorem spaced (hk : PhaseLogPiecewiseSmooth h .spaced P K) (p : P) (y : Y.X) : K p y (-1) = 0 :=
  (at_plotFilter p hk).spaced rfl (0 : ℝ) rfl y

theorem unspaced (hk : PhaseLogPiecewiseSmooth h .unspaced P K) (p : P) (y : Y.X) (t : ℝ) :
    K p y t = K p y 1 :=
  (at_plotFilter p hk).unspaced rfl (0 : ℝ) rfl y t

theorem bare (hk : PhaseLogPiecewiseSmooth .bare m P K) : K = 0 :=
  funext fun p => funext fun y => funext fun t =>
    (at_plotFilter p hk).bare rfl (0 : ℝ) rfl y t

end PhaseLogPiecewiseSmooth

theorem pushLog_apply (b : RectPrism P X Y) (K : P → LogField X) (p : P) :
    pushLog b K p = pushTime (b.placementPrism.atPt p) (b.height.get p) 0 (K p) := rfl

theorem pushLog_east {K : P → LogField X} (hk : PhaseLogPiecewiseSmooth h m P K)
    (b : RectPrism P X Y) (p : P) (y : Y.X) :
    pushLog b K p y 1 = extendAlong (b.placementPrism.atPt p) 0 (fun x => K p x 1) y := by
  rw [pushLog_apply]
  by_cases hy : y ∈ range (b.placementPrism.atPt p).f
  · obtain ⟨x, rfl⟩ := hy
    rw [pushTime_on, extendAlong_on, (hk.ends p).east (inverseTime_hi _)]
  rw [pushTime_off hy, extendAlong_off hy]

theorem endValue_pushLog {K : P → LogField X} (hk : PhaseLogPiecewiseSmooth h m P K)
    (b : RectPrism P X Y) :
    endValue (pushLog b K) = pushLog b.erase (endValue K) := by
  funext p y t
  exact (pushLog_east hk b p y).trans
    (congrFun (congrFun (pushTime_const_time _ 1 0 (fun x => K p x 1)) y) t).symm

theorem reverseLog_pushLog {K : P → LogField X} (hk : PhaseLogPiecewiseSmooth h m P K)
    (b : RectPrism P X Y) :
    reverseLog (pushLog b K) = pushLog b.rev (reverseLog K) := by
  funext p y t
  change LogField.rev (pushLog b K p) y t = pushTime (b.placementPrism.atPt p)
    (flipLittleDisk (b.height.get p)) 0 (K p).rev y t
  rw [LogField.rev, pushLog_apply]
  by_cases hy : y ∈ range (b.placementPrism.atPt p).f
  · obtain ⟨x, rfl⟩ := hy
    rw [pushTime_on, pushTime_on, pushTime_on, pushTime_on, LogField.rev, inverseTime_flip, neg_neg,
      (hk.ends p).east (inverseTime_hi _), (hk.ends p).west (inverseTime_lo _)]
  simp [pushTime_off hy]

end

end OAI.Geometry.Skein.Cylinder
