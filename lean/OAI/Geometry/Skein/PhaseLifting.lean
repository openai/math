import OAI.Geometry.Skein.PhasedTangle.BoundaryExtension
import OAI.Geometry.Skein.PhasedTangle.Plots
import OAI.Topology.AffinePlot.SectionExtension
import OAI.Topology.HermitianLine.Degree

/-!
Local sections and gauge shifts lift families of tangles to phase-decorated families.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Geometry.Skein.PhasedTangle
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily
  OAI.Topology.AffinePlot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E}

variable {k n : ℕ} {M : Manifold.Collars.CollaredPiece 2}

section Tail
variable {T : Type} {s t : Set T} {N : Manifold.Collars.CollaredPiece n}

structure PhaseTail (s : Set T) (b : T → N.bd.X → Circle) (f : T × N.inside.X → Circle) :
    Prop where
  atInfinity_one : ∀ᶠ x in atInfinity N, ∀ p ∈ s, f (p, x) = 1
  collar : ∀ᶠ y in nearBoundary N, ∀ p ∈ s, f (p, N.body.innerCollar y) = b p y.1

variable {b : T → N.bd.X → Circle} {f g : T × N.inside.X → Circle}

lemma PhaseTail.exists (h : ∀ᶠ x in cocompact N.bd.X, ∀ p ∈ s, b p x = 1) :
    ∃ f, PhaseTail s b f := by
  classical
  let b' (x : N.bd.X) (p : T) := if p ∈ s then b p x else 1
  obtain ⟨f, hf, he⟩ := nearBoundary_extend N (a := 1) (p := b')
    (h.mono fun x hx => funext fun p => by by_cases hp : p ∈ s <;> simp [b', hp, hx p])
  exact ⟨(fun z => f z.2 z.1),
    hf.mono fun _ hx _ _ => congrFun hx _,
    he.mono fun _ hx p hp => (congrFun hx p).trans (ite_eq_left hp)⟩

lemma PhaseTail.mono (hf : PhaseTail s b f) (i : t ⊆ s) : PhaseTail t b f :=
  ⟨hf.atInfinity_one.mono fun _ hx _ hp => hx _ (i hp),
   hf.collar.mono fun _ hx _ hp => hx _ (i hp)⟩

lemma PhaseTail.congr (hf : PhaseTail s b f)
    (e : ∀ᶠ x in cocompact N.inside.X, ∀ p ∈ s, g (p, x) = f (p, x)) :
    PhaseTail s b g :=
  ⟨((e.filter_mono (atInfinity_le N)).and hf.atInfinity_one).mono fun _ hx p hp =>
      (hx.1 p hp).trans (hx.2 p hp),
   (((nearBoundary_tends N).eventually e).and hf.collar).mono fun _ hx p hp =>
      (hx.1 p hp).trans (hx.2 p hp)⟩

end Tail

section Piece

variable {P : OpenManifold k} {s : Set P.X}

lemma fiber_strip (N : Manifold.Collars.CollaredPiece n) {z : P.X × (N.bd.X × OpenUnit)}
    (hz : z.1 ∈ s) :
    FiberwiseDiffeoAt P (CollarDomain N) (Inner N) (N.body.innerCollar ∘ Prod.snd) s z :=
  ⟨hz, ((strip_here N _).smoothAt.comp smoothAt_snd).smoothGermWithin, strip_here N _⟩

variable {c : P.X → Background .lifted M} {a : ∀ p, DecoratedTangle (c p).forget}
         {f : P.X × M.inside.X → Circle}

lemma compatibleAt_collar {h : PhaseMode} {N : Manifold.Collars.CollaredPiece n}
    {a : P.X → Field (Inner N)} {d : P.X → Field N.bd}
    {L : P.X → N.inside.X → LocalPhases} {B : P.X → N.bd.X → LocalPhases}
    (hd : CompatibleFamily h P N.bd s B d)
    (ed : ∀ᶠ y in nearBoundary N, ∀ p ∈ s, MatchesBoundary N (d p) (a p) y)
    (eB : ∀ᶠ y in nearBoundary N, ∀ p ∈ s, L p (N.body.innerCollar y) = B p y.1) :
    ∀ᶠ y in nearBoundary N, ∀ p ∈ s,
      FamilyCompatibleAt h P (Inner N) s L a (Prod.fst ⁻¹' s) (p, N.body.innerCollar y) := by
  filter_upwards [near_nearBoundary ed, near_nearBoundary eB] with y h₁ h₂
  intro p hp
  let z := (p, y)
  have hf := fiber_strip N (z := z) hp
  refine compatibleAt_rise (L := fun q y => L q (N.body.innerCollar y)) hf
    (area hp) hf.map GaugeAt.refl ?_
  have ht : FamilyCompatibleAt h P (CollarDomain N) s (fun q y => B q y.1)
      (familyGaugePull (CollarDomain N) (Prod.fst ∘ Prod.snd) 1 d) (Prod.fst ⁻¹' s) z := by
    refine FamilyCompatibleAt.pull (hd _ hp) (area hp)
      ((smoothAt_fst.comp smoothAt_snd).smoothGermWithin)
      self_mem_nhdsWithin GaugeAt.refl (fun hm => ?_)
    change Surjective (pullFrame (CollarDomain N) Prod.fst (d p).frame y)
    rw [pullFrame_fst]
    exact ((hd (p, y.1) hp).regularFrame.surjective hp hm).comp (fun v => ⟨(v, 0), rfl⟩)
  have snd : Tendsto Prod.snd (fiberNhds s z) (𝓝 y) := continuous_snd.continuousWithinAt
  exact ht.congr (area hp)
    (((snd.eventually h₂).and self_mem_nhdsWithin).mono fun _ hk => (hk.1 _ hk.2).symm)
    (((snd.eventually h₁).and self_mem_nhdsWithin).mono fun _ hk => (hk.1 _ hk.2).symm)

lemma compatibleAt_atInfinity {h : PhaseMode} {N : Manifold.Collars.CollaredPiece n}
    {a : P.X → Field (Inner N)} {L : P.X → N.inside.X → LocalPhases}
    (ea : ∀ᶠ x in atInfinity N, ∀ p ∈ s, a p x = 0)
    (eL : ∀ᶠ x in atInfinity N, ∀ p ∈ s, L p x = 1) :
    ∀ᶠ x in atInfinity N, ∀ p ∈ s,
      FamilyCompatibleAt h P (Inner N) s L a (Prod.fst ⁻¹' s) (p, x) := by
  filter_upwards [near_atInfinity ea, near_atInfinity eL] with x h₁ h₂
  intro p hp
  have snd : Tendsto Prod.snd (fiberNhds s (p, x)) (𝓝 x) := continuous_snd.continuousWithinAt
  exact (compatible_zero.toFamily (W := univ) (area hp) (.of_forall fun _ => trivial)).congr
    (area hp)
    (((snd.eventually h₂).and self_mem_nhdsWithin).mono fun _ hk => (hk.1 _ hk.2).symm)
    (((snd.eventually h₁).and self_mem_nhdsWithin).mono fun _ hk => (hk.1 _ hk.2).symm)

abbrev decoratedTangleLine (P : OpenManifold k) (s : Set P.X)
    (c : P.X → Background .lifted M) (a : ∀ p, DecoratedTangle (c p).forget) :=
  line (fun z => (c z.1).phases z.2) * familyPhaseLine P (Inner M) s (fun p => (a p).tangle.w)

lemma decoratedTangleLine_locallyTrivial (hc : BackgroundFamilyOn P s c)
    (ha : DecoratedTangleFamilyOn P s a) :
    (decoratedTangleLine P s c a).LocallyTrivialOn (Prod.fst ⁻¹' s) :=
  hc.regularBackground.reg.locallyTrivial.mul (RegularFamily.bundleOn
      (fun z hz => (ha.compatible z hz).regularFrame))

lemma decoratedTangleLine_tail (hc : BackgroundFamilyOn P s c) (ha : DecoratedTangleFamilyOn P s a)
    (hf : PhaseTail s (fun p => (c p).boundary.phase) f) :
    ∀ᶠ x in cocompact M.inside.X, ∀ p ∈ s,
      (decoratedTangleLine P s c a).SectionWithinAt f (Prod.fst ⁻¹' s) (p, x) := by
  let b p := makeField (a p).tangle.w (fun x => f (p, x))
  have eb : ∀ᶠ x in atInfinity M, ∀ p ∈ s, b p x = 0 :=
    (ha.trivialAtInfinity.and hf.atInfinity_one).mono fun _ hx _ hp =>
      Fiber.ext (by have eq := congrArg Fiber.frame (hx.1 _ hp); exact eq) (hx.2 _ hp)
  have ed : ∀ᶠ y in nearBoundary M, ∀ p ∈ s, MatchesBoundary M (c p).boundary.field (b p) y :=
    (ha.collar.and hf.collar).mono fun _ hx _ hp =>
      MatchesBoundary.sep.mpr ⟨(MatchesBoundary.sep.mp (hx.1 _ hp)).1, hx.2 _ hp⟩
  exact (off_compact M (compatibleAt_atInfinity eb hc.trivialAtInfinity)
    (compatibleAt_collar hc.boundary.compatible ed hc.collar)).mono fun _ hx p hp => (hx p hp).phased rfl

lemma decoratedTangleLine_mono (ha : DecoratedTangleFamilyOn P s a) {t : Set P.X} (i : t ⊆ s) :
    (decoratedTangleLine P s c a).EqOn (decoratedTangleLine P t c a) (Prod.fst ⁻¹' t) :=
  (Line.EqOn.refl _ _).mul (fun z hz =>
    (ha.compatible z (i hz)).regularFrame.view_congr hz
      (mem_of_superset self_mem_nhdsWithin i)
      (.of_forall fun _ => rfl) self_mem_nhdsWithin)

lemma decoratedTangleLine_inter {t : Set P.X} (ha : DecoratedTangleFamilyOn P s a)
    (ha' : DecoratedTangleFamilyOn P t a) :
    (decoratedTangleLine P s c a).EqOn (decoratedTangleLine P t c a) (Prod.fst ⁻¹' (s ∩ t)) :=
  (decoratedTangleLine_mono ha inter_subset_left).trans
    (decoratedTangleLine_mono ha' inter_subset_right).symm

lemma decoratedTangleLine_slice (ha : DecoratedTangleFamilyOn P s a) {p : P.X} (hp : p ∈ s) :
    (decoratedTangleLine P s c a).pull (Prod.mk p) =
      line (c p).phases * phaseLine (Inner M) (a p).tangle.w := by
  have ct : Continuous (Prod.mk p : M.inside.X → _) :=
    continuous_const.prodMk continuous_id
  rw [decoratedTangleLine, Line.pull_mul ct]
  exact Line.eqOn_univ.mp ((line_comp _ ct.continuousOn).symm.mul
    (fun x _ => (ha.compatible (p, x) hp).regularFrame.phaseLine_slice hp))

lemma decoratedTangleLine_start (ha : DecoratedTangleFamilyOn P s a)
    (hf : PhaseTail s (fun p => (c p).boundary.phase) f)
    {p : P.X} (hp : p ∈ s) (w : DecoratedTangle (c p)) (e : w.forget = a p) :
    Matches ((decoratedTangleLine P s c a).pull (Prod.mk p)) (f ∘ Prod.mk p) w.phase := by
  rw [decoratedTangleLine_slice ha hp, ← e]
  refine ⟨fun x => (w.compatible x).phased rfl, off_compact M ?_ ?_⟩
  · filter_upwards [hf.atInfinity_one, w.trivialAtInfinity] with x hx h
    exact Eq.trans (show w.phase x = 1 by have t := congrArg Fiber.phase h; exact t) (hx p hp).symm
  · filter_upwards [hf.collar, w.collar] with y hy h
    exact (MatchesBoundary.sep.mp h).2.trans (hy p hp).symm

lemma decoratedTangleLine_solution (ha : DecoratedTangleFamilyOn P s a)
    (hf : PhaseTail s (fun p => (c p).boundary.phase) f)
    (o : (decoratedTangleLine P s c a).SectionOn f (Prod.fst ⁻¹' s))
    {p : P.X} (hp : p ∈ s) :
    ∃ w : DecoratedTangle (c p), w.forget = a p ∧ w.phase = f ∘ Prod.mk p := by
  let w : DecoratedTangle (c p) :=
    { tangle := (a p).tangle
      phase := f ∘ Prod.mk p
      compatible := fun x => ⟨((a p).compatible x).regularFrame, by simp, fun _ => by
        have r := o.pull (p := Prod.mk p)
          ((continuous_const (y := p)).prodMk continuous_id |>.continuousOn)
          (show MapsTo (Prod.mk p) univ _ from fun _ _ => hp)
        rw [decoratedTangleLine_slice ha hp] at r
        exact r x trivial⟩
      trivialAtInfinity := ((a p).trivialAtInfinity.and hf.atInfinity_one).mono fun _ hx =>
        Fiber.ext (by have eq := congrArg Fiber.frame hx.1; exact eq) (hx.2 _ hp)
      collar := ((a p).collar.and hf.collar).mono fun _ hy =>
        MatchesBoundary.sep.mpr ⟨(MatchesBoundary.sep.mp hy.1).1, hy.2 _ hp⟩ }
  exact ⟨w, DecoratedTangle.unphased_ext rfl, rfl⟩

lemma decoratedTangleLine_familyOn (hc : BackgroundFamilyOn P s c)
    (ha : DecoratedTangleFamilyOn P s a)
    (hf : PhaseTail s (fun p => (c p).boundary.phase) f)
    (o : (decoratedTangleLine P s c a).SectionOn f (Prod.fst ⁻¹' s))
    {w : ∀ p, DecoratedTangle (c p)} (e : ∀ p, (w p).forget = a p)
    (ef : ∀ p ∈ s, (w p).phase = f ∘ Prod.mk p) :
    DecoratedTangleFamilyOn P s w := by
  rw [← funext e] at ha o
  refine ⟨hc, fun z hz => ⟨(ha.compatible z hz).regularFrame, by simp, fun _ =>
    o.congr (fun y hy => congrFun (ef y.1 hy) y.2) z hz⟩, ?_, ?_⟩
  · filter_upwards [ha.trivialAtInfinity, hf.atInfinity_one] with x hx h p hp
    have eq := congrArg Fiber.frame (hx p hp)
    exact Fiber.ext eq ((congrFun (ef p hp) x).trans (h p hp))
  · filter_upwards [ha.collar, hf.collar] with y hy h p hp
    exact MatchesBoundary.sep.mpr ⟨(MatchesBoundary.sep.mp (hy p hp)).1,
      (congrFun (ef p hp) _).trans (h p hp)⟩

end Piece

section
variable {h : PhaseMode}

lemma Retracts.boundaryPlot
    {A : OpenManifold 2}
    {w : s → Boundary h A}
    {ρ : E → s} (hρ : Retracts ρ) :
    BoundaryPlot w ↔ ∀ᶠ q in cover s, BoundaryFamilyOn (vec E) q.v (fun x => w (ρ x)) := by
  unfold BoundaryPlot
  apply eventually_congr
  apply Eventually.of_forall
  intro q
  have eq : q.i = fun x : q.v => ρ x := funext fun x => (hρ (q.i x)).symm
  rw [eq]
  exact ⟨fun h => .of_family h, fun h => h.family⟩

lemma Retracts.backgroundPlot
    {w : s → Background h M}
    {ρ : E → s} (hρ : Retracts ρ) :
    BackgroundPlot w ↔ ∀ᶠ q in cover s, BackgroundFamilyOn (vec E) q.v (fun x => w (ρ x)) := by
  unfold BackgroundPlot
  apply eventually_congr
  apply Eventually.of_forall
  intro q
  have eq : q.i = fun x : q.v => ρ x := funext fun x => (hρ (q.i x)).symm
  rw [eq]
  exact ⟨fun h => .of_family h, fun h => h.family⟩

lemma Retracts.decoratedTanglePlot
    {c : s → Background h M}
    {w : ∀ p, DecoratedTangle (c p)}
    {ρ : E → s} (hρ : Retracts ρ) :
    DecoratedTanglePlot w ↔ ∀ᶠ q in cover s, DecoratedTangleFamilyOn (vec E) q.v
      (fun x => w (ρ x)) := by
  unfold DecoratedTanglePlot
  apply eventually_congr
  apply Eventually.of_forall
  intro q
  have eq : q.i = fun x : q.v => ρ x := funext fun x => (hρ (q.i x)).symm
  rw [eq]
  exact ⟨fun h => .of_family h, fun h => h.family⟩

lemma Retracts.insertionPlot
    {ι : Type}
    {N : ι → Manifold.Collars.CollaredPiece 2}
    {b : s → ∀ i, Background h (N i)}
    {c : s → Background h M}
    {w : ∀ p, Insertion (b p) (c p)}
    {ρ : E → s} (hρ : Retracts ρ) :
    InsertionPlot w ↔ ∀ᶠ q in cover s, InsertionFamilyOn (vec E) q.v (fun x => w (ρ x)) := by
  unfold InsertionPlot
  apply eventually_congr
  apply Eventually.of_forall
  intro q
  have eq : q.i = fun x : q.v => ρ x := funext fun x => (hρ (q.i x)).symm
  rw [eq]
  exact ⟨fun h => .of_family h, fun h => h.family⟩

end

open OAI.Topology.HermitianLine.Hc

variable {c : s → Background .lifted M} {a : ∀ p, DecoratedTangle (c p).forget}

theorem DecoratedTanglePlot.lift_core (hs : Cell s)
    (hc : BackgroundPlot c) (ha : DecoratedTanglePlot a)
    (p : s) (Q : (M.inside.X → Circle) → Prop)
    (hp : (∃ w : DecoratedTangle (c p), w.forget = a p ∧ Q w.phase) ∨
      (Subsingleton (Hc M.inside.X 2) ∧ ∀ v, Q v)) :
    ∃ l : ∀ p, DecoratedTangle (c p), DecoratedTanglePlot l ∧ (∀ p, (l p).forget = a p) ∧
      Q (l p).phase := by
  let := locallyCompact_interior M.inside
  obtain ⟨ρ, hρ⟩ := exists_retract hs.nonempty
  let good (q : Piece s) :=
    BackgroundFamilyOn (vec E) q.v (fun x => c (ρ x)) ∧ DecoratedTangleFamilyOn (vec E) q.v (fun x => a (ρ x))
  have hg : ∀ᶠ q in cover s, good q :=
    (hρ.backgroundPlot.mp hc).and (hρ.decoratedTanglePlot.mp ha)
  have ht : ∀ᶠ x in cocompact M.bd.X, ∀ e ∈ s, (c (ρ e)).boundary.phase x = 1 := by
    apply cover_tail hs
    exact hg.mono fun _ h => h.1.boundary.trivialAtInfinity.mono fun _ hx e he => by
      have t := congrArg Fiber.phase (hx e he).2
      exact t
  obtain ⟨f, hf⟩ := PhaseTail.exists ht
  let L (q : Piece s) := decoratedTangleLine (vec E) q.v (fun x => c (ρ x)) (fun x => a (ρ x))
  obtain ⟨v, o, t, r⟩ := patch_lines hs hg (L := L) (f := f)
    (fun q h => .of_tail (decoratedTangleLine_locallyTrivial h.1 h.2) (decoratedTangleLine_tail h.1 h.2 (hf.mono q.sub)))
    (fun _ h _ k => decoratedTangleLine_inter h.2 k.2) p Q (by
      intro q h m
      have hp' := hp
      conv at hp' => lhs; rw [← hρ p]
      exact hp'.imp (fun ⟨w, e, r⟩ => ⟨_, decoratedTangleLine_start h.2 (hf.mono q.sub) m w e, r⟩) id)
  have hv := hf.congr t
  have solve :
      ∀ e ∈ s, ∃ w : DecoratedTangle (c (ρ e)), w.forget = a (ρ e) ∧ w.phase = v ∘ Prod.mk e :=
    cover_all hs (hg.mono fun q h _ he => decoratedTangleLine_solution h.2 (hv.mono q.sub) (o q h) he)
  have solve' (x : s) :
      ∃ w : DecoratedTangle (c x), w.forget = a x ∧ w.phase = v ∘ Prod.mk x.val := by
    have t := solve x x.prop
    rwa [hρ x] at t
  choose l e g using solve'
  refine ⟨l, hρ.decoratedTanglePlot.mpr ?_, e, (g p).symm ▸ r⟩
  exact hg.mono fun q h => decoratedTangleLine_familyOn h.1 h.2 (hv.mono q.sub) (o q h)
    (fun _ => e _)
    (fun x hx => by rw [g, hρ.fix (q.sub hx)])

/-- Lifts over the prism exist through any given lift at one parameter value. -/
theorem DecoratedTanglePlot.lift (hs : Cell s)
    (hc : BackgroundPlot c) (ha : DecoratedTanglePlot a)
    (p : s) (w : DecoratedTangle (c p)) (e : w.forget = a p) :
    ∃ l : ∀ p, DecoratedTangle (c p), DecoratedTanglePlot l ∧ (∀ p, (l p).forget = a p) ∧ l p =
      w := by
  obtain ⟨l, h, g, u⟩ := ha.lift_core hs hc p (· = w.phase) (.inl ⟨w, e, rfl⟩)
  have eq := congrArg (fun v : DecoratedTangle (c p).forget => v.field.frame) ((g p).trans e.symm)
  exact ⟨l, h, g, DecoratedTangle.ext (Field.ext eq u)⟩

theorem DecoratedTanglePlot.lift_vanish (hs : Cell s)
    (hc : BackgroundPlot c) (ha : DecoratedTanglePlot a)
    (hv : Subsingleton (Hc M.inside.X 2)) :
    ∃ l : ∀ p, DecoratedTangle (c p), DecoratedTanglePlot l ∧ ∀ p, (l p).forget = a p :=
  let ⟨l, h, g, _⟩ := ha.lift_core hs hc ⟨_, hs.nonempty.choose_spec⟩ (fun _ => True)
    (.inr ⟨hv, fun _ => trivial⟩)
  ⟨l, h, g⟩

theorem lift_vanish (hv : Subsingleton (Hc M.inside.X 2)) (c : Background .lifted M)
    (a : Undecorated c) :
    ∃ w : DecoratedTangle c, w.tangle = a := by
  have hs : Cell ({0} : Set ℝ) := ⟨singleton_nonempty _, isCompact_singleton, convex_singleton _⟩
  obtain ⟨l, _, g⟩ :=
    DecoratedTanglePlot.lift_vanish hs (BackgroundPlot.const c) (DecoratedTanglePlot.const
        (unphasedDecoratedTangle _ a)) hv
  exact ⟨_, congrArg DecoratedTangle.tangle (g ⟨0, rfl⟩)⟩

end Geometry.Skein.PhasedTangle
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Geometry.Skein.PhasedTangle
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily
  OAI.Topology.AffinePlot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E}

def gaugeShifts (M : Manifold.Collars.CollaredPiece 2) : Subgroup (M.inside.X → Circle) where
  carrier := {g | Continuous g ∧ g =ᶠ[cocompact M.inside.X] 1}
  one_mem' := ⟨continuous_const, .refl ..⟩
  mul_mem' hx hy := ⟨hx.1.mul hy.1, by simpa only [mul_one] using hx.2.mul hy.2⟩
  inv_mem' hx := ⟨hx.1.inv, by simpa only [inv_one] using hx.2.inv⟩

def GaugeShift (M : Manifold.Collars.CollaredPiece 2) := ↥(gaugeShifts M)
deriving CommGroup

variable {M : Manifold.Collars.CollaredPiece 2} {k : ℕ}

def GaugeShift.phase (r : GaugeShift M) : M.inside.X → Circle := r.1

lemma GaugeShift.continuous (r : GaugeShift M) : Continuous r.phase := r.2.1

lemma GaugeShift.compactlySupported (r : GaugeShift M) : r.phase =ᶠ[cocompact M.inside.X] 1 := r.2.2

def GaugeShift.mk (g : M.inside.X → Circle) (c : Continuous g)
    (t : g =ᶠ[cocompact M.inside.X] 1) : GaugeShift M := ⟨g, c, t⟩

lemma GaugeShift.ext {r q : GaugeShift M} (e : r.phase = q.phase) : r = q := Subtype.ext e

section Point
variable {c : Background .lifted M}

def gaugeShift (r : GaugeShift M) (a : DecoratedTangle c) : DecoratedTangle c where
  tangle := a.tangle
  phase := r.phase * a.phase
  compatible x := ⟨(a.compatible x).regularFrame, by simp, fun _ => by
    change (line c.phases * phaseLine (Inner M) a.tangle.w).SectionAt (r.phase * a.phase) x
    rw [← one_mul (line c.phases * _)]
    exact (Line.has_one.mpr r.continuous x).mul ((a.compatible x).phased rfl)⟩
  trivialAtInfinity := by
    filter_upwards [a.trivialAtInfinity, r.compactlySupported.filter_mono (atInfinity_le M)] with x
      hx hr
    have h := congrArg Fiber.frame hx
    refine Fiber.ext h ?_
    change r.phase x * a.phase x = 1
    rw [hr, Pi.one_apply, one_mul]
    have t := congrArg Fiber.phase hx
    exact t
  collar := by
    filter_upwards [a.collar, (nearBoundary_tends M).eventually r.compactlySupported] with z hz hr
    refine MatchesBoundary.sep.mpr ⟨(MatchesBoundary.sep.mp hz).1, ?_⟩
    change r.phase _ * a.phase _ = _
    rw [hr, Pi.one_apply, one_mul]
    exact (MatchesBoundary.sep.mp hz).2

lemma gaugeShift_one (a : DecoratedTangle c) : gaugeShift 1 a = a :=
  DecoratedTangle.ext (Field.ext rfl (show 1 * a.phase = _ from one_mul _))

lemma gaugeShift_mul (r q : GaugeShift M) (a : DecoratedTangle c) :
    gaugeShift (r*q) a = gaugeShift r (gaugeShift q a) :=
  DecoratedTangle.ext (Field.ext rfl (mul_assoc r.phase q.phase a.phase))

/-- Difference, oriented from x to y. -/
def delta (x y : DecoratedTangle c) (e : x.forget = y.forget) : GaugeShift M :=
  .mk (y.phase / x.phase) (by
    have h : (line c.phases * phaseLine (Inner M) x.forget.tangle.w).IsSection y.phase := by
      rw [e]
      exact fun z => (y.compatible z).phased rfl
    exact h.continuous (fun z => (x.compatible z).phased rfl))
    ((y.agree x).mono fun _ hz => div_eq_one.mpr (by have t := congrArg Fiber.phase hz; exact t))

lemma gaugeShift_delta (x y : DecoratedTangle c) (e : x.forget = y.forget) :
    gaugeShift (delta x y e) x = y := by
  have t := congrArg (fun v : DecoratedTangle c.forget => v.field.frame) e
  exact DecoratedTangle.ext (Field.ext t (div_mul_cancel y.phase x.phase))

lemma gaugeShift_free (x : DecoratedTangle c) : Injective (fun r => gaugeShift r x) :=
  fun _ _ e => GaugeShift.ext (mul_right_cancel (b := x.phase) (congrArg DecoratedTangle.phase e))

def gaugeShiftInsertion (r : GaugeShift M) (c : Background .lifted M) :
    Insertion (fun _ : Unit => c) c where
  placements _ := .refl _
  disjoint_ranges := fun _ _ h => (h (Subsingleton.elim ..)).elim
  insertRaw a := a ()
  pull_insertRaw _ _ := pullFrame_id _
  insertRaw_eq_off _ _ _ hx := (hx (mem_iUnion.mpr ⟨(), _, rfl⟩)).elim
  gauges _ := r.phase
  gaugeOn _ := ⟨by simp,fun _ => by
    change (line c.phases / line c.phases).SectionOn r.phase univ
    rw [div_self']
    exact (Line.has_one.mpr r.continuous).on _⟩
  insert a := gaugeShift r (a ())
  underlying_insert _ := rfl
  pull_insert a _ := Field.ext (pullFrame_id _) (mul_div_cancel_left _ (a ()).phase)
  insert_eq_off _ _ _ hx := (hx (mem_iUnion.mpr ⟨(), _, rfl⟩)).elim

end Point

section PP
variable {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']

structure GaugeShiftPlot (r : T → GaugeShift M) : Prop where
  continuous : Continuous (fun z : T × M.inside.X => (r z.1).phase z.2)
  tail : ∀ᶠ x in cocompact M.inside.X, ∀ p, (r p).phase x = 1

lemma GaugeShiftPlot.const (r : GaugeShift M) : GaugeShiftPlot (fun _ : T => r) :=
  ⟨r.continuous.comp continuous_snd, r.compactlySupported.mono fun _ hx _ => hx⟩

variable {r q : T → GaugeShift M}

lemma GaugeShiftPlot.mul (hr : GaugeShiftPlot r) (hq : GaugeShiftPlot q) : GaugeShiftPlot (r*q) :=
  ⟨hr.continuous.mul hq.continuous, (hr.tail.and hq.tail).mono fun _ hx p =>
    (congrArg₂ (· * ·) (hx.1 p) (hx.2 p)).trans (one_mul _)⟩

end PP

section Wide
variable {P : OpenManifold k} {s : Set P.X}
         {c : P.X → Background .lifted M} {r : P.X → GaugeShift M}

structure GaugeShiftFamilyOn {T : Type} [TopologicalSpace T] (s : Set T) (r : T → GaugeShift M) :
    Prop where
  continuous : ContinuousOn (fun z : T × M.inside.X => (r z.1).phase z.2) (Prod.fst ⁻¹' s)
  tail : ∀ᶠ x in cocompact M.inside.X, ∀ p ∈ s, (r p).phase x = 1

lemma GaugeShiftFamilyOn.comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}
    {r : X → GaugeShift M} (hr : GaugeShiftFamilyOn s r)
    {i : Y → X} {t : Set Y} (hi : ContinuousOn i t) (hm : MapsTo i t s) :
    GaugeShiftFamilyOn t (r ∘ i) :=
  ⟨hr.continuous.comp
      ((hi.comp continuousOn_fst (fun _ => id)).prodMk continuousOn_snd) (fun _ hz => hm hz),
    hr.tail.mono fun _ hx _ hp => hx _ (hm hp)⟩

lemma GaugeShiftPlot.familyOn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {r : X → GaugeShift M} (hr : GaugeShiftPlot r)
    {i : Y → X} {t : Set Y} (hi : ContinuousOn i t) :
    GaugeShiftFamilyOn t (r ∘ i) :=
  have h : GaugeShiftFamilyOn univ r :=
    ⟨hr.continuous.continuousOn, hr.tail.mono fun _ hx p _ => hx p⟩
  h.comp hi (mapsTo_univ ..)

lemma GaugeShiftFamilyOn.gaugeShift (hr : GaugeShiftFamilyOn s r)
    {a : ∀ p, DecoratedTangle (c p)} (ha : DecoratedTangleFamilyOn P s a) :
    DecoratedTangleFamilyOn P s (fun p => gaugeShift (r p) (a p)) := by
  refine ha.of_near ?_ (fun z hz => ⟨(ha.compatible z hz).regularFrame, by simp, fun _ => ?_⟩)
  · filter_upwards [hr.tail] with x hx p hp
    refine Fiber.ext rfl ?_
    change (r p).phase x * _ = _
    rw [hx p hp, one_mul]
  · change (decoratedTangleLine P s c (fun p => (a p).forget)).SectionWithinAt _ _ _
    rw [← one_mul (decoratedTangleLine P s c _)]
    exact (Line.on_one.mpr hr.continuous z hz).mul ((ha.compatible z hz).phased rfl)

lemma GaugeShiftFamilyOn.insertion (hr : GaugeShiftFamilyOn s r) (hc : BackgroundFamilyOn P s c) :
    InsertionFamilyOn P s (fun p => gaugeShiftInsertion (r p) (c p)) where
  dom _ := hc
  cod := hc
  smooth _ _ _ := smoothAt_snd.smoothGermWithin
  gauge _ := ⟨by simp,fun _ => by
    let L := line (fun z : P.X × M.inside.X => (c z.1).phases z.2)
    change (L / L).SectionOn _ _
    rw [div_self']
    exact Line.on_one.mpr hr.continuous⟩
  insertRaw_familyOn _ _ _ ha := ha ()
  insert_familyOn hi _ _ ha :=
    (hr.comp (fun x hx => (hi.smooth x hx).continuous hx) hi.maps).gaugeShift (ha ())

lemma DecoratedTangleFamilyOn.delta {x y : ∀ p, DecoratedTangle (c p)}
    (hx : DecoratedTangleFamilyOn P s x) (hy : DecoratedTangleFamilyOn P s y)
    (e : ∀ p, (x p).forget = (y p).forget) :
    GaugeShiftFamilyOn s (fun p => delta (x p) (y p) (e p)) where
  tail := (hy.agree hx).mono fun _ h p hp =>
    div_eq_one.mpr (by have t := congrArg Fiber.phase (h p hp); exact t)
  continuous z hz := by
    have h : (decoratedTangleLine P s c (fun p => (x p).forget)).SectionWithinAt
        (fun y' => (y y'.1).phase y'.2) (Prod.fst ⁻¹' s) z := by
      rw [funext e]
      exact (hy.compatible z hz).phased rfl
    exact h.continuous ((hx.compatible z hz).phased rfl)

end Wide

lemma continuousOn_retract {X : Type} [TopologicalSpace X] {s : Set X} {ρ : X → s}
    (hρ : Retracts ρ) : ContinuousOn ρ s :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_id.congr fun x => (hρ x).symm)

lemma GaugeShiftPlot.insertion {c : s → Background .lifted M} {r : s → GaugeShift M}
    (hr : GaugeShiftPlot r) (hc : BackgroundPlot c) :
    InsertionPlot (fun p => gaugeShiftInsertion (r p) (c p)) :=
  Eventually.mono hc fun q h _ hρ =>
    (hr.familyOn ((continuous_inclusion q.sub).comp_continuousOn
      (continuousOn_retract hρ))).insertion (h _ hρ)

lemma GaugeShiftPlot.gaugeShift {c : s → Background .lifted M} {r : s → GaugeShift M}
    {x : ∀ p, DecoratedTangle (c p)}
    (hr : GaugeShiftPlot r) (hx : DecoratedTanglePlot x) :
    DecoratedTanglePlot (fun p => gaugeShift (r p) (x p)) :=
  (hr.insertion hx.background).insert_plot _ (fun _ => hx)

omit [FiniteDimensional ℝ E] in
lemma cover_ct {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hs : Cell s) {f : E × X → Y}
    (h : ∀ᶠ q in cover s, ContinuousOn f (Prod.fst ⁻¹' q.v)) :
    ContinuousOn f (Prod.fst ⁻¹' s) := by
  suffices ∀ u, Covered (fun q : Piece s => ContinuousOn f (Prod.fst ⁻¹' q.v)) u →
      IsClosed u ∧ ContinuousOn f (Prod.fst ⁻¹' u) from
    (this _ (cover_iff.mp h hs.piece)).2
  intro u hu
  induction hu with
  | one q k => exact ⟨q.cell.compact.isClosed,k q Subset.rfl⟩
  | union _ _ i j =>
    exact ⟨i.1.union j.1, i.2.union_of_isClosed j.2
      (i.1.preimage continuous_fst) (j.1.preimage continuous_fst)⟩
  | empty => exact ⟨isClosed_empty,continuousOn_empty f⟩

lemma GaugeShiftFamilyOn.plot (hs : Cell s) {r : E → GaugeShift M}
    (hr : ∀ᶠ q in cover s, GaugeShiftFamilyOn q.v r) :
    GaugeShiftPlot (fun p : s => r p) where
  continuous := (cover_ct hs (hr.mono fun _ k => k.continuous)).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun z => z.1.prop)
  tail := (cover_tail hs (hr.mono fun _ k => k.tail)).mono fun _ h p => h _ p.prop

lemma DecoratedTanglePlot.delta {c : s → Background .lifted M} {x y : ∀ p, DecoratedTangle (c p)}
    (hx : DecoratedTanglePlot x) (hy : DecoratedTanglePlot y)
    (hs : Cell s) (e : ∀ p, (x p).forget = (y p).forget) :
    GaugeShiftPlot (fun p => delta (x p) (y p) (e p)) := by
  obtain ⟨ρ, hρ⟩ := exists_retract hs.nonempty
  let r p := PhasedTangle.delta (x p) (y p) (e p)
  change GaugeShiftPlot r
  rw [show r = fun p : s => (r ∘ ρ) p from funext fun p => congrArg r (hρ p).symm]
  apply GaugeShiftFamilyOn.plot hs
  filter_upwards [hρ.decoratedTanglePlot.mp hx, hρ.decoratedTanglePlot.mp hy] with q h k
  exact h.delta k (fun _ => e _)

end Geometry.Skein.PhasedTangle
end

end OAI
