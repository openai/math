module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Shade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TowerStamp

/-!
# Transport of event projections

An operation across matched slots respects the two colors cut
out by an event as soon as we can increment by the corresponding
two subpins on both sides. In particular we can use:

* all phase events with relations stable under all simultaneous increments;
* clopen place events with a `Shape`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge MeasureTheory Filter
open scoped Topology NNReal Cut

open P4 Across Log QSlot

/-! First, generic transport for a two-color decomposition. -/

section
variable {T C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} [F.Additive]
  {C' : Type*} [Category* C'] [Preadditive C']
  {F' : C' ⥤ D} [F'.Additive] [PreservesFiniteLimits F']
  {X : T ⥤ C} {Y : T ⥤ C'} {r} (f : Across F F' X Y r) {a b} (h : r a b)

omit [Preadditive C] [F.Additive]
  [Preadditive C'] [F'.Additive] [PreservesFiniteLimits F'] in
private lemma dark {p : Cut T} (h' : r (a+p) (b+p))
    {Z} {g : Z ⟶ (X ⋙ F).obj a} (d : Dark (X ⋙ F) p g) :
    Dark (Y ⋙ F') p (g ≫ f.app a b h) := by
  change (g ≫ _) ≫ F'.map _ = _
  erw [Category.assoc, ← f.naturality (stepR a p).le (stepR b p).le h h', ← Category.assoc]
  exact (congrArg (· ≫ f.app _ _ h') d.eq).trans (zero_comp ..)

private lemma shade {p q p' q' : Cut T} (hp : r (a+p) (b+p)) (hq : r (a+q) (b+q))
    {e : X ⟶ X} {e' : Y ⟶ Y} (s : Shade p q e) (s' : Shade p' q' e')
    (cp : CartSq Y p q') (cq : CartSq Y p' q) :
    F.map (e.app a) ≫ f.app a b h = f.app a b h ≫ F'.map (e'.app b) := by
  symm
  apply (s'.map F').piece (dark f h hp ((s.map F).left a)) _ (cp.map F') (cq.map F')
  simpa only [Preadditive.sub_comp, Category.id_comp] using dark f h hq ((s.map F).right a)

end

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
  {I : Type} [Finite I] [LinearOrder I]
  {M : Refinement R z p p} {n : ℕ} {B : AxBlock (Refinement.Axis z) I}
  {ps qs : List (Cut (RefTw p I))}

open Duration (piece)

private lemma cart (hr : Regular ((M.fplus n).mat B) qs)
    (i : I) (s : Set (Phase p)) (u v : Cut (Duration p)) :
    CartSq (QSlot ((M.fplus n).mat B) qs)
      (durationPin i (piece s u)) (durationPin i (piece sᶜ v)) := by
  let f (d : Cut (Duration p)) : Cut (RefinedPole p) :=
    ⟨RefinedPole.ofDuration d.val, map_nonneg _ d.2⟩
  have k : apart (f (piece s u)).val (f (piece sᶜ v)).val :=
    ⟨by simp [f], Duration.piece_apart disjoint_compl_right u v⟩
  exact (hr.crt ((M.fplus n).isSheaf B) (((M.fplus n).frame B).cr i k)).1

variable {D : Type*} [Category* D] [Abelian D]
  {R' : Realization} [R'.World] {z' : ℝ}
  {M' : Refinement R' z' p p} {B' : AxBlock (Refinement.Axis z') I}
  {F : Obj (RawOver (M.palettePlus n B.s)) ⥤ D} [F.Additive]
  [PreservesFiniteColimits F]
  {F' : Obj (RawOver (M'.palettePlus n B'.s)) ⥤ D} [F'.Additive] [PreservesFiniteLimits F']
  {r : MatchRel p I} (f : Motion M M' n B B' F F' r) {a b : RefTw p I}
  (h : Corners r ps qs a b) {i : I}
  (l : Live ((M.fplus n).mat B) [expPin p i 1] ps)
  (l' : Live ((M'.fplus n).mat B') [expPin p i 1] qs)
  (hr : Regular ((M'.fplus n).mat B') qs)
include hr

private lemma event_aux {s} (hs : MeasurableSet s) (u : Cut (Duration p))
    (k : Killed (QSlot ((M.fplus n).mat B) ps) (durationPin i u))
    (inc : ∀ t, t = s ∨ t = sᶜ →
      ∀ x y, r x y →
        r (x + (durationPin i (piece t u)).val) (y + (durationPin i (piece t u)).val)) :
    (charts I F).map ((TowerEnd.slot ps l ((M.phaseActions n B).event i s)).app a) ≫
      (f.qslot ps qs).app a b h =
    (f.qslot ps qs).app a b h ≫
      (charts I F').map ((TowerEnd.slot qs l' ((M'.phaseActions n B').event i s)).app b) := by
  obtain ⟨v,k'⟩ := exists_duration qs l'
  have sh := (M.phaseActions n B).toPhaseEvents.shaded i hs
  have sh' := (M'.phaseActions n B').toPhaseEvents.shaded i hs
  have : PreservesFiniteLimits (charts I F') := ⟨fun _ _ _ => inferInstance⟩
  exact shade _ h (h.add (inc s (.inl rfl))) (h.add (inc sᶜ (.inr rfl)))
    (sh u ps l k) (sh' v qs l' k') (cart hr i s u v) (cart hr i s v u)

/-- Unary events are respected, given stability under simultaneous increments. -/
theorem event {s} (hs : MeasurableSet s)
    (inc : ∀ x y, r x y → ∀ d : Cut (RefTw p I), r (x + d) (y + d)) :
    (charts I F).map ((TowerEnd.slot ps l ((M.phaseActions n B).event i s)).app a) ≫
      (f.qslot ps qs).app a b h =
    (f.qslot ps qs).app a b h ≫
      (charts I F').map ((TowerEnd.slot qs l' ((M'.phaseActions n B').event i s)).app b) := by
  obtain ⟨u,k⟩ := exists_duration ps l
  exact event_aux f h l l' hr hs u k (fun _ _ x y z => inc x y z _)

open TopologicalSpace

omit hr [Finite I] [LinearOrder I] in
private lemma piece_place (i : I) (s : Clopens (PhasePlace p)) (w : ℝ≥0) :
    durationPin (S := Seam) i (piece (Phase.place ⁻¹' s) (Duration.window p w)) =
      wsector s i w := by
  classical
  apply Subtype.ext
  rw [coe_durationPin, coe_wsector]
  congr 1
  apply RefinedPole.ext
  · rw [RefinedPole.away_ordinary, RefinedPole.away_ofDuration]
    ext x
    rw [RefinedPole.awayPart_apply]
    cases x with
    | inl x =>
      rw [Pole.wsector_inl]
      split_ifs with h h'
      · rfl
      · exact (h ((Label.inl_mem_baseSet ..).mpr h')).elim
      · rfl
      · rfl
    | inr x => simp
  · rw [RefinedPole.here_ordinary, RefinedPole.here_ofDuration]
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (RefinedPole.duration_ae p _).symm
    refine (Duration.cut_ae
      (s.isOpen.measurableSet.preimage Phase.continuous_place.measurable) _).trans ?_
    filter_upwards with q
    simp [Set.indicator, Pole.wsector_val, Duration.window, Phase.period]

/-- Clopen place events are respected. -/
theorem place_event (s : Clopens (PhasePlace p)) {J} (shape : Shape J r) :
    (charts I F).map ((TowerEnd.slot ps l ((M.phaseActions n B).event i (Phase.place ⁻¹' s))).app a) ≫
      (f.qslot ps qs).app a b h =
    (f.qslot ps qs).app a b h ≫
      (charts I F').map ((TowerEnd.slot qs l' ((M'.phaseActions n B').event i (Phase.place ⁻¹' s))).app b) := by
  obtain ⟨w,k⟩ := window_live_iff.mp (live_expPin_iff.mp l)
  rw [← durationPin_window] at k
  refine event_aux f h l l' hr
    (s.isOpen.measurableSet.preimage Phase.continuous_place.measurable) _ k ?_
  intro t ht x y z
  obtain ⟨s,rfl⟩ : ∃ s : Clopens (PhasePlace p), t = Phase.place ⁻¹' s :=
    ht.elim (fun e => ⟨s,e⟩) (fun e => ⟨sᶜ,e⟩)
  rw [piece_place]
  exact shape.add_sector z s i w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
