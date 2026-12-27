module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Dolphin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Octave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Motif


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Sound Shore Depth Log

variable {R : Realization} {p : Nat.Primes}

open Rec P3.Paired Soundings Keel

set_option maxHeartbeats 30000

section
variable {H C D : Type*} [Category* H] [Category* C] [Category* D]
  [Preadditive H] [Preadditive C] [Preadditive D]
  {U : D ⥤ H} {V : D ⥤ C} [U.Additive] [V.Additive]
  (x y : Hawser U V)

lemma Hawser.eqToHom {i j : ℤ} (e : i = j) :
    (x.lane i).Lash (x.lane j)
      (_root_.CategoryTheory.eqToHom (congrArg x.weak.lane e))
      (_root_.CategoryTheory.eqToHom (congrArg x.A.lane e)) := by
  cases e
  exact .id _

lemma Hawser.beat {d : StepBlocks x.weak.lane y.weak.lane}
    {e : StepBlocks x.A.lane y.A.lane}
    (h : ∀ k : Tag, ∀ n, (x.lane n).Lash (y.lane (k.dst n)) (d k n) (e k n))
    (i : ℤ) :
    (x.term i).Lash (y.term (i+1)) (x.weak.beat y.weak d i) (x.A.beat y.A e i) := by
  refine y.from_tap _ fun c => x.from_feed _ fun b => ?_
  rw [Slots.beat_cell, Slots.beat_cell]
  exact (h _ _).comp (y.eqToHom (b.tag_dst c i))

end

lemma map_complex_beat {A C : Type*} [Category* A] [Preadditive A] [Category* C] [Abelian C]
    (X : Pair A ℤ) (F : A ⥤ C) [F.Additive] (i : ℤ) :
    (X.map F).complex.d i (i+1) =
      (outline (X.map F)).beat (outline (X.map F)) (fun k n => F.map (X.blocks.get k n)) i := by
  erw [Pair.complex_d, ← Slots.beat_d (outline (X.map F))]
  exact Slots.beat_congr _ _ _ (fun t n => Blocks.map_get ..)

variable (p) (X : Pair (Shore R) ℤ)

/-- Weave global sections to readouts in the actual realization.
`(soundboard _).weak` is exactly `banks` and `(pages ...).weak` is
exactly `waves`. -/
abbrev soundboard := reefSlots p (fun n => (X.R n).B)

abbrev pages (t : ℝ) (u : Profile) := reefSlots p (fun n => (X.R n).Γ t (u n))

lemma lash_emblem (u : Profile) (r : ℝ) (i : ℤ) :
    ((pages p X r u).term i).Lash ((soundboard p X).term i)
      (inc X.R r u i) (emblem X p u r i) :=
  (pages p X r u).dia (soundboard p X) (fun n => coral_map p ((X.R n).β r (u n))) _

lemma lash_dB (i : ℤ) :
    ((soundboard p X).term i).Lash ((soundboard p X).term (i+1))
      (dB X.blocks i) ((veil X p).complex.d i (i+1)) := by
  erw [dB_beat, map_complex_beat]
  exact (soundboard p X).beat (soundboard p X)
    (fun k n => coral_map p (X.blocks.get k n).betti) i

variable {p X} {u v : Profile} {r t : ℝ}

def dPages (p : Nat.Primes) (a : Admits X.blocks r u t v) (i : ℤ) :=
  (pages p X r u).A.beat (pages p X t v).A
    (fun k n => (surfaced R p).map (a.pay k n).sectionMap) i

lemma lash_dPages (p : Nat.Primes) (a : Admits X.blocks r u t v) (i : ℤ) :
    ((pages p X r u).term i).Lash ((pages p X t v).term (i+1))
      (a.dΓ i) (dPages p a i) :=
  (pages p X r u).beat (pages p X t v) (fun k n => coral_map p (a.pay k n).sectionMap) i

variable (x : Raft X p)

abbrev character (ok : ∀ n, u n (.finite p) ≤ -x.l n) (r : ℝ) (n : ℤ) :
    (pages p X r u).A.lane n ⟶ (pane x.slot r).lane n :=
  (x.m n).chord r (ok n)

lemma cord_dia (ok : ∀ n, u n (.finite p) ≤ -x.l n) (r : ℝ) (i : ℤ) :
    x.cord ok r i = (pages p X r u).A.dia _ (character x ok r) i := rfl

lemma cord_arrow (ok : ∀ n, u n (.finite p) ≤ -x.l n) (r : ℝ) (i : ℤ) :
    x.cord ok r i ≫ ((x.slot.term i).U r 0).arrow =
      (pages p X r u).A.dia (outline (basin X p p)) (fun n => (X.R n).flarp p p r (u n)) i := by
  erw [cord_dia, pane_arrow, Slots.dia_dia]
  exact congrArg (fun f => (pages p X r u).A.dia (outline (basin X p p)) f i)
    (funext fun n => (x.m n).chord_arrow r (ok n))
private lemma cord_aux {C : Type*} [Category* C] [Abelian C] {A B U V : C}
    {x : Subobject A} {y : Subobject B} {d : A ⟶ B} (e : Subobject.MapsTo d x y)
    {f : U ⟶ (x : C)} {g : V ⟶ (y : C)} {k : U ⟶ V}
    {l : U ⟶ A} {m : V ⟶ B} {n : A ⟶ B}
    (a : f ≫ x.arrow = l) (b : g ≫ y.arrow = m) (c : d = n)
    (s : k ≫ m = l ≫ n) :
    f ≫ e.restrict = k ≫ g := by
  rw [← cancel_mono y.arrow, assoc, e.restrict_arrow, ← assoc, a, assoc, b, s, ← c]
lemma cord_d (ok : ∀ n, u n (.finite p) ≤ -x.l n)
    (y : Raft X p) (ok' : ∀ n, v n (.finite p) ≤ -y.l n)
    (a : Admits X.blocks r u t v) (i : ℤ)
    (d : Subobject.MapsTo ((basin X p p).complex.d i (i+1))
      ((x.slot.term i).U r 0) ((y.slot.term (i+1)).U t 0)) :
    x.cord ok r i ≫ d.restrict = dPages p a i ≫ y.cord ok' t (i+1) := by
  refine cord_aux d (cord_arrow _ ok _ _) (cord_arrow _ ok' _ _)
    (map_complex_beat X (reefswell R p p) i) ?_
  exact Slots.beat_square _ _ _ _ (fun k n => ((a.pay k n).flarp p p).symm) _

section
variable {x} {k : Radii} {L : Loom k X.R} (M : Motif L X.blocks)
include M in
lemma blank_slot : IsZero ((basin X p p).complex.X 0) := by
  rw [Pair.complex_X]
  have h (i : ℤ) (e : i ≤ 0) : IsZero ((basin X p p).R i) :=
    (reefswell R p p).map_isZero (M.neg e)
  exact (IsZero.iff_id_eq_zero _).mpr
    (biprod.hom_ext _ _ ((h (0-1) (by decide)).eq_of_tgt _ _) ((h _ le_rfl).eq_of_tgt _ _))

include M in
lemma shift_out (w : ℝ) : ∃ v, Shift X w v := by
  have hp := k.large
  let b := max k.a w + 7*k.T
  have wb : w ≤ b := (le_max_right _ _).trans (by dsimp [b]; linarith)
  refine ⟨b, wb, fun t n => ?_⟩
  have l := M.along (show max k.a w + 7*k.T ≤ b from le_rfl) t n
  dsimp only [riff]
  rw [Blocks.sub_get]
  exact l.sub (Along.basic wb t n)

end

open Local Mobile Ripple SharedCat Adic Filter Subobject

/-- Solo caps. -/
abbrev alone : Profile := fun i => pdepth p (x.l i)

lemma alone_ok (i : ℤ) : alone x i (.finite p) ≤ -x.l i := (pdepth_apply ..).le

/-- Paired solo patch. -/
abbrev alonePatch (i : ℤ) :=
  (soloPatch (x.m _) (x.l _)).sum (soloPatch (x.m _) (x.l _))
    (std (basin X p p).R i) (BinSum.std _ _)
    (fun s => floes X p (alone x) s i)

lemma alonePatch_loc (i : ℤ) (r : ℝ) :
    (alonePatch x i).loc r = x.cord (alone_ok x) r i := by
  unfold alonePatch
  erw [ Patch.sum_loc, islet_chord, islet_chord]
  rfl

private lemma dense_eq {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    {G H H' Z : C} {g : G ⟶ H} {A : Slot p H} {B : Slot p H'}
    {a : Ripple A Z} {b : Ripple B Z} {L : Subobject Z}
    (P : Patch A g) (ha : a.Wash L) (hb : b.Wash L) (h : Separated p (L : C))
    {f : H ⟶ H'} (flow : Flows A B f r t)
    (test : P.loc r ≫ a.app r = P.loc r ≫ flow.base.restrict ≫ b.app t) :
    a.app r = flow.base.restrict ≫ b.app t := by
  rw [← sub_eq_zero]
  apply scale_separation _ h
  intro n
  obtain ⟨u,hu⟩ := (hb t n).exists
  obtain ⟨v,hv⟩ := flow.deep u
  obtain ⟨w, ⟨hw,h0⟩, k⟩ :=
    (((eventually_ge_atTop v).and (eventually_ge_atTop 0)).and (ha r n)).exists
  rw [← push_top, ← P.dense_loc r r w (A.anti _ h0), push_sup, ← image_comp,
    Preadditive.comp_sub, test, sub_self]
  refine sup_le (by simp) (k.sub (MapsTo.comp ?_ hu))
  rw [MapsTo, ← push_le_iff_le_pull, ← push_comp, MapsTo.restrict_arrow, push_comp]
  exact (push_mono _ ((push_pull_le ..).trans (A.anti _ hw))).trans hv

variable {X' : Pair (Shore R) ℤ} {x' : Raft X' p}
    {k : Radii} {L : Loom k X.R} {L' : Loom k X'.R}
local notation "T" L:arg s:arg => Slots.term (Stack.slot (ridge L) s)
local notation "K" => keel R p

/-- Compact-disk readings into one stage, characterized by their wash control
(depth continuity) and agreement with the arithmetic residue map F on all
global sections. -/
structure Tremolo (M : Motif L X.blocks) (s : ℝ) where
  tune : (K).Tune x.slot.term (T L s)
  wash (i) : (tune i).Wash ((K).wt _)
  lash {u : Profile} (ok : ∀ n, u n (.finite p) ≤ -x.l n) (r i) :
    ((pages p X r u).term i).Lash ((K).top _) (M.F r u s i)
      (x.cord ok r i ≫ (tune i).app r)

namespace Tremolo
variable {M : Motif L X.blocks} {N : Motif L' X'.blocks}
    {s w : ℝ} {x} (m : Tremolo x M s) (n : Tremolo x' N w)
    {i j : ℤ}

lemma square {f : (basin X p p).complex.X i ⟶ (basin X' p p).complex.X j}
    (flow : Flows (x.slot.term i) (x'.slot.term j) f r t)
    (g : (T L s) i ⟶ (T L' w) j)
    (test : x.cord (alone_ok x) r i ≫ (m.tune i).app r ≫ (K).rev.map g =
      x.cord (alone_ok x) r i ≫ flow.base.restrict ≫ (n.tune j).app t) :
    (m.tune i).app r ≫ (K).rev.map g = flow.base.restrict ≫ (n.tune j).app t := by
  obtain ⟨k,hk⟩ := (obeys R p).bound g
  exact dense_eq (alonePatch x i) ((m.wash i).post k hk) (n.wash j) ((K).complete _).separated
    flow (by erw [alonePatch_loc]; exact test)

lemma slide (n : Tremolo x M w)
    (go : w ≤ s ∨ (r ≤ s ∧ k.a ≤ s)) (i : ℤ) :
    (m.tune i).app r ≫ (K).rev.map ((ridge L).slide s w i) = (n.tune i).app r := by
  have fl : Flows (x.slot.term i) (x.slot.term i) (𝟙 _) r r :=
    ⟨.id _, fun t => ⟨t,.id _⟩⟩
  refine (m.square n fl _ ?_).trans ?_
  · rw [MapsTo.restrict_id,id_comp,← assoc]
    refine ((m.lash ..).comp ((K).top_map _)).settle (n.lash ..) ?_
    rw [forget_slide]
    rcases go with l|⟨l,h⟩
    · exact M.trunc _ _ l i
    · exact M.slide_F l _ h _ _
  rw [MapsTo.restrict_id,id_comp]

variable (x) in
lemma u_anti (y : Raft X p) (e : y.m = x.m) (l : y.l ≤ x.l) (r t : ℝ) (i : ℤ) :
    (x.slot.term i).U r t ≤ (y.slot.term i).U r t := by
  have h (j : ℤ) : x.slot.U r t j ≤ y.slot.U r t j := by
    change _ ≤ ((y.m j).slot (y.l j)).U r t
    rw [e]
    exact (x.m j).anti (l j) _ _
  exact (std _ i).subobj_mono (h _) (h _)

lemma anti {y : Raft X p} (n : Tremolo y M s)
    (e : y.m = x.m) (l : y.l ≤ x.l) (r : ℝ) (i : ℤ) :
    ofLE _ _ (u_anti x y e l r 0 i) ≫ (n.tune i).app r = (m.tune i).app r := by
  have h (t) : MapsTo (𝟙 _) ((x.slot.term i).U r t) ((y.slot.term i).U r t) :=
    (MapsTo.id _).mono le_rfl (u_anti _ _ e l ..)
  have fl : Flows (x.slot.term i) (y.slot.term i) (𝟙 _) r r :=
    ⟨h _, fun t => ⟨t,h _⟩⟩
  have ok j : alone x j (.finite p) ≤ -y.l j := (alone_ok x j).trans (neg_le_neg (l j))
  have c : x.cord (alone_ok x) r i ≫ fl.base.restrict = y.cord ok r i := by
    apply (cancel_mono ((y.slot.term i).U r 0).arrow).mp
    rw [assoc, fl.base.restrict_arrow, comp_id, cord_arrow, cord_arrow]
  have f : ofLE _ _ (u_anti x y e l r 0 i) = fl.base.restrict := by
    apply (cancel_mono ((y.slot.term i).U r 0).arrow).mp
    simp
  rw [f,← m.square n fl (𝟙 _), (K).rev.map_id, comp_id]
  rw [(K).rev.map_id, comp_id, ← assoc _ fl.base.restrict, c]
  exact (m.lash ..).settle (n.lash ..) rfl

variable (x M) in
lemma chain (g : Shift X r t) :
    ∃ d : ℤ → ℝ, ∀ i,
      ∃ h : MapsTo ((basin X p p).complex.d i (i+1)) ((x.slot.term i).U r 0)
        ((((⟨x.m,d⟩ : Raft X p).slot).term (i+1)).U t 0),
      ∀ (s) (m : Tremolo x M s) (n : Tremolo ⟨x.m,d⟩ M s),
        (m.tune i).app r ≫ (K).rev.map ((M.reactor.raiseStrong M.potent).d s i) =
        h.restrict ≫ (n.tune (i+1)).app t := by
  obtain ⟨v,a⟩ := Along.admits g.get (alone x)
  let y : Raft X p := ⟨x.m, fun i => min (x.l i) (-v i (.finite p))⟩
  have l : y.l ≤ x.l := fun _ => min_le_left ..
  have l' (i) : y.l i ≤ -v i (.finite p) := min_le_right ..
  have ok (i) : v i (.finite p) ≤ -y.l i := le_neg_of_le_neg (l' i)
  have pass : Pass (basin X p p).blocks (x.slot.U r 0) (y.slot.U t 0) := by
    intro tag i
    erw [Blocks.map_get]

    exact Mobile.move _ _ (g.get tag i) (((a.pay tag i).spends p).mono
      (by simp [alone,pdepth_apply]) (l' _))
  refine ⟨y.l, fun i => ?_⟩
  have f : Flows (x.slot.term i) (y.slot.term (i+1)) ((basin X p p).complex.d i (i+1)) r t := by
    constructor
    · rw [Pair.complex_d]
      exact pass.d _ _
    intro u
    obtain ⟨v,hv⟩ := x.deep g i u
    exact ⟨v, hv.mono le_rfl (u_anti x y rfl l ..)⟩
  refine ⟨f.base, fun s m n => m.square n f _ ?_⟩
  erw [← assoc _ f.base.restrict, cord_d _ _ y ok a, assoc, ← assoc]
  exact ((m.lash ..).comp ((K).raise (M.potent.d s i))).settle ((lash_dPages ..).comp (n.lash ..)) (M.chain a s i).symm

end Tremolo

variable (L) {s w : ℝ}

abbrev valt (h : w ≤ s) :=
  duet x.slot ((ridge L).slot s) (alpine x.m x.l L h)

lemma lash_valt (h : w ≤ s) (ok : ∀ n, u n (.finite p) ≤ -x.l n) (r : ℝ) (i : ℤ) :
    ((pages p X r u).term i).Lash ((K).top _)
      (L.see w s r u i ≫ L.add w s i)
      (x.cord ok r i ≫ (valt x L h i).app r) := by
  erw [cord_dia, duet_app, Slots.dia_dia (X := (pages p X r u).A)]
  exact lash_see (m:=x.m) L r u h ok i

variable {x L} {M : Motif L X.blocks}

lemma Tremolo.crest_eq (m : Tremolo x M s) (l : k.a ≤ w) (h : w ≤ s) (i : ℤ)
    (wash : (valt x L h i).Wash ((K).wt _)) :
    (m.tune i).post ((K).rev.map (crest (ridge L) w s i)) = valt x L h i := by
  obtain ⟨j,hj⟩ := (obeys R p).bound (crest (ridge L) w s i)
  refine Wash.ext (alonePatch x i) ((m.wash i).post j hj) wash
    ((K).complete _).separated fun r => ?_
  erw [alonePatch_loc, Ripple.post_app, ← assoc]
  refine ((m.lash ..).comp ((K).top_map _)).settle (lash_valt ..) ?_
  erw [forget_crest _ (by radii k) h, ← assoc, M.high _ _ l h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
