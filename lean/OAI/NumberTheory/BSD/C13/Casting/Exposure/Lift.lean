module

public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Negative
public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Grid
public import OAI.NumberTheory.BSD.C13.Casting.Tail
public import OAI.NumberTheory.BSD.C13.Light.Criterion
public import OAI.NumberTheory.BSD.C13.Light.Join
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Display

import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.C03.Grid.Basic

/-!
# Lift good-gate cones

We:
* give wrappers for diagonal testing at high widths;
* track cuts across pointwise isos with spectators;
* apply display to get the raw corner and cone cut laws;
* deduce goodness and pointwise evaluations from separate-affinity tests;
* put together, lifting at a negative.

The main result is `Negative.lift`.
-/

/-!
## Diagonal testing above a gate

Wrappers for diagonal tests at the high width pairs.
-/

public section

namespace OAI.NumberTheory.BSD.C13.Casting.Gate
open ShaFiniteness Stage RankCircuits.EC

variable {X : Case} {d : ℕ} {B : Box} {a c : Fin d → ℚ}

namespace Above

variable {g : Gate B} (h : g.Above a c) (L : Layout X d)
include h

theorem tail_wt :
    L.totalSplit.inTail (g.base L.pairs) (L.wt a c) := by
  rw [L.wt_eq_diag]
  exact h.tail _

theorem wt_mem : L.wt a c ∈ Set.range (reel g L).w :=
  ⟨⟨a,c,h⟩, rfl⟩

theorem advance_v (i : Fin d) :
    L.wt a c + (y X i).sq ∈ Set.range (reel g L).w := by
  simpa only [L.wt_update_v, add_sub_cancel_left, one_smul] using
    (h.update_v i ((h.v i).trans (lt_add_one _))).wt_mem L

theorem advance_h (i : Fin d) :
    L.wt a c + (L.z i).sq ∈ Set.range (reel g L).w := by
  simpa only [L.wt_update_h, add_sub_cancel_left, one_smul] using
    (h.update_h i ((h.h i).trans (lt_add_one _))).wt_mem L

end Above

variable (g : Gate B) (L : Layout X d)

/-- Wrap diagonal hypotheses for light's tests. -/
theorem test_high {p : Width → Prop}
    (h : ∀ ⦃a c⦄, g.Above a c → p (L.wt a c)) :
    ∀ ⦃m⦄, L.totalSplit.Positive (m - g.coef L.pairs) → p (L.totalSplit.diag m) := by
  intro m hm
  rw [L.total_diag_wt]
  exact h ((g.tail_diag_iff L.pairs).mp (L.totalSplit.inTail_of_positive hm))

variable [SplitRank] {E : Geo}

theorem reel_le {C : Stage} [C.Strict] {F : LexMod (widthChart E L.total) C}
    (blind : F.Blind L.totalSplit) {U V : F.Cut}
    (h : ∀ i, U.eval ((reel g L).w i) ≤ V.eval ((reel g L).w i)) :
    U ≤ V :=
  SplitRank.le_of_diag blind _ (g.test_high L (p := fun w => U.eval w ≤ V.eval w)
    (fun a c hw => h ⟨a,c,hw⟩))

end OAI.NumberTheory.BSD.C13.Casting.Gate

end

/-!
## Tracking cuts through raw diagonal comparison

One-step calculations used repeatedly, isolated for defeq cost.
Unqualified "cut" is primal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C13.Casting

open ShaFiniteness ShaFiniteness.Stage Obj OrderDual HeckeWeil.AR

variable {C : Stage} [C.Tensor] {F G K : C.Obj}

/-- Across `e` a cut corresponds to another cut times spectator. -/
def Tracks (e : F ≅ₒ G ⊗ₒ K) (X : F.Cut) (Y : G.Cut) : Prop :=
  e.hom.comap (Y ⊗ₛ ⊤) = X

namespace Tracks

variable {e : F ≅ₒ G ⊗ₒ K} {X X' : F.Cut} {Y Y' : G.Cut}

theorem of_dmap {x : F.DCut} {y : G.DCut}
    (h : e.hom.dmap (y ⊗ᵈ ⊤) = x) :
    Tracks e (ofDual x) (ofDual y) := by
  rw [← h, Hom.ofDual_dmap, DCut.ofDual_tens, ofDual_top, Cut.cross_bot]
  rfl

theorem mono (h : Tracks e X Y) (h' : Tracks e X' Y') (le : Y ≤ Y') : X ≤ X' := by
  unfold Tracks at *
  rw [← h, ← h']
  exact e.hom.comap_mono (Cut.tens_mono le le_rfl)

theorem len_eq [C.TensorVol] (h : Tracks e X Y) (hk : K.vol = 1) :
    len X = len Y := by
  unfold Tracks at h
  rw [← h, Iso.hom_comap_eq, Iso.hom_len_map, Cut.len_tens_top, hk, mul_one]

theorem qlen_eq [C.TensorVol] (h : Tracks e X Y) (hk : K.vol = 1) :
    qlen X = qlen Y := by
  unfold qlen
  rw [h.len_eq hk, len_top, len_top, e.vol_eq, TensorVol.vol_tens, hk, mul_one]

variable [C.TensorFlat]

/-- Pull back corresponding cuts through an intertwining square. -/
theorem pull {F' G' : C.Obj} (h : Tracks e X Y)
    {e' : F' ≅ₒ G' ⊗ₒ K} {p : F' ⟶ₒ F} {q : G' ⟶ₒ G}
    (sq : e.hom ∘ₒ p = (q ⊗ₕ K.id) ∘ₒ e'.hom) :
    Tracks e' (p.comap X) (q.comap Y) := by
  unfold Tracks at *
  rw [← h, ← Hom.comp_comap, sq, Hom.comp_comap, Hom.comap_tens_top_of_flat _ _ K.flat]

/-- If a postcomposition tracks X to Y, and Y pulls to Y', then
the first map tracks X to Y'. -/
theorem of_comp {G' : C.Obj} (h : Tracks e X Y)
    {e' : F ≅ₒ G' ⊗ₒ K} {q : G' ⟶ₒ G}
    (sq : e.hom = (q ⊗ₕ K.id) ∘ₒ e'.hom)
    {Z : G'.Cut} (hq : q.comap Y = Z) :
    Tracks e' X Z := by
  subst Z
  simpa using h.pull (p := F.id) (by simpa using sq)

theorem good {A : AC} [A.Tensor] {F G K : A.Bundle} {X : F.Cut} {Y : G.Cut}
    {e : F ≅ᵦ G ⊗ᵦ K} (h : Tracks e.fiber X Y) (hy : G.Good Y) : F.Good X := by
  unfold Tracks at h
  rw [← h]
  exact (hy.tens K.good_top).comap e.hom

end Tracks

/-- Cancel postcomposition to deduce a square. -/
theorem mask_square {G' : C.Obj}
    {e : F ≅ₒ G ⊗ₒ K} {e' : F ≅ₒ G' ⊗ₒ K} (d : G' ≅ₒ G)
    (he : e.hom = (d.hom ⊗ₕ K.id) ∘ₒ e'.hom)
    {p : F ⟶ₒ F} {q : G ⟶ₒ G} {r : G' ⟶ₒ G'}
    (hq : e.hom ∘ₒ p = (q ⊗ₕ K.id) ∘ₒ e.hom)
    (hr : d.hom ∘ₒ r = q ∘ₒ d.hom) :
    e'.hom ∘ₒ p = (r ⊗ₕ K.id) ∘ₒ e'.hom := by
  have hinj : Function.Injective (d.hom ⊗ₕ K.id) := (d.tens (.refl K)).injective
  rw [← Hom.cancel_left hinj, ← Hom.assoc, ← he, hq, he,
    ← Hom.assoc, ← Hom.assoc, ← Hom.tens_comp, ← Hom.tens_comp, hr]

end OAI.NumberTheory.BSD.C13.Casting

end

/-!
## Raw packet display above a gate

Connect the corner syntax of C13 with the coupled display law
of C07. All pairs and arbitrary labels.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open C07

variable [RFClosed] {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup}
    (L : Layout X d) {B : Box} (D : Kit S X.E G (Fin d))
    {a c : Fin d → ℚ}

local notation "C" => L.coupled B D

/-- Raw corner phrased with `Board.rect`. -/
theorem raw_corner {l e : ℝ} (σ : Label d) (j : Corner d B l e) :
    (rawPattern D.pkt B a c).corner σ j =
      ((C).board a c).slot j.b ⊓ ⨅ i,
        ((C).board a c).rect (.axis i) i (σ i) (j.g i) (j.d i) (j.k i) := by
  simp only [Pattern.corner, Pattern.rect, Board.rect_def]
  rfl

variable (g : Gate B) (σ : Label d)

/-- Raw many-pair vanishing. -/
def many : (C).F.gen.Cut :=
  (C).cone id id σ g.l g.e

/-- Raw single-pair vanishing, used for domination. -/
def single (i : Fin d) : (C).F.gen.Cut :=
  (C).diag i i (σ i) g.l g.e

theorem single_le (i) : single L D g σ i ≤ many L D g σ :=
  (C).diag_le_cone id id σ g.l g.e i

namespace Gate.Above

variable {g} (h : g.Above a c)

section
include h

theorem fit : (C).Fit a c :=
  L.coupled_fit _ _ h.v_pos h.h_pos

theorem cap (i : Fin d) : g.e < (C).cap a c i i := by
  change _ < harm (B.band.lower * a i) _
  linarith [h.small i, g.pos]

end

variable [CoupledCutsAPI] (ok : (L.coupled B D).Valid)

include ok h

theorem corner_display (j : Corner d B g.l g.e) :
    (C).Display a c ((C).corner id id σ j)
      ((rawPattern D.pkt B a c).corner σ j) := by
  rw [raw_corner L]
  exact (ok.cuts (h.fit L D)).corner Function.injective_id Function.injective_id σ
    g.slope (fun i => (h.cap L D i).le) j

theorem cone_display (hd : 0 < d) :
    (C).Display a c (many L D g σ)
      ((rawPattern D.pkt B a c).cone B g.l g.e σ) := by
  change (C).Display _ _ _ ((raw D.pkt _ _ _ g).cut σ)
  rw [raw_cut]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (ok.cuts (h.fit L D)).cone Function.injective_id Function.injective_id σ
    g.slope (fun i => (h.cap L D i).le)

theorem single_display (i : Fin d) :
    (C).Display a c (single L D g σ i)
      (((C).board a c).diag (.axis i) i (σ i) g.l g.e) :=
  (ok.cuts (h.fit L D)).diag _ _ _ g.slope (h.cap L D i).le

end Gate.Above

/-- Each ingredient has a single witnessing cut over the high diagonals. -/
theorem ingredient_display [CoupledCutsAPI] (ok : (C).Valid)
    (j : Corner d B g.l g.e) (k : Kind d) :
    ∃ Y : (C).F.gen.Cut, ∀ ⦃a c⦄, g.Above a c →
      (C).Display a c Y ((rawPattern D.pkt B a c).ingredient σ j k) := by
  rcases k with _| (i|i)
  · exact ⟨_, fun _ _ h => (ok.cuts (h.fit L D)).slot j.b⟩
  · exact ⟨_, fun _ _ h => (ok.cuts (h.fit L D)).v i (j.g i)
      ((g.depth j i).1.trans (Rat.cast_lt.mpr (h.v i))).le⟩
  · exact ⟨_, fun _ _ h => (ok.cuts (h.fit L D)).h i (j.g i + σ i)
      ((g.depth j i).2.trans (Rat.cast_lt.mpr (h.h i))).le⟩

end OAI.NumberTheory.BSD.C13.Casting

end

/-!
## Cone lift by separate-affinity tests

To lift a cone, we test three *pointwise* ingredients: the
corner constituents, the corners, the cone. The separate-affinity
tests concern rank only on the diagonal marker tail. We show how
to pass a test via any marker cut in a smaller system, with the
same rank and known to be good at these diagonals.

Note we are *not* testing on a cofinal family of widths;
we need blindness here!
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C13.Casting

open RankCircuits.EC (Geo)
open ShaFiniteness Stage HeckeWeil.AR OrderDual

variable {E : Geo} {T : Scope} {C : Stage}
    {F : LexMod (widthChart E T) C}

/-- Separate-affinity test on a family of pointwise vanishing cuts. -/
def Test (S : Split T) (b : Axis → ℚ) (x : ∀ W, (F.eval W).Cut) : Prop :=
  S.SepTwo b fun a => len (x (S.diag a))

namespace Test

variable {S : Split T} {b : Axis → ℚ} {x : ∀ W, (F.eval W).Cut}

theorem congr (hx : Test S b x) {y : ∀ W, (F.eval W).Cut}
    (h : ∀ ⦃W⦄, S.inTail (S.diag b) W → x W = y W) : Test S b y :=
  Split.SepTwo.congr hx (fun _ ha => congrArg len (h (S.inTail_of_positive ha)))

theorem of_marker [LexLength] {G : LexMod (widthChart E S.m) C} (Y : G.Cut)
    (h : ∀ ⦃a⦄, S.Positive (a - b) →
      Y.Good (S.diag a) ∧ len (x (S.diag a)) = len (Y.eval (S.diag a))) :
    Test S b x := by
  have hy : S.SepTwo b (fun a => len (Y.eval (S.diag a))) := by
    intro a ha i hi
    dsimp only
    rw [S.diag_bump_two a hi, S.diag_bump_two _ hi, S.diag_bump_two _ hi]
    exact (h ha).1.len_affine (.axis hi)
  exact hy.congr fun _ ha => (h ha).2.symm

theorem good [LexLength] [SplitRank] [C.Strict]
    (X : F.Cut) (hx : Test S b x) (hF : F.Blind S)
    (h : ∀ ⦃W⦄, S.inTail (S.diag b) W → X.eval W = x W) :
    ∀ ⦃W⦄, S.inTail (S.diag b) W → X.Good W :=
  (X.sepTwo_len_iff hF).mp (hx.congr fun _ hw => (h hw).symm)

end Test

namespace Pattern

variable {d : ℕ} [C.Full]

/-- Tests on pointwise vanishing cuts. -/
structure Tests (p : Pattern d F.Cutᵒᵈ) (S : Split T) (b : Axis → ℚ)
    (B : Box) (l e : ℝ) (σ : Label d) : Prop where
  ing (j : Corner d B l e) (k : Kind d) :
    Test S b (F := F) (fun W => ofDual ((p.eval W).ingredient σ j k))
  corner (j : Corner d B l e) :
    Test S b (F := F) (fun W => ofDual ((p.eval W).corner σ j))
  cone :
    Test S b (F := F) (fun W => ofDual ((p.eval W).cone B l e σ))

namespace Tests

variable [LexLength] [LexJoin] [SplitRank] {S : Split T} {b : Axis → ℚ}
    {p : Pattern d F.Cutᵒᵈ} {B : Box} {l e : ℝ} {σ : Label d}
    (t : p.Tests S b B l e σ) (hF : F.Blind S)
include t hF

theorem eval {W} (hw : S.inTail (S.diag b) W) :
    (p.vanish B l e σ).eval W = ofDual ((p.eval W).cone B l e σ) := by
  refine p.vanish_eval _ _ (fun j => p.corner_eval _ _ _ ?_)
  refine (LexMod.Cut.iSup_sepTwo _ hF ?_ ?_ hw).2
  · intro k
    exact (t.ing j k).good _ hF (fun _ _ => p.ingredient_eval ..)
  · refine (t.corner j).congr (y := fun W => ⨆ k, (ofDual (p.ingredient σ j k)).eval W) ?_
    intro _ _
    simp only [corner_eq, ofDual_iInf, ingredient_eval]

theorem good :
    ∀ ⦃W⦄, S.inTail (S.diag b) W → (p.vanish B l e σ).Good W :=
  t.cone.good _ hF (fun _ => t.eval hF)

end Tests
end Pattern
end OAI.NumberTheory.BSD.C13.Casting

end

/-!
## Lifting at a negative

Three steps:
1. Pass the separate-affinity tests by comparison.
2. Therefore the cone vanishing evaluates correctly and is good.
3. Therefore it is also rational by diagonal testing.
We obtain a rational cut evaluating correctly on the entire tail,
good there, and tracked by β at all high diagonals.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open ShaFiniteness Stage OrderDual HeckeWeil.AR C07

variable [RFClosed]
variable {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup} {B : Box}
    {L : Layout X d} {D : Kit S X.E G (Fin d)}
    {F : BLex (widthChart X.E L.total) S.A} {T : Tiles} {lg : Light L.totalSplit F}
    {I : Inlay T lg} {p : Pattern d F.gen.Cutᵒᵈ}
    (N : Negative L B D I p)

local notation "C" => L.coupled B D

/-- A developed cone vanishing. -/
structure Bin (g : Gate B) (σ : Label d) (U : F.gen.Cut) : Prop where
  good ⦃W⦄ : L.totalSplit.inTail (g.base L.pairs) W → U.Good W
  eval ⦃W⦄ : L.totalSplit.inTail (g.base L.pairs) W →
    U.eval W = ofDual ((p.eval W).cone B g.l g.e σ)
  trace ⦃a c⦄ (h : g.Above a c) :
    Tracks (N.beta h.v_pos h.h_pos).fiber (U.eval _) ((many L D g σ).eval _)

namespace Negative

section

variable {a c : Fin d → ℚ} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)

theorem eq_gen :
    (N.alpha ha hc).fiber.hom =
      (((C).splitMap a c).fiber ⊗ₕ N.K.fiber.id) ∘ₒ (N.beta ha hc).fiber.hom :=
  congrArg AC.Bundle.Hom.fiber (N.eq ha hc)

/-- Carrying and display ⇒ trace. -/
theorem trace_of_display {U : (F.gen.eval (L.wt a c)).Cut} {Y : (C).F.gen.Cut}
    {P : (rawBoard D.pkt B a c).obj.DCut}
    (hu : ofDual (project (N.alpha ha hc).fiber P) = U)
    (hy : (C).Display a c Y P) :
    Tracks (N.beta ha hc).fiber U (Y.eval _) := by
  subst U
  exact (Tracks.of_dmap rfl).of_comp (N.eq_gen ha hc) hy.comap

end

variable (g : Gate B) (σ : Label d)

theorem trace_cone {a c} (h : g.Above a c) :
    Tracks (N.alpha h.v_pos h.h_pos).fiber
      (ofDual ((p.eval (L.wt a c)).cone B g.l g.e σ))
      (ofDual ((rawPattern D.pkt B a c).cone B g.l g.e σ)) :=
  .of_dmap ((N.carries ..).cone_project ..)

variable [LexLength]

/-- Test via displayed packet. -/
theorem test {x : ∀ W, (F.gen.eval W).DCut} (Y : (C).F.gen.Cut)
    (h : ∀ ⦃a c⦄ (hw : g.Above a c), ∃ P : (rawBoard D.pkt B a c).obj.DCut,
      project (N.alpha hw.v_pos hw.h_pos).fiber P = x (L.wt a c) ∧
      (C).Display a c Y P) :
    Test L.totalSplit (g.coef L.pairs) (F := F.gen) (fun W => ofDual (x W)) := by
  refine Test.of_marker Y (g.test_high L (p := fun W =>
    Y.Good W ∧ len (ofDual (x W)) = len (Y.eval W)) ?_)
  intro a c hw
  obtain ⟨P, ux, hy⟩ := h hw
  exact ⟨hy.good, (N.trace_of_display _ _ (congrArg ofDual ux) hy).len_eq N.rank⟩

variable [CoupledCutsAPI] (hd : 0 < d) (ok : (L.coupled B D).Valid)
include N hd ok

theorem tests :
    p.Tests L.totalSplit (g.coef L.pairs) B g.l g.e σ where
  ing j k := by
    obtain ⟨Y, hy⟩ := ingredient_display L D g σ ok j k
    exact N.test g Y fun _ _ h => ⟨_, (N.carries ..).ingredient σ j k, hy h⟩
  corner j := N.test g _ fun _ _ h =>
    ⟨_, (N.carries ..).corner_project σ j, h.corner_display L D σ ok j⟩
  cone := N.test g _ fun _ _ h =>
    ⟨_, (N.carries ..).cone_project g.l g.e σ, h.cone_display L D σ ok hd⟩

variable [LexJoin] [SplitRank] (blind : F.gen.Blind L.totalSplit)
include blind

/-- Develop the negative for any gate in good standing. -/
theorem lift (gate : GoodGate D.pkt g) :
    ∃ U : F.RCut, Bin N g σ U.toCut := by
  let V := p.vanish B g.l g.e σ
  have t := N.tests g σ hd ok
  have ev {a c} (h : g.Above a c) :
      V.eval (L.wt a c) = ofDual ((p.eval _).cone B g.l g.e σ) :=
    t.eval blind (h.tail_wt L)
  have tr {a c} (h : g.Above a c) :
      Tracks (N.alpha h.v_pos h.h_pos).fiber (V.eval _) (ofDual ((raw D.pkt B a c g).cut σ)) := by
    rw [ev h]
    exact N.trace_cone g σ h
  have vr : F.Rational V :=
    F.rational_of_diag blind _ (g.test_high L (p := fun W => (F.eval W).Good (V.eval W))
      fun _ _ h => (tr h).good ((gate _ _ h).good σ).good)
  refine ⟨⟨V, vr⟩, t.good blind, fun _ => t.eval blind, ?_⟩
  intro a c h
  exact (tr h).of_comp (N.eq_gen ..) (h.cone_display L D σ ok hd).comap

end Negative
end OAI.NumberTheory.BSD.C13.Casting

end
