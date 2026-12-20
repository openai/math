module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Tiles
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Glue
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Goal
import OAI.NumberTheory.BSD.RADCOM.C02.PP.MatBasic
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Ctrl
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Warmth

/-!
# Printer assembly

Finish the printer assuming suitable pairing formulas with Glue laws on a
given table.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Print.Table
open OAI.NumberTheory.HeckeWeil.G Layout Stamp Moment PP Filter Mark
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology

variable {I : Type 1} [Nonempty I] {τ K : Type} [Field K] [CharZero K]
    {S : Setup K I} {s : Spec S} (D : Decor τ) (T : Table S)

@[expose] public section

abbrev Bond := Glue (T.left τ) (T.right D)

-- Arguments ordered D then T!
def pad {A} (L : Layout τ) (x : T.X A) : T.Y D A L := T.prod x (T.X _).o

def roll (A : Rows I) (v : I → Plane) : T.Y D A empty :=
  T.pad D empty (T.deck A (fun i => record K _ (v i) 0))

end

variable {D} {T}

public structure Press (r : Ribbon s D) (G : T.Bond D) : Prop where
  laws : G.Laws
  pad {A} (x y : T.X A) (L) (J) :
    (G.desk A L).Q x (T.pad D L y) J = (G.desk A empty).Q x (T.pad D empty y) J
  Q {A L J} (hJ : 0 < J) {x y} (hx : Near S.u x) (hy : Near S.u y) :
    (G.desk A L).Q (T.deck A x) (T.deck _ y) J = Money.ruler J ((r.hand J).q J x y)
  bare {A J} (hJ : 0 < J) {x y} (hx : Near S.u x) (hy : Near S.u y) :
    (G.desk A empty).Q (T.deck A x) (T.pad D empty (T.deck A y)) J =
      Money.ruler J (simpleQ s D A J x y)
  boost (A) {v : I → Plane} (hv : Tendsto v S.u (𝓝 0)) :
    G.rev.env.Boost (T.roll D A v)

variable {G : T.Bond D} {r : Ribbon s D}
variable {W : Web (book I τ)} [Lat W] [AllTight W] [Loose W] [TrivialCenter W]

private abbrev machine (G : T.Bond D) (p : Realizer (T.right D) W) :
    Printer S D where
  X := T.X
  deck := T.deck
  perm := T.perm
  prod := T.prod
  stk := T.stk
  mix := T.mix
  desk := G.desk
  W := W
  pt := @p

section

variable (G) (p : Realizer (T.right D) W) {A B : Rows I} {L M : Layout τ}

private lemma bare_gate (g : A.Gate B) (r : Hom L M) (x : T.X A) :
    (machine G p).perm g x =
      (T.left τ).rel r ((T.left τ).push (.gate g) x) :=
  (T.act_gate ..).symm

private lemma gate (g : A.Gate B) (r : Hom L M) (x : T.Y D A L) :
    (machine G p).permY g r x =
      (T.right D).rel r ((T.right D).push (.gate g) x) :=
  (T.rel_gate ..).symm

private lemma plain_gate (g : A.Gate B) (x : T.Y D A L) :
    (machine G p).permY g (.refl L) x =
      (T.right D).push (.gate g) x :=
  (T.actY_gate ..).symm

private lemma stack (P : Slots) (x : P → T.Y D A L) :
    (machine G p).stkY P x = (T.right D).stack P x :=
  (T.right_stack ..).symm

private lemma mixer (P : Slots) (g : P.GLQ) (x : T.Y D (copies P A) L) :
    (machine G p).mixY P g x = (T.right D).mix P g x :=
  (T.right_mix ..).symm

end

variable {p : Realizer (T.right D) W} (h : Press r G) (w : Works G.rev.env p)

include w in
private theorem congruent : (machine G p).Congruent where
  act_eq {A B L M} g g' e he x := by
    refine w.actsThrough S.u L ?_ g g' he e x
    intro A B g g' he y
    change T.actY D _ _ = T.actY D _ _
    rw [T.actY_gate, T.actY_gate]
    refine T.perm_of_eventually ?_ _
    filter_upwards [he] with i hi
    simp [aug, Rows.Gate.prod, hi]

include h w in
private theorem monitor : (machine G p).Monitor := by
  intro A B L M x y hy v hv Z f g k hs
  refine w.controlled hy (h.boost Z hv) _ _ (hs.mono ?_) x
  intro e h
  rw [plain_gate] at h
  exact h

public theorem Press.realize [Glue.API] (h : Press r G) :
    ∃ F : Printer S D, F.Works ∧ F.Tested r := by
  have a := Glue.API.full h.laws
  have b := Glue.API.full a.rev
  have := b.env
  obtain ⟨W, lat, tight, loose, p, w, center, moments, cube⟩ := b.realize
  have ink : (machine G p).Ink :=
    ⟨T.repr, T.deck_le_iff, T.deck_wire, T.deck_shift, T.deck_concat,
     T.deck_perm, T.deck_prod, T.deck_stack, T.deck_mix⟩
  have core : (machine G p).Core := {
    deskLaws := a.desk
    Q_pad := h.pad
    moments := moments
    cubeLimit := cube
    len_pt := w.length
    call_pt := w.gap
    pt_mono := w.mono
    pt_o := w.origin
    pt_shift := w.lift
    pt_perm g e _ hy := by rw [gate]; exact w.gate g e hy
    pt_prod := w.ten
    pt_stk P _ _ y hy := by rw [stack]; exact w.stack P y hy
    pt_mix P g _ _ _ hy := by rw [mixer]; exact w.mix P g hy
    hot_perm g e _ hy := by
      rw [gate]
      exact PP.Env.Laws.gen_rel (E := G.rev.env) e (PP.Env.Laws.gen_iso (.gate g) hy)
    hot_prod hy hz := PP.Env.Laws.gen_ten (E := G.rev.env) hy hz
    hot_stk P _ _ y hy := by rw [stack]; exact w.gen_stack P y hy
    hot_mix P g _ _ _ hy := by rw [mixer]; exact w.gen_mix P g hy
    align_perm g e _ _ z := by
      rw [gate, bare_gate _ _ _ e]
      exact a.align_rel e (a.align_gate g z)
    align_prod := a.align_ten
    align_stk P _ _ x y z := by
      rw [stack]
      simpa only [T.left_stack] using a.align_stack P x y z
  }
  have test : (machine G p).Tested r := ⟨h.Q, h.bare⟩
  have := test.warm
  have := congruent w
  have := Printer.ea _ (monitor h w)
  exact ⟨machine G p, ⟨w.window, w.fuseMix⟩, test⟩

end OAI.NumberTheory.BSD.RADCOM.Print.Table
