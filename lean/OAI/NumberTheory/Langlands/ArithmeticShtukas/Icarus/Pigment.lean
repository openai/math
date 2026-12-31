module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Waver

/-!
# Static tones and flags against a year's colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT

section

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {v : x.View} {c : Canvas K} {T : Tray} {r : S.Record}
variable {u t : Bead K}

abbrev Palette (E : Costumer K) (T : Tray) (c : Canvas K) :=
  Bool → ∀ g, c.sys.pred ((sky E T).v g)

abbrev Crest (E : Costumer K) (T : Tray) (c : Canvas K) (u t : Bead K) :=
  c.sys.pred (load E T u t)

abbrev Palette.cut (p : Palette E T c) (P : Pattern K) (b : Bool) :=
  stripe E T P c.sys (p b)

abbrev Crest.knot (m : Crest E T c u t) (l : Lapel K) :=
  l.ribbon E T u t c.sys m

namespace Camera

variable (a : Camera x r T) (i : Image v a.ink c)

def Tint (p : Palette E T c) :=
  ∀ b g, i.σ.sp (a.tone v b g) = p b g

structure Sign (n : ParcelNote x r T u t) (m : Crest E T c u t) : Prop where
  good : n.Sound a.jacket a.ink
  wax : n.shadow i = m

variable {a i}

lemma Sign.knot {n : ParcelNote x r T u t} {m} (h : a.Sign i n m) {l : Lapel K} (w : l.Wear x) :
    icon c (a.snap i (w.onBead u) _ (w.wrap n.pegLift))
      (a.snap i (w.onBead u) (w.onBead t) (w.wrap n.numLift)) = m.knot l :=
  (Lapel.launch w a i n h.good).trans (congrArg _ h.wax)

lemma head_hem {C : Ac} [Abel C] {A B X : C} (e : IsoA A B) (s : Sq B X) (b : Bool) :
    e.hom.push (hem (head e s) b) = hem s b := by
  rw [e.push_eq_pull]
  ext y
  rw [Mor.mem_pull]
  cases b <;> simp [hem, Sq.mem_hi, Sq.mem_lo, head_has]

lemma Tint.cut {p} (h : a.Tint i p) {P : Pattern K} (q : Ticket x P) (b) :
    i.film.wash _ (hem (a.packet q v).q b) =
      (a.aisle q i).hom.push (p.cut P b) := by
  have t : i.σ.sp ((tagPort x v).tag (hem (a.page v q) b)) = p.cut P b :=
    (a.strip v q i.σ b).trans (congrArg _ (funext (h b)))
  rw [← head_hem (a.place q v)]
  exact (a.wash q i _).trans (congrArg _ t)


variable (a i)

lemma plank_id {P : Pattern K} (q : Ticket x P) :
    a.plank q q (.id _ _ _) = aid _ := by
  refine Eq.trans ?_ (x.B.F.mapBipro (a.stage q)).total
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · erw [Mat.id_same, Ent.eval_id, Mor.aid_seq]; rfl
  · intro z _ ne; erw [Mat.id_ne _ _ q.pkt ne.symm, Ent.eval_zero, Mor.zero_seq, Mor.seq_zero]
  · simp

lemma snap_id {P : Pattern K} (q : Ticket x P) :
    a.snap i q q (.id _ _ _) = aid _ := by
  rw [snap, packed, plank_id, Mor.aid_seq, ← x.B.F.map_seq, IsoA.hom_inv, x.B.F.map_aid]
  exact i.id

variable {l : Lapel K} (w : l.Wear x)

lemma wrap_id {G : Graded x.B.N Grade} :
    w.wrap (Ent.id G x.B.A (x.atom u)) = Mat.id _ _ _ := by
  apply Mat.eq_id
  · intro y; rw [Lapel.Wear.diag, Ent.wl_id, Ent.wr_id]; rfl
  · exact fun _ _ => Lapel.Wear.off w _

variable {a i}

lemma Sign.knot_id {n : ParcelNote x r T u t} {m} (h : a.Sign i n m) (p : n.peg = aid _) :
    c.see.graphSb (a.snap i (w.onBead u) (w.onBead t) (w.wrap n.numLift)) = m.knot l := by
  have t : n.pegLift = Ent.id _ _ _ := by rw [ParcelNote.pegLift, p]; rfl
  rw [graph, ← h.knot w, t, wrap_id, snap_id]

end Camera

abbrev shades (v : x.View) (j : x.Jacket r T) : Palette E T (live x v)
  | true => (hang j).hi v
  | false => (hang j).lo v

lemma Camera.tone_eq (a : Camera x r T) (v : x.View) (b) (g) :
    a.tone v b g = shades v a.jacket b g := by cases b <;> rfl
end

open Supply PIT Carrier Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Atlas

variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet}
variable {T : I → Tray} {u t : I → Bead B.N.op}
variable {i : I} {c : Cabin} {e : Bool}

structure Sight (w : Pass x e c) where
  canvas : J → Canvas B.N.op
  into (j : J) : (x.glass e w.arm j).Emb (canvas j).sys

abbrev source (x : Atlas F B U V) (i) := live (x.old.actor i) (x.old.view i)

namespace Depot
variable (z : Depot k n T) {w : Pass x e c}
variable (s : Sight w) (f : Sale x u t)

abbrev paints (i) : Palette x.g.costumer (T i) (x.source i) := fun b => z.tone b i

abbrev crest (i) : Crest x.g.costumer (T i) (x.source i) (u i) (t i) := z.flag f i

abbrev paintsD (j) : Palette x.g.costumer (T (x.b.base j)) (s.canvas j) :=
  fun b g => s.into j ((x.wash e w.arm j).sp (z.hue c b j g))

abbrev Targets := ∀ j, Crest x.g.costumer (T (x.b.base j)) (s.canvas j) (u (x.b.base j)) (t (x.b.base j))

abbrev crestD (m : Target n T u t c) : Targets (T := T) (u := u) (t := t) s :=
  fun j => s.into j (report w (m j).mail)

abbrev Mail (x : Atlas F B U V) e (T : I → Tray) (u t : I → Bead B.N.op) :=
  Notes (x.finish e) (T ∘ x.b.base) (u ∘ x.b.base) (t ∘ x.b.base)

abbrev crestA (m : Mail x e T u t) : Targets (T := T) (u := u) (t := t) s :=
  fun j => s.into j ((x.steam e w.arm j) (((x.finish e).actor j).range (x.weight j) (m j).mail))

abbrev fork := (z.hinge w).send s.into

lemma colors (b) (P : I → Pattern B.N.op) :
    (z.fork s).Lifts (fun i => pocket _ (T i) (P i))
      (fun i => (z.paints i).cut (P i) b)
      (fun j => (z.paintsD s j).cut (P (x.b.base j)) b) :=
  (z.fork s).striped P fun g => (z.stains w b g).send _

abbrev Posts (q : Targets (T := T) (u := u) (t := t) s) :=
  (z.fork s).Lifts (loads x T u t) (z.crest f) q

lemma Posts.lifts {q} (h : z.Posts s f q) (l : I → Lapel B.N.op) :
    (z.fork s).Lifts _
      (fun i => (z.crest f i).knot (l i))
      (fun j => (q j).knot (l (x.b.base j))) :=
  (z.fork s).ribbon l h

lemma postsD [Horizon] (hb : ∀ᶠ i in U.f, Paid f i)
    {m : Target n T u t c} (h : z.Sold f m) :
    z.Posts s f (crestD s m) :=
  (z.sells w f hb m h).send _

variable (rack : CoatRack (x.finish e) (T ∘ x.b.base))

lemma postsA (tray : ∀ j, (x.pages e j).tray = T (x.b.base j))
    (ep : ∀ j, RX.Endpoint (w.arm j)) (hv : (k e).Valid) {p g}
    (h : (k e).Loads u t (fun _ => aid _) f p g) :
    z.Posts s f (crestA s (fun j => ParcelNote.echo (rack j) (p j) (g j))) :=
  (z.ends w f rack tray ep hv h).send _

-- Old-year markers.
abbrev Origin (x : Atlas F B U V) (i : I) (T : Tray) :=
  Camera (x.old.actor i) (x.old.recs i) T

abbrev selfie {T : Tray} (a : Origin x i T) :=
  mirror (x.old.actor i) (x.old.view i) a.ink

abbrev returnSlip {T : Tray} (a : Origin x i T) :=
  ParcelNote.echo a.jacket (aid _) (f i)

lemma tint (a : Origin x i (T i)) (hi : z.good i)
    (q : a.jacket = (z.fuel i hi).coat) :
    a.Tint (selfie a) (z.paints i) := by
  intro b g
  rw [a.tone_eq, q, paints, tone, dite_eq_left hi]
  cases b <;> rfl

lemma sign (a : Origin x i (T i)) (hi : z.good i)
    (q : a.jacket = (z.fuel i hi).coat)
    (h : (returnSlip f a).Sound a.jacket a.ink) :
    a.Sign (selfie a) (returnSlip f a) (z.crest f i) := by
  refine ⟨h,?_⟩
  rw [crest, flag, dite_eq_left hi, ParcelNote.shadow, selfie, mirror_print, returnSlip, q]

variable {s} {j : J}

abbrev washD (s : Sight w) (j : J) := (s.into j).spec.comp (x.wash e w.arm j)
abbrev steamA (s : Sight w) (j : J) := (s.into j).comp (x.steam e w.arm j)

section D
variable {a : Camera (x.actor c j) (n c j) (T (x.b.base j))}
    (d : Image (x := x.actor c j) (x.weight j) a.ink (s.canvas j))
    (eqn : d.σ = washD s j)
include eqn

lemma tintD (q : a.jacket = z.caps c j) : a.Tint d (z.paintsD s j) := by
  intro b g
  erw [eqn, a.tone_eq, q]
  cases b <;> rfl

lemma signD (m : Target n T u t c) (h : (m j).Sound a.jacket a.ink) :
    a.Sign d (m j) (crestD s m j) := by
  refine ⟨h,?_⟩
  refine (d.project a.still (h.mail a.still)).symm.trans ?_
  rw [eqn]
  exact ((s.into j).app_map ..).symm

end D

lemma signA {a : Camera ((x.finish e).actor j) ((x.finish e).recs j) (T (x.b.base j))}
    (d : Image (x := (x.finish e).actor j) (x.weight j) a.ink (s.canvas j))
    (eqn : d.σ = (steamA s j).spec)
    (m : Mail x e T u t) (h : (m j).Sound a.jacket a.ink) :
    a.Sign d (m j) (crestA s m j) := by
  refine ⟨h,?_⟩
  refine (d.at_emb a.still _ eqn (h.mail a.still)).symm.trans ?_
  rw [eqn]
  rfl

end Depot
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
