module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine.Shutter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera.Retray
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine.Portage

/-!
# Photographic paper

To each Slate price index and aglet, associate the pad of its old
year packet and pose D year packet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
open scoped Ac
open Filter LatticeModifications Icarus Atlas Supply Display

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin} {e : Bool}

open PIT Negative
variable {w : x.ways c}
variable (s : Shutter e w) (z : Cache k n T)
variable (p q : Slate n c) {a b : Aglet I}


abbrev dawn (a : Aglet I) : Negative x (p.P a) :=
  ⟨p.O a,p.o a,p.fitO a⟩

abbrev job (m : p.Old q a b) : (dawn p a).Job (dawn q b) :=
  x.eyesO.map m

lemma dawn_static {i} {m : p.Old q a b} {f}
    (y : ∀ h, Twins (z.original h).jacket (p.O a i) (q.O b i) f (m.val i ())) :
    Accepts z.toDepot (dawn p a) (dawn q b) i (job p q m i) ((x.source i).see.map f.eval) := by
  intro h hp hq
  exact ((z.original h).binder_twins (x.old.view i) hp hq (y h) :)

lemma dawn_post {f : x.Edge a b} {m : p.Old p a b} (y : p.WritesOld f m) :
    ∀ᶠ i in U.f, ∃ g,
      Accepts z.toDepot (dawn p a) (dawn p b) i (job p p m i) g ∧
      (x.source i).see.graphSb g = (z.crest f i).knot (p.shape i) := by
  filter_upwards [z.ae,y] with i h copy
  obtain ⟨g,sq,kg⟩ := (awake z.toDepot h).binder_peg
    (x.old.view i) (p.wo i) (awake_signed z.toDepot h f) copy rfl
  exact ⟨g, fun _ => sq, kg⟩

abbrev paper (a : Aglet I) : Pad s.sight T (p.P a) where
  old := dawn p a
  room := z.well w (p.d a)
  door j := ((z.rawCam c j).gatehouse (s.image j) (z.tray c j) (p.D a j) (p.d a j) :)
  ae := by
    filter_upwards [p.fitD a] with j fit
    exact ((z.rawCam c j).gatehouse_iso (s.image j) (z.tray c j) (p.D a j) fit :)

abbrev lets {P Q} (g : MX (ferryD n c) P Q) :
    Mist.Tide (z.vault w P) (z.vault w Q) :=
  fun j => ((z.rawCam c j).lease (s.image j) (g.val j ()) :)

lemma lets_reads {P Q} {g : MX (ferryD n c) P Q} {h} :
    Mist.Permit (lets s z g) h → z.ReadsD w g h := by
  rintro ⟨f,eq,ae⟩
  refine ⟨f,eq.symm,?_⟩
  filter_upwards [ae] with j y
  obtain ⟨m,o,k,e⟩ := y
  exact ⟨m,o,e,k⟩

lemma through_noon (j) :
    (z.noon c j).Retray (s.image j) (z.rawCam c j) (s.image j) :=
  z.midday (c := c) (j := j) (e := e)
    (fun _ d _ => (z.noon c j).Retray (s.image j) (z.daylight d.jacket) (s.image j)) .refl

abbrev ends (a : Aglet I) (y : Bool) (j) : Sb (z.well w (p.d a) j) :=
  z.rinse w j _ (hem (z.packet j (p.d a j)).q y)

lemma ribbons (a : Aglet I) (y : Bool) :
    ∀ᶠ j in V.f, ((paper s z p a).door j).push
      ((z.paintsD s.sight j).cut (p.P a _) y) =
        ends (w := w) z p a y j := by
  filter_upwards [p.fitD a] with j hp
  have tint : (z.noon c j).Tint (s.image j) (z.paintsD s.sight j) :=
    z.tintD (s := s.sight) (a := z.noon c j) (s.image j) rfl rfl
  exact ((through_noon s z j).rim (z.tray c j) (p.D a j) hp tint y :)

lemma inks {j} {l : p.New q a b} {g}
    (h : Twins (z.caps c j) (p.D a j) (q.D b j) g (l.val j ())) :
    ∃ t, lets s z l j t ∧
      (paper s z p a).door j ≫ₐ t =
        (s.sight.canvas j).see.map g.eval ≫ₐ (paper s z q b).door j :=
  ((through_noon s z j).static (z.tray c j) h :)

lemma inks_pair [Horizon] [HemKit] {f : x.Edge a b} {m : Cache.MailD n T c a b}
    {u : p.New p a a} {g : p.New p a b} {t : DPost n c a b}
    (y : z.SendsD f m) (k : t.Same (Cache.issueD m)) (h : p.WritesD t u g) :
    ∀ᶠ j in V.f,
      Mist.Passage (c := s.sight.canvas j)
        ((paper s z p a).door j) ((paper s z p b).door j)
        (lets s z u j) (lets s z g j)
        ((Depot.crestD s.sight m j).knot (p.shape (x.b.base j))) := by
  filter_upwards [y.sound, k, h] with j hy eq copy
  rw [eq.1, eq.2] at copy
  have sn : (z.noon c j).Sign (s.image j) (m j) (Depot.crestD s.sight m j) :=
    Depot.signD (s := s.sight) (a := z.noon c j) (s.image j) rfl m hy
  exact ((through_noon s z j).post (z.tray c j) (p.wd j) sn copy.1 copy.2 :)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
