module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Vault
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist.MistDelivery
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.MistArmor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine.Paper
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine.Duet.Duplex

/-!
# The pose receipt

We get to the receipt, controlling comparisons of multipliers
in context by specific operators on ambient objects.
-/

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


abbrev Route :=
  Passageway x.cold z.toDepot s.sight (x.air w)

lemma chart [HasDenseExtensions.{0}] : Nonempty (Route s z) := by
  refine Mist.deliver _ ⟨.of_forall (fun i => ?_), .of_forall (fun i => ?_)⟩
  · exact tagPort_dense (x.old.actor i) (x.old.view i)
  · apply tendsto_const_nhds.congr
    intro j
    change 1 * ((x.old.actor i).a.port (x.old.view i)).W =
      (x.pose w).adjust j 1 * (s.port j).W
    rw [Armor.w, mul_one, s.width]
    exact ((x.pose w).check j 1).symm

variable {s z}
namespace Route
variable (l : Route s z)

abbrev receipt : z.Receipt w where
  α := l.α
  exact := l.exact
  isometry := l.value
  q p a := (l.page (paper s z p a) :)
  hi p a := (l.rim _ true _ (ribbons s z p a true) :)
  lo p a := (l.rim _ false _ (ribbons s z p a false) :)

lemma nav (p q : Slate n c) {m : p.Old q a b} {g : p.New q a b}
    (h : p.Matches q z m g) :
    ∃ t, z.ReadsD w g t ∧ (l.receipt.q p a).Square (l.receipt.q q b) t
      (l.receipt.α.map (mapO m)) := by
  obtain ⟨f,ho,hd⟩ := h
  obtain ⟨t,sq,per⟩ := l.static (paper s z p a) (paper s z q b)
    (fun i => (f i).eval) (job p q m) (lets s z g)
    (ho.mono fun _ y => dawn_static z p q y)
    (hd.mono fun _ y => inks s z p q y)
  exact ⟨t, lets_reads s z per, (sq :)⟩

lemma posted (p : Slate n c) {f : x.Edge a b} {m : p.Old p a b}
    (h : p.WritesOld f m)
    (u : Mist.Tide (z.vault w (p.d a)) (z.vault w (p.d a)))
    (g : Mist.Tide (z.vault w (p.d a)) (z.vault w (p.d b)))
    {U G}
    (readsU : ∀ {t}, Mist.Permit u t → U t)
    (readsG : ∀ {t}, Mist.Permit g t → G t)
    {t} (y : z.Posts s.sight f t)
    (post : ∀ᶠ j in V.f,
      Mist.Passage (c := s.sight.canvas j)
        ((paper s z p a).door j) ((paper s z p b).door j)
        (u j) (g j) ((t j).knot (p.shape (x.b.base j)))) :
    l.receipt.Compatible p m U G := by
  obtain ⟨w,sq,use⟩ := l.pegged f p.shape (paper s z p a) (paper s z p b)
    (job p p m) (dawn_post z p h)
  obtain ⟨i,⟨v,iv,vi⟩,req,msg⟩ := use t y u g post
  exact ⟨⟨i,v,iv,vi⟩, w, readsU req, readsG msg, (sq :)⟩

lemma pays [Horizon] [HemKit] : l.receipt.Pays where
  nav p q _ _ _ _ := l.nav p q
  pg p f m t u g := by
    rintro ⟨_,sent,k⟩ h wr
    exact l.posted p h (lets s z u) (lets s z g)
      (lets_reads s z) (lets_reads s z) (sent.posts s.sight)
      (inks_pair s z p sent k wr)

end Route

section EP

variable (z) (e) (s₀ : x.spin c)

abbrev duet (j) : Duet x e c j where
  slip := epSlip e s₀
  T := _
  r := n c j
  d := (z.rawCam c j).jacket
  a := (z.rawEnd c e j).jacket

abbrev morningImage (j) :
    Image (x := (x.finish e).actor j) (x.weight j) (z.morning e j).ink
      ((summer e s₀).sight.canvas j) :=
  (epSlip e s₀).imageA j _

lemma through_morning (j) :
    (duet e z s₀ j).camA.Retray (duet e z s₀ j).idA (z.morning e j)
      (morningImage e z s₀ j) :=
  z.midday (c := c) (e := e) (j := j)
    (fun _ _ a => a.Retray ((epSlip e s₀).imageA j _) (z.morning e j)
      (morningImage e z s₀ j))
    .refl

abbrev listen {P Q} (f : z.Actual e s₀ P Q) :
    Mist.Tide (z.vault (x.epi e s₀) P) (z.vault (x.epi e s₀) Q) :=
  fun j => ((duet e z s₀ j).inkA (f j) :)

lemma listen_reads {P Q} {f : z.Actual e s₀ P Q} {h} :
    Mist.Permit (listen e z s₀ f) h → z.ReadsA e s₀ f h := by
  rintro ⟨g,eq,ae⟩
  exact ⟨g, eq.symm, (ae :)⟩

variable [HemKit]

local notation "ε" => summer e s₀

lemma ep_post {f : x.Edge a b} {m : Cache.MailA x T e a b}
    (p : Slate n c)
    {u : z.Actual e s₀ (p.d a) (p.d a)}
    {g : z.Actual e s₀ (p.d a) (p.d b)}
    (sent : z.SendsA f m)
    (wr : z.WritesA e s₀ p (Cache.issueA m) u g) :
    ∀ᶠ j in V.f,
      Mist.Passage (c := (ε).sight.canvas j)
        ((paper ε z p a).door j) ((paper ε z p b).door j)
        (listen e z s₀ u j) (listen e z s₀ g j)
        ((Depot.crestA (ε).sight m j).knot (p.shape (x.b.base j))) := by
  filter_upwards [wr, p.fitD a, p.fitD b] with j copy ba bb
  obtain ⟨_,same,h⟩ := copy
  have sn : (z.morning e j).Sign (morningImage e z s₀ j) (m j)
      (Depot.crestA (ε).sight m j) :=
    Depot.signA (s := (ε).sight) (a := z.morning e j)
      (morningImage e z s₀ j) rfl m (sent.sound j)
  exact ((duet e z s₀ j).postA (through_morning e z s₀ j)
    (z.tray c j) same ba bb (f := u j) (g := g j) sn h :)

lemma ep_also (l : Route ε z) : l.receipt.Also where
  pg p f m t u g := by
    rintro ⟨_,sent,rfl⟩ h wr
    exact l.posted p h (listen e z s₀ u) (listen e z s₀ g)
      (listen_reads e z s₀) (listen_reads e z s₀)
      (sent.posts (ε).sight (fun _ => ⟨_,rfl⟩))
      (ep_post e z s₀ p sent wr)

end EP

public theorem vault [HasDenseExtensions.{0}] [HemKit] [Horizon]
    (z : Cache k n T) : Vault z where
  ep c e g := by
    obtain ⟨l⟩ := chart (summer e g) z
    exact ⟨l.receipt,l.pays,ep_also e z g l⟩
  slot c e p h := by
    obtain ⟨l⟩ := chart (autumn e h) z
    exact ⟨l.receipt,l.pays⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
