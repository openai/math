module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

/-!
# Qualification and suffix arrows

A depot-independent license to carry emissions through every leg;
a depot-dependent suffix arrow ending in the sampled book. In the
singleton palette-deck case this gives the direct specialization.
No payment or activation assumptions yet.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply Travel Emission _root_.CategoryTheory
open scoped Ac

variable {I J : Type} {S : Theme I} {U : UFrame I} {T : Theme J} {V : UFrame J}
  {b : U.Branch V} {β : TempoBand U} {γ : TempoBand V} {P : S.Patch} {Q : T.Patch}
  {p : Pack S U} {g F : Face} {z : Ridge T V}
variable {K : Ac.{0}} [Tensor K]
  {x : Years K S} {y : Years K T} {u : x.Buttons} {v : y.Buttons}
  {s : ℕ → ℕ}

lemma over (ne : F.Nonempty) {d} (h : (plot β P F).Layout d) :
    β.Over d F :=
  ⟨⟨h.valid, h.nonempty,
    fun a ha => by rw [h.shape a ha]; exact ne,
    fun a ha => (h.shape a ha).le⟩, h.time⟩

lemma covers (sub : g ⊆ F) {d} (h : (plot β P F).Layout d) :
    d.Covers g :=
  fun _ a => sub.trans (h.shape _ a).ge

lemma can (sr : x.Sunrise β u s P F) : Can β P F :=
  fun _ h => sr.can (over sr.nonempty h)

lemma age (a : x.Ground β u s P g F) {d m} (h : (plot β P F).Station d m) :
    x.Age U u s d g m :=
  a.age (over a.nonempty h.toLayout) h.works a.ne (covers a.sub h.toLayout)

lemma incl (a : x.Ground β u s P g F) {d m e n} (h : (plot β P F).Inc d m e n) :
    x.Incl U u s g m n 1 := by
  have ok : P.OK _ _ := h.src.works
  exact ⟨(age a h.src).grown, (age a h.tgt).grown, ok.augments h.tgt.works h.tgt.valid
    le_rfl rfl h.deck h.agree one_pos (.of_factors (a.flux
      (over a.nonempty h.src.toLayout).toUnder
      (over a.nonempty h.tgt.toLayout).toUnder h.deck))⟩

lemma apt_of (i : Ridge S U)
    (time : β.time i.tempo) (ok : P.OK {i.card F} i.data) :
    (plot β P F).Apt i :=
  Travel.Realm.plot_apt (R := (P.sector U F F).zone β) (p := F)
    (Theme.Patch.fits ⟨le_rfl, le_rfl⟩ time ok)

lemma fits_stop (sub : g ⊆ F) {i : Ridge S U} (h : (plot β P F).Apt i) :
    P.Fits β g F (i.stop F) :=
  Travel.Realm.apt_plot ⟨sub, le_rfl⟩ h

namespace Route

variable [Serre.Available.{0}]
variable {k : Shift x b y} {q : Face → ℝ} {ρ : ℝ}
variable {L : Type} {W₀ : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
  {π : (W₀.bind Z).Reindex V}
variable {r : Route F z} {D : Depot K}

structure Stamp (r : Route F z) (k : Shift x b y) (u : x.Buttons) (v : y.Buttons)
    (s : ℕ → ℕ) (g : Face) (p : Pack S U) (ρ : ℝ) : Prop where
  root : x.Age U u s p.deck g p.m
  age (i) : y.Age V v s (r.deck i) g (r.m i)
  air : k.Air u v s g p.m (r.m .w) ρ
  incl {i j} : Camp.Leg i j → y.Incl V v s g (r.m i) (r.m j) 1
  deck {i j} : Camp.Leg i j → r.deck i ⊆ r.deck j
  fast {i j} : Camp.Down i j → ∃ a ∈ r.deck i, ∀ c ∈ r.deck j, c.tempo ≤ a.tempo

structure Sent (r : Route F z) (k : Shift x b y) (π : (W₀.bind Z).Reindex V)
    (u : x.Buttons) (v : y.Buttons) (s : ℕ → ℕ) (g : Face) (p : Pack S U)
    (ρ : ℝ) : Prop extends r.Stamp k u v s g p ρ where
  choir : y.Choir π v s g z.data

lemma Fits.stamp (h : r.Fits b β γ P Q k.cable p)
    (c : k.Crossing β γ u v s P Q g F q) :
    r.Stamp k u v s g p (q g) where
  root := age c.left h.root
  age i := age c.right (h.ok i)
  air := by
    have a := age c.left h.root
    have b := age c.right h.first
    have pm : P.OK _ _ := h.root.works
    have wm : Q.OK _ _ := h.first.works
    exact ⟨c.ignited, a.grown, b.grown, (Shift.links_iff h.sync pm.tray wm.tray).mpr h.goes,
      c.lets.rate (over c.left.nonempty h.root.toLayout)
        (over c.right.nonempty h.first.toLayout) h.sync pm wm c.left.ne
        (covers c.left.sub h.root.toLayout)⟩
  incl t := incl c.right (h.inc t)
  deck t := (h.inc t).deck
  fast := h.fast

/-- Suffix at any staged vertex. -/
def mail (r : Route F z) (D : Depot K) (y : Years K T) (π : (W₀.bind Z).Reindex V) (g : Face) :
    ∀ i, (D.Venue V y g (r.m i)).C ⟶ (D.crowd y π g z.data).book.C :=
  Camp.backward _ (D.scan y π g z.data)
    (fun _ m => D.incl V y g _ _ ≫ m)
    (fun _ m => (D.fleet V y).tram.back g _ _ ≫ m)

lemma mail_last :
    r.mail D y π g .e = D.scan y π g z.data :=
  rfl

def parcel (r : Route F z) (D : Depot K) (k : Shift x b y)
    (π : (W₀.bind Z).Reindex V) (g : Face) (m : S.Records) :
    (D.Venue U x g m).C ⟶ (D.crowd y π g z.data).book.C :=
  D.emit k g m (r.m .w) ≫ r.mail D y π g .w

lemma mail_up {i j} (l : Camp.Up i j) :
    r.mail D y π g i = D.incl V y g (r.m i) (r.m j) ≫ r.mail D y π g j := by
  cases l <;> rfl

namespace Stamp

variable (t : r.Stamp k u v s g p ρ) (a : D.BasicLaw) {i j : Camp}
include t a

lemma iso (l : Camp.Down i j) :
    IsIso (D.incl V y g (r.m i) (r.m j)) :=
  a.base.incl_iso (t.incl l.leg) (t.age _) (t.age _) (t.deck l.leg) (t.fast l)

lemma mail_down (l : Camp.Down i j) :
    letI := t.iso a l
    r.mail D y π g j = inv (D.incl V y g (r.m i) (r.m j)) ≫ r.mail D y π g i := by
  refine Eq.trans (b := (D.fleet V y).tram.back g (r.m i) (r.m j) ≫ r.mail D y π g i)
    ?_ (congrArg (· ≫ _) (Tram.back_eq (t.iso a l)))
  cases l <;> rfl

lemma leg (l : Camp.Leg i j) :
    D.incl V y g (r.m i) (r.m j) ≫ r.mail D y π g j = r.mail D y π g i := by
  rcases l with l|l
  · exact (mail_up l).symm
  · have := t.iso a l
    rw [t.mail_down a l, IsIso.hom_inv_id_assoc]

end Stamp
namespace Sent

variable (t : r.Sent k π u v s g p ρ) (a : D.Law)
include t a

lemma passport_mail : ∀ i, (D.Venue V y g (r.m i)).Passport (D.crowd y π g z.data).book
    (.id _) 1 (r.mail D y π g i) := by
  apply Camp.backward
  · exact a.scanRules.passport t.choir
  · intro i j l h
    have v := (a.base.incl (t.incl l.leg)).comp h
    rw [one_mul] at v
    rw [mail_up l]
    exact v
  · intro i j l h
    have := t.iso a.toBasicLaw l
    have v := (a.base.incl (t.incl l.leg)).inv.comp h
    rw [inv_one, one_mul] at v
    rw [t.mail_down a.toBasicLaw l]
    exact v

lemma passport : (D.Venue U x g p.m).Passport (D.crowd y π g z.data).book
    (.id _) ρ (r.parcel D k π g p.m) := by
  have v := (a.air.passport t.air).comp (t.passport_mail a .w)
  rw [mul_one] at v
  exact v

end Sent

/-!
### Recovering the direct measurement
-/

namespace Fits

variable (a : D.BasicLaw)
include a

private lemma emit_w
    (t : r.Stamp k u v s g p ρ) (e : r.m .a = r.m .w) :
    D.emit k g p.m (r.m .w) =
      D.emit k g p.m (r.m .a) ≫ D.incl V y g (r.m .a) (r.m .w) := by
  have iso := t.iso a .aw
  rw [e] at iso ⊢
  have i := (t.age .w).grown.refl
  have id : D.incl V y g (r.m .w) (r.m .w) = 𝟙 _ := by
    rw [← cancel_mono (D.incl V y g (r.m .w) (r.m .w)), Category.id_comp]
    exact a.base.incl_comp i i
  rw [id, Category.comp_id]

variable [Theme.GrowLaw]

private lemma mail_AC
    (h : r.Fits b β γ P Q k.cable p)
    (c : k.Crossing β γ u v s P Q g F q) :
    r.mail D y π g .a =
      D.walk y Q g F (r.A.stop F) (r.C.stop F) ≫ r.mail D y π g .c := by
  have t := h.stamp c
  have f := c.right.step a (Travel.Realm.tile_plot ⟨c.right.sub, le_rfl⟩ h.tileB)
  rw [mail_up .ab, ← t.leg a Camp.Down.cb.leg, ← Category.assoc]
  exact congrArg (· ≫ _) f.eq.symm

private lemma mail_CE
    (h : r.Fits b β γ P Q k.cable p)
    (c : k.Crossing β γ u v s P Q g F q) :
    r.mail D y π g .c =
      D.walk y Q g F (r.C.stop F) (z.stop F) ≫ r.mail D y π g .e := by
  have t := h.stamp c
  have f := c.right.step a (Travel.Realm.tile_plot ⟨c.right.sub, le_rfl⟩ h.tileD)
  rw [mail_up .cd, ← t.leg a Camp.Down.ed.leg, ← Category.assoc]
  exact congrArg (· ≫ _) f.eq.symm

lemma parcel_a
    (h : r.Fits b β γ P Q k.cable p)
    (c : k.Crossing β γ u v s P Q g F q) (e : r.m .a = r.m .w) :
    r.parcel D k π g p.m =
      D.emit k g p.m r.A.data ≫ D.walk y Q g F (r.A.stop F) (z.stop F) ≫
        D.scan y π g z.data := by
  have t := h.stamp c
  rw [parcel, emit_w a t e, Category.assoc, t.leg a Camp.Down.aw.leg,
    mail_AC a h c, mail_CE a h c]
  have f := (c.right.tracks a).comp (fits_stop c.right.sub h.tileB.src)
    (fits_stop c.right.sub h.tileB.tgt) (fits_stop c.right.sub h.tileD.tgt)
    h.tileB.step.1 h.tileD.step.1
  rw [← f, Category.assoc (D.walk ..)]
  rfl

lemma parcel_direct [CableKit] {o : Ridge S U}
    (h : r.Fits b β γ P Q k.cable (o.pack F))
    (c : k.Crossing β γ u v s P Q g F q) :
    r.parcel D k π g o.data = D.sendOff k Q π g F (o.stop F) (z.stop F) := by
  obtain ⟨card, e⟩ := h.singleton o rfl
  have time : r.A.tempo = o.tempo.roll b := congrArg Card.tempo card
  have name : r.A.name = o.name := congrArg Card.name card
  have ramp : OnRamp b β γ P g F (o.stop F) :=
    ⟨fits_stop c.left.sub h.root,
      show γ.time (o.tempo.roll b) by rw [← time]; exact h.tileB.src.in_time⟩
  have le : o.tempo.roll b ≤ z.tempo := by
    rw [← time]
    exact h.tileB.step.1.trans h.tileD.step.1
  have board : k.Boarded Q (o.stop F) r.A.data := by
    constructor
    · change Q.OK {(o.card F).play b.playback} _
      rw [← card]
      exact h.tileB.src.works
    · rw [e]
      exact (h.stamp c).air.links
  refine (parcel_a a h c e).trans ?_
  rw [Depot.sendOff, (c.channel a).eq ramp board (fits_stop c.right.sub h.tileD.tgt) le,
    Category.assoc]
  change _ =
    D.emit k g o.data r.A.data ≫
      D.walk y Q g F ⟨F, o.tempo.roll b, o.name, r.A.data⟩ (z.stop F) ≫ D.scan y π g z.data
  rw [← time, ← name]

end Fits
end Route
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
