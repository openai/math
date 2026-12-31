module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.FireYear


import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Drift

/-!
# Applying the actual year activation over a visitor cabin.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open Lander Place Cabinet Supply Emission Chief FieldSetup.Scope
set_option linter.unusedSectionVars false
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H)
variable {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)
    (z : Island l y)
    {I : Type} {U : UFrame I}
    {P : Legend.Patch l} {ω : FrostCode S.clock.totalDim} {f r : Face}
variable {w L z}

lemma tuned_under {J : Type} {V : UFrame J} {d : Deck U} {k : Deck V} {θ}
    (s : Deck.Tune θ d k) (h : d.Under f) : k.Under f where
  valid := s.right
  nonempty := s.nonempty_iff.mp h.nonempty
  shape a ha := by
    obtain ⟨b,hb,i⟩ := s.find' ha
    rw [← i.shape]
    exact h.shape b hb
  sub a ha := by
    obtain ⟨b,hb,i⟩ := s.find' ha
    rw [← i.shape]
    exact h.sub b hb

variable {c : I → Cabin} {e : I → ℝ} {W : ℝ} {d : Deck U}

variable (t w L z P ω f c e W d r) in
structure Camp : Prop where
  season : Season t w L z P ω f
  pack : Pack w P ω
  req : Request z Z f c e W d r

namespace Camp

variable (h : Camp t w L z P ω f r c e W d)
include h

lemma wide : 1 ≤ W := h.req.width.symm ▸ le_max_left ..


lemma tall (i) : W ≤ e i := h.req.tall i

lemma sync : Deck.Sync Sigma.fst d (left c d) :=
  h.req.under.valid.sync_left _

lemma tray (j) : (left c d).tray j = d.tray j.1 := (h.sync.tray j).symm

lemma left_zoom : zoom (left c d) = loft c (zoom d) :=
  funext fun j => congrArg Tray.badgeZoom (h.tray j)

lemma split (j) : (left c d).epoch.inn j = Cabin.era (d.epoch.inn j.1) c := by
  unfold left
  rw [left_epoch h.req.under.valid h.req.under.nonempty]
  rfl

lemma visitor {u n flap}
    (ok : (w.plate.film.patch (fun _ => z.T u)).OK (left c d) n)
    (tray : ∀ j, (n j).tray = (left c d).tray j)
    (back : ∀ j, ((visit w c e W d z u n flap).back j).tray = (left c d).tray j) :
    FireYear t L z P ω f r u (visit w c e W d z u n flap) where
  season := h.season
  pack := h.pack
  atT := rfl
  wide := h.wide
  booked := {
    under := tuned_under h.sync.toTune h.req.under
    ok := ok
    winter := Eventually.of_forall fun _ =>
      fixed_season (h.season.mild.fits u) (Eventually.of_forall fun _ => rfl)
    pos := zero_lt_one.trans_le h.wide
    high j := h.tall j.1
    deep := h.req.high.deep.comp (Cabin.fst U c).tendsto
    back := back
  }
  covers := (h.sync.covers_iff _).mp h.req.covers
  slots := h.req.slots
  tray := tray


omit h in
abbrev visitor_route (u : Bool) (k : Spots z c) : Route z c :=
  ⟨k, fun _ => z.venue u, z.T u⟩

lemma visitor_good (U' : UFrame I) {u} {k : Spots z c}
    (guest : ∀ᶠ j in (Cabin.era U' c).f, z.v.Guest (k j.1 j.2).val Z (z.venue u)) :
    (visitor_route u k).Good L U' P f where
  stays := guest.mono fun _ gj => (show z.v.Guest _ f.slots _ from by rw [h.season.slots]; exact gj)
  climate := (h.season.mild.fits u).legal.climate (Eventually.of_forall fun _ => rfl)
  fits := h.season.mild.fits u
  opens := h.season.mild.atEP u
  anchor := guest.mono fun _ gj => h.season.mild.anchor u _ gj

lemma inbound {u} {k : Spots z c}
    (guest : ∀ᶠ j in (Cabin.era U c).f, z.v.Guest (k j.1 j.2).val Z (z.venue u)) :
    ∀ᶠ j in (Cabin.era U c).f, (d.epoch.inn j.1).CI ∧
      (visitor_route u k).Good L (d.epoch.inn j.1) P f ∧
      ∀ A, payOK r ((left c d).tray j) A →
        Episode t w L z (d.epoch.inn j.1) (zoom d) A P ω f := by
  filter_upwards [(left c d).epoch.eventually_iff.mp guest,
    (Cabin.fst U c).tendsto.eventually (h.season.episodes h.req.slots h.req.under)]
    with j g episodes
  rw [h.split] at g
  rw [h.tray]
  exact ⟨episodes.1, h.visitor_good _ g, episodes.2⟩


open Pillar PIT
variable [PrintingKit] [PeriodKit] [SpringKit]

private lemma hedged_visit {v : t.Valid} {k R E} {u} {n : Copy (S := S) m c} {flap lit}
    (p : Drift.Pair w L z c e v k R E)
    (tray : ∀ q, (n q).tray = d.tray q.1) :
    (foot w L (visit w c e W d z u n flap) r (z.T u) lit).Hedged E := by
  let V := fun i => (c i).V
  have dv := h.req.under.valid
  have ne := h.req.under.nonempty
  refine Coffer.hedged_bind V _ _ ?_ ?_ (by intros; rfl) ?_ ?_ p.near
  · intro i
    change ∃ U : UFrame I, (d.left V).epoch.inn i = U.bind V
    rw [left_epoch dv ne]; exact ⟨_,rfl⟩
  · intro i A
    exact ⟨A.withZoom (d.tray i).badgeZoom, fun j =>
      congrArg (fun r : Tray => A.withZoom r.badgeZoom) (tray _)⟩
  · intro i A
    exact ⟨_, fun j => congrArg (a₂ := d.tray i) (fun r : Tray =>
      (cargo w L (z.T u) (e i) (A.withZoom r.badgeZoom) A.slots).mass) (tray ⟨i,j⟩)⟩
  · intro i A
    exact ⟨_, fun j => congrArg (a₂ := d.tray i) (fun r : Tray =>
      (cargo w L (z.T u) (e i) (A.withZoom r.badgeZoom) A.slots).unit) (tray ⟨i,j⟩)⟩

private lemma cash_visit {v : t.Valid}
    {u n flap}
    (ok : (w.plate.film.patch (fun _ => z.T u)).OK (left c d) n)
    (tray : ∀ j, (n j).tray = (left c d).tray j)
    (back : ∀ j, ((visit w c e W d z u n flap).back j).tray = (left c d).tray j) {k : Spots z c}
    (guest : ∀ᶠ j in (Cabin.era U c).f, z.v.Guest (k j.1 j.2).val Z (z.venue u))
    {R E} (p : Drift.Pair w L z c e v k R E) :
    Earned E ((visit w c e W d z u n flap).period H r L (z.T u) (h.visitor ok tray back).lit) := by
  have a := h.visitor ok tray back
  apply a.earned _ (h.hedged_visit p (fun j => (tray j).trans (h.tray j)))
  filter_upwards [a.quoted,h.inbound guest] with j pr inbound A ok
  have q := pr A ok
  let := inbound.1
  change Quote _ _ (East.crate _ _ ((left c d).epoch.inn j) _ _ (zoom (left c d)) _) at q
  rw [h.split, h.left_zoom] at q
  change East.Clear _ _ ((left c d).epoch.inn j) _ (zoom (left c d)) _ _ _ _
  rw [h.split, h.left_zoom]
  exact p.clear (inbound.2.2 A ok) (visitor_route u k) inbound.2.1 rfl q

lemma visit_earnings {β : Pouch t w L} {v : t.Valid} (hv : β.Valid v)
    {u n flap}
    (ok : (w.plate.film.patch (fun _ => z.T u)).OK (left c d) n)
    (tray : ∀ j, (n j).tray = (left c d).tray j)
    (back : ∀ j, ((visit w c e W d z u n flap).back j).tray = (left c d).tray j) :
    (β.chief z).VisitEarnings w c e W d r u n flap := by
  have a := h.visitor ok tray back
  refine ⟨a.lit,a.operating,?_,?_⟩
  · intro k guest
    exact h.cash_visit ok tray back guest (Drift.here z c e hv k)
  · intro v k _ guest q
    obtain ⟨E,p⟩ := Drift.issued z U c e hv k q
    exact ⟨E,p.catches W,h.cash_visit ok tray back guest p⟩

end Camp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
