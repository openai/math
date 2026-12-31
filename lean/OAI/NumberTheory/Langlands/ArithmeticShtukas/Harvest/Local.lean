module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Settled
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Relative
public import OAI.NumberTheory.Langlands.LatticeModifications.Regulator
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed

/-!
Generic and regular Year recipes share a form: scale by the
regulator, tests from a quote local on each word's palette.
Here we give refinement and locality criteria.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

open Tender

variable {R : Type} {B : Backdrop} {W : WireSys B.N}

variable (g R B W) in
structure Harvest where
  r : R → g.d.Leg → ℝ
  harvest : R → (Col → g.clock.Color) → Quote g.setup W

namespace Harvest

variable (t : Harvest g R B W)

def Local :=
  ∀ j (X Y : Col → g.clock.Color) (w : Sigils), (∀ a ∈ w.forget.face, X a = Y a) →
    t.harvest j X w = t.harvest j Y w

def bureau (q : Fuel) : Bureau g R (B.script g.setup W) where
  request j _ X := ⟨agenda (t.harvest j X), q.regulator (Schedule.prefab (t.r j) X)⟩

variable {f : Face} {D : Deck U}

private lemma tray_face (h : D.Under f) (i) :
    ∀ p ∈ D.tray i, p.shape ⊆ f := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  exact h.sub a ha

private lemma under_face (h : D.Under f) (i) {w} (hw : w ⊆ (D.tray i).sigils) :
    w.forget.face ⊆ f := by
  have b := Sigils.forget_mono hw
  rw [Tray.sigils, Badges.forget_withZoom] at b
  intro c hc
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨p,hp,e⟩ := Finset.mem_biUnion.mp (b hz)
  exact tray_face h i p hp (Ticket.badge_spec e).2.1

variable {d e : District g R I} {x y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

theorem refine_ok (h : D.Under f)
    (hr : (fun i => t.r (d.page i)) =ᶠ[U.f] fun i => t.r (e.page i))
    (hc : ∀ᶠ i in U.f, ∀ a ∈ f, x.colors i a = y.colors i a)
    (N : ℕ → ℕ)
    (hq : ∀ᶠ i in U.f, ∀ n (w : Sigils), Ordinary.Single w → w.forget.face ⊆ f → ∀ b,
      t.harvest (d.page i) (x.colors i) w (N n) b →
      t.harvest (e.page i) (y.colors i) w n b)
    {q m} (p : ((t.bureau q).patch d x).OK D m) :
    ((t.bureau q).patch e y).OK D m where
  tray := p.tray
  on := p.on
  checks E s n := by
    filter_upwards [p.checks E s n, E.epoch.eventually_iff.mp hq] with i hd he k
    filter_upwards [hd (N k), he] with j h1 h2 w hw sg
    exact h2 k w sg (under_face (h.subset s n) _ hw) _ (h1 w hw sg)
  scale := by
    filter_upwards [p.scale, hr, hc] with i hd he hz a ha
    rw [hd a ha]
    exact q.regulator_congr (s := Schedule.prefab (t.r (d.page i)) (x.colors i))
      (r := Schedule.prefab (t.r (e.page i)) (y.colors i))
      (h.valid.tray_names i) le_rfl (fun p hp c hcp => by
        unfold Schedule.pixel
        dsimp only [Schedule.prefab]
        rw [he, hz c (tray_face h i p hp hcp)]) ha

variable {t}

private lemma Local.ext_ok_aux (ht : t.Local) (h : D.Under f)
    (hc : ∀ᶠ i in U.f, ∀ a ∈ f, x.colors i a = y.colors i a) {q m} :
    ((t.bureau q).patch d x).OK D m → ((t.bureau q).patch d y).OK D m :=
  t.refine_ok h (.of_forall fun _ => rfl) hc id (hc.mono fun i hi n w _ hf b k => by
    rw [← ht _ _ _ _ (fun a ha => hi a (hf ha))]
    exact k)

theorem Local.ext_ok (ht : t.Local) (hxy : Ramp.LE U.f x y) (h : D.Under x.shape) {q m} :
    ((t.bureau q).patch d x).OK D m ↔ ((t.bureau q).patch d y).OK D m :=
  ⟨ht.ext_ok_aux h hxy.eq, ht.ext_ok_aux h (hxy.eq.mono fun _ e a ha => (e a ha).symm)⟩

end Harvest
end OAI.NumberTheory.Langlands.ArithmeticShtukas
