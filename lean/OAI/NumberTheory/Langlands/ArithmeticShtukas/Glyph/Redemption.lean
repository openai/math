module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Glasses
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Token
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reclaim.Round
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Nets
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Climb
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Ticket
import OAI.NumberTheory.Langlands.Price.Regular

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply

/-! ## The redemption policy built into an order -/

set_option autoImplicit false


variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}


variable {c : Laureate.Cup r} (s : Hall.Schedule c.venue) (clr : c.Clear)

omit [Serre.Available] in
private lemma close_of_range {C : TriCat.{0}} {A B : Type} {f : A → Price C} {g : B → Price C}
    (h : Set.range f = Set.range g) (c : ∀ i j, ∃ k, (g i).Close (g j) k) (i j) :
    ∃ k, (f i).Close (f j) k := by
  have rep (a) : f a ∈ Set.range g := h ▸ Set.mem_range_self a
  obtain ⟨x,hx⟩ := rep i
  obtain ⟨y,hy⟩ := rep j
  rw [← hx, ← hy]
  exact c x y

private lemma readsLift
    (reads : ∀ i, ∃ g : Diag s.Bc.K r.o.D, Nonempty (c.d.comp g ≅ (c.u i).comp s.c.gen))
    (H : Form c) :
    ∃ x : Diag s.Bc.K H.cat, Nonempty (H.p.comp x ≅ s.c.gen) := by
  choose g e using reads
  obtain ⟨x,a,b,h⟩ := (H.post s.Bc.K).essSurj s.c.gen g (fun i => (e i).some.symm)
  exact ⟨x,⟨a⟩⟩

/-- Solvency for both kinds of purchase, for any well-lit binder. -/
@[expose] def Solvent (c : Laureate.Cup r) : Prop :=
  ∀ (H : Form c) (b : Binder H), b.Embossed → b.Solvent

include clr in
lemma redemption [BUP.Law] (runs : s.Runs)
    (costC : Set.range s.c.price = Set.range c.priceC)
    (costP : Set.range s.p.price = Set.range c.priceP)
    (paired : Set.range (fun i => (s.o.price i,s.p.price i)) =
      Set.range (fun i : Zone F => (r.o.price i,c.priceP i)))
    (reads : ∀ i, ∃ g : Diag s.Bc.K r.o.D, Nonempty (c.d.comp g ≅ (c.u i).comp s.c.gen)) :
    Refill c ∧ (∀ t : Zone F, (r.o.price t).DirectComplete) ∧ Solvent c := by
  have pin (t : Zone F) : ∃ i, s.o.price i = r.o.price t ∧ s.p.price i = c.priceP t := by
    have z : (r.o.price t,c.priceP t) ∈ Set.range (fun i => (s.o.price i,s.p.price i)) := by
      rw [paired]; exact ⟨t,rfl⟩
    exact z.imp fun _ => Prod.mk.inj
  have close := close_of_range costP clr.closeP
  constructor
  · intro D _ P h j t
    obtain ⟨i,a,b⟩ := pin t
    rw [← a, ← b]
    exact runs.pin.extrapolate close h.regular
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨i,a,b⟩ := pin t
    rw [← a]
    exact (runs.pin.original.complete i).direct (by trivial)
  intro H b hb
  constructor
  · obtain ⟨i,a,b⟩ := pin (hue F I)
    rw [← a, ← b]
    exact Reclaim.refuel runs.pin close i
  · have rep := Set.ext_iff.mp costC
    obtain ⟨i,hi⟩ := (rep _).mpr (Set.mem_range_self (hue F I))
    have display := hb.left (hue F I)
    rw [← hi] at display ⊢
    refine Reclaim.repeatable runs.color.spec (close_of_range costC clr.closeC)
      H.p ?_ (readsLift s reads H) i display
    intro j
    obtain ⟨z,hz⟩ := (rep _).mp (Set.mem_range_self j)
    exact ⟨_, hz ▸ hb.left z⟩

variable [Db.Law] {E : Type} {d : ℕ} {e : E → ℕ}
  {c : Crown p r (Sum.elim (Probe.one d) e)}
  {f : Hall.Leg r.pier (turret p (Sum.elim (Probe.one d) e)).toPier}

theorem kiosks
    [Probe.PricingAPI] [Recording.HasReadPerm.{0}] [Price.MultiPullAPI]
    {cp : Currency p} (shine : c.Shines) (fit : (c.pass f).Fits)
    (tan : Tangent cp f) (color : Colored cp c)
    (sol : Solvent c.cup)
    (o : ∀ t : Zone F, (r.o.price t).DirectComplete)
    (s : Stroke S) (H : Form c.cup) :
    ∃ b : Binder H, Glows c f s H b := by
  obtain ⟨b,hb⟩ := bind H shine.clear o
  refine ⟨b,glows shine fit tan color ⟨bell_display p, ?_⟩ s hb (sol H b hb)⟩
  let := p.sound
  exact Bill.coals_netted (X := (typeface c f).C) (total_token p.Z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
