module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Rate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.WinchCost
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Luff

/-!
# Sleeves and Excursions

An excursion takes us out through a turret (Γ), then uses a sleeve
(credentialed Luff passport). Clearance for the S portfolio follows from
a tiny displacement hypothesis on Γ. The ultimate price chooses a narrow
height for the sleeves, able to treat even two unrelated sleeves at once.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply Galley Laureate

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}
    {z : Galley.Bow x} {w : Galley.Bow y}
    {F : Face} {L : Layout S}
    {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
    {p : SSP.Prize Λ g base core}
    [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

open Resolve

omit [Serre.Available] [Db.Law] in
lemma Dash.connect {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
    {P : Price A.triCat} {Q : Price B.triCat} {R : Price C.triCat}
    {F : Enh A B} {G : Enh B C} {a b : ℝ}
    (h : Dash P Q F a b) (d : Q.Display R G.h) :
    Dash P R (G.comp F) a b where
  high _ _ x := d.high_iff.mpr (h.high x)
  low _ _ x := d.low_iff.mpr (h.low x)
  bounded := by rw [DGCat.Obj.comp_h]; exact h.bounded.trans d.mapBounded

variable {c : Cup r}

structure Sleeve (f : Passport (guild p) c.venue) : Prop where
  fits : f.Fits
  stays : ∃ l : Luff w F L, l.Tight r.o ∧ f.o = l.send r.o

lemma Sleeve.inner [WinchLaw] [S.Pulls] [V.CI] (h : c.Clear) {f : Passport (guild p) c.venue} (s : Sleeve f) :
    ∃ v, ∀ (t : Zone F) (e : ℝ), r.o.Slight t.val e v →
      Dash (silver y) (c.priceP t) f.p e e := by
  obtain ⟨l,u,w⟩ := s.stays
  refine ⟨l.v,?_⟩
  intro t e slight
  have dash : Dash (silver y) (r.o.price t.val) f.o e e := by
    rw [w]
    have v := u.strict_of_cell (slight _)
    exact ⟨v.high,v.low,u.bounded _⟩
  have mv := (dash.connect (h.upgrade t)).iso s.fits.mint.iso
  change Dash _ _ (f.p.comp (guild p).P.eta) _ _ at mv
  rw [DGCat.Obj.comp_eta] at mv
  exact mv

variable [Probe.PricingAPI]

lemma Sleeve.narrow [WinchLaw] [InkLaw] [V.CI] [S.Pulls]
    (h : c.Clear) (o : r.o.Open)
    {f f' : Passport (guild p) c.venue} (s : Sleeve f) (s' : Sleeve f')
    {e : ℝ} (e₀ : 0 < e) :
    ∃ t, Dash (silver y) (c.priceP t) f.p e e ∧
      Dash (silver y) (c.priceP t) f'.p e e := by
  obtain ⟨_,i⟩ := s.inner h
  obtain ⟨_,i'⟩ := s'.inner h
  suffices ∃ (t : Zone F), _ ∧ _ by
    obtain ⟨t,w,w'⟩ := this
    exact ⟨t,i _ _ w,i' _ _ w'⟩
  obtain ⟨t,d,w,w'⟩ := o.slight₂ _ _ e₀ (r := fun _ => 1) (fun _ => one_pos)
  exact ⟨⟨t,fun j => (congrFun d j).ge⟩,w,w'⟩

structure Aim (s : Lab.Stencil σ F) (u : F → ℝ)
    (a : Passport c.venue ((guild p).raise (Probe.shape ℚ d))) : Prop where
  fits : a.Fits
  pin (money : Currency p) (t : Zone F) (q) (pos : Positive q) (route : s.route q = t.val) :
    (c.priceP (plus t u)).Display (money.pinPrice d q) a.p.h

lemma aim_of_arrival {s s' : Lab.Stencil σ F}
    {a : Passport c.venue ((guild p).raise (Probe.shape ℚ d))}
    (fit : a.Fits)
    (arr : Arrival (p := p) (d := d) (Lift.ofPassport a) s')
    {u : F → ℝ} (shift : ∀ q, s'.route q = s.route q + Lab.rc u) : Aim s u a where
  fits := fit
  pin money t q pos route :=
    arr.pin money _ pos (by rw [shift,route]; rfl)

variable {z' : Galley.Bow x} {w' : Galley.Bow y}
    {F' : Face} {L' : Layout S}
    {r' : Derby z' w' F' L'} {c' : Cup r'}

abbrev excursion (a : Passport c.venue ((guild p).raise (Probe.shape ℚ d)))
    (f : Passport (guild p) c'.venue) :=
  (f.raise _).comp a

attribute [local irreducible] DGCat.Obj.post DGCat.Obj.comp

theorem excursion_clear [Price.MultiPullAPI] [Price.Brody] [Probe.ComparisonAPI]
    [WinchLaw] [InkLaw] [V.CI] [S.Pulls]
    {s : Lab.Stencil σ F} {R : Type}
    {a : R → Passport c.venue ((guild p).raise (Probe.shape ℚ d))}
    {f : R → Passport (guild p) c'.venue}
    (money : Currency p)
    (rx : Ready c.venue c.priceP c.priceC) (cover : s.Covers (Lab.orthant F))
    (h : c'.Clear) (o : r'.o.Open)
    {δ : ℝ} (m : Margin c.priceP δ)
    (aim : ∀ r, ∃ u, ‖u‖ < δ ∧ Aim s u (a r))
    (sleeve : ∀ r, Sleeve (f r)) :
    Qualified (fun r => excursion (a r) (f r)) := by
  choose u tiny hits using aim
  apply rx.qualify ((menu h).lift d) (fun r =>
    ((sleeve r).fits.raise _).comp (hits r).fits)
  refine m.blend u tiny (fun r => (a r).p) (fun r => ((f r).raise _).p)
    (fun _ => rfl) s cover (money.pinPrice d) (fun r => (hits r).pin money) ?_
  intro r r' q pos e ep
  obtain ⟨t,d₁,d₂⟩ := (sleeve r).narrow h o (sleeve r') (half_pos ep)
  exact ⟨⟨t, q, pos⟩, e/2, e/2, (add_halves e).le,
    d₁.altitude d money.pin (h.completeP t) pos, d₂.altitude d money.pin (h.completeP t) pos⟩

omit [Fintype σ] [Probe.PricingAPI] in
lemma view_excursion
    (a : Passport c.venue ((guild p).raise (Probe.shape ℚ d)))
    (f : Passport (guild p) c'.venue)
    (i : (Probe.shape ℚ d).Obj) :
    (c'.venue.viewAt i).comp (excursion a f) =
      f.comp (((guild p).viewAt i).comp a) := by
  rw [excursion,← Passport.comp_assoc,Passport.viewAt_raise,Passport.comp_assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
