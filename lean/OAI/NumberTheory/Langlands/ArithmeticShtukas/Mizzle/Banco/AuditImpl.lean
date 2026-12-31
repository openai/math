module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Auditor
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Wrap
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.RackCuts.Spill
import OAI.NumberTheory.Langlands.DG.StableDiag

/-!
# Audit rulings
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

open Supply PIT Emission Cuisine Stereo Mountain

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {t : Twin}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Banco

/-- Facade needed here of the opening theorem. -/
@[expose] def Rolls : Prop :=
  ∀ {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {t : Twin}
    [Serre.Available.{0}] [RoofLaw]
    {M : Type} [GeneralizedBooleanAlgebra M] {o : Thermo t}
    {h : Perch x U t.fx t.fy m} {p s}
    {g : Grant M x U m} {τ : Mountain.Task M} {fee},
    h.Listed p s (o.strait τ.a) g.recipe →
    Recipe.Good (m.station U t.face) g.recipe (o.strait τ.a).Wide fee →
    ∀ {l}, h.Moon l →
      Pane.Fiscal (o.strait τ.a) (o.trolley h g τ l) fee ∧
        Pane.Wrap (o.trolley h g τ l)

variable {o : Thermo t} {h : Perch x U t.fx t.fy m} {p : x.Buttons} {s : ℕ → ℕ}
variable {void P : M → Prop}
variable {σ : Tide.Strait t} {c : Trolley h M}

lemma quiet_of_fiscal {fee} (a : Pane.Fiscal σ c fee)
    (null : ∀ ℓ, σ.Wide ℓ → ∀ d ≤ c.Ω, void d → fee ℓ d = 0) :
    QuietMask void c where
  complete := a.complete
  funds v p q xp yq := by
    have purse := a.purse v p q xp yq
    refine ⟨_,purse.funds,fun d le nul => ?_⟩
    exact le_of_eq (mul_eq_zero_of_right _ (null _ purse.wide d le nul))

omit [GeneralizedBooleanAlgebra M] in
lemma cart_eq (τ : Mountain.Task M) (l : Aglet I) (Ω : M)
    {g g' : Grant M x U m} (e : g'.recipe = g.recipe) :
    cart (o.trolley h g τ l) Ω = o.trolley h g' {τ with mask := Ω} l := by
  cases g
  cases g'
  dsimp at e
  cases e
  rfl

variable [RoofLaw]

lemma Checked.audited (R : Rolls) {g : Grant M x U m} {τ}
    (v : h.Valid U) (a : Checked void o h p s g τ)
    {l} (sat : o.Satellite h τ l) :
    let r := o.trolley h g τ l
    QuietMask void r ∧ Pane.Day r ∧ Pane.Fire r ∧ r.Safe := by
  obtain ⟨fee, good, zero⟩ := a.null
  have b := R (g:=g) (τ:=τ) (a.charter.listed v) good sat.1
  exact ⟨quiet_of_fiscal b.1 zero, b.2.day, b.2.fire, a.unlock.safe sat⟩

lemma audit_rack (R : Rolls) [ReservoirLaw] {g : Grant M x U m} {τ}
    (a : Auditor void P o h p s g τ) {l} (sat : o.Satellite h τ l) :
    RackCuts P (o.trolley h g τ l) := by
  have w {Ω} (hΩ : P Ω) :
      let r := cart (o.trolley h g τ l) Ω
      QuietMask void r ∧ Pane.Day r ∧ Pane.Fire r ∧ r.Safe := by
    obtain ⟨g',a',eq⟩ := a.checked Ω hΩ
    rw [cart_eq τ l Ω eq]
    exact a'.audited R a.valid sat
  exact (ReservoirLaw.drain ⟨a.skirt, fun p => (w p).1, fun p => (w p).2.1⟩).2
    ⟨fun p => (w p).2.2.1, fun p => (w p).2.2.2⟩

omit [Serre.Available] [RoofLaw] in
lemma empty_cistern {X Y : DGCat.{0}} [Stable Y] (no : ¬ ∃ Ω, P Ω)
    (g : M → Set (Nick M X Y)) :
    Cistern P g := by
  obtain ⟨r⟩ := (Stable.zero (C := X.bar ⤇ Y)).nonempty
  refine ⟨fun _ => ⟨r,r,fun _ => 𝟙 _⟩, fun Ω p => (no ⟨Ω,p⟩).elim, ⟨?_⟩⟩
  exact fun p => (no ⟨_,p⟩).elim

lemma basin_case (R : Rolls) [ReservoirLaw] [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
    {g : M → Grant M x U m} (τ : Mountain.Task M) {mass : M → ℝ}
    (v : h.Valid U) (skirt : Skirt void P)
    (good : ∀ Ω, P Ω → Checked void o h p s (g Ω) {τ with mask := Ω})
    (recipe : ∀ Ω, P Ω → ∀ ω, P ω → (g Ω).recipe = (g ω).recipe)
    (rate : ∃ c, ∀ Ω, P Ω → (g Ω).rate = (mass Ω)⁻¹ * c) :
    Basin P mass (fun Ω => o.gift h (g Ω) {τ with mask := Ω})
     (τ.label + o.card.bar * τ.a) := by
  by_cases ok : ∃ Ω, P Ω
  swap
  · exact ⟨rate,empty_cistern ok _,empty_cistern ok _⟩
  obtain ⟨ω,mw⟩ := ok
  let σ := {τ with mask := ω}
  have au : Auditor void P o h p s (g ω) σ :=
    ⟨v,skirt,fun Ω pΩ => ⟨_,good Ω pΩ,recipe Ω pΩ ω mw⟩⟩
  have charter : o.Charter p s (g ω) σ := (good ω mw).charter
  let y : ℚ := σ.label + o.card.bar * σ.a
  have permit : o.Permit p s h (g ω) σ := ⟨charter.license,v⟩
  have high : o.High σ y := le_rfl
  refine ⟨rate,?_,?_⟩
  · obtain ⟨_,_,l,sat,q,tune,_⟩ := permit.nonempty_T high
    refine (audit_rack R au sat).potT q
      (charter.ready.hot charter.pos sat high tune) ?_
    intro Ω pΩ
    rw [cart_eq σ l Ω (recipe Ω pΩ ω mw)]
    exact ⟨high,l,sat,q,tune,rfl⟩
  · obtain ⟨_,l,sat,q,tune,_⟩ := permit.nonempty_S y
    refine (audit_rack R au sat).potS q ?_
    intro Ω pΩ
    rw [cart_eq σ l Ω (recipe Ω pΩ ω mw)]
    exact ⟨l,sat,q,tune,rfl⟩

omit [Serre.Available] [RoofLaw] in
lemma auditImpl [ReservoirLaw] [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
    (R : Rolls) : AuditorLaw where
  rack a _ sat := audit_rack R a sat
  basin v sk good recipe rate := basin_case R ⟨_,_,⊥⟩ v sk good recipe rate

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
