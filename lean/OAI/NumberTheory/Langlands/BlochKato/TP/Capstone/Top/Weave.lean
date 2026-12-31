module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Top.Assertion
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Road
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Top.Site
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.AviationClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Closure

/-!
# Capstone: activating at a March and assembling the stations
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone


namespace Top
open _root_.Filter Studio Gait Scale Solo Crown Launch CMP

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
  [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.Wave K] {R : Rates K} [R.Valid]

/-! ## On one aligned crossing -/

variable [PeriodRings] [LocalWDData]

section
variable {H : HilbRep (TimeGroup K)}
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {V : FRep (QpBar p) (AbsGal ℚ)}
    {Δ J d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype J] [DecidableEq J] [Fintype d]
    {U : K → Matrix Δ Δ ℂ}
    {n : ℕ} [NeZero n] {c : Cargo K p Δ J d} {w : Solo.Word c n} {t : Toy 2} {u : Toy p} {r : ℕ}
    {C : Craft R c.χ} {T : TanShift C.D.E}

omit [StabProjection K] [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.Wave K] in
private theorem crossing [Epoch ()] {S : Finset (Place ℚ)} {Ω : Zoom T.target}
    {e : Court (C.W.aura (T.zoom Ω)).S} {z : Zenith R c.χ (C.W.aura (T.zoom Ω)) e}
    {tr : Routes c S} {f : Orb z.sound c.q S} {d₀ : Dress e tr}
    (pr : Primer.API) (pj : Projection.API) (pw : Powered R)
    (air : Air C) (wire : Wire.Warranty C.B T)
    (one : Single H ι V U w t u r)
    (jub : Jubilee r w.mode z tr f d₀)
    (a : Axes C.D.b)
    (mk : Mikado.Exhibit z tr a d₀) :
    Trial R C.B T Ω w.order V.dPlus w.R.X c.R.X c.R.P w.ins w.test S a.J := by
  have ch := charged C tr.taxed
  have pl := C.D.baseline_plays (window_of_paid tr.taxed)
  have good := one.festal.solos.good 0
  have sx : Sailing w.R c.q := ⟨good.sound, good.lesser⟩
  have sy : Sailing c.R c.q := ⟨tr.legal.sound, tr.legal.lesser⟩
  have ax := Visit.apparent (T := T) pw ch sx good.rate air.extra C.scions pl
  have ay := Visit.apparent (T := T) pw ch sy tr.legal.rate air.extra C.scions pl
  obtain ⟨g, ferry⟩ := MX.glyph (Ω := Ω) pw ch one wire C.S sx sy
    good.rate tr.legal.rate a ax ay jub
  refine ⟨g, ?_⟩
  obtain ⟨canvas⟩ := pr.canvas C.fixture e.ready p
  rw [← one.split]
  have price : total w.mode = 2 * (2 * n * w.order) := by
    change (∑ _ : Fin n, 4 * w.order) = _
    simp
    ring
  exact pj (jub.picnic a) price mk canvas ferry

end

omit [PeriodRings] [LocalWDData] in
private theorem axes (b : ℕ → ℝ) (one : {i | b i = 1}.Infinite)
    (A : Finset ℕ) (four : A.card = 4) (unit : ∀ x ∈ A, b x = 1) :
    ∃ a : Axes b, a.J = A := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨u, bu, hu⟩ := one.exists_notMem_finset A
  obtain ⟨z, bz, nz⟩ := one.exists_notMem_finset (insert u A)
  rw [Finset.mem_insert, not_or] at nz
  exact ⟨⟨A, four, unit, x, x, hx, hx, u, z, hu, nz.2, bu, bz, Ne.symm nz.1⟩, rfl⟩

private theorem claim (pr : Primer.API) (pj : Projection.API)
    (prim : ∀ {D : Cadre K}, D.Equipped R → Primer.Warranty D R)
    {H : HilbRep (TimeGroup K)} (m : March R H) : Claim K := by
  refine ⟨R, ?_, ?_⟩
  · obtain ⟨_, _, _, C, air⟩ := m.air
    exact ⟨_, _, _, Wire.shift _, site prim m.toAtmosphere air⟩
  intro p _ ι V g simpV wt
  obtain ⟨Δ, J, d, _, _, _, _, _, _, _, _, n, _, U, c, w, t, u, r,
          one, rank, ⟨C, air⟩, sky⟩ := m.walk ι V g simpV wt
  have ht : V.hSelmer ∅ = w.order := by
    exact_mod_cast rank.symm.trans one.analytic
  have good := one.festal.solos.good 0
  have okx : Action w.R.U := action_of_sound good.sound
  have oky : Action c.R.U := action_of_sound one.festal.legal.sound
  refine ⟨Δ, J, inferInstance, inferInstance, inferInstance, inferInstance,
          n, w.order, U, w.R.U, c.R.U, c.R.P, w.ins, w.test,
          one.analytic, ht, one.setup, okx, oky, C.D, C.dye, C.B, Wire.shift _, ?_⟩
  intro T
  have here := site prim m.toAtmosphere air T
  refine ⟨here, ?_⟩
  intro epoch
  refine ⟨m.zoom _, fun Ω => ?_⟩
  obtain ⟨_, z⟩ := air.zenith (T.zoom Ω)
  refine (sky z).2.mono fun S h => ?_
  obtain ⟨tr, _, ⟨f⟩, ⟨d₀⟩, path⟩ := h
  obtain ⟨jub, mk⟩ := path f d₀
  refine ⟨okx.permit good.lesser tr.taxed, oky.permit tr.legal.lesser tr.taxed, ?_⟩
  intro A four unit
  obtain ⟨a, rfl⟩ := axes C.D.b here.2.1.spare A four unit
  rw [withTime_of_sound good.sound good.rate, withTime_of_sound tr.legal.sound tr.legal.rate]
  exact crossing (Ω := Ω) pr pj m.toPowered air here.2.1 one jub a (mk a)

end

public theorem weave [ED.Division] [PeriodRings] [LocalWDData]
    (pr : Primer.API) (pj : Projection.API)
    (road : Road) : Assertion := by
  obtain ⟨hc, hp, B, vb, T, vt, rv, costs, m⟩ := road
  exact ⟨hc, hp, B, vb, T, vt, claim pr pj (fun eqp => pr.warranty costs.spectral_energy eqp) m⟩

end Top
end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone
