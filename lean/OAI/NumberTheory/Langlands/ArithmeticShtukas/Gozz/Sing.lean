module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz.Speaker
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Marketplace.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.AbbeyLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Cove
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Sings
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Rain
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Speaker evaluation

From Maker letter and Y stamps, first on chips; extend by continuity.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz

open ArithmeticIntersections Arith LatticeModifications Supply Solo Exchange.Glacier
open DG Pair Exchange
open scoped Ac

set_option autoImplicit false

private lemma power (a c v : ℂ) (m : ℕ) :
    a * c * v = ((-1 * m.factorial : ℝ) : ℂ) *
      (-a * (m.factorial : ℂ)⁻¹ * c * v) := by
  have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  push_cast
  rw [show -1 * (m.factorial : ℂ) * (-a * (m.factorial : ℂ)⁻¹ * c * v) =
    ((m.factorial : ℂ) * (m.factorial : ℂ)⁻¹) * (a*c*v) from by ring]
  rw [mul_inv_cancel₀ this, one_mul]

private lemma solve (a k b s : ℂ) (ha : a ≠ 0) :
    (a * k) * (a⁻¹ * (s * b)) = k * b * s := by
  calc
    _ = (a * a⁻¹) * (k * b * s) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha, one_mul]

private lemma score {c : Seal.Mode} {ι τ : Type} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι} {M : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab τ} {A : Scene L}
    {p} {X : BP.Gadget A M} {w k χ}
    (b : BP.Credit c p X (some w) k χ) :
    BP.Score c p X ⟨True,w⟩ k χ := by
  obtain ⟨q,h₁,h₂,h₃,e⟩ := b
  refine ⟨q,h₁,h₂,h₃,fun _ => e,fun i j _ => ?_⟩
  rw [e i,e j]
  simp

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale] [Db.Law]
  {g : Config F} {W : Palace g.setup}
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}
  {D : Daylight g.setup} {r : Wall.Reservoir} {c : Seal.Mode}
  {e : H.spool} {B : Basic F g.n g.b} {C : ℂ}

private lemma hear {y : H.Y c e} {ψ}
    (h : Admits H D r c H.m y.O.root ψ B C)
    (p : H.Pulse) (Ω : Anchor.Plaque g.setup) :
    H.Reads D r p y ψ (-1) Ω
      (fun u => ((Real.sqrt H.P.vol : ℂ)⁻¹ * (g.rainFactor * C)) *
        p.v.patter B.Φ u⁻¹) := by
  refine Plaza.Station.reads_of_loyal (continuous_const.mul
    ((p.v.continuous_patter H.P.l B).comp continuous_inv)).continuousOn rfl ?_
  intro u _
  obtain ⟨v,hv⟩ := p.v.exists_shift H.P.l u⁻¹
  obtain ⟨o,clear,loyal⟩ := h v
  refine ⟨⟨v,o⟩,clear,hv,_,loyal,?_⟩
  rw [hv.sample H.P.l]
  exact power ..

omit [HaveLocale] in
private lemma tribute (m : Plaza.Marketplace W r D)
    (h : H.Open D r) {p : H.Pulse} (hp : H.Clear D r true p)
    {χ} (mk : Maker (H.P.seat.lights p.o I) U H.F H.a H.recd c H.m 1 χ) :
    H.p.Laud H.F H.i c χ := by
  obtain ⟨_,_,_,_,_,_,b,rfl⟩ := mk
  obtain ⟨_,loft⟩ := m.loft h hp
  rw [one_smul]
  exact ⟨_,_,_,loft,c,_,_,trivial,score b⟩

theorem sing
    [Abbey W] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
    (bench : ∀ {I : Type} {U : UFrame I} {H : Plaza.Station W U}
      (c : Seal.Mode), H.Open D r → ∃ d, (H.p.chapel H.F H.i c).P.Bench d)
    (market : Plaza.Marketplace W r D) : Speak W D r := by
  intro I U H c e y x ψ χ B C Ω h up patch n degree lit tr ti val promise
  subst n
  obtain ⟨R,⟨z,hz,M,fees⟩,eq,hR⟩ := promise
  let a : ℂ := Real.sqrt H.P.vol
  let T : H.P.l.weightsUnram →ₗ[ℂ] (x.hall.cat → ℂ) :=
    R.comp H.P.l.weightsUnram.subtype
  let color : (x.hall.cat → ℂ) →ₗ[ℂ] ℂ := (H.deal y x).color H.bank Ω ψ
  let L := a • color.comp T

  have hempty : g.setup.UnramSmall ∅ :=
    ⟨RegularSet.empty,by simp,fun _ _ => rfl⟩
  obtain ⟨v₀,-⟩ := FieldSetup.FanMap.exists_of_unram H.P.l hempty
  have q : ∃ q, H.Clear D r false q := by
    obtain ⟨o,good,-⟩ := val v₀
    exact ⟨⟨v₀,o⟩,good⟩
  constructor
  · obtain ⟨_,good,-⟩ := hR v₀
    exact (market.trades h up good q).plays y x
  have cont : Continuous L := by
    obtain ⟨_,good,-⟩ := hR v₀
    have open₀ := market.trades h up good q
    have dense : (Submodule.span ℂ {w | H.p.Laud H.F H.i c (T w)}).topologicalClosure = ⊤ := by
      refine top_unique (H.P.l.span_chip.ge.trans
        (Submodule.topologicalClosure_mono (Submodule.span_mono ?_)))
      rintro _ ⟨v,rfl⟩
      obtain ⟨_,clear,mk⟩ := hR v
      exact tribute market h clear mk
    obtain ⟨_,b⟩ := bench c h
    have sustained := Plaza.Station.sustaining h.toSite y x (open₀.canX x)
      (open₀.plays y x) b T hz (fun w => fees w.val) dense lit Ω
    exact continuous_const.smul sustained.2

  -- The row at the charged weight, via all its chip values.
  have ha : a ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (g.setup.clock.vol_pos H.P.offset)).ne'
  change color χ = _
  rw [eq]
  refine (map_smul color a _).trans ?_
  refine g.rain H.P.l patch ⟨L,cont⟩ (·⁻¹) (.inr rfl) _ _ _
    (solve a H.κ C g.rainFactor ha) ?_
  intro v
  obtain ⟨o,good,mk⟩ := hR v
  have exch := (market.trades h up good q).exchange y x one_ne_zero
    mk lit tr ti (hear val ⟨v,o⟩ Ω) trivial
  rw [mul_assoc a]
  exact congrArg (a * ·) exch.2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz
