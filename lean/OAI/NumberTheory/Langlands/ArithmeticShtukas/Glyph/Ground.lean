module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Tangent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Link.Derby
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Lilt
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Daylot.Water

public section

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply


/-! ## The looper supplies tangency

Price along the ray through the hub: use the calibration
of the left-restriction lamp at the solo stencil, washed
by the same era. On the desk this is the full ray display.
-/

open Probe Supply Podium PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
  {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W}
  {u : Arc e g} {s : ℕ → ℕ} {d : ℕ} {x : Panel}
  {ax : u.Arch s d x}
  {Λ : Type}
  {p : SSP.Prize Λ g e.b.base (core r)}


omit [Serre.Available] in
open Lab in
lemma solo_route (x : Panel) (d : ℕ) (t : ℍ) :
    ((x.solo d).stencil x.F).route (here t) = fun _ => (t:ℂ) := by
  let e := (x.solo d).stencil x.F
  have h : e.dir () = fun _ => 1 :=
    x.F.pack_extend (fun _ => (1:ℚ))
  change e.route _ = _
  rw [Stencil.route_apply, show e.origin = 0 from rfl, map_zero, map_zero, sub_zero,
    show here t = (t:ℂ) • rc (Euler.axis ()) by
      funext ⟨⟩; simp [Euler.axis_eq_single]; rfl,
    map_smul,cx_rc,rx_axis,Stencil.mat_axis,h]
  funext i
  simp

lemma wash (px : ax.Paso) : Wash ((x.day s d).stencil x.F) :=
  px.seat.ready.ok.wash 0

variable [Db.Law] [BrewLaw] [InkLaw] [o.U.CI] [Rollout.Tools]
    [RoofLaw] [SealLaw] [PrismLaw] [PricingAPI]
    [S.Pulls] [ComparisonAPI]

lemma tangible (px : ax.Paso) (wx : u.Crew x.F) (cp : Currency p) :
    Tangent (r := e.derby x.F (big r)) (d := d) (e := x.F.degrees s) cp (ax.leg wx) := by
  have g := px.right.good (big_valid r) (.refl _)
  have age : o.port.Ripe o.recd x.F (big r) :=
    ⟨o.btn,s,px.seat.air.tgt⟩
  have edge : ((x.day s d).stencil x.F).EdgeL ((x.solo d).stencil x.F) 0 := by
    have e := (x.solo d).edge_pair x.F s 0 0
    rw [add_zero] at e
    exact e
  have bay : Bay (big r) (squeeze r) := (squeeze_top r).ge
  intro t ht
  have route : ((x.solo d).stencil x.F).route (here t) ∈ x.F.cone.tube := by
    rw [solo_route]
    exact Lab.orthant_tube.mpr fun _ => t.im_pos
  have h := g.tune_shines_bay age (wash px) 0 edge bay .direct
    (Lab.orthant_tube.mpr (here_mem t)) route
  rw [Aperture.tune_def, solo_route, ← hue_safe ht] at h
  rw [← DMap.mk_rep ((ax.right.cup x.F).aperture.light _ _)] at h
  exact h.shows o.br.good


lemma colored (px : ax.Paso) (wx : u.Crew x.F) (cp : Currency p)
    {c : Crown p (e.derby x.F (big r)) (x.deg s d)} (hc : c.cup.Clear)
    (fits : (c.pass (ax.leg wx)).Fits)
    (arr : c.Arrives ((x.day s d).stencil x.F))
    (fills : Refill c.cup) :
    Colored (d := d) (e := x.F.degrees s) cp c := by
  let t := hue x.F I
  have mem := Lab.orthant_tube.mpr (show ∀ i, 0 < (t.val i).im from
    fun i => zero_lt_one.trans_le (t.property i))
  obtain ⟨q,pos,route⟩ := (wash px).cover mem
  exact refill fits hc fills (tangible px wx cp) pos (arr.pin cp t pos route)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
