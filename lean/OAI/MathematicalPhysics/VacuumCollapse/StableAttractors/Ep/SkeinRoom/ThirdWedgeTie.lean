module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeSetup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeWeft

-- internal

/-!
# Extra forward estimates used in slow metric inversion and auxiliary waves

* `extra`: port to `Inverse`, `LowAux` for the forward facts (at
  a given setup), including additional properties on one-dimensional
  plots used for linearization (see `Rest`).
* `tie`: lateral ties to the auxiliary estimates in `LowAux`, e.g.
  for the transfer of the constraint wave operator. Here work with
  an even larger reserve: H^(−0.6) perturbations of station.

Proof using `Weft` and comparison on swatches (as for `Direct`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

noncomputable section

open Wedge ER
open scoped Accelerate

variable [Epoch]

public theorem extra [Setup] : Rest ∧ Forward := /-impl-/
  ⟨rest, forward⟩

@[expose] public section

/-- Aligned constraint; as for LowAux, full law, aligned by composition. -/
abbrev wc [Cur] (x : Draft) := deck.law.C x.lab ∘ x.chart

/-- Aligned constraint wave operator; as for LowAux. -/
abbrev wcF [Cur] (x : Draft) (h : VecF) :=
  deck.law.cF x.lab (h ∘ x.back) ∘ x.chart

/-- Host metric in aligned chart (tensorial pullback). -/
abbrev hostGeo [Cur] (x : Draft) :=
  pullMetric x.chart (tensor x.lab)

/-- Properties at the draft to support the auxiliary estimates:
nearby pose, skew condition and metric estimates for guards;
aligned constraint estimates (initial input);
small change in constraint wave operator from station (for transfer). -/
structure Tie (S : Spool) (x : ℋ Draft) : Prop where
  nearby : Ev (Nearby x.conf.pose)
  skew : Ev (∀ t, skew cfg rates (hostGeo x ∘ X.cons t) = 0)
  geo (y : ℋ (X 4)) (_ : Ev (y ∈ deck.D)) :
    ordinary.Sym (cfg.N + 1) (hostGeo x) y 1 1 ∧
    ¬ K.g.Dom (1 : ℋ ℝ) (dist (hostGeo x y) (deck.aligned y))
  con : S.Aux (fun _ ↦ H.val ^ (0.0001 : ℝ)) (wc x) ∧ Ev (Cyl.Periodic (wc x) Δ)
  test {w : ℋ (ℝ → ℝ)} {h : ℋ VecF} :
    K.g.StepEnv w → S.Aux w h →
    S.AuxForce (fun t ↦ H.val ^ (-0.5 : ℝ) * w t) (wcF x h - wcF still h) ∧
    Ev (Cyl.Periodic h Δ → Cyl.Periodic (wcF x h - wcF still h) Δ)

end
variable [Setup] {S : Spool}

-- begin internal

namespace Swatch.Body
open scoped EvRW

attribute [local instance] Setup.ready Setup.stock Setup.ladder

private theorem geo_stock {P : Swatch S} (h : P.Body 80)
    {y : ℋ (X 4)} (hy : Ev (y ∈ D.wedge)) :
    (P.meter (y 0) 1).Stock (cfg.N + 1) (fun q ↦ hostGeo (P.d q)) y := by
  have read : Readable kRem (1 + ↑(cfg.N + 1 : ℕ)) y := ⟨hy, .inl (by room)⟩
  -- Infer this type before unifying with the goal to save elaboration.
  have stock := Desk.Posed.geom (g := fun z : X P.n × X 4 ↦ P.host z.1)
    (h.posed4 (k := 1) (n := cfg.N + 1 + 2) (wedge_full hy) (by room))
    (h.host_stock (k := 1) (n := cfg.N + 1) read (by room))
  exact stock

omit [Epoch] in
private theorem stock_symbol {l : ℕ} {m : Meter l} {f : ℋ (X l → X 4 → Mat 4)}
    {n : ℕ} {y : ℋ (X 4)} (h : m.Stock n f y) :
    ordinary.Sym n (f m.p) y 1 1 :=
  ⟨fun _ hi ↦ Ev.mono h.reg fun a ↦ a.self_of_nhds.lower hi,
    fun w hw _ ↦ (h.light.view w (by exact_mod_cast hw)).val⟩

private theorem still_geo : Ev (hostGeo still.trim = deck.aligned) := by
  evt [still_facts.trim, still_facts.lab] with t l
  rw [t, hostGeo, l]
  rfl

variable {P : Swatch S} (h : P.Body 600000)
include h

omit [Setup] in
theorem hi : P.Body 80 := h.lower (by norm_num)

theorem tie {x : ℋ Draft} (he : Ev (x = P.d P.p)) (hp : Ev (P.x P.p).Periodic) :
    Tie S x where
  nearby := he.mp (h.hi.nearby.mono fun e h ↦ h.symm ▸ e)
  skew := by
    evt [he, h.hi.lo.host_germ] with e g
    rw [e]
    exact fun t ↦ (g t).self_of_nhds.skew
  geo y hy := by
    evrw [he, ← still_geo]
    refine ⟨by simpa using! stock_symbol (geo_stock h.hi hy), ?_⟩
    -- Compare: 80 ppm bound above (even through one parameter derivative).
    have d := h.compare (k := 0) (show (80 : ℝ) ≤ 600000 by norm_num)
      (fun x _ ↦ hostGeo x.trim) (fun h ↦ (geo_stock h hy).val.view)
    simp only [dist_eq_norm]
    intro p
    apply chip.tiny (show (0 : ℝ) < 600000 - 80 by norm_num)
    simpa using! p.trans d.val.norm
  con := by
    evrw [he]
    refine ⟨h.hi.con.at_param.split.mono ?_, (hp.mp h.hi.echo).mono fun z ↦ z.con⟩
    intro _
    exact H_dom.mp ((H.const_bd (1 : ℝ)).mono (by norm_num)).dom
  test hw hh := by
    obtain ⟨_, sp⟩ := hh
    let L : Lamp S := ⟨_, _, _, hw, sp⟩
    -- Compare on the *split*, to gain even on the tail.
    have := h.sharpen_split (show (80 : ℝ) ≤ 600000 by norm_num)
      (fun x _ ↦ wcF x.trim L.f)
      (fun x B ↦ deck.law.base.cF (x.trimPart B ∘ x.trim.back) (L.a ∘ x.trim.back)
        ∘ x.trim.chart)
      (fun h ↦ h.test L)
    evrw [he, ← still_facts.trim]
    constructor
    · apply this.at_param.split.mono
      intro t
      have d := chip.pay h.ok (show 2 ≤ 10 * root by room)
        (show (500000 : ℝ) + 1/2 ≤ 600000 - 80 by norm_num)
      rw [show (-0.5 : ℝ) = -500000/1000000 by norm_num]
      exact (d.mul_right (L.w t)).congr (Ev.all (by intro; ring))
    · evt [hp.mp h.hi.echo, still_facts.periodic.mp (h.plain 80).echo] with a b
      exact fun hh y ↦ congrArg₂ (· - ·) (a.test _ hh y) (b.test _ hh y)

end Swatch.Body

-- end internal

/-- Forward estimates at an aligned periodic draft with the larger reserve. -/
public theorem tie {x : ℋ Draft} (hs : S.Ok) (hx : Ev x.Aligned) (hp : Ev x.Periodic)
    (h : S.Small (fun _ ↦ H.val ^ (-0.60 : ℝ)) (x - still)) :
    Tie S x := /-impl-/ by
  obtain ⟨B, h⟩ := h
  have hh : (Swatch.single S x (B + stillPart)).Body 600000 :=
    .single hs (by
      simpa [chip, show (-600000 : ℝ) / 1000000 = -0.60 by norm_num] using h)
  exact hh.tie (hx.mp (hh.hi.lo.fixed.mono fun e ha ↦ (e ha).symm)) hp

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
