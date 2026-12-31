module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Payments
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Tests
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.PairRates
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamGentle
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Recognition

/-!
# Proof of Primer and its Canvas

For the Primer, assemble rectangle laws and the pulse bounds after verifying
the local-motion ingredient. For the Canvas, use exactly the stage
rectangle isomorphism and seam recognition.

Assumes edge geometry and spray, and residue cardinal normalization,
here to keep imports narrow; discharged in Closure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer

open Studio

section LocalMotion

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

open LocalWeil

variable [StabProjection K]

/-- Fixing a place point means coming from a local movement at the
level of time and absolute Galois action (up to conjugation). -/
private lemma fixed_weil {x : PlacePt K} {z : TimeGroup K} (hz : z • x = x)
    {v : Place ℚ} (hv : x.rational = v) :
    ∃ (w : LocalWeil v.Comp) (g : AbsGal ℚ), z.1 = ntime _ w ∧
      TimeGroup.gal K z = g * v.loc.galMap (toGalois _ w) * g⁻¹ := by
  let P := Prolong.std K (ClosureHom.id ℚ) v
  obtain ⟨a, ha⟩ := (P.pt.rational_eq x).mp (P.place.trans hv.symm)
  obtain ⟨t, ht⟩ := ZF.subtype_surjective K (ClosureHom.id ℚ) (a⁻¹ * z * a)
  have hfix : ZF.subtype K _ t • P.pt = P.pt := by
    rw [ht, mul_smul, ha, mul_smul, hz, ← ha, inv_smul_smul]
  let u : P.D := ⟨t, hfix⟩
  have inP : (P.toGal u, P.time u) ∈ Set.range (P.toGal.prod P.time) := ⟨u, rfl⟩
  rw [StabProjection.range_eq] at inP
  obtain ⟨w, e⟩ := inP
  change (toGalois _ w, ntime _ w) = _ at e
  obtain ⟨gal, time⟩ := Prod.mk.inj e
  refine ⟨w, TimeGroup.gal K a, ?_, ?_⟩
  · rw [time, P.time_apply]
    change z.1 = (ZF.subtype K _ t).1
    rw [ht]
    simp [mul_comm]
  · rw [gal, ← show P.loc = v.loc from Prolong.std_loc .., P.galMap_toGal]
    have g := ZF.galMap_gal K _ t
    rw [ClosureHom.id_galMap_apply, ht] at g
    rw [g, map_mul, map_mul, map_inv]; group

private lemma fixed_local (hc : ∀ v : FinPlace ℚ, resCard v.Comp = v.q)
    {x : PlacePt K} {z : TimeGroup K} (hz : z • x = x) :
    Local z x.rational := by
  generalize hv : x.rational = v
  obtain ⟨w, g, time, gal⟩ := fixed_weil hz hv
  cases v with
  | finite v =>
    rw [Local, time, ← hc]
    change LocalWeil v.Comp at w
    exact ⟨_, _, ntime_apply_na w, degree_toGalois w, g, gal⟩
  | infinite v => exact ⟨_, g, gal⟩

end LocalMotion

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {R : Rates K}

private lemma canvas {P : Packets K} {L : D.Binding P}
    (h : L.Fixture R) (ready : L.fixed.stage.Ready) (p : ℕ) [Fact p.Prime] :
    Nonempty (Marquetry.Canvas L.fixed.stage p (tablet D p)) := by
  let ink (U : Coef) (d) := ((h.draws U).equiv d).symm
  have cancel (U d x) : Lens.eta D.E.R _ (L.ink U (ink U d x)) = x.val :=
    congrArg Subtype.val (((h.draws U).equiv d).apply_symm_apply x)
  refine ⟨⟨fun n => ink (digit p n), ?_, ?_, ?_⟩⟩
  · intro n d e le v w eqn
    let U := digit p n
    have vm : (ink U d v).val ∈ D.X U e :=
      (h.equipped.rect U).toRect.mono le (ink U d v).property
    exact (h.draws U).inj e vm (ink U e w).property
      ((cancel ..).trans (eqn.trans (cancel ..).symm))
  · intro m n le d v
    let x := ink (digit p n) d v
    let f := digit.down p le
    refine (h.draws (digit p m)).inj d (D.goes f d x.property) (ink _ d _).property ?_
    refine Eq.trans ?_ (cancel _ d _).symm
    change Lens.eta D.E.R _ (L.ink _ (D.map f x)) = (Lens.map (L.map f)).f v
    rw [h.natural f x.property, ← Lens.map_eta]
    exact congrArg _ (cancel _ d v)
  -- The kernel question is exactly about agreement modulo this lag ideal
  · intro n i j ne e he ce d v
    refine (Gait.Echo.colimitKernel_iff h ready ne he ce (ink _ d v).property).symm.trans ?_
    exact iff_of_eq (congrArg (fun z => z ∈ _) (cancel _ d v))

variable [HaveEdgeGeometry] [HaveSpray]

theorem assemble (hc : ∀ v : FinPlace ℚ, resCard v.Comp = v.q) : API where
  canvas h := canvas h
  warranty {K} _ _ _ _ _ _ _ _ _ _ {R} _ {D} energy eqp := by
    have e (F : Profile K) (gen : Gentle F) : R.energy F = (wave F).toReal := by
      rw [energy gen, ENNReal.toReal_ofReal (Rates.Valid.energy_nonneg gen)]
    let ok := eqp.rect
    refine {
      one := by simpa only [Rat.cast_one] using eqp.rendered 1 one_pos le_rfl
      vertical := eqp.vertical
      stone := fun U => (ok U).stone
      length := fun U => (ok U).length
      meet := fun U d d' => ((ok U).inf d d').symm
      crt := fun U _ _ _ _ => crt (ok U).toRect
      separation := separation ok (fixed_local hc)
      energy := e
      priced := fun F r pr => ⟨?_, plateau ok pr, transfer ok pr⟩
      compact := fun U _ _ F _ _ => cut_stone (ok U).toRect F
      pull := fun U _ _ _ _ => cut_pull (ok U)
      overlap := fun U _ _ _ _ _ => cut_overlap (ok U).toRect
      reads := fun U _ _ F _ ne => sieve_reads (ok U).toRect ne F
      seam := fun f hf cf => ⟨_, fun _ => rfl, f.profile_gentle hf (Seam.exists_box cf)⟩
    }
    have gen := pr.gentle
    refine ⟨by rw [energy gen]; exact ENNReal.ofReal_ne_top, ?_⟩
    intro U i j d ne
    rw [← sieve_reads (ok U).toRect ne, ← e F gen]
    exact ⟨(ok U).upper ne gen pr.rate,
      fun ha hb => (ok U).lower ne gen pr.rate (sub_pos.mp ha) (sub_pos.mp hb),
      (ok U).high ne gen pr.rate⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer
