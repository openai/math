module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale

/-! # Disk arcs and analytic germs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Filter
open scoped Analytic

set_option autoImplicit false
open AlgebraicGeometry Topology Modular.Geo Hodge Function
variable {p : Nat.Primes}

local notation "C" => Cp p
local notation "D" => Disk p
local notation "ι" => algebraMap C D

open FormalMultilinearSeries

/-- Evaluation, using zero as default argument outside the range. -/
def pearl (t : C) : D →ₐ[C] C :=
  if ht : ‖t‖ < 1 then Disk.eval t ht else Disk.eval 0 (by simp)

@[simp] lemma pearl_zero (g : D) : pearl 0 g = Disk.coeff 0 g := by
  simp [pearl, Disk.eval_zero]

lemma pearl_X (t : C) (ht : ‖t‖ < 1) : pearl t Disk.X = t := by
  rw [pearl,_root_.dite_eq_left ht, Disk.eval_X]

lemma tiny : ∀ᶠ t : C in 𝓝 0, ‖t‖ < 1 :=
  (continuous_norm.continuousAt).eventually (gt_mem_nhds (by simp))

lemma pearl_expansion (g : D) :
    HasFPowerSeriesAt (fun t => pearl t g)
      (ofScalars C (fun n => Disk.coeff n g)) 0 := by
  refine ⟨1, ?_, by simp, ?_⟩
  · apply le_radius_of_bound (r := 1) _ ‖g‖
    intro n
    simpa [ofScalars_norm] using Disk.norm_coeff_le g n
  intro t ht
  have ht' : ‖t‖ < 1 := by rw [← ENNReal.ofReal_lt_one, ofReal_norm]; simpa using ht
  simpa [pearl, ht', mul_comm] using Disk.hasSum_eval (x := t) (hx := ht') g

lemma pearl_ext {g f : D} (h : ∀ᶠ t in 𝓝 0, pearl t g = pearl t f) : g = f :=
  Disk.ext fun n => congrFun (ofScalars_series_injective C C
    (((pearl_expansion g).congr h).eq_formalMultilinearSeries (pearl_expansion f))) n

lemma wane (a : C) : Tendsto (a * ·) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_id (x := 𝓝 0)).const_mul a

lemma exists_rain {f : C → C} (hf : AnalyticAt C f 0) :
    ∀ᶠ a in 𝓝 0, ∃ g : D, ∀ᶠ t in 𝓝 0, pearl t g = f (a * t) := by
  obtain ⟨q,h⟩ := hf
  filter_upwards [h.eventually_hasSum] with a ha
  have r := RelTB.of_totallyBounded (ha.summable.tendsto_atTop_zero.cauchySeq.totallyBounded_range)
  refine ⟨Disk.mk _ r, ?_⟩
  filter_upwards [(wane a).eventually h.eventually_hasSum,tiny] with t ht he
  rw [pearl,_root_.dite_eq_left he]
  exact (Disk.hasSum_eval t he (Disk.mk _ r)).unique
    (by simpa [apply_eq_pow_smul_coeff,mul_pow,mul_comm,mul_left_comm,mul_assoc] using ht)

open Sch

variable {R : Type} [CommRing R] {X Y : Sch R} {i : R →+* Cp p}

abbrev nozzle (i : R →+* C) : R →+* D := (ι).comp i

lemma pearl_over (i : R →+* C) (t : C) : (pearl t).toRingHom.comp (nozzle i) = i :=
  RingHom.ext fun _ => (pearl t).commutes _

/-- Evaluation of an arc. -/
def bead (γ : X.pt (nozzle i)) (t : C) : X.pt i := X.map _ (pearl_over i t) γ

lemma bead_app (f : X ⟶ Y) (γ : X.pt (nozzle i)) (t : C) :
    bead (f.app _ γ) t = f.app _ (bead γ t) :=
  (f.naturality _ (pearl_over i t) γ).symm

lemma bead_ext [IsSeparated X.scheme.hom] {γ δ : X.pt (nozzle i)}
    (h : bead γ =ᶠ[𝓝 0] bead δ) : γ = δ := by
  have := X.diagonal_isClosedImmersion
  obtain ⟨e, he⟩ := X.diagonal.range_app_joint (f := nozzle i) (γ, δ)
    (fun t : {t // bead γ t = bead δ t} => (pearl t.val).toRingHom)
    (fun t => pearl_over i _)
    (fun g hg => pearl_ext (h.mono fun t ht => by rw [map_zero]; exact hg ⟨t,ht⟩))
    (fun t => ⟨bead γ _, Prod.ext rfl t.property⟩)
  exact (congrArg Prod.fst he).symm.trans (congrArg Prod.snd he)

lemma bead_analytic (γ : X.pt (nozzle i)) : X.AnalyticPtAt (bead γ) 0 := by
  let lift : D →+* analyticRing C (0 : C) :=
    (RingHom.pi fun t => (pearl t).toRingHom).codRestrict _
      (fun g => (pearl_expansion g).analyticAt)
  have e : lift.comp (nozzle i) = analyticBase i 0 :=
    RingHom.ext fun _ => Subtype.ext (funext fun t => (pearl t).commutes _)
  exact ⟨X.map lift e γ, .of_forall fun t => X.map_map_eq (hj := rfl) (hij := pearl_over i t) rfl γ⟩

lemma exists_bead_spec {S : Type} [CommRing S] {u : R →+* S} (hu : u.FiniteType)
    {x : C → (spec u).pt i} (h : (spec u).AnalyticPtAt x 0) :
    ∀ᶠ a in 𝓝 0, ∃ γ : (spec u).pt (nozzle i), bead γ =ᶠ[𝓝 0] x ∘ (a * ·) := by
  obtain ⟨n,v,hv⟩ := exists_generates hu
  filter_upwards [eventually_all.mpr fun j => exists_rain ((hv.analyticPtAt_iff).mp h j)] with a ha
  choose g hg using ha
  have e : ∀ᶠ t in 𝓝 0, (pearl t).toRingHom ∘ g = evalCoords v (x (a * t)) :=
    (eventually_all.mpr hg).mono fun _ ht => funext ht
  obtain ⟨γ,hγ⟩ := (hv.range_evalCoords (f := nozzle i) g).mpr (by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    apply pearl_ext
    filter_upwards [e] with t ht
    rw [map_zero]
    refine (MvPolynomial.eval₂_comp_left (pearl t).toRingHom _ _ _).trans ?_
    rw [ht,pearl_over]
    exact (eval_evalCoords ..).trans (by rw [hq,map_zero]))
  refine ⟨γ, e.mono fun t ht => hv.injective_evalCoords ?_⟩
  rw [bead,evalCoords_map,hγ]; exact ht

lemma exists_bead [LocallyOfFiniteType X.scheme.hom]
    {x : C → X.pt i} (h : X.AnalyticPtAt x 0) :
    ∀ᶠ a in 𝓝 0, ∃ γ : X.pt (nozzle i), bead γ =ᶠ[𝓝 0] x ∘ (a * ·) := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains (x 0)
  obtain ⟨y,e⟩ := exists_eventually_lift
    (((c.analyticPtAt_iff hc).mp h).1.mono fun _ ht => (c.contains_iff_range _).mp ht)
  filter_upwards [exists_bead_spec c.finiteType (c.hom.analytic_of_open (h.congr e.symm))] with a ha
  obtain ⟨γ,hγ⟩ := ha
  refine ⟨c.hom.app _ γ, ?_⟩
  filter_upwards [hγ,(wane a).eventually e] with t ht he
  rw [bead_app,ht]; exact he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
