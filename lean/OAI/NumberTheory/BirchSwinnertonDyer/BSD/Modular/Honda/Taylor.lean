module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Reads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
public import Mathlib.Analysis.Analytic.Order

/-!
# Taylor series and associated formal arcs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Honda

open Topology Common PowerSeries
open scoped LaurentSeries

variable {f g : ℂ → ℂ}

def jet (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  mk fun n => iteratedDeriv n f 0 / n.factorial

lemma coeff_jet (f : ℂ → ℂ) (n : ℕ) :
    coeff n (jet f) = iteratedDeriv n f 0 / n.factorial := coeff_mk ..

@[simp] lemma constant_jet (f : ℂ → ℂ) : constantCoeff (jet f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff,coeff_jet]; simp

lemma coeff_one_jet (f : ℂ → ℂ) : coeff 1 (jet f) = deriv f 0 := by simp [coeff_jet]

lemma jet_sums (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 0, HasSum (fun n => coeff n (jet f) * z ^ n) (f z) := by
  simpa [coeff_jet,mul_comm] using hf.hasFPowerSeriesAt.eventually_hasSum

lemma jet_reads (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 0, GF.Reads (jet f) z (f z) :=
  (jet_sums hf).mono fun _ => (GF.Reads.powerSeries _).mpr

lemma jet_eq (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (e : jet f = jet g) : f =ᶠ[𝓝 0] g :=
  ((jet_reads hf).and (jet_reads hg)).mono fun _ h =>
    GF.Reads.unique h.1 (e.symm ▸ h.2)

lemma jet_congr (e : f =ᶠ[𝓝 0] g) : jet f = jet g := by
  ext; simp [coeff_jet,e.iteratedDeriv_eq]

lemma jet_unique (hf : AnalyticAt ℂ f 0) (s : ℂ⟦X⟧)
    (h : ∀ᶠ z in 𝓝[≠] 0, GF.Reads s z (f z)) : jet f = s := by
  have := GF.Reads.unique_germ tendsto_id ((jet_reads hf).filter_mono nhdsWithin_le_nhds) h
  exact IsFractionRing.injective ℂ⟦X⟧ ℂ⸨X⸩ this

lemma jet_const (z : ℂ) : jet (fun _ => z) = C z := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_jet,iteratedDeriv_const]

lemma jet_id : jet (fun z => z) = X := by
  refine jet_unique analyticAt_id _ (.of_forall fun z => (GF.Reads.powerSeries _).mpr ?_)
  convert hasSum_single 1 _ using 1 <;> simp [coeff_X]
  grind

lemma jet_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun z => f z + g z) = jet f + jet g := by
  apply jet_unique (hf.add hg)
  filter_upwards [(jet_reads hf).filter_mono nhdsWithin_le_nhds,
    (jet_reads hg).filter_mono nhdsWithin_le_nhds] with z h k
  simpa using h.add k

lemma jet_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun z => f z * g z) = jet f * jet g := by
  apply jet_unique (hf.mul hg)
  filter_upwards [(jet_reads hf).filter_mono nhdsWithin_le_nhds,
    (jet_reads hg).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h k hz
  simpa using h.mul k hz

abbrev Desk := Sch.analyticRing ℂ (0:ℂ)

def inks : Desk →+* ℂ⟦X⟧ where
  toFun f := jet f.val
  map_zero' := by change jet (fun _ => 0) = _; simp [jet_const]
  map_one' := by change jet (fun _ => 1) = _; simp [jet_const]
  map_add' f g := jet_add f.prop g.prop
  map_mul' f g := jet_mul f.prop g.prop

lemma jet_pow (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    jet (fun z => f z ^ n) = jet f ^ n :=
  map_pow inks ⟨_,hf⟩ n

lemma jet_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun z => f z - g z) = jet f - jet g :=
  map_sub inks ⟨_,hf⟩ ⟨_,hg⟩

lemma jet_sum {ι : Type*} (s : Finset ι) (u : ι → ℂ → ℂ)
    (hu : ∀ i, AnalyticAt ℂ (u i) 0) :
    jet (fun z => ∑ i ∈ s, u i z) = ∑ i ∈ s, jet (u i) := by
  let v (i : ι) : Desk := ⟨_,hu i⟩
  have he : (fun z => ∑ i ∈ s, u i z) = (∑ i ∈ s, v i).val :=
    funext fun z => (map_sum (Sch.analyticEval 0 z) v s).symm
  rw [he]; exact map_sum inks v s

lemma jet_comp (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) :
    jet (fun z => f (g z)) = chain (jet f) (jet g) := by
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa [ContinuousAt,h0] using hg.continuousAt
  have hc : constantCoeff (jet g) = 0 := by simp [h0]
  ext n
  obtain ⟨F,hF,he⟩ := hf.exists_eventuallyEq_sum_add_pow_mul (n+1)
  have he' : (fun z => f (g z)) =ᶠ[𝓝 0] fun z =>
      ∑ i ∈ Finset.range (n+1), (coeff i (jet f) * g z ^ i)
      + g z ^ (n+1) * F (g z) := by
    filter_upwards [ht.eventually he] with z hz
    rw [hz,smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul,coeff_jet]; ring
  have hF' : AnalyticAt ℂ (fun z => F (g z)) 0 :=
    AnalyticAt.comp (by rwa [h0]) hg
  rw [jet_congr he',jet_add (by fun_prop) (by exact (hg.pow _).mul hF'),
    jet_sum _ _ (by intro i; fun_prop),jet_mul (hg.fun_pow _) hF',jet_pow hg]
  rw [coeff_chain hc,map_add,map_sum]
  have low : X ^ (n+1) ∣ jet g ^ (n+1) * jet (fun z => F (g z)) :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hc) _) _
  rw [X_pow_dvd_iff.mp low n (Nat.lt_succ_self _),add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jet_mul analyticAt_const (hg.fun_pow _),jet_const,jet_pow hg,coeff_C_mul]

/-! ### Taylor series of analytic point families -/

open Sch

variable {R : Type} [CommRing R] {a : R →+* ℂ} {G : GS R}

lemma inks_comp : inks.comp (analyticBase a (0:ℂ)) = C.comp a :=
  RingHom.ext fun _ => jet_const _

/-- An analytic trajectory, and its Taylor series viewed as a formal arc. -/
def Stamp (G : GS R) {a : R →+* ℂ}
    (x : ℂ → G.pt a) (t : G.pt (C.comp a)) : Prop :=
  ∃ b : G.pt (analyticBase a (0:ℂ)),
    (∀ᶠ z in 𝓝 (0:ℂ), G.map (analyticEval 0 z) rfl b = x z) ∧
    G.map inks inks_comp b = t

variable {x y : ℂ → G.pt a} {t u : G.pt (C.comp a)}

lemma exists_stamp (h : G.AnalyticPtAt x 0) : ∃ t, Stamp G x t := by
  obtain ⟨b,hb⟩ := h
  exact ⟨_,b,hb,rfl⟩

namespace Stamp

lemma analytic : Stamp G x t → G.AnalyticPtAt x 0
  | ⟨b,hb,_⟩ => ⟨b,hb⟩

lemma congr (h : Stamp G x t) (e : x =ᶠ[𝓝 0] y) : Stamp G y t := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨b,(hb.and e).mono fun _ h => h.1.trans h.2,rfl⟩

lemma chart (h : Stamp G x t) (c : G.space.AffChart) (hc : c.contains (x 0)) :
    c.contains t ∧ ∀ r, c.coord r t = jet (fun z => c.coord r (x z)) := by
  obtain ⟨b,hb,rfl⟩ := h
  rw [← hb.self_of_nhds] at hc
  obtain ⟨m,hm,k⟩ := c.hom.analyticLift_open b ((c.contains_iff_range _).mp hc)
  let b' : G.pt (analyticBase a (0:ℂ)) := G.map (analyticModify hm) rfl b
  have hc' : c.contains b' := (c.contains_iff_range _).mpr k
  have e : G.map inks inks_comp b' = G.map inks inks_comp b :=
    G.map_map_eq (RingHom.ext fun d => jet_congr (analyticModify_eq hm d)) _
  rw [← e]
  refine ⟨c.contains_map hc' _ _, fun r => (c.coord_map hc' inks inks_comp r).trans ?_⟩
  apply jet_congr
  filter_upwards [hm,hb] with z hz ez
  change analyticEval 0 z (c.coord r b') = _
  rw [← c.coord_map hc' (analyticEval 0 z) (g := a) rfl]
  congr 1
  exact (analyticFamily_modify (X := G.space) hm b z).trans
    ((congrArg (G.space.analyticFamily a 0 b) hz).trans ez)

lemma unique (h : Stamp G x t) (k : Stamp G x u) : t = u := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (x 0)
  obtain ⟨hc1,he1⟩ := h.chart c hc
  obtain ⟨hc2,he2⟩ := k.chart c hc
  exact c.eq_of_coord_eq hc1 hc2 fun r => (he1 r).trans (he2 r).symm

lemma add (h : Stamp G x t) (k : Stamp G y u) :
    Stamp G (fun z => x z + y z) (t + u) := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := k
  exact ⟨b+c,by filter_upwards [hb,hc] with z hz ez; rw [map_add,hz,ez],map_add ..⟩

lemma sub (h : Stamp G x t) (k : Stamp G y u) :
    Stamp G (fun z => x z - y z) (t - u) := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := k
  exact ⟨b-c,by filter_upwards [hb,hc] with z hz ez; rw [map_sub,hz,ez],map_sub ..⟩

lemma zero : Stamp G (a := a) (fun _ => 0) 0 :=
  ⟨0,.of_forall fun _ => map_zero _,map_zero _⟩

lemma nsmul (h : Stamp G x t) (n : ℕ) :
    Stamp G (fun z => n • x z) (n • t) := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨n • b,by filter_upwards [hb] with z hz; rw [map_nsmul,hz],map_nsmul ..⟩

lemma zsmul (h : Stamp G x t) (n : ℤ) :
    Stamp G (fun z => n • x z) (n • t) := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨n • b,by filter_upwards [hb] with z hz; rw [map_zsmul,hz],map_zsmul ..⟩

lemma of_chart (ha : G.AnalyticPtAt x 0) (c : G.space.AffChart)
    (hc : c.contains (x 0)) (ht : c.contains t)
    (e : ∀ r, c.coord r t = jet (fun z => c.coord r (x z))) : Stamp G x t := by
  obtain ⟨u,h⟩ := exists_stamp ha
  obtain ⟨hu,k⟩ := h.chart c hc
  rwa [c.eq_of_coord_eq ht hu (fun r => (e r).trans (k r).symm)]

lemma composition (h : Stamp G x t) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0)
    (i : ℂ⟦X⟧ →+* ℂ⟦X⟧) (hi : i.comp (C.comp a) = C.comp a)
    (hic : ∀ s, i s = chain s (jet g)) :
    Stamp G (fun z => x (g z)) (G.map i hi t) := by
  have ha : G.AnalyticPtAt x (g 0) := by rw [h0]; exact h.analytic
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (x 0)
  obtain ⟨ht,k⟩ := h.chart c hc
  refine of_chart (ha.comp hg) c (by simpa [h0]) (c.contains_map ht i hi) fun r =>
    (c.coord_map ht i hi r).trans ?_
  rw [k,hic]
  exact (jet_comp (h.analytic.coord c hc r) hg h0).symm

lemma expand (h : Stamp G x t) (p : ℕ) (hp : p ≠ 0)
    (hi : (PowerSeries.expand p hp).toRingHom.comp (C.comp a) = C.comp a) :
    Stamp G (fun z => x (z^p)) (G.map _ hi t) := by
  refine h.composition (g := fun z => z^p) (by fun_prop) (zero_pow hp) _ hi fun s => ?_
  rw [jet_pow (f := fun z => z) analyticAt_id,jet_id,chain_expand _ hp]; rfl

lemma center (h : Stamp G x t) (hi : constantCoeff.comp (C.comp a) = a) :
    G.map _ hi t = x 0 := by
  obtain ⟨b,hb,rfl⟩ := h
  exact (G.map_map_eq (RingHom.ext fun _ => constant_jet _) b).trans hb.self_of_nhds

end Stamp


/-! ### More scalar series -/

lemma jet_exists_of_convergent {s : ℂ⟦X⟧} {w : ℂ} (hw : w ≠ 0)
    (h : Summable (fun n => coeff n s * w ^ n)) :
    ∃ f, AnalyticAt ℂ f 0 ∧ jet f = s := by
  let P := FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n s)
  have hr : 0 < P.radius :=
    (show 0 < (‖w‖₊ : ENNReal) by simp [hw]).trans_le
      (P.le_radius_of_summable (by simpa [P] using h.norm))
  have hp := (P.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  refine ⟨_,hp.analyticAt, jet_unique hp.analyticAt s ?_⟩
  filter_upwards [hp.eventually_hasSum.filter_mono nhdsWithin_le_nhds]
    with z hz
  rw [GF.Reads.powerSeries]
  simpa [P,mul_comm] using hz

lemma coeff_jet_deriv (n : ℕ) :
    coeff n (jet (deriv f)) = coeff (n+1) (jet f) * (n+1 : ℂ) := by
  simp only [coeff_jet,iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

lemma coeff_jet_scale (hf : AnalyticAt ℂ f 0) (r : ℂ) (n : ℕ) :
    coeff n (jet (fun z => f (r*z))) = coeff n (jet f) * r^n := by
  have ht : Tendsto (fun z => r*z) (𝓝 0) (𝓝 (0:ℂ)) := by
    simpa using tendsto_const_nhds (x := r) |>.mul (@tendsto_id _ (𝓝 (0:ℂ)))
  have ha : AnalyticAt ℂ (fun z => f (r*z)) 0 :=
    AnalyticAt.comp (by simpa) (by fun_prop)
  have he := jet_unique ha (mk fun n => coeff n (jet f) * r^n) (by
    filter_upwards [(ht.eventually (jet_sums hf)).filter_mono nhdsWithin_le_nhds] with z hz
    rw [GF.Reads.powerSeries]
    simpa [mul_pow,mul_assoc] using hz)
  rw [he,coeff_mk]

lemma jet_pulled (hf : AnalyticAt ℂ f 0) (k : ℕ) (hk : k ≠ 0) :
    jet (fun z => f (z^k)) = expand k hk (jet f) := by
  rw [jet_comp (g := fun z => z^k) hf (by fun_prop) (zero_pow hk),
    jet_pow (f := fun z => z) analyticAt_id, jet_id,chain_expand _ hk]

lemma jet_monomial (n : ℕ) (b : ℂ) :
    jet (fun z => b*z^n) = C b * X ^ n := by
  rw [jet_mul analyticAt_const (by fun_prop),jet_const,
    jet_pow (f := fun z => z) analyticAt_id,jet_id]

end BSD.Modular.Honda

end OAI.NumberTheory.BirchSwinnertonDyer
