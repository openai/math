module

public import OAI.NumberTheory.BSD.C04.Down.Core
public import Mathlib.Order.SupIndep
import OAI.NumberTheory.BSD.C04.Indep

/-!
# Projecting age axes; transport and products of down-set representations

* `ageRes e`: retain axes indexed by `e`, keep the age.
* `ageMeasure_split`: mass in a pulled-back set times a constraint on
  omitted coordinates (sets arbitrary). `measurePreserving_ageRes`.
* `DownRep.res`, `DownRep.resTo`: represent down-sets on fewer axes.
* `DownRep.transport`: transport along a lattice map scaling lengths.
* `DownRep.iSum`: combine below finitely many independent blocks (colors).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory

namespace OAI.NumberTheory.BSD.C04

variable {ι κ : Type} {h : ℝ} {a : ι → ℝ}

def ageRes (e : κ → ι) (x : Age ι) : Age κ := (x.1, x.2 ∘ e)

lemma ageRes_mono (e : κ → ι) : Monotone (ageRes e) :=
  fun _ _ h => ⟨h.1, fun _ => h.2 _⟩

lemma continuous_ageRes (e : κ → ι) : Continuous (ageRes e) := by
  unfold ageRes Function.comp
  fun_prop

@[simp] lemma ageRes_fst (e : κ → ι) (x : Age ι) : (ageRes e x).1 = x.1 := rfl

@[simp] lemma ageRes_snd_apply (e : κ → ι) (x : Age ι) (i : κ) :
    (ageRes e x).2 i = x.2 (e i) := rfl

lemma ageRes_mapsTo (e : κ → ι) : MapsTo (ageRes e) (ageBox h a) (ageBox h (a ∘ e)) :=
  fun _ hx => mem_ageBox.mpr ⟨(mem_ageBox.mp hx).1, fun _ => (mem_ageBox.mp hx).2 _⟩

def agePull (e : κ → ι) (s : LowerSet (Age κ)) : LowerSet (Age ι) :=
  ⟨ageRes e ⁻¹' s.carrier, fun _ _ h hx => s.2 (ageRes_mono e h) hx⟩

@[simp] lemma mem_agePull {e : κ → ι} {s : LowerSet (Age κ)} {x : Age ι} :
    x ∈ agePull e s ↔ ageRes e x ∈ s := Iff.rfl

@[simp] lemma agePull_top (e : κ → ι) : agePull e ⊤ = ⊤ := rfl
@[simp] lemma agePull_bot (e : κ → ι) : agePull e ⊥ = ⊥ := rfl
@[simp] lemma agePull_sup (e : κ → ι) (s t) :
    agePull e (s ⊔ t) = agePull e s ⊔ agePull e t := rfl
@[simp] lemma agePull_inf (e : κ → ι) (s t) :
    agePull e (s ⊓ t) = agePull e s ⊓ agePull e t := rfl

@[simp] lemma agePull_uPrefix (e : κ → ι) (t) :
    agePull e (Age.uPrefix t) = Age.uPrefix t := rfl
@[simp] lemma agePull_yPrefix (e : κ → ι) (i t) :
    agePull e (Age.yPrefix i t) = Age.yPrefix (e i) t := rfl

variable [Fintype ι] [Fintype κ]

/-- Split axes according to `e`. -/
theorem ageMeasure_split {σ : Type} [Fintype σ] (e : κ ⊕ σ ≃ ι)
    (s : Set (Age κ)) (t : Set (σ → ℝ)) :
    ageMeasure h a (ageRes (e ∘ Sum.inl) ⁻¹' s ∩
      {x | (fun j => x.2 (e (Sum.inr j))) ∈ t}) =
    ageMeasure h (a ∘ e ∘ Sum.inl) s *
      Measure.pi (fun j => axisMeasure (a (e (Sum.inr j)))) t := by
  let ρ : (ι → ℝ) ≃ᵐ (κ → ℝ) × (σ → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi _)
  let φ : Age ι ≃ᵐ Age κ × (σ → ℝ) :=
    ((MeasurableEquiv.refl ℝ).prodCongr ρ).trans MeasurableEquiv.prodAssoc.symm
  let ν := fun i => axisMeasure (a i)
  let μ := axisMeasure h
  let ν₁ := Measure.pi fun i => ν (e (Sum.inl i))
  let ν₂ := Measure.pi fun j => ν (e (Sum.inr j))
  have hρ : MeasurePreserving ρ (Measure.pi ν) (ν₁.prod ν₂) :=
    (measurePreserving_piCongrLeft ν e).symm.trans
      (measurePreserving_sumPiEquivProdPi (fun i => ν (e i)))
  have hφ : MeasurePreserving φ (μ.prod (Measure.pi ν)) ((μ.prod ν₁).prod ν₂) :=
    (measurePreserving_prodAssoc μ ν₁ ν₂).symm.comp ((MeasurePreserving.id μ).prod hρ)
  exact (hφ.measure_preimage_emb φ.measurableEmbedding (s ×ˢ t)).trans (Measure.prod_prod s t)

private lemma axis_measure_one {x : ℝ} (hx : 0 < x) :
    axisMeasure x univ = 1 := by
  rw [axisMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le),
    inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one]

theorem ageMeasure_preimage_ageRes (e : κ → ι) (he : Function.Injective e)
    (ha : ∀ i, i ∉ range e → 0 < a i) (s : Set (Age κ)) :
    ageMeasure h a (ageRes e ⁻¹' s) = ageMeasure h (a ∘ e) s := by
  classical
  let R := range e
  let f : κ ⊕ ↥(Rᶜ) ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans (Equiv.Set.sumCompl R)
  have f₁ : f ∘ Sum.inl = e := rfl
  have hm : Measure.pi (fun j => axisMeasure (a (f (Sum.inr j)))) univ = 1 := by
    rw [Measure.pi_univ]
    exact Finset.prod_eq_one fun j _ => axis_measure_one (ha j.val j.property)
  have := ageMeasure_split (h := h) (a := a) f s univ
  rw [f₁, hm, mul_one] at this
  simpa using this

theorem measurePreserving_ageRes (e : κ → ι) (he : Function.Injective e)
    (ha : ∀ i, i ∉ range e → 0 < a i) :
    MeasurePreserving (ageRes e) (ageMeasure h a) (ageMeasure h (a ∘ e)) := by
  refine ⟨(continuous_ageRes e).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_ageRes e).measurable hs,
    ageMeasure_preimage_ageRes e he ha]

namespace DownRep
variable {L : Type*} [RankLat L]

lemma res_len (D : DownRep h a L) (e : κ ↪ ι)
    (s : LowerSet (Age κ)) {b : κ → ℝ} (hb : ∀ j, b j = a (e j)) :
    len (D.cut (agePull e s)) =
    len (D.cut ⊤) * (ageMeasure h b).real s := by
  rw [D.len_cut]
  by_cases ha : ∀ i, 0 < a i
  · change _ * (ageMeasure h a).real (ageRes e ⁻¹' s.carrier) = _
    rw [show b = a ∘ e from funext hb, measureReal_def,
      ageMeasure_preimage_ageRes _ e.injective (fun i _ => ha i)]
    rfl
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    have hμ : ageMeasure h a univ = 0 := by
      rw [ageMeasure, ← univ_prod_univ, Measure.prod_prod, Measure.pi_univ]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [axisMeasure, Ioo_eq_empty_of_le hi]
    have h0 := D.len_cut ⊤
    change _ = _ * (ageMeasure h a).real univ at h0
    rw [measureReal_def, hμ, ENNReal.toReal_zero, mul_zero] at h0
    rw [h0, zero_mul, zero_mul]

/-- Restrict to a sublist of axes, allowing rewrite of spans. -/
def resTo (D : DownRep h a L) (e : κ ↪ ι) {b : κ → ℝ} (hb : ∀ j, b j = a (e j)) :
    DownRep h b L where
  cut s := D.cut (agePull e s)
  cut_sup s t := D.cut_sup (agePull e s) (agePull e t)
  cut_inf s t := D.cut_inf (agePull e s) (agePull e t)
  len_cut s := res_len D e s hb

/-- Restrict to a sublist of axes. -/
def res (D : DownRep h a L) (e : κ ↪ ι) :
    DownRep h (a ∘ e) L :=
  D.resTo e (fun _ => rfl)

@[simp] lemma resTo_cut (D : DownRep h a L) (e : κ ↪ ι) {b : κ → ℝ}
    (hb : ∀ j, b j = a (e j)) (s) :
    (D.resTo e hb).cut s = D.cut (agePull e s) := rfl

@[simp] lemma res_cut (D : DownRep h a L) (e : κ ↪ ι) (s) :
    (D.res e).cut s = D.cut (agePull e s) := rfl

lemma resTo_flag [FTh L] (D : DownRep h a L) (e : κ ↪ ι) {b : κ → ℝ}
    (hb : ∀ j, b j = a (e j)) {f : Age κ → ℝ} (hf : Antitone f) :
    (D.resTo e hb).flag f = D.flag (f ∘ ageRes e) := by
  have hm := hf.comp_monotone (ageRes_mono e)
  have ht (s) : Age.atLeast (f ∘ ageRes e) s = agePull e (Age.atLeast f s) := by
    apply SetLike.ext; intro x
    rw [Age.mem_atLeast hm, mem_agePull, Age.mem_atLeast hf]
    rfl
  simp only [flag, ht, resTo_cut]

lemma res_flag [FTh L] (D : DownRep h a L) (e : κ ↪ ι)
    {f : Age κ → ℝ} (hf : Antitone f) :
    (D.res e).flag f = D.flag (f ∘ ageRes e) :=
  D.resTo_flag e (b := a ∘ e) (fun _ => rfl) hf

end DownRep

lemma profileScore_comp_ageRes (e : κ ↪ ι) {β : κ → ℝ} {γ : ι → ℝ}
    (hβ : ∀ j, γ (e j) = β j)
    (hγ : ∀ i, i ∉ range e → γ i ≤ 0) (t : ℝ) :
    profileScore t β ∘ ageRes e = profileScore t γ := by
  classical
  funext x
  have hsum :
      (∑ j, max (β j) 0 * (ageRes e x).2 j) =
      ∑ i, max (γ i) 0 * x.2 i := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
    · simp [hβ]
    · intro i _ hi
      have : i ∉ range e := by
        rintro ⟨j, rfl⟩
        exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      rw [max_eq_right (hγ i this), zero_mul]
  simp only [Function.comp_apply, profileScore, ageRes_fst, hsum]

lemma agePull_profileSupport (e : κ ↪ ι) {β : κ → ℝ} {γ : ι → ℝ}
    (hβ : ∀ j, γ (e j) = β j)
    (hγ : ∀ i, i ∉ range e → γ i ≤ 0) (t : ℝ) :
    agePull e (profileSupport t β) = profileSupport t γ := by
  apply SetLike.ext; intro x
  rw [mem_agePull, profileSupport, profileSupport,
    Age.mem_above (profileScore_antitone _ _), Age.mem_above (profileScore_antitone _ _),
    ← profileScore_comp_ageRes e hβ hγ]
  rfl

namespace DownRep
variable {L : Type*} [RankLat L]

lemma resTo_profile [FTh L] (D : DownRep h a L) (e : κ ↪ ι) {b : κ → ℝ}
    (hb : ∀ j, b j = a (e j)) {β : κ → ℝ} {γ : ι → ℝ}
    (hβ : ∀ j, γ (e j) = β j) (hγ : ∀ i, i ∉ range e → γ i ≤ 0) (t : ℝ) :
    (D.resTo e hb).profile t β = D.profile t γ := by
  rw [profile, resTo_flag D e hb (profileScore_antitone _ _),
    profileScore_comp_ageRes e hβ hγ]
  rfl

lemma res_profile [FTh L] (D : DownRep h a L) (e : κ ↪ ι)
    {β : κ → ℝ} {γ : ι → ℝ}
    (hβ : ∀ j, γ (e j) = β j) (hγ : ∀ i, i ∉ range e → γ i ≤ 0) (t : ℝ) :
    (D.res e).profile t β = D.profile t γ :=
  resTo_profile D e (b := a ∘ e) (fun _ => rfl) hβ hγ t

section Transport
variable {M : Type*} [RankLat M] {c : ℝ} (D : DownRep h a L) (g : L → M)
  (hsup : ∀ x y, g (x ⊔ y) = g x ⊔ g y)
  (hinf : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
  (hlen : ∀ x, len (g x) = c * len x)

/-- Transport a representation along a length-scaling lattice map. -/
def transport : DownRep h a M where
  cut s := g (D.cut s)
  cut_sup s t := (congrArg g (D.cut_sup s t)).trans (hsup _ _)
  cut_inf s t := (congrArg g (D.cut_inf s t)).trans (hinf _ _)
  len_cut s := by rw [hlen, hlen, mul_assoc, D.len_cut s]

@[simp] lemma transport_cut (s) :
    (D.transport g hsup hinf hlen).cut s = g (D.cut s) := rfl

end Transport

section Sum

variable {α : Type*}

private lemma cut_below (D : DownRep h a L) (s) : D.cut s ≤ D.cut ⊤ := by
  rw [← inf_eq_left, ← D.cut_inf, inf_top_eq]

variable {D : α → DownRep h a L}

lemma indep_cut (hi : iSupIndep (fun i => (D i).cut ⊤)) (s : α → LowerSet (Age ι)) :
    iSupIndep (fun i => (D i).cut (s i)) :=
  hi.mono fun _ => cut_below _ _

lemma len_iSup_cut [Fintype α] (hi : iSupIndep (fun i => (D i).cut ⊤))
    (s : α → LowerSet (Age ι)) :
    len (⨆ i, (D i).cut (s i)) = ∑ i, len ((D i).cut (s i)) :=
  (indep_cut hi s).len_iSup

lemma iSup_cut_sup (D : α → DownRep h a L) (s t : α → LowerSet (Age ι)) :
    (⨆ i, (D i).cut (s i ⊔ t i)) = (⨆ i, (D i).cut (s i)) ⊔ (⨆ i, (D i).cut (t i)) := by
  simp only [cut_sup, iSup_sup_eq]

variable [Finite α]

lemma iSup_cut_inf (hi : iSupIndep (fun i => (D i).cut ⊤))
    (s t : α → LowerSet (Age ι)) :
    (⨆ i, (D i).cut (s i ⊓ t i)) = (⨆ i, (D i).cut (s i)) ⊓ (⨆ i, (D i).cut (t i)) := by
  simp only [cut_inf]
  exact (hi.iSup_inf_iSup (fun i => cut_below _ (s i)) (fun i => cut_below _ (t i))).symm

lemma len_iSup_cut_const (hi : iSupIndep (fun i => (D i).cut ⊤))
    (s : LowerSet (Age ι)) :
    len (⨆ i, (D i).cut s) = len (⨆ i, (D i).cut ⊤) * (ageMeasure h a).real s := by
  cases nonempty_fintype α
  rw [len_iSup_cut hi (fun _ => s), hi.len_iSup, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (D i).len_cut s

/-- Join independent blocks with the same age box. -/
def iSum (D : α → DownRep h a L) (hi : iSupIndep (fun i => (D i).cut ⊤)) :
    DownRep h a L where
  cut s := ⨆ i, (D i).cut s
  cut_sup s t := iSup_cut_sup D (fun _ => s) (fun _ => t)
  cut_inf s t := iSup_cut_inf hi (fun _ => s) (fun _ => t)
  len_cut s := len_iSup_cut_const hi s

@[simp] lemma iSum_cut (hi : iSupIndep (fun i => (D i).cut ⊤)) (s) :
    (iSum D hi).cut s = ⨆ i, (D i).cut s := rfl

end Sum

end DownRep

end OAI.NumberTheory.BSD.C04
