module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Nuclear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Operator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Nuclear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Prod

/-!
# Analytic columns: locality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter TopologicalSpace
open scoped ENNReal Topology

/-!
## Graph norm and countably many bounds

To realize countably many maps as bounded simultaneously after a
single smaller source ball, shrink each by a scalar far enough for
summable costs, then take the graph norm for the tuple.
-/

namespace BSD.P3.ArcCat

open Vol

variable {S : Probe} [S.Saturated] {X Y Z : Ban ℂ S}

open Ban in
lemma graph_price (f : X ⟶ Y) :
    ∃ W, ∃ g : W ≅ X, ocost g.hom 0 = 0 ∧ ocost (g.hom ≫ f) 0 = 0 ∧
      ocost g.inv 0 ≤ ocost f 0 := by
  let d := fst X Y ≫ f - snd X Y
  let g := (ker d).ι ≫ fst X Y
  have h : g ≫ f = (ker d).ι ≫ snd X Y := by
    have e := ker_ι_comp d
    unfold d at e
    rw [Preadditive.comp_sub, sub_eq_zero, ← Category.assoc] at e
    exact e
  refine ⟨_,⟨g,kerLift d (Ban.lift (𝟙 X) f) (by simp [d]),?_,?_⟩, ?_, ?_, ?_⟩
  · rw [← cancel_mono (ker d).ι, Category.assoc, kerLift_ι,Category.id_comp]
    exact prod_ext (by simp [g]) (by simp [h])
  · simp [g]
  · exact nonpos_iff_eq_zero.mp (((ker d).ocost_ι_comp _ _).trans_eq ocost_fst)
  · dsimp
    rw [h]
    exact nonpos_iff_eq_zero.mp (((ker d).ocost_ι_comp _ _).trans_eq ocost_snd)
  · simpa [ocost_id] using ocost_lift_le (𝟙 X) f 0

open Germ.Impl

private lemma exists_summable_smul (u : ℕ → (X ⟶ Y)) :
    ∃ c : ℕ → ℂ, (∀ n, c n ≠ 0) ∧ Summable (fun n => c n • u n) := by
  have h (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ CostCat.gauge (c • u n) ≤ ENNReal.ofReal ((1/2)^n) := by
    have t : Tendsto (fun c : ℂ => c • u n) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun c : ℂ => c • u n) (𝓝[≠] 0) (𝓝 ((0:ℂ) • u n)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.smul tendsto_const_nhds)
      simpa using this
    obtain ⟨c,hc,lt⟩ := (eventually_mem_nhdsWithin.and (t.eventually
      (Metric.eball_mem_nhds _ (show 0 < ENNReal.ofReal ((1/2)^n) by positivity)))).exists
    change CostCat.gauge (c • u n - 0) < _ at lt
    exact ⟨c,hc,by simpa using lt.le⟩
  choose c hc b using h
  exact ⟨_,hc,summable_of_gauge_le (fun _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) b⟩

lemma graph_many {ι : Type*} [Countable ι] (f : ι → (X ⟶ Y)) :
    ∃ W, ∃ g : W ≅ X, ocost g.hom 0 = 0 ∧ ∀ i, ∃ t, ocost (g.hom ≫ f i) t = 0 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨_,.refl _, ocost_id _ le_rfl, isEmptyElim⟩
  obtain ⟨j,hj⟩ := exists_surjective_nat ι
  obtain ⟨c,hc,v,sum⟩ := exists_summable_smul (fun n => f (j n) ≫ unit Y n)
  obtain ⟨W,g,hg,hv,-⟩ := graph_price v
  refine ⟨_,g,hg,fun i => ?_⟩
  obtain ⟨n,rfl⟩ := hj i
  have e : v ≫ coeff Y n = c n • f (j n) := by
    refine (sum.post _).unique ((hasSum_ite_eq' n _).congr_fun fun k => ?_)
    by_cases h : n = k <;> simp [unit_coeff,h]
  have b : ocost (c n • (g.hom ≫ f (j n))) 0 = 0 := by
    simpa [e,hv] using ocost_comp (g.hom ≫ v) (coeff Y n) 0 0
  refine ⟨Real.log ‖(c n)⁻¹‖, nonpos_iff_eq_zero.mp ?_⟩
  rw [← inv_smul_smul₀ (hc n) (g.hom ≫ _)]
  refine (ocost_smul _ _ ?_).trans_eq b
  rw [Real.exp_zero,mul_one,Real.exp_log]
  exact norm_pos_iff.mpr (inv_ne_zero (hc n))

end BSD.P3.ArcCat


namespace BSD.P3.ArcCat

open Vol

variable {S : Probe} [S.Saturated] {X Y Z : Ban ℂ S}

open Germ Germ.Impl Operator Det
variable {U : Opens ℂ} {A B : ArcCat U S} {f : A ⟶ B}
  {z : ℂ} {u : ℂ → (X ⟶ Y)}

def Patch (u : ℂ → (X ⟶ Y)) (c : X ⟶ box Y) (z : ℂ) :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ‖g z‖ < 1 ∧
    ∀ᶠ x in 𝓝 z, u x = c ≫ boxEval _ (g x)

def Covered (u : ℂ → (X ⟶ Y)) (U : Opens ℂ) :=
  ∀ z ∈ U, ∃ c, Patch u c z

def Warm (u : ℂ → (X ⟶ Y)) (U : Opens ℂ) :=
  ∀ z ∈ U, ∃ c, Patch u c z ∧ Nuclear c

variable {c : X ⟶ box Y}

lemma Warm.covered (h : Warm u U) : Covered u U :=
  fun z hz => (h z hz).imp fun _ => And.left

lemma isOpen_patch : IsOpen {z | Patch u c z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨g,hg,b,e⟩
  filter_upwards [hg.eventually_analyticAt,hg.continuousAt.norm.eventually (gt_mem_nhds b),
    e.eventually_nhds] with x hx bx ex
  exact ⟨_,hx,bx,ex⟩

lemma Patch.comp {g : ℂ → ℂ} (h : Patch u c (g z)) (hg : AnalyticAt ℂ g z) :
    Patch (u ∘ g) c z := by
  obtain ⟨w,hw,b,e⟩ := h
  exact ⟨_,hw.comp hg,b,hg.continuousAt.eventually e⟩

lemma Warm.comp {V : Opens ℂ} {g : ℂ → ℂ} (h : Warm u U)
    (hg : AnalyticOnNhd ℂ g V) (hm : Set.MapsTo g V U) : Warm (u ∘ g) V :=
  fun _ hz => (h _ (hm hz)).imp fun _ => And.imp_left fun p => p.comp (hg _ hz)

lemma Column.exists_patch (h : Column f) (hz : z ∈ U) :
    ∃ D i, Patch (value f) (h.col D i) z := by
  obtain ⟨r,hr,i⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hz)
  let g x := (x - z) / (r : ℂ)
  have hg : AnalyticAt ℂ g z := by unfold g; fun_prop
  have b : ‖g z‖ < 1 := by simp [g]
  let D : Disk := ⟨z,r,hr.le⟩
  refine ⟨D,i,_,hg,b,?_⟩
  filter_upwards [hg.continuousAt.norm.eventually (gt_mem_nhds b)] with x hx
  rw [h.col_boxEval D i hx, ← value_mem]
  congr 1
  change x = z + r * ((x-z)/_)
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_div_cancel₀ _ this]; ring

lemma Column.covered (h : Column f) : Covered (value f) U := by
  intro z hz
  obtain ⟨_,_,p⟩ := h.exists_patch hz
  exact ⟨_,p⟩

lemma NColumn.warm (h : NColumn f) : Warm (value f) U := by
  intro z hz
  obtain ⟨_,_,p⟩ := h.column.exists_patch hz
  exact ⟨_,p,h.nuclear ..⟩

lemma Patch.model {e : Z ⟶ X} {t : ℝ} (p : Patch u c z)
    (h : ocost (e ≫ c) t = 0) :
    ∃ F : ℂ → Operator Z Y, AnalyticAt ℂ F z ∧
      ∀ᶠ x in 𝓝 z, un (F x) = e ≫ u x := by
  obtain ⟨g,hg,b,eq⟩ := p
  have hs (k : ℕ) : Short (seq (e ≫ c) k) (Real.exp t) := by
    rw [short_exp,Impl.seq]
    simpa [h] using ocost_comp (e ≫ c) (coeff Y k) t 0
  let a (k : ℕ) : Operator Z Y := ⟨_,_,hs k⟩
  have ha (k) : ‖a k‖ ≤ Real.exp t := norm_le_iff.mpr (hs _)
  refine ⟨_,(eval_unit ha b).2.comp hg,?_⟩
  filter_upwards [eq,hg.continuousAt.norm.eventually (gt_mem_nhds b)] with x ex bx
  rw [ex,← Category.assoc]
  refine ((eval_unit ha bx).1.hasSum.mapL un).unique ?_
  refine (hasSum_pre_boxEval _ bx).congr_fun fun k => ?_
  rw [map_smul]
  rfl

/-- After source change the family is analytic in operator norm. -/
structure Model (u : ℂ → (X ⟶ Y)) (U : Opens ℂ) where
  W : Ban ℂ S
  e : W ≅ X
  F : ℂ → Operator W Y
  analytic : AnalyticOnNhd ℂ F U
  eq (z : ℂ) : z ∈ U → un (F z) = e.hom ≫ u z

theorem Covered.model (h : Covered u U) : ∃ m : Model u U, ocost m.e.hom 0 = 0 := by
  obtain ⟨s,hs,eq⟩ := isOpen_iUnion_countable (fun c => {z | Patch u c z})
    (fun _ => isOpen_patch)
  have := hs.to_subtype
  obtain ⟨W,e,b,he⟩ := graph_many (fun c : s => c.val)
  have loc (z : ℂ) (hz : z ∈ U) : ∃ F : ℂ → Operator W Y, AnalyticAt ℂ F z ∧
      ∀ᶠ x in 𝓝 z, un (F x) = e.hom ≫ u x := by
    obtain ⟨c,hc,p⟩ : ∃ c ∈ s, Patch u c z := by
      simpa using (Set.ext_iff.mp eq z).mpr (Set.mem_iUnion.mpr (h z hz))
    obtain ⟨_,b⟩ := he ⟨c,hc⟩
    exact p.model b
  choose! F ha hv using loc
  have hd (x : ℂ) (hx : x ∈ U) := (hv x hx).self_of_nhds
  refine ⟨⟨W,e,fun x => F x x,fun z hz => (ha z hz).congr ?_,hd⟩, b⟩
  filter_upwards [U.isOpen.mem_nhds hz, hv z hz] with x hx eq
  exact un_injective (eq.trans (hd x hx).symm)

end BSD.P3.ArcCat

/-!
## Making columns

An analytic family in operator norm after a source change
canonically gives a column, by ordinary Taylor expansion and
Cauchy estimates.
-/

namespace BSD.P3.ArcCat

open Vol

variable {S : Probe} [S.Saturated] {X Y Z : Ban ℂ S}

open Germ Germ.Impl Operator Det
variable {U : Opens ℂ} {A B : ArcCat U S} {f : A ⟶ B}
  {z : ℂ} {u : ℂ → (X ⟶ Y)}

namespace Model

variable (m : Model u U)

def raw : Raw U X Y :=
  fun z k => m.e.inv ≫ un (tay m.F z k)

lemma head (z : U) : m.raw z 0 = u z := by
  simp [raw,m.eq z z.property]

def term (D : Disk) (k : ℕ) :=
  (D.r : ℂ)^k • tay m.F D.c k

lemma scale_eq (D : Disk) (i : D.set ⊆ U) (k : ℕ) :
    scale m.raw D i k = m.e.inv ≫ un (m.term D k) := by simp [term,scale,raw]

lemma bound (D : Disk) (i : D.set ⊆ U) :
    ∃ t, ∀ k, ‖m.term D k‖ ≤ Real.exp t := by
  have h := m.analytic.mono i
  obtain ⟨C,hC⟩ := D.compact.exists_bound_of_continuousOn h.continuousOn
  exact ⟨C,fun k => (norm_tay_le D.nonneg h hC k).trans
    (by linarith [Real.add_one_le_exp C])⟩

lemma summable (D : Disk) (i : D.set ⊆ U) :
    Summable (fun k => un (m.term D k) ≫ unit Y k) := by
  obtain ⟨r,hr,j⟩ := enlarge_radius i
  have rp := D.nonneg.trans_lt hr
  let E : Disk := ⟨D.c,r,rp.le⟩
  obtain ⟨q,hq,hq'⟩ := exists_between ((div_lt_one rp).mpr hr)
  have qp := (div_nonneg D.nonneg rp.le).trans_lt hq
  obtain ⟨t,b⟩ := m.bound E j
  refine summable_capped (M := fun k => q^k * Real.exp t) (fun _ => by positivity)
    ((summable_geometric_of_lt_one qp.le hq').mul_right _) fun k => ?_
  have h : ‖m.term D k‖ ≤ Real.exp (Real.log (q^k * Real.exp t)) := calc
    _ = (D.r / r)^k * ‖m.term E k‖ := by
      simp only [term,norm_smul,norm_pow,E, Complex.norm_real,
        Real.norm_of_nonneg rp.le, Real.norm_of_nonneg D.nonneg, div_pow]
      field_simp
    _ ≤ q^k * Real.exp t :=
      mul_le_mul (pow_le_pow_left₀ (div_nonneg D.nonneg rp.le) hq.le _) (b k)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.exp_log (by positivity)]
  simpa [norm_le_exp.mp h] using
    ocost_comp (un (m.term D k)) (unit Y k) (Real.log (q^k * Real.exp t)) 0

lemma hasSum (D : Disk) (i : D.set ⊆ U) (hz : ‖z‖ ≤ 1) :
    HasSum (fun k => z^k • m.term D k) (m.F (D.c + D.r * z)) := by
  obtain ⟨r,hr,j⟩ := enlarge_radius i
  refine (hasSum_tay (m.analytic.mono (Metric.ball_subset_closedBall.trans j)) ?_).congr_fun ?_
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg D.nonneg]
    exact (mul_le_of_le_one_right D.nonneg hz).trans_lt hr
  · intro k
    rw [term,smul_smul,mul_pow,mul_comm]

theorem fits : Fits m.raw where
  column D i := by
    obtain ⟨c,hc⟩ := m.summable D i
    refine ⟨m.e.inv ≫ c, Formal.ext fun k => ?_⟩
    rw [Impl.seq,Category.assoc,scale_eq]
    congr 1
    refine (hc.post _).unique ((hasSum_ite_eq' k _).congr_fun fun n => ?_)
    by_cases h : k = n <;> simp [unit_coeff,h]
  agrees D i z hz := by
    have h := ((m.hasSum D i hz.le).mapL un).pre m.e.inv
    rw [m.eq _ (i (mem_disk D hz.le)),Iso.inv_hom_id_assoc] at h
    rw [head]
    refine h.congr_fun fun k => ?_
    rw [scale_eq,map_smul,Linear.comp_smul]

def arc : of (U := U) X ⟶ of Y := m.fits.hom

lemma column : Column m.arc := m.fits

lemma value_arc (hz : z ∈ U) : value m.arc z = u z := by
  rw [value_mem _ hz]
  exact m.head ⟨_,hz⟩

lemma pre_col (D : Disk) (i : D.set ⊆ U) (k : ℕ) :
    (m.e.hom ≫ m.column.col D i) ≫ coeff Y k = un (m.term D k) := by
  rw [Category.assoc]
  change m.e.hom ≫ Impl.seq _ k = _
  rw [Column.seq_col,expands_map]
  change m.e.hom ≫ scale m.raw D i k = _
  rw [scale_eq,Iso.hom_inv_id_assoc]

lemma bound_col (D : Disk) (i : D.set ⊆ U) :
    ∃ t, ocost (m.e.hom ≫ m.column.col D i) t = 0 := by
  obtain ⟨t,b⟩ := m.bound D i
  refine ⟨t,box_ocost.mpr (fun k => ?_)⟩
  rw [pre_col]
  exact norm_le_exp.mp (b k)

/-- Refinement of the Cauchy estimate: restrict inputs, and to impose
bounds for all coefficients it suffices to impose a bound on values
on the disk. -/
lemma bound_pre_col (D : Disk) (i : D.set ⊆ U)
    {d : Z ⟶ m.W} (hd : ocost d 0 = 0) {t : ℝ}
    (b : ∀ z ∈ D.set, ocost (d ≫ m.e.hom ≫ u z) t = 0) :
    ocost (d ≫ m.e.hom ≫ m.column.col D i) t = 0 := by
  let L : Operator m.W Y →L[ℂ] _ := pre hd
  have ha : AnalyticOnNhd ℂ (L ∘ m.F) D.set :=
    fun z hz => (L.analyticAt _).comp (m.analytic z (i hz))
  have hb (z) (hz : z ∈ D.set) : ‖L (m.F z)‖ ≤ Real.exp t := by
    rw [norm_le_exp, un_pre,m.eq _ (i hz)]
    exact b z hz
  refine box_ocost.mpr fun k => ?_
  have h := norm_tay_le D.nonneg ha hb k
  rw [tay_map _ (m.analytic _ (i D.center_mem)),← map_smul,norm_le_exp,un_pre] at h
  rw [Category.assoc,pre_col]
  exact h

/-- Substitute parameters in the ordinary analytic model. -/
def comp {V : Opens ℂ} {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g V)
    (hm : Set.MapsTo g V U) : Model (u ∘ g) V :=
  ⟨m.W,m.e,m.F ∘ g,m.analytic.comp hg hm, fun _ hz => m.eq _ (hm hz)⟩

lemma raw_comp {V : Opens ℂ} {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g V)
    (hm : Set.MapsTo g V U) (z : V) :
    (m.comp hg hm).raw z = substTaylor g z (m.raw ⟨_,hm z.property⟩) := by
  refine Formal.ext fun n => ?_
  change m.e.inv ≫ un (tay (m.F ∘ g) z n) = _
  rw [tay_comp (m.analytic _ (hm z.property)) (hg _ z.property)]
  simp [raw,substTaylor,Preadditive.comp_sum]

end Model

lemma Column.eq_arc (h : Column f) (m : Model (value f) U) :
    f = m.arc :=
  h.ext m.column (fun _ hz => by rw [← value_mem, ← value_mem,m.value_arc hz])

end BSD.P3.ArcCat


namespace BSD.P3.ArcCat

open Vol

variable {S : Probe} [S.Saturated] {X Y Z : Ban ℂ S}

open Germ Germ.Impl Operator Det
variable {U : Opens ℂ} {A B : ArcCat U S} {f : A ⟶ B}
  {z : ℂ} {u : ℂ → (X ⟶ Y)}

def Control (u : ℂ → (X ⟶ Y)) (K : Set ℂ) :=
  ∃ Z, ∃ a : X ⟶ Z, Nuclear a ∧ ∀ z ∈ K, ∃ b : Z ⟶ Y, ocost b 0 = 0 ∧ u z = a ≫ b

variable {K L : Set ℂ}

lemma Control.mono (h : Control u L) (i : K ⊆ L) : Control u K := by
  obtain ⟨Z,a,ha,p⟩ := h
  exact ⟨Z,a,ha,fun _ hz => p _ (i hz)⟩

open Ban in
lemma Control.union (h : Control u K) (h' : Control u L) : Control u (K ∪ L) := by
  obtain ⟨Z,a,ha,p⟩ := h
  obtain ⟨Z',a',ha',p'⟩ := h'
  refine ⟨_,_,(ha.comp (inl _ _)).add (ha'.comp (inr _ _)), ?_⟩
  rintro z (hz|hz)
  · obtain ⟨b,hb,e⟩ := p z hz
    exact ⟨fst _ _ ≫ b,by simp [hb],by simp [e]⟩
  · obtain ⟨b,hb,e⟩ := p' z hz
    exact ⟨snd _ _ ≫ b,by simp [hb],by simp [e]⟩

private lemma bound_eval {w : ℂ} {r : ℝ} (hw : ‖w‖ < r) (hr : r < 1) :
    ocost (boxEval Y w) ((1-r)⁻¹) = 0 := by
  have rp := (norm_nonneg _).trans_lt hw
  have lt : (1-r)⁻¹ < Real.exp ((1-r)⁻¹) :=
    (lt_add_one _).trans_le (Real.add_one_le_exp _)
  refine capped_tsum (fun k => pow_pos rp k) (hasSum_geometric_of_lt_one rp.le hr)
    (fun k => nonpos_iff_eq_zero.mp ((ocost_smul _ _ ?_).trans_eq (ocost_coeff ..))) lt
  rw [Real.exp_log (pow_pos rp _),Real.exp_zero,mul_one,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hw.le _

private lemma scale_down (a : X ⟶ Y) (t s : ℝ) :
    ocost ((Real.exp t : ℂ) • a) (t+s) ≤ ocost a s :=
  ocost_smul _ _ (by simp [Real.exp_add])

omit [S.Saturated] in
private lemma across (a : X ⟶ Y) (b : Y ⟶ Z) (t : ℝ) :
    ((Real.exp t : ℂ) • a) ≫ ((Real.exp (-t) : ℂ) • b) = a ≫ b := by
  simp [smul_smul,← Complex.exp_add]

theorem Warm.control (h : Warm u U) (hk : IsCompact K) (hi : K ⊆ U) : Control u K := by
  refine hk.induction_on ⟨Y,0,.zero,by simp⟩ (fun _ _ i p => p.mono i)
    (fun _ _ => Control.union) (fun z hz => ?_)
  obtain ⟨c,⟨g,hg,b,e⟩,hc⟩ := h z (hi hz)
  obtain ⟨r,hr,r1⟩ := exists_between b
  let t := (1-r)⁻¹
  refine ⟨_,nhdsWithin_le_nhds (e.and (hg.continuousAt.norm.eventually (gt_mem_nhds hr))),
    _,_,hc.smul (Real.exp t : ℂ),?_⟩
  rintro x ⟨ex,bx⟩
  refine ⟨_,?_,ex.trans (across ..).symm⟩
  simpa [t,bound_eval bx r1] using scale_down (boxEval Y (g x)) (-t) t

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Uniform pricing, even in the analytic model's ball. -/
theorem Control.price (h : Control u K) (e : Z ⟶ X) :
    ∃ p : Growth, ∀ t : ℝ, 0 ≤ t →
      ∃ W, ∃ d : W ≅ Z, ocost d.hom 0 = 0 ∧ ocost d.inv 0 ≤ ENNReal.ofReal (p t) ∧
        ∀ z ∈ K, ocost (d.hom ≫ e ≫ u z) (-t) = 0 := by
  obtain ⟨T,a,ha,b⟩ := h
  obtain ⟨p,hp⟩ := ha.precomp e
  refine ⟨p,fun t ht => ?_⟩
  obtain ⟨W,d,hd,h0,hi⟩ := graph_price ((Real.exp t : ℂ) • (e ≫ a))
  refine ⟨_,d,hd,hi.trans (le_trans ?_ (hp t ht)),fun z hz => ?_⟩
  · simpa using scale_down (e ≫ a) t (-t)
  obtain ⟨c,hc,eq⟩ := b z hz
  have hc' : ocost ((Real.exp (-t) : ℂ) • c) (-t) = 0 := by
    simpa [hc] using scale_down c (-t) 0
  rw [eq,← Category.assoc e,← across (e ≫ a) c t,← Category.assoc]
  have bnd := ocost_comp (d.hom ≫ ((Real.exp t : ℂ) • (e ≫ a)))
    ((Real.exp (-t) : ℂ) • c) 0 (-t)
  rw [zero_add,h0,hc',add_zero] at bnd
  exact nonpos_iff_eq_zero.mp bnd

theorem Model.nColumn (m : Model u U) (h : Warm u U) : NColumn m.arc where
  column := m.column
  nuclear D i := by
    suffices Nuclear (m.e.hom ≫ m.column.col D i) by
      simpa using this.precomp m.e.inv
    obtain ⟨p,hp⟩ := (h.control D.compact i).price m.e.hom
    refine ⟨p,fun t ht => ?_⟩
    obtain ⟨W,d,hd,hi,b⟩ := hp t ht
    have hc := m.bound_pre_col D i hd b
    apply le_trans _ hi
    simpa [hc] using ocost_comp d.inv (d.hom ≫ m.e.hom ≫ m.column.col D i) 0 (-t)

theorem Warm.exists_arc (h : Warm u U) :
    ∃ f : of (U := U) X ⟶ of Y, NColumn f ∧ Set.EqOn (value f) u U := by
  obtain ⟨m,-⟩ := h.covered.model
  exact ⟨_,m.nColumn h,fun _ => m.value_arc⟩

end BSD.P3.ArcCat

end OAI.NumberTheory.BirchSwinnertonDyer
