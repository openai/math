module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Motion

/-!
# Funding a matrix observation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Table
open Filter PF Topology

variable {F : Type} [Field F] [NumberField F] [Places F] {A Λ : Type}

namespace Device

variable (d : Device F A) (side : Base) (f : Λ → A) (u : Pose)

abbrev tune (q : d.Col → ℝ) : Device F A := { d with p := q }

lemma rows_nonempty (a : A) : Nonempty d.Row := by
  by_contra! h
  obtain ⟨_,_,e,_⟩ := d.split a (Classical.ofNonempty)
  simp at e

lemma partition_add_le {q q' : d.Col → ℝ} {H ε : ℝ} (hp : 0 < H)
    (h : ∀ i, q i ≤ q' i + ε) :
    d.partition H q ≤ d.partition H q' + ε := by
  unfold partition
  rw [← mul_div_cancel₀ ε hp.ne', ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [← Real.exp_le_exp,Real.exp_add, Real.exp_log (by positivity),
    Real.exp_log (by positivity), Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (h i) hp.le

abbrev ArrayType := d.Col → A × d.Row → F

def pack (x : d.ArrayType) (c : d.Col → ℝ) (e : ℝ) : Factor Point F Λ :=
  Factor.of ((Layout.leg (u.atBase side) c).prod
    (Layout.leg u.center (fun j => u.size * d.m j))) (fun l ij => x ij.1 (f l,ij.2)) *
      Factor.cash e

variable [Finite Λ]

/-- Column gauges preserve all prices if the score gap is large enough. -/
lemma gauge {x : d.ArrayType} {K : ℝ} {t : Temp}
    (hg : Relation.ReflTransGen (TriStep (K*t) (fun i => -d.p i)) d.vectors x)
    (c : d.Col → ℝ)
    (hc : ∀ i j, d.p i < d.p j →
      max K 0 * (d.p j - d.p i) ≤ c j - c i)
    (e : ℝ) :
    Equivalent t (d.pack side f u d.vectors c e) (d.pack side f u x c e) := by
  intro M _ ι p hr
  induction hg with
  | refl => exact .refl _ _
  | @tail x y _ h ih =>
    apply ih.trans
    unfold pack
    rw [map_mul, map_mul]
    apply Factor.EqualRate.right
    let R (j i : d.Col) := d.p i < d.p j
    have wf : WellFounded R := by
      have : IsTrans _ R := ⟨fun _ _ _ a b => lt_trans b a⟩
      have : Std.Irrefl R := ⟨fun _ => lt_irrefl _⟩
      exact Finite.wellFounded_of_trans_of_irrefl R
    apply Factor.Gauges.triangular wf
    intro i
    obtain ⟨s,k,hk,hy⟩ := h i
    refine ⟨s,k,fun j hj => ?_,fun _ _ => hy _⟩
    obtain ⟨hw,hk⟩ := hk j hj
    have hlt := neg_lt_neg_iff.mp hw
    have gap := sub_nonneg.mpr hlt.le
    refine ⟨hlt,hr.scalar _ _
      ((mul_nonneg (le_max_right ..) gap).trans (hc i j hlt)) (fun v => ?_)⟩
    refine (hk v).trans (Real.exp_le_exp.mpr ?_)
    rw [neg_sub_neg, mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (le_max_left ..) gap).trans (hc i j hlt)) (by positivity)

/-- Approximation continuity. -/
lemma allow_tune (hp : 0 < ‖side‖)
    (q q' : d.Col → ℝ) {ε : ℝ} (h : ∀ i, |q i - q' i| ≤ ε)
    {M : Type} [Field M] (ι : F →+* M) (p : Flat.TF Point M) :
    Factor.Allow p (Factor.mapCoeff ι ((d.tune q).factor side f u))
      (Factor.mapCoeff ι ((d.tune q').factor side f u)) (u.size*(2*ε)) := by
  intro C
  simp only [factor, Factor.of_mul_cash, Factor.mapCoeff_of]
  refine Factor.price_budget _ _ rfl (fun j => ?_)
  have hb := d.partition_add_le (q:=q') (q':=q) hp
    (fun i => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h i)).2)
  unfold partition at hb
  simp [layout,base,partition,tune]
  linarith only [mul_le_mul_of_nonneg_left hb u.size.coe_nonneg,
    mul_le_mul_of_nonneg_left (abs_le.mp (h j.1)).2 u.size.coe_nonneg]

variable [Nonempty Λ]

lemma allow_reset (hp : 0 < ‖side‖) (q : d.Col → ℝ)
    {Δ : ℝ} (h : ∀ i j, d.m i - d.m j ≤ Δ) :
    Factor.Allow (supply F).geo ((d.tune q).factor side f u)
      (d.factor side f u) (u.size*Δ) := by
  have := d.rows_nonempty (f (Classical.ofNonempty))
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d.m Finset.univ_nonempty
  let a := u.size*d.m i
  have lo (j) : a ≤ u.size*d.m j :=
    mul_le_mul_of_nonneg_left (hi _ (Finset.mem_univ j)) u.size.coe_nonneg
  have hi (j) : (u.size:ℝ)*d.m j ≤ a + u.size*Δ := by
    rw [show a = u.size*d.m i from rfl, ← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (h j i)) u.size.coe_nonneg
  intro C
  have hl := (d.price_atTest_impl (Reader.geo 1) hp C f u.center u.size lo hi).1
  have hu := ((d.tune q).price_atTest_impl (Reader.geo 1) hp C f u.center u.size lo hi).2
  rw [PF.map_id] at hl hu
  rw [EReal.coe_add, ← add_assoc] at hu
  exact hu.trans (add_le_add hl le_rfl)

variable (t : Temp) (L : d.Col → IPlace F → ℝ)

def move (r : ℝ) (i : d.Col) := u.size*d.p i + r*arch (L i)
def cash (r : ℝ) := -(u.size*d.base side) + r*(d.size/t)
def path (x : d.ArrayType) (r : ℝ) :=
  d.pack side f u x (d.move u L r) (d.cash side u t r)

omit [Finite Λ] [Nonempty Λ] in
lemma path_zero :
    d.path side f u t L d.vectors 0 = d.factor side f u := by
  unfold path move cash
  simp
  rfl

/-- Paying for one test path, before gauging. The perturbation
`p ↦ p+τL` corresponds to `r=size*τ`. -/
lemma pays (hp : 0 < ‖side‖) (hu : 0 < (u.size:ℝ))
    {τ Δ b : ℝ} (h : ∀ i j, d.m i - d.m j ≤ Δ) (hτ : 0 < τ)
    (he : Δ + d.partition ‖side‖ (fun i => d.p i + τ * arch (L i))
      - d.partition ‖side‖ d.p ≤ τ*b)
    (C : Factor Point F Λ) (z : ℝ)
    (hz : (C*d.factor side f u).price (supply F).geo ≤ (z:EReal)) :
    Pays z (b+d.size/t) (fun r => C * d.path side f u t L d.vectors r) := by
  let r := u.size*τ
  have hr : 0 < r := mul_pos hu hτ
  refine Pays.of_chord hr (by simpa [path_zero]) ?_ ?_
  · let q i := d.p i + τ*arch (L i)
    let bonus := d.cash side u t r + u.size*d.partition ‖side‖ q
    have e : d.path side f u t L d.vectors r =
        (d.tune q).factor side f u * Factor.cash bonus := by
      have ec : d.move u L r = fun i => u.size*q i := by
        funext; dsimp [q,r,move]; ring
      rw [path,ec,pack,factor,mul_assoc, ← Factor.cash_add,
        show (d.tune q).base side = d.partition ‖side‖ q from rfl,
        show -_ + bonus = d.cash side u t r by dsimp [bonus]; ring]
      rfl
    rw [e, ← mul_assoc, Factor.price_mul_cash]
    apply (add_le_add ((d.allow_reset side f u hp q h C).trans (add_le_add hz le_rfl)) le_rfl).trans
    rw [← EReal.coe_add, ← EReal.coe_add,EReal.coe_le_coe_iff]
    dsimp [r,q,bonus,cash,base]
    linarith only [mul_le_mul_of_nonneg_left he hu.le]
  · intro s
    refine .mul (.refl ..) (.mul (.of ?_ _) (.cash ?_))
    · refine .prod (.leg (Step.refl ..) (fun i => ?_)) (.refl ..)
      unfold move
      field_simp; ring
    · unfold cash
      field_simp; ring

omit [Nonempty Λ] in
lemma ledger (x : d.ArrayType)
    (h : ∀ i r (σ : IPlace F), σ.abs (x i r) ≤ Real.exp (t * L i σ)) :
    ∃ D : Ledger F Λ t, D.path = d.path side f u t L x := by
  refine ⟨{
    I := d.Col × d.Row
    entry l ij := x ij.1 (f l,ij.2)
    basic := eventually_all.mpr fun _ => eventually_all.mpr fun _ => cofinite_abs _
    L r := ((Layout.leg (u.atBase side) (d.move u L r)).prod
      (.leg u.center (fun j => u.size*d.m j))).shift (d.cash side u t r)
    point _ := rfl
    pen ij := (t:ℝ) • L ij.1 + (fun _ => d.size)
    sep σ := Format.Local.asep (p:=u.atBase side) fun ij kl h =>
      congrArg (fun i => t*L i σ + d.size) (h.1 rfl)
    line := ?_
    fits := ?_
  }, funext fun _ => (Factor.of_mul_cash ..).symm⟩
  · intro r ij
    simp [move,cash]
    field_simp
    ring
  · intro l σ
    have := d.rows_nonempty (f l)
    apply Total.finite (fun _ => mul_nonneg (σ.abs.nonneg _) (Real.exp_pos _).le)
    apply le_trans (b := ∑ _ : d.Col × d.Row, Real.exp (-d.size))
    · exact Finset.sum_le_sum fun ij _ =>
        (mul_le_mul_of_nonneg_right (h ..) (Real.exp_pos _).le).trans_eq (by
          simp [← Real.exp_add])
    · simp [Real.exp_neg,size,Real.exp_add,Real.exp_log (by positivity : (0:ℝ) < Fintype.card d.Row)]
      rw [Real.exp_log (by positivity)]
      field_simp
      exact le_rfl

lemma funded (hp : 0 < ‖side‖)
    {K b : ℝ} (h : d.Test ‖side‖ K t 0 b)
    (hu : max K 0 < (u.size:ℝ))
    (C : Factor Point F Λ) (z : ℝ)
    (hz : (C*d.factor side f u).price (supply F).geo ≤ (z:EReal)) :
    Funded t (d.factor side f u) C z (b+d.size/t) := by
  obtain ⟨q,x,L,Δ,τ,hq,hg,ha,hΔ,hτ,he⟩ := h
  obtain rfl : q = d.p := funext fun i => by simpa [sub_eq_zero] using hq i
  obtain ⟨D,ed⟩ := d.ledger side f u t L x ha
  have gap : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i j, d.p i < d.p j →
      max K 0 * (d.p j-d.p i) ≤ d.move u L r j - d.move u L r i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun h => ?_
    have ct : Continuous (fun r => d.move u L r j - d.move u L r i) := by
      unfold move; fun_prop
    apply ct.continuousAt.eventually
    exact le_mem_nhds (by simpa [move,mul_sub] using
      mul_lt_mul_of_pos_right hu (sub_pos.mpr h))
  have hg : ∀ᶠ r in 𝓝 (0:ℝ), Equivalent t
      (d.path side f u t L d.vectors r) (D.path r) := by
    rw [ed]
    exact gap.mono fun _ h => d.gauge _ _ _ hg _ h _
  refine ⟨D, ?_, ?_⟩
  · rw [← d.path_zero side f u t L]
    exact hg.self_of_nhds
  · refine (d.pays _ _ _ _ L hp ((le_max_right ..).trans_lt hu) hΔ hτ he C z hz).of_le ?_
    exact (hg.filter_mono nhdsWithin_le_nhds).mono fun _ h => (h.geo C).ge

lemma Test.exact {H K t ε b : ℝ} (h : d.Test H K t ε b) :
    ∃ q, (∀ i, |q i-d.p i| ≤ ε) ∧ (d.tune q).Test H K t 0 b := by
  obtain ⟨q,x,L,Δ,τ,hq,h⟩ := h
  exact ⟨q,hq,q,x,L,Δ,τ,fun _ => by simp, h⟩

lemma Test.relax {H K t ε b : ℝ} (h : d.Test H K t 0 b) (he : 0 < ε) :
    d.Test H K t ε (b+ε) := by
  obtain ⟨q,x,L,Δ,τ,hq,h1,h2,h3,ht,h⟩ := h
  exact ⟨q,x,L,Δ,τ,fun i => (hq i).trans he.le, h1,h2,h3,ht,h.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) ht.le)⟩

end Device

variable [Finite Λ] [Nonempty Λ]
variable (d : Table F A) (f : Λ → A) (u : Pose)

abbrev watch : Obs F Λ := (⟨_,f,.tab d⟩,u)

/-- Testimony requiring no perturbation. -/
def Firm := ∃ K : ℝ, ∀ᶠ t in (uTemp : Filter Temp),
  (d.data t).Test ‖d.side‖ K t 0 d.charge

lemma Firm.eligible (h : d.Firm) : (d.watch f u).Eligible := by
  obtain ⟨K,h⟩ := h
  refine Obs.eligible (max K 0 + 1) ?_ u
  intro p hp hp' W ε he
  filter_upwards [h,d.small.eventually (gt_mem_nhds he)] with t ht hsmall
  have hk : max K 0 < (p.size:ℝ) := (lt_add_one _).trans_le hp'
  refine ((d.data t).funded d.side f p t d.pos ht hk _ _
    ((d.watch f p).geo_eq W t).le).mono ?_
  rw [Obs.charge, _root_.ite_eq_right (NNReal.coe_pos.mp hp).ne']
  exact add_le_add le_rfl hsmall.le

lemma approx (ε : ℝ) (he : 0 < ε) :
    ∃ d' : Table F A, d'.Firm ∧ d'.charge = d.charge + ε ∧
      ∀ c W, |price c (d'.watch f u ::ₘ W) - price c (d.watch f u ::ₘ W)| ≤
        u.size*(2*ε) := by
  obtain ⟨K,h⟩ := d.certified ε he
  choose! q hq ht using (fun t (ht : (d.data t).Test ‖d.side‖ K t ε (d.charge+ε)) =>
    Device.Test.exact _ ht)
  let d' : Table F A := {
    side := d.side
    pos := d.pos
    data t := (d.data t).tune (q t)
    bounded := d.bounded
    small := d.small
    charge := d.charge + ε
    certified _ hp := ⟨K,h.mono fun t e => Device.Test.relax _ (ht t e) hp⟩
  }
  refine ⟨d', ⟨K,h.mono ht⟩, rfl, fun c W => ?_⟩
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add'] <;> apply price_add_bound <;>
    filter_upwards [h] with t e m <;> rw [scan_cons,scan_cons]
  · exact (d.data t).allow_tune _ f u d.pos _ _ (hq t e) _ _ _
  · exact (d.data t).allow_tune _ f u d.pos _ _ (fun i => (abs_sub_comm ..).trans_le (hq t e i)) _ _ _

/-- Every matrix observation can be funded up to approximation and dilation. -/
lemma valid : (d.watch f u).Valid := by
  have : Nonempty (Table F A) := ⟨d⟩
  choose! a ha he hc using d.approx f u
  let l := 𝓝[>] (0:ℝ)
  have tid : Tendsto (fun ε : ℝ => ε) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine Obs.valid_approx (l:=l) (f:= fun ε => (a ε).watch f u) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε h using Firm.eligible _ _ _ (ha ε h)
  · intro c W
    have h0 : Tendsto (fun ε : ℝ => (u.size:ℝ)*(2*ε)) l (𝓝 0) := by
      simpa using (tid.const_mul 2).const_mul (u.size:ℝ)
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds hδ)] with ε hp h
    rw [Real.dist_eq]
    exact (hc ε hp c W).trans_lt h
  · intro W
    simp only [watch,Obs.charge,Scheme.charge]
    split
    · exact .const _
    have h : Tendsto (fun ε => d.charge + ε) l (𝓝 d.charge) := by
      simpa using tid.const_add d.charge
    refine .of_tendsto (h.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] using fun ε hp => (he ε hp).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Table
