module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Asset

/-! # Cash metric and completeness -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open Filter Topology OAI.NumberTheory.RankCircuits
open scoped ENNReal NNReal

section
variable {A : Type*} [AddCommMonoid A] [PartialOrder A] [Purse A]
  [IsOrderedAddMonoid A]

/-- Approximate either way with r cash. -/
def Close (r : ℝ) (x y : A) := x ≤ y + cash r ∧ y ≤ x + cash r

variable {x y z : A} {r s : ℝ}

omit [IsOrderedAddMonoid A] in
lemma Close.refl (x : A) : Close 0 x x := by simp [Close]

omit [IsOrderedAddMonoid A] in
lemma Close.symm (h : Close r x y) : Close r y x := ⟨h.2,h.1⟩

omit [IsOrderedAddMonoid A] in
lemma Close.eq (h : Close 0 x y) : x = y := by
  rw [Close,map_zero,add_zero,add_zero] at h
  exact le_antisymm h.1 h.2

lemma Close.mono (h : Close r x y) (le : r ≤ s) : Close s x y :=
  ⟨h.1.trans (add_le_add_right (cash_le_cash le) _),
    h.2.trans (add_le_add_right (cash_le_cash le) _)⟩


lemma Close.trans (h : Close r x y) (g : Close s y z) : Close (r+s) x z := by
  rw [Close, map_add]
  constructor
  · rw [add_comm (cash r), ← add_assoc]
    exact h.1.trans (add_le_add_left g.1 _)
  · rw [← add_assoc]
    exact g.2.trans (add_le_add_left h.2 _)

lemma Close.add {x' y' : A} (h : Close r x y) (g : Close s x' y') :
    Close (r+s) (x+x') (y+y') := by
  rw [Close,map_add,add_add_add_comm y,add_add_add_comm x]
  exact ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

omit [IsOrderedAddMonoid A] in
lemma Close.closed (h : ∀ s, r < s → Close s x y) : Close r x y :=
  ⟨cash_close (fun s hs => (h s hs).1),cash_close (fun s hs => (h s hs).2)⟩

omit [IsOrderedAddMonoid A] in
lemma Close.cash_pair {c d : ℝ} (h : |c-d| ≤ r) : Close r (cash c : A) (cash d) := by
  rw [Close, ← map_add, ← map_add]
  rw [abs_le] at h
  constructor <;> apply cash_le_cash <;> linarith [h.1,h.2]


def haze (x y : A) : ℝ≥0∞ :=
  ⨅ r : ℝ≥0, ⨅ (_ : Close r x y), ↑r

lemma haze_le_iff {r : ℝ≥0} : haze x y ≤ r ↔ Close r x y := by
  constructor
  · intro h
    refine Close.closed fun s hs => ?_
    let z : ℝ≥0 := ⟨s, r.2.trans hs.le⟩

    have hm : haze x y < z := lt_of_le_of_lt h (ENNReal.coe_lt_coe.mpr hs)
    simp only [haze,iInf_lt_iff, ENNReal.coe_lt_coe] at hm
    obtain ⟨_,a,b⟩ := hm
    exact a.mono b.le
  · exact fun h => iInf₂_le r h

omit [IsOrderedAddMonoid A] in
lemma haze_bound {c : ℝ≥0∞} (h : ∀ r : ℝ≥0, Close r x y → c ≤ r) :
    c ≤ haze x y :=
  le_iInf₂ h

omit [IsOrderedAddMonoid A] in
lemma haze_add_bound {c : ℝ≥0∞} {z t : A}
    (h : ∀ r s : ℝ≥0, Close r x y → Close s z t → c ≤ ↑(r+s)) :
    c ≤ haze x y + haze z t := by
  unfold haze
  simp_rw [ENNReal.iInf_add,ENNReal.add_iInf]
  exact le_iInf₂ fun r hr => le_iInf₂ fun s hs => by
    simpa only [ENNReal.coe_add] using h r s hr hs

@[instance_reducible] def mist : EMetricSpace A where
  edist := haze
  edist_self x := le_zero_iff.mp (by
    simpa using (haze_le_iff (r:=0)).mpr (Close.refl x))
  edist_comm x y := le_antisymm
    (haze_bound fun _ h => haze_le_iff.mpr h.symm)
    (haze_bound fun _ h => haze_le_iff.mpr h.symm)
  edist_triangle _ _ _ :=
    haze_add_bound (fun _ _ h g => haze_le_iff.mpr (h.trans g))
  eq_of_edist_eq_zero h :=
    ((haze_le_iff (r:=0)).mp ((show haze _ _ = 0 from h).le.trans bot_le)).eq

end

section
variable {ι : Type*} {l : Filter ι} {A : ι → Type*}
  [∀ i, AddCommMonoid (A i)] [∀ i, PartialOrder (A i)] [∀ i, Purse (A i)]
  [∀ i, IsOrderedAddMonoid (A i)]

instance : EMetricSpace (Fog l A) := mist

variable {x y : Fog l A}

lemma edist_le_iff {r : ℝ≥0} : edist x y ≤ r ↔ Close r x y := haze_le_iff

lemma edist_real {r : ℝ} (hr : 0 ≤ r) :
    edist x y ≤ ENNReal.ofReal r ↔ Close r x y := by
  rw [ENNReal.ofReal,edist_le_iff,Real.coe_toNNReal _ hr]

variable {J : Type*} {u : Filter J} {f : J → Fog l A}


lemma tendsto_fog :
    Tendsto f u (𝓝 x) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in u, Close ε (f j) x := by
  rw [EMetric.tendsto_nhds]
  constructor
  · intro h ε he
    exact (h _ (ENNReal.ofReal_pos.mpr he)).mono fun _ hj => (edist_real he.le).mp hj.le
  · intro h ε he
    obtain ⟨r,hr,r0,re⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
    exact (h r (ENNReal.ofReal_pos.mp r0)).mono fun _ hj =>
      lt_of_le_of_lt ((edist_real hr).mpr hj) re

lemma cauchy_fog [Nonempty J] [SemilatticeSup J] :
    CauchySeq f ↔ ∀ ε : ℝ, 0 < ε → ∃ m, ∀ i ≥ m, ∀ j ≥ m, Close ε (f i) (f j) := by
  rw [EMetric.cauchySeq_iff]
  constructor
  · intro h ε he
    obtain ⟨m,hm⟩ := h _ (ENNReal.ofReal_pos.mpr he)
    exact ⟨m,fun _ hi _ hj => (edist_real he.le).mp (hm _ hi _ hj).le⟩
  · intro h ε he
    obtain ⟨r,hr,r0,re⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
    obtain ⟨m,hm⟩ := h r (ENNReal.ofReal_pos.mp r0)
    exact ⟨m,fun _ hi _ hj => lt_of_le_of_lt ((edist_real hr).mpr (hm _ hi _ hj)) re⟩


instance : ContinuousAdd (Fog l A) where
  continuous_add := by
    refine continuous_iff_continuousAt.mpr fun z => tendsto_fog.mpr fun ε he => ?_
    filter_upwards [tendsto_fog.mp (continuous_fst.tendsto z) _ (half_pos he),
      tendsto_fog.mp (continuous_snd.tendsto z) _ (half_pos he)] with w ha hb
    exact (ha.add hb).mono (add_halves _).le

@[fun_prop]
lemma continuous_cash : Continuous (cash : ℝ → Fog l A) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_fog.mpr fun ε he => ?_
  filter_upwards [Metric.ball_mem_nhds x he] with y hy
  exact .cash_pair (by simpa only [Real.dist_eq] using (Metric.mem_ball.mp hy).le)

instance : OrderClosedTopology (Fog l A) where
  isClosed_le' := by
    rw [isClosed_iff_frequently]
    intro z hz
    change z.1 ≤ z.2
    apply Purse.closed
    intro ε he
    obtain ⟨w,hw,ha,hb⟩ := (hz.and_eventually
      ((tendsto_fog.mp (continuous_fst.tendsto z) _ (half_pos he)).and
       (tendsto_fog.mp (continuous_snd.tendsto z) _ (half_pos he)))).exists
    change w.1 ≤ w.2 at hw
    refine ha.2.trans ((add_le_add_left (hw.trans hb.1) _).trans ?_)
    rw [add_assoc,← map_add, add_halves]


lemma close_of {a b : ∀ i, A i} {r : ℝ} (h : ∀ᶠ i in l, Close r (a i) (b i)) :
    Close r (Fog.of l a) (Fog.of l b) := by
  rw [Close, ← Fog.of_cash, ← Fog.of_add, ← Fog.of_add]
  exact ⟨Fog.mk_mono (h.mono fun _ h => h.1),Fog.mk_mono (h.mono fun _ h => h.2)⟩

lemma close_out {r s : ℝ} (h : Close r x y) (hs : r < s) :
    ∀ᶠ i in l, Close s (Fog.out x i) (Fog.out y i) := by
  rw [Close, ← Fog.of_out x, ← Fog.of_out y,
    ← Fog.of_cash, ← Fog.of_add, ← Fog.of_add] at h
  filter_upwards [Fog.le_iff.mp h.1 _ (sub_pos.mpr hs),
                  Fog.le_iff.mp h.2 _ (sub_pos.mpr hs)] with i a b
  rw [add_assoc, ← map_add, add_sub_cancel] at a b
  exact ⟨a,b⟩


lemma complete_fog {n : ι → ℕ} (hn : Tendsto n l atTop) :
    CompleteSpace (Fog l A) := by
  classical
  refine EMetric.complete_of_cauchySeq_tendsto fun z h => ?_
  let r (k : ℕ) := 1 / ((k : ℝ)+1)
  have rp k : 0 < r k := by unfold r; positivity
  choose K hK using fun k => cauchy_fog.mp h _ (half_pos (rp k))
  let P (i : ι) (m : ℕ) := ∀ k ∈ Set.Iic m, K k ≤ m →
    Close (r k) (Fog.out (z (K k)) i) (Fog.out (z m) i)
  have hp m : ∀ᶠ i in l, P i m := by
    refine (eventually_all_finite (Set.finite_Iic m)).mpr fun k _ => ?_
    by_cases e : K k ≤ m
    · exact (close_out (hK k _ le_rfl _ e)
        (half_lt_self (rp k))).mono fun _ h _ => h
    · exact .of_forall fun _ g => (e g).elim
  let M i := Nat.findGreatest (P i) (n i)
  let y i := Fog.out (z (M i)) i
  have hy k : Close (r k) (z (K k)) (Fog.of l y) := by
    rw [← Fog.of_out (z (K k))]
    apply close_of
    filter_upwards [hn.eventually (eventually_ge_atTop (max k (K k))), hp (max k (K k))]
      with i hi hpi
    have hm : P i (M i) := Nat.findGreatest_spec hi hpi
    obtain ⟨a,b⟩ := max_le_iff.mp (Nat.le_findGreatest hi hpi)
    exact hm k a b


  refine ⟨Fog.of l y, tendsto_fog.mpr fun ε he => ?_⟩
  have rz : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hk⟩ := (rz.eventually_lt_const (half_pos he)).exists
  filter_upwards [eventually_ge_atTop (K k)] with j hj
  exact ((hK k j hj _ le_rfl).trans (hy k)).mono (by linarith)

end


section
variable {S : Scene} {p : Nat.Primes} {A B : Type}
  [CommRing A] [Algebra (Cp p) A] [CommRing B] [Algebra (Cp p) B]

instance : CompleteSpace (Asset S p A) :=
  complete_fog (tendsto_n S p)

@[fun_prop] lemma continuous_issue (g : A →ₐ[Cp p] B) :
    Continuous (issue (S:=S) g) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_fog.mpr fun ε he => ?_
  filter_upwards [tendsto_fog.mp (tendsto_id (x:=𝓝 x)) ε he] with y hy
  constructor
  · simpa using (issue g).monotone' hy.1
  · simpa using (issue g).monotone' hy.2

@[fun_prop] lemma continuous_pre {α β : Type} (j : β → α) :
    Continuous (pre (S:=S) (p:=p) j) :=
  continuous_issue _

end


lemma token_of_tendsto {I A : Type*} [AddCommMonoid A] [PartialOrder A]
    [TopologicalSpace A] [OrderClosedTopology A] [ContinuousAdd A]
    {f : I → A} {l : Filter I} [l.NeBot] {x : A}
    (hf : Tendsto f l (𝓝 x)) (h : ∀ᶠ i in l, Token (f i)) :
    Token x := by
  refine ⟨ge_of_tendsto hf (h.mono fun _ h => h.nonneg), ?_⟩
  exact tendsto_nhds_unique (hf.add hf) (hf.congr' (h.mono fun _ h => h.idem.symm))
