module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology
open scoped ENNReal
open BSD.Probe BSD.Probe.RAb

namespace BSD.P3.Vol.Balls

variable {P : Probe.{u}} {X Y : P.RAb}

structure Prec (B : Balls X) (A D : X.Part) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  le : h A (D + B.ball r) ≤ ENNReal.ofReal r

variable {B : Balls X} {A A' C C' D : X.Part} {r s : ℝ}

lemma Prec.mono (p : B.Prec A C r) (ha : A' ≤ A) (hc : C ≤ C') :
    B.Prec A' C' r :=
  ⟨p.nonneg, (h_mono ha (add_le_add hc le_rfl)).trans p.le⟩

lemma Prec.weaken (p : B.Prec A C r) (hrs : r ≤ s) : B.Prec A C s :=
  ⟨p.nonneg.trans hrs, (h_mono le_rfl (add_le_add le_rfl (B.ball_mono hrs))).trans
    (p.le.trans (ENNReal.ofReal_le_ofReal hrs))⟩

lemma Prec.of_le_ball (hr : 0 ≤ r) (h : A ≤ C + B.ball r) : B.Prec A C r :=
  ⟨hr, by simp [h_eq_zero.mpr h]⟩

@[simp] lemma prec_zero : B.Prec A C 0 ↔ A ≤ C := by
  constructor
  · intro p; simpa using p.le
  · intro h
    exact .of_le_ball le_rfl (by simpa)

lemma Prec.of_le (hr : 0 ≤ r) (h : A ≤ C) : B.Prec A C r :=
  (prec_zero.mpr h).weaken hr

lemma Prec.of_h (hr : 0 ≤ r) (h : h A C ≤ ENNReal.ofReal r) : B.Prec A C r :=
  ⟨hr, (h_anti_right _ (Part.le_add_l ..)).trans h⟩

lemma Prec.offset (p : B.Prec A C r) (E : X.Part) :
    B.Prec (A+E) (C+E) r := by
  refine ⟨p.nonneg, ?_⟩
  rw [add_right_comm]
  simpa using (h_add_add_le A E (C+B.ball r) E).trans (add_le_add p.le le_rfl)

lemma Prec.trans (p : B.Prec A C r) (q : B.Prec C D s) : B.Prec A D (r+s) := by
  refine ⟨add_nonneg p.nonneg q.nonneg, ?_⟩
  rw [ENNReal.ofReal_add p.nonneg q.nonneg]
  apply (h_triangle ..).trans
  apply add_le_add p.le
  apply le_trans _ (q.offset (B.ball r)).le
  rw [add_assoc]
  exact h_anti_right _ (add_le_add le_rfl (B.add_ball p.nonneg q.nonneg))

lemma Prec.add (p : B.Prec A C r) (q : B.Prec A' C' s) :
    B.Prec (A+A') (C+C') (r+s) :=
  (p.offset A').trans (by rw [add_comm C, add_comm C]; exact q.offset C)

lemma Prec.image (p : B.Prec A C r) (f : X ⟶ Y) {H : Balls Y}
    (hf : (B.ball r).image f ≤ H.ball s) (hrs : r ≤ s) :
    H.Prec (A.image f) (C.image f) s := by
  refine ⟨p.nonneg.trans hrs, ?_⟩
  apply le_trans _ ((h_image_le _ _ f).trans (p.le.trans (ENNReal.ofReal_le_ofReal hrs)))
  rw [Part.image_add]
  exact h_anti_right _ (add_le_add le_rfl hf)

/-- Tighten the target by any constraint valid throughout the tube of the source. -/
lemma Prec.tighten (p : B.Prec A C r)
    (h : C ⊓ (A+B.ball r) ≤ D) : B.Prec A D r := by
  refine ⟨p.nonneg, ?_⟩
  apply le_trans _ p.le
  rw [← h_inf_self A (C+_)]
  apply h_anti_right
  rintro U z ⟨hz, hz'⟩
  rw [Part.add_apply] at hz' ⊢
  apply hz'.mono
  rintro V f ⟨x,y,hx,hy,e⟩
  refine ⟨x,y,h ⟨hx, ?_⟩, hy, e⟩
  simpa [← e] using Part.mem_add (A.res f hz) (B.neg_mem hy)

lemma Prec.bound (p : B.Prec A C r) {R T : ℝ} (ha : A ≤ B.ball R)
    (hR : 0 ≤ R) (ht : R + r ≤ T) : B.Prec A (C ⊓ B.ball T) r :=
  p.tighten (inf_le_inf_left _ ((add_le_add ha le_rfl).trans
    ((B.add_ball hR p.nonneg).trans (B.ball_mono ht))))

lemma Prec.cut (p : B.Prec A C r) {R T : ℝ} (hR : 0 ≤ R) (ht : R + r ≤ T) :
    B.Prec (A ⊓ B.ball R) (C ⊓ B.ball T) r :=
  (p.mono inf_le_left le_rfl).bound inf_le_right hR ht

lemma prec_all_iff : (∀ r : ℝ, 0 < r → B.Prec A C r) ↔ A ≤ B.cl C := by
  constructor
  · intro p
    refine le_iInf fun r ↦ le_iInf fun hr ↦ h_eq_zero.mp ?_
    have lim : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt] using ENNReal.continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact (h_anti_right _ (add_le_add le_rfl (B.ball_mono hs.2.le))).trans (p s hs.1).le
  · intro h r hr
    exact .of_le_ball hr.le (h.trans (iInf₂_le r hr))

variable {U : P.C}

lemma Prec.cost (p : B.Prec A C r) {x : X U} (hx : A x) :
    cost (fun f ↦ ∃ y, C y ∧ B.ball r (y - X.res f x)) ≤ ENNReal.ofReal r := by
  apply le_trans cost_loc
  apply le_trans _ ((cost_le_h _ hx).trans p.le)
  refine cost_mono fun f hf ↦ ?_
  apply ((Part.add_apply _ _ _).mp hf).mono
  rintro V g ⟨y,z,hy,hz,e⟩
  exact ⟨y,hy,by simpa [← e] using B.neg_mem hz⟩

/-- Completeness along a directed-error sequence. -/
theorem prec_seq [P.Saturated] (hB : B.Complete)
    (A : ℕ → X.Part) (e : ℕ → ℝ) (hp : ∀ n, B.Prec (A n) (A (n+1)) (e n))
    (he : Summable e) (hr : ∑' n, e n < r) :
    ∃ T, B.Prec (A 0) T r ∧ ∀ s : ℝ, 0 < s → ∀ᶠ n in atTop, T ≤ A n + B.ball s := by
  let T := ⨅ n : ℕ, ⨅ s : ℝ, ⨅ _ : (∑' k, e (n+k)) < s, A n + B.ball s
  have hen (n) := (hp n).nonneg
  refine ⟨T, ⟨(tsum_nonneg hen).trans hr.le, ?_⟩, ?_⟩
  · apply h_le
    intro U x hx
    have step := cost_seq (fun _ ↦ X.toPre) (fun n ↦ @Part.has _ _ (A n))
      (fun n _ x y ↦ B.ball (e n) (y-x)) (fun n ↦ ENNReal.ofReal (e n)) x
      (fun n _ _ f _ ↦ (A n).res f)
      (fun n _ _ f _ _ h ↦ by simpa using (B.ball (e n)).res f h)
      (fun n _ _ h ↦ (hp n).cost h)
      hx
    rw [← ENNReal.ofReal_tsum_of_nonneg hen he] at step
    apply le_trans _ (step.trans (ENNReal.ofReal_le_ofReal hr.le))
    apply cost_mono
    rintro V f ⟨z,hz₀,hz,hs⟩
    obtain ⟨y,hy⟩ := hB z e hen he hs
    have ty : T y := by
      simp only [T,Part.iInf_apply]
      intro n s h
      simpa using Part.mem_add (hz n) (hy n s h)
    rw [← hz₀]
    simpa using Part.mem_add ty (B.neg_mem (hy 0 r (by simpa)))
  · intro s hs
    filter_upwards [(tendsto_sum_nat_add e).eventually (gt_mem_nhds hs)] with n hn
    have hn : (∑' k, e (n+k)) < s := by simpa [Nat.add_comm n] using hn
    exact iInf_le_of_le n (iInf₂_le s hn)

end BSD.P3.Vol.Balls

namespace BSD.P3.Vol.Gauge.IsLC

/-! ### Padding by a bounded piece -/

variable {P : Probe.{u}} {X : P.RAb} {B : Gauge X} {r s : ℝ}

private theorem no_linear (hB : B.IsLC) (hr : 0 < r) (hs : 0 < s)
    (h : ∀ n : ℕ, ENNReal.ofReal (n * s) ≤ h (B.ball (n * r)) (B.ball s)) :
    False := by
  have t : Tendsto (fun n : ℕ ↦ (n:ℝ) * r) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hr
  obtain ⟨n,hn,hc⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (hB s hs (s/2/r) (by positivity)))).exists
  have eq : s/2/r * (n * r) = n * (s/2) := by field_simp
  rw [eq] at hc
  exact ((h n).trans hc).not_gt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (mul_lt_mul_of_pos_left (half_lt_self hs) (by positivity)))

private theorem pad {A C D : X.Part} (n : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hAC : ¬ B.Prec (A ⊓ B.ball r) C s)
    (hD : A - C ≤ D) :
    ENNReal.ofReal s + h (C ⊓ B.ball (n*r)) (B.ball s) ≤
      h (D ⊓ B.ball (↑(n+1 : ℕ)*r)) (B.ball s) := by
  let a := A ⊓ B.ball r
  let c := C ⊓ B.ball (n*r)
  have hcost : ENNReal.ofReal s ≤ h a (B.ball s - -c) := by
    rw [sub_neg_eq_add, add_comm]
    by_contra! h
    exact hAC ⟨hs.le, (h_anti_right _ (add_le_add inf_le_left le_rfl)).trans h.le⟩
  have hneg : h (-c) (B.ball s) = h c (B.ball s) := by
    simpa using h_neg c (B.ball s)
  apply ((add_le_add hcost hneg.ge).trans (h_shear a (-c) (B.ball s))).trans
  apply h_mono_left
  rw [← sub_eq_add_neg]
  apply le_inf ((Part.sub_mono inf_le_left inf_le_left).trans hD)
  apply (Part.sub_mono inf_le_right inf_le_right).trans
  rw [sub_eq_add_neg, B.neg_ball, show (↑(n+1 : ℕ):ℝ)*r = r+n*r by push_cast; ring]
  exact B.add_ball hr.le (by positivity)

variable {ι : Sort*} [Nonempty ι]

/-- Exhausting a subgroup. Given radius and precision, one cover piece
suffices. -/
theorem prec_cover (hB : B.IsLC) {A : X.Part} (hA : A - A ≤ A)
    (F : ι → X.Part) (hf : A ≤ ⨆ i, F i) (hr : 0 < r) (hs : 0 < s) :
    ∃ i, B.Prec (A ⊓ B.ball r) (F i) s := by
  by_contra! hbad
  have lb (n : ℕ) : ENNReal.ofReal (n * s) ≤ h (A ⊓ B.ball (n*r)) (B.ball s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have eq : (⨆ i, (A ⊓ F i) ⊓ B.ball (n*r)) = A ⊓ B.ball (n*r) := by
        rw [← iSup_inf_eq, ← inf_iSup_eq, inf_eq_left.mpr hf]
      rw [← eq, h_iSup] at ih
      rw [show (↑(n+1 : ℕ):ℝ)*s = s+n*s by push_cast; ring,
        ENNReal.ofReal_add hs.le (by positivity)]
      apply (add_le_add le_rfl ih).trans
      rw [ENNReal.add_iSup]
      refine iSup_le fun i ↦ pad n hr hs
        (fun p ↦ hbad i (p.mono (A := A ⊓ B.ball r) le_rfl inf_le_right))
        ((Part.sub_mono le_rfl inf_le_left).trans hA)
  exact no_linear hB hr hs (fun n ↦ (lb n).trans (h_mono_left inf_le_right _))

theorem prec_exhaust (hB : B.IsLC) {A : X.Part} (hA : A - A ≤ A)
    (F : ι → X.Part) (hf : A ≤ B.cl (⨆ i, F i)) (hr : 0 < r) (hs : 0 < s) :
    ∃ i, B.Prec (A ⊓ B.ball r) (F i) s := by
  have cov : A ≤ ⨆ i, F i + B.ball (s/2) := by
    rw [← Part.iSup_add]
    exact hf.trans (iInf₂_le _ (half_pos hs))
  obtain ⟨i,p⟩ := prec_cover hB hA _ cov hr (half_pos hs)
  exact ⟨i, (p.trans (.of_le_ball (half_pos hs).le le_rfl)).weaken (by linarith)⟩

private theorem prec_down (hB : B.IsLC) (F : ι → X.Part)
    (hd : Directed (· ≥ ·) F) (hf : ∀ i, ∃ k, F k - F k ≤ F i)
    (hr : 0 < r) (hs : 0 < s) :
    ∃ i, ∀ j, B.Prec (F i ⊓ B.ball r) (F j) s := by
  by_contra! hbad
  have lb (n : ℕ) (i) : ENNReal.ofReal (n * s) ≤ h (F i ⊓ B.ball (n*r)) (B.ball s) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      obtain ⟨k,hk⟩ := hf i
      obtain ⟨j,hj⟩ := hbad k
      obtain ⟨l,h₁,h₂⟩ := hd k j
      rw [show (↑(n+1 : ℕ):ℝ)*s = s+n*s by push_cast; ring,
        ENNReal.ofReal_add hs.le (by positivity)]
      apply (add_le_add le_rfl (ih l)).trans
      exact pad n hr hs (fun p ↦ hj (p.mono le_rfl h₂))
        ((Part.sub_mono le_rfl h₁).trans hk)
  exact no_linear hB hr hs (fun n ↦
    (lb n (Classical.arbitrary _)).trans (h_mono_left inf_le_right _))

/-- LC compactness: decreasing approximate-subgroup conditions converge
to the closed intersection, uniformly on bounded sets. -/
theorem prec_inter [P.Saturated] (hB : B.IsLC) (F : ι → X.Part)
    (hd : Directed (· ≥ ·) F) (hf : ∀ i, ∃ k, F k - F k ≤ F i)
    (hr : 0 < r) (hs : 0 < s) :
    ∃ i, B.Prec (F i ⊓ B.ball r) (⨅ j, B.cl (F j)) s := by
  let e (n : ℕ) : ℝ := s/4 * (1/2)^n
  have he (n) : 0 < e n := by unfold e; positivity
  have he' : Summable e := summable_geometric_two.mul_left _
  have he'' : ∑' n, e n < s := by
    unfold e; rw [tsum_mul_left, tsum_geometric_two]; linarith
  let R (n : ℕ) := r + ∑ k ∈ Finset.range n, e k
  have hR (n) : 0 < R n := add_pos_of_pos_of_nonneg hr (Finset.sum_nonneg fun k _ ↦ (he k).le)
  choose i hi using fun n ↦ prec_down hB F hd hf (hR n) (he n)
  let A (n) := F (i n) ⊓ B.ball (R n)
  have hp (n) : B.Prec (A n) (A (n+1)) (e n) :=
    (hi n _).bound inf_le_right (hR n).le (by simp [R, Finset.sum_range_succ, add_assoc])
  obtain ⟨T,p,hT⟩ := Balls.prec_seq B.complete A e hp he' he''
  refine ⟨i 0, p.mono (by simp [A,R]) (le_iInf fun j ↦ ?_)⟩
  rw [← Balls.prec_all_iff]
  intro t ht
  obtain ⟨n,hn,hn'⟩ := ((hT _ (half_pos ht)).and
    (he'.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos ht)))).exists
  exact ((Balls.Prec.of_le_ball (half_pos ht).le hn).trans
    ((hi n j).weaken hn'.le)).weaken (by linarith)

end BSD.P3.Vol.Gauge.IsLC

end OAI.NumberTheory.BirchSwinnertonDyer
