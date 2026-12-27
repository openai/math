module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Contact.Separate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Quote
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Contact test

Given a desired root depth and a leaf depth of mass (on one cell)
even slightly greater than the leaf width, one can propagate
leaf depth to that root depth across short arcs. One archimedean arc;
at finite places, enough pairwise disjoint arcs to impose a jointly
supercritical cut, and split with zero cost there.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

namespace Contact

open Stars P2 P4 Filter Real
open P2.Guard
open scoped Topology NNReal

variable {F : Level} {γ : F.G} {b s t : ℝ}
variable {δ : ℝ}

lemma degree_gap (w : Place F) (h : b < t * F.mass w) :
    b * F.degree < t * (w.localDegree : ℝ) := by
  rwa [Level.mass,← mul_div_assoc,lt_div_iff₀ (by exact_mod_cast F.degree_pos)] at h

lemma exists_shape (a : ℝ) {L H M : ℝ}
    (hH : 0 < H) (hM : 0 < M) (hm : M < L * H) :
    ∃ p : Window, p.mass = M ∧ (∀ x, p x ≤ H) ∧ ∀ x, 0 < p x → x ∈ Set.Ioo a (a+L) := by
  have mL : M/H < L := (div_lt_iff₀ hH).mpr hm
  set d := (L - M/H)/2
  have hd : 0 < d := by unfold d; linarith
  have dl : a+L-d-(a+d) = M/H := by unfold d; ring
  let q := Window.plateau (a+d) (a+L-d) d
  have hq : M/H ≤ q.mass := by
    have e : a+d ≤ a+L-d := sub_nonneg.mp (by rw [dl]; positivity)
    simpa only [mul_one,dl] using q.area_le_mass e
      (fun _ hx => le_of_eq (Window.plateau_one hd ⟨hx.1.le,hx.2.le⟩).symm)
  have pq : 0 < q.mass := (div_pos hM hH).trans_le hq
  have hb : M/q.mass ≤ H := by
    rwa [div_le_iff₀ pq,mul_comm,← div_le_iff₀ hH]
  let c : ℝ≥0 := ⟨M/q.mass, by positivity⟩
  refine ⟨c • q, ?_, ?_, ?_⟩
  · rw [Window.mass_smul]
    exact div_mul_cancel₀ M pq.ne'
  · intro x
    rw [Window.smul_apply]
    exact (mul_le_of_le_one_right c.coe_nonneg (Window.plateau_le_one ..)).trans hb
  · intro x p
    rw [Window.smul_apply] at p
    have : 0 < q x := pos_of_mul_pos_right p c.coe_nonneg
    simpa using (Window.plateau_pos hd).mp this

lemma mass_of_shape {p : Window} (γ : F.G) (hm : b * F.degree < p.mass) :
    b < (Spoke.single F γ p).mass := by
  rwa [Spoke.mass_single,F.card_G,lt_div_iff₀ (by exact_mod_cast F.degree_pos)]

/-! ## Archimedean place -/

lemma arch_delay (s : ℝ) {M t : ℝ} (h : M < t * 2) :
    ∃ T : ℝ, 0 < T ∧ exp (-T) * s + M/2/(1 - exp (-T)) ≤ t := by
  have he := tendsto_exp_neg_atTop_nhds_zero
  have ha := (he.mul_const s).add
    ((tendsto_const_nhds (x := M/2)).div (he.const_sub 1) (by simp))
  simp only [zero_mul,sub_zero,div_one,zero_add] at ha
  exact ((eventually_gt_atTop 0).and (ha.eventually (ge_mem_nhds (by linarith : M/2 < t)))).exists

lemma trans_pos {p : Window} {t : ℝ} (h : 0 < p.transpose t) : 0 < p (-t) := by
  rw [Window.transpose_apply] at h
  exact (mul_pos_iff_of_pos_left (exp_pos _)).mp h

lemma exists_contact_arch (dδ : 0 < δ) (w : IPlace F) (γ : F.G) (s : ℝ)
    (ht : 0 < t) (h : b < t * F.mass (.infinite w)) :
    ∃ p : Window, b < (Spoke.single F γ p).mass ∧
      Span δ p ∧ Pass ((Place.infinite w).below ℚ) γ⁻¹ p.transpose s t := by
  have h2 : b * F.degree < t * 2 :=
    (degree_gap _ h).trans_le (mul_le_mul_of_nonneg_left
      (show (w.localDegree : ℝ) ≤ 2 by exact_mod_cast w.localDegree_le_two) ht.le)
  obtain ⟨M,hm,hM⟩ := exists_between (max_lt h2 (by positivity : 0 < t * 2))
  obtain ⟨T,hT,d⟩ := arch_delay s hM
  obtain ⟨p,pm,-,ph⟩ := exists_shape (2*T) (H := t*2/(δ/2)) (L := δ/2)
    (by positivity) ((le_max_right ..).trans_lt hm) (by rw [mul_div_cancel₀ _ (by positivity)]; exact hM)
  refine ⟨p,mass_of_shape _ (by rw [pm]; exact (le_max_left ..).trans_lt hm),
    ⟨2*T,2*T+δ/2,by linarith,fun _ t ht => Set.Ioo_subset_Icc_self (ph t ht)⟩,
    pass_of_cost _ _ _ ht.le ?_⟩
  rintro (u|u) e
  · cases e
  refine (cost_arch_mass_pin (S := s) (b := -(2*T)) (T := -T) (by linarith)
    ink_nonneg ink_atLevel ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    rw [ink_apply] at hx
    linarith [(ph _ (trans_pos (Spoke.single_support hx).2)).1]
  · intro g
    rw [Pole.down_smul,Pole.down_atBase,Place.below_smul,ite_eq_left e,mul_one]
  · rw [nu_ink,Window.transpose_transpose,F.card_G,pm,
      mul_div_cancel₀ _ (by exact_mod_cast F.degree_pos.ne'),
      show -(2*T) - -T = -T by ring]
    exact d

/-! ## Finite place -/

noncomputable def periodicity (w : FPlace F) : ℝ :=
  (w.inertiaDeg ℚ : ℝ) * period w

noncomputable def fee (w : FPlace F) : ℝ :=
  period w / (index w : ℝ)

lemma periodicity_pos (w : FPlace F) : 0 < periodicity w :=
  mul_pos (by exact_mod_cast w.inertiaDeg_pos ℚ) (period_pos _)

lemma fee_pos (w : FPlace F) : 0 < fee w :=
  div_pos (period_pos _) (by exact_mod_cast index_pos w)

lemma degree_mul_fee (w : FPlace F) :
    (w.localDegree : ℝ) * fee w = periodicity w := by
  have hi := index_pos w
  unfold fee periodicity
  rw [w.localDegree_eq, ← w.card_inertiaOver ℚ]
  rw [Nat.cast_mul]
  change ((index w : ℝ) * _) * _ = _
  field_simp

lemma eq_periods {w u : FPlace F} (h : w.below ℚ = u.below ℚ) :
    periodicity w = periodicity u ∧ fee w = fee u := by
  obtain ⟨σ,rfl⟩ := FPlace.exists_smul_eq h
  simp only [periodicity,fee,index,period,FPlace.card_inertiaOver,FPlace.inertiaDeg_smul,
    FPlace.p_smul,FPlace.ramificationIdx_smul,true_and]

/-- On a monochrome ray, two points in the same deck orbit closer than
one full local winding are identical. -/
lemma eq_of_close {w : FPlace F} {x y : F.Time}
    (h : SameOrbit w x y) (e : x.g = y.g) (d : |y.t - x.t| < periodicity w) :
    x = y := by
  obtain ⟨k,diff,hk⟩ := (sameOrbit_iff w).mp h
  rw [e,inv_mul_cancel,FPlace.one_mem_frobCoset] at hk
  obtain ⟨n,rfl⟩ := hk
  have d' : y.t - x.t = (n : ℝ) * periodicity w := by
    rw [diff, Int.cast_mul, Int.cast_natCast,periodicity]
    ring
  rw [d',abs_mul,abs_of_pos (periodicity_pos w)] at d
  have hn : |(n : ℝ)| < 1 := (mul_lt_mul_iff_left₀ (periodicity_pos w)).mp (by simpa)
  have hz : |n| < 1 := by exact_mod_cast hn
  rw [abs_lt] at hz
  have : n = 0 := by omega
  simp only [this, Int.cast_zero,zero_mul,sub_eq_zero] at d'
  exact TimeType.ext d'.symm e

lemma read_pos {x : F.Time} {p : Window}
    (h : 0 < (ink γ p.transpose).down F x) :
    x.g = γ ∧ 0 < p (-x.t) ∧ x.R * (ink γ p.transpose).down F x = p (-x.t) := by
  classical
  unfold ink at h ⊢
  rw [Spoke.seam_toProfile,Spoke.atLevel_single.profile_down,Spoke.down_single] at h ⊢
  by_cases e : x.g = γ
  · rw [ite_eq_left e] at h ⊢
    refine ⟨e,trans_pos h,?_⟩
    rw [Window.transpose_apply,TimeType.R,← mul_assoc,← exp_add]
    simp
  · simp [e] at h

lemma pass_fin (w : FPlace F) {H T : ℝ} {p : Window} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : ∀ x, p x ≤ H) (hq : ∀ x, 0 < p x → x ∈ Set.Ioo T (T + periodicity w))
    (h : exp (-T) * s + fee w * H ≤ t) :
    Pass ((Place.finite w).below ℚ) γ p.transpose s t := by
  refine pass_of_cost _ _ _ ht ?_
  rintro (u|u) e
  swap; · cases e
  obtain ⟨st,fe⟩ := eq_periods (Place.finite.inj e)
  refine cost_fin_unique_pin ?_ ?_
  · intro x hx _ y hor hy
    obtain ⟨gx,px,-⟩ := read_pos hx
    obtain ⟨gy,py,-⟩ := read_pos hy
    obtain ⟨lx,rx⟩ := hq _ px
    obtain ⟨ly,ry⟩ := hq _ py
    exact eq_of_close hor (gx.trans gy.symm) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · intro x hx _
    obtain ⟨-,px,hval⟩ := read_pos hx
    rw [Pole.down_smul,Pole.down_atBase,Place.below_smul,ite_eq_left e,mul_one,
      hval, ← fee,fe]
    have he : x.R ≤ exp (-T) := exp_le_exp.mpr (by linarith [(hq _ px).1])
    exact (add_le_add (mul_le_mul_of_nonneg_right he hs)
      (mul_le_mul_of_nonneg_left (hp _) (fee_pos _).le)).trans h

lemma descend_pos {x : F.Time} {p : Window}
    (h : 0 < (ink γ p).down F x) :
    x.g = γ ∧ 0 < p x.t := by
  classical
  unfold ink at h
  rw [Spoke.seam_toProfile,Spoke.atLevel_single.profile_down,Spoke.down_single] at h
  split at h <;> simp_all

/-- Cost zero for the seam-seam guard at the designated input place. -/
lemma split_cost (w : FPlace F) {p q : Window} {T c : ℝ}
    (l : ∀ x, 0 < p x → x ∈ Set.Ioo T c)
    (r : ∀ x, 0 < q x → x ∈ Set.Ioo c (T + periodicity w)) :
    Cheap ((Place.finite w).below ℚ) 0 γ p q := by
  apply cheap_of_cost le_rfl
  · apply ink_apart
    intro x
    by_cases e : p x = 0
    · exact .inl e
    right
    by_contra ne
    exact (l x ((p.nonneg x).lt_of_ne (Ne.symm e))).2.not_gt (r x ((q.nonneg x).lt_of_ne (Ne.symm ne))).1
  rintro (u|u) e
  swap; · cases e
  rw [cost_fin_zero]
  · exact zero_le
  intro x y hx hy orbit
  obtain ⟨gx,hx⟩ := descend_pos hx
  obtain ⟨gy,hy⟩ := descend_pos hy
  obtain ⟨lx,rx⟩ := l _ hx
  obtain ⟨ly,ry⟩ := r _ hy
  have d : |y.t - x.t| < periodicity u := by
    rw [(eq_periods (Place.finite.inj e)).1, abs_lt]
    constructor <;> linarith
  obtain rfl := eq_of_close orbit (gx.trans gy.symm) d
  exact rx.not_gt ly

/-- A tree of contacts on short arcs. Each node corresponds to their
sum on some subtree: its children are disjoint, and split at zero cost
here. We also record a guard for the node itself. -/
inductive Spray (v : Place ℚ) (δ : ℝ) (γ : F.G) (s t : ℝ) : Window → Prop where
  | short {p} (span : Span δ p) (pass : Pass v γ⁻¹ p.transpose s t) : Spray v δ γ s t p
  | add {p q} (split : Cheap v 0 γ p q) (pass : Pass v γ⁻¹ (p+q).transpose s t)
      (l : Spray v δ γ s t p) (r : Spray v δ γ s t q) : Spray v δ γ s t (p+q)

def Fits (a b H : ℝ) (p : Window) : Prop :=
  (∀ x, p x ≤ H) ∧ ∀ x, 0 < p x → x ∈ Set.Ioo a b

lemma Fits.add {a b c H : ℝ} {p q : Window}
    (ac : a ≤ c) (cb : c ≤ b)
    (l : Fits a c H p) (r : Fits c b H q) :
    Fits a b H (p+q) := by
  constructor
  · intro x; rw [Window.add_apply]
    rcases (p.nonneg x).eq_or_lt with h|h
    · rw [← h,zero_add]; exact r.1 x
    rcases (q.nonneg x).eq_or_lt with g|g
    · rw [← g,add_zero]; exact l.1 x
    exact ((l.2 x h).2.not_gt (r.2 x g).1).elim
  · intro x hx
    rw [Window.add_apply] at hx
    by_cases h : 0 < p x
    · exact Set.Ioo_subset_Ioo le_rfl cb (l.2 _ h)
    · exact Set.Ioo_subset_Ioo ac le_rfl (r.2 _ (by linarith))

lemma fill (w : FPlace F) (γ : F.G)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {T H : ℝ} (hH : 0 < H)
    (h : exp (-T) * s + fee w * H ≤ t)
    (n : ℕ) {a b M : ℝ} (ha : T ≤ a) (hb : b ≤ T + periodicity w)
    (hM : 0 < M) (m : M < (b-a)*H) (l : b-a < 2^n * δ) :
    ∃ p, Spray ((Place.finite w).below ℚ) δ γ s t p ∧ p.mass = M ∧ Fits a b H p := by
  induction n generalizing a b M with
  | zero =>
    obtain ⟨p,pm,hp,hq⟩ := exists_shape a hH hM m
    rw [add_sub_cancel ..] at hq
    exact ⟨p,.short
      ⟨a,b,by simpa using l,fun _ x hx => Set.Ioo_subset_Icc_self (hq x hx)⟩
      (pass_fin w hs ht hp (fun x hx => Set.Ioo_subset_Ioo ha hb (hq x hx)) h),
      pm,hp,hq⟩
  | succ n ih =>
    let c := (a+b)/2
    have ab := pos_of_mul_pos_left (hM.trans m) hH.le
    have ac : a ≤ c := by unfold c; linarith
    have cb : c ≤ b := by unfold c; linarith
    rw [pow_succ] at l
    obtain ⟨p,left,pm,hp⟩ := ih ha (cb.trans hb) (half_pos hM) (by unfold c; linarith) (by unfold c; linarith)
    obtain ⟨q,right,qm,hq⟩ := ih (ha.trans ac) hb (half_pos hM) (by unfold c; linarith) (by unfold c; linarith)
    have fit := Fits.add ac cb hp hq
    refine ⟨_, .add (split_cost w (fun x hx => Set.Ioo_subset_Ioo ha le_rfl (hp.2 x hx))
      (fun x hx => Set.Ioo_subset_Ioo le_rfl hb (hq.2 x hx)))
      (pass_fin w hs ht fit.1 (fun x hx => Set.Ioo_subset_Ioo ha hb (fit.2 x hx)) h)
      left right, by rw [Window.mass_add,pm,qm,add_halves], fit⟩

lemma exists_contact_fin (d : 0 < δ) (w : FPlace F) (γ : F.G)
    (hs : 0 ≤ s) (ht : 0 < t) (h : b < t * F.mass (.finite w)) :
    ∃ p : Window, b < (Spoke.single F γ p).mass ∧
      Spray ((Place.finite w).below ℚ) δ γ s t p := by
  have hf := fee_pos w
  have hl := periodicity_pos w
  have hi : b * F.degree < periodicity w * (t / fee w) := by
    have he : periodicity w * (t / fee w) = t * (w.localDegree : ℝ) := by
      rw [← degree_mul_fee]
      field_simp
    rw [he]
    exact degree_gap _ h
  obtain ⟨M,hm,hM⟩ := exists_between
    (max_lt hi (by positivity : 0 < periodicity w * (t / fee w)))
  have hm0 := (le_max_right ..).trans_lt hm
  obtain ⟨H,h1,h2⟩ := exists_between
    (show M / periodicity w < t / fee w by rwa [div_lt_iff₀ hl,mul_comm])
  have hH := (div_pos hm0 hl).trans h1
  rw [div_lt_iff₀ hl,mul_comm] at h1
  rw [lt_div_iff₀ hf,mul_comm] at h2
  have ha := (tendsto_exp_neg_atTop_nhds_zero.mul_const s).add_const (fee w * H)
  rw [zero_mul,zero_add] at ha
  obtain ⟨T,hT⟩ := (ha.eventually (ge_mem_nhds h2)).exists
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (periodicity w / δ) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ d] at hn
  obtain ⟨p,u,pm,-⟩ := fill w γ hs ht.le hH hT n le_rfl le_rfl hm0 (by simpa) (δ:=δ) (by simpa)
  exact ⟨p, mass_of_shape _ (by rw [pm]; exact (le_max_left ..).trans_lt hm), u⟩

/-- Across a supercritical sum of short arcs, compare through depth s at
the root using depth t at the leaf when t has more than the leaf width on
a single cell. -/
theorem exists_spray (d : 0 < δ) (w : Place F) (γ : F.G)
    (hs : 0 ≤ s) (ht : 0 < t) (h : b < t * F.mass w) :
    ∃ p : Window, b < (Spoke.single F γ p).mass ∧
      Spray (w.below ℚ) δ γ s t p := by
  cases w with
  | finite w => exact exists_contact_fin d w γ hs ht h
  | infinite w =>
    obtain ⟨p,m,small,pass⟩ := exists_contact_arch d w γ s ht h
    exact ⟨p,m,.short small pass⟩


/-! ## Contact argument -/

open Raw _root_.CategoryTheory CategoryTheory Limits SharedCat FM
open scoped ENNReal

variable {C : Context} {v : Place ℚ} {B : Block C} {D : Sheet C} {M : FAb}
    {i j : B.J}

lemma thin (a : Wheel C (.laur v)) : (band D a M).Thin := by
  intro ε hε
  let f d := ENNReal.ofReal (D.volume * log (Nat.card M.obj) * (d * harvest a.val) / D.area a.val)
  have t : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    rw [← show f 0 = 0 by simp [f]]
    exact (show Continuous f from
      ENNReal.continuous_ofReal.comp ((continuous_const.mul
        (continuous_id'.mul continuous_const)).div_const _)).continuousWithinAt
  obtain ⟨d,pos,h⟩ := (eventually_mem_nhdsWithin.and
    (t.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hε)))).exists
  refine ⟨d,pos,fun k l e => ?_⟩
  rw [← ENNReal.ofReal_toReal (D.finite_B M v k l a.valid),
    (eq_div_iff (D.area_pos _).ne').mpr (D.rrB _ _ _ _ a.valid),
    e, max_eq_left (show 0 < d from pos).le]
  exact h

lemma along (ij : i ≠ j) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : Val D (B.vertex (n:=.laur v) i) M)
    (y : Val D (B.vertex (n:=.laur v) j) M)
    (eq : ∀ p, Span δ p → step (ltoe j γ p) x = step (tip ij) y)
    (h : Deep t y)
    {w} (sp : Spray v δ γ s t w) :
    Deep s (step (ltoe j γ w) x) := by
  induction sp with
  | short span pass =>
    rw [eq _ span]
    exact h.contact hs ht pass _ (different ij).symm rfl
  | add split _ _ _ ih ik =>
    apply separate ij split
    · rw [step_step]; exact ih
    · rw [step_step]; exact ik

public lemma zero (d : 0 < δ) (ij : i ≠ j) (γ : F.G) (w : Cell F v)
    {T : Curr C}
    (x : T ⟶ (D.V (B.vertex (n:=.laur v) i)).obj M)
    (y : T ⟶ (D.V (B.vertex (n:=.laur v) j)).obj M)
    (eq : ∀ t p, Span δ p →
      step (ltoe j γ p) (pap x t) = step (tip ij) (pap y t))
    (deep : ∀ t, Deep (a:=B.vertex j) (D.width j / F.mass w.val) (pap y t)) :
    x = 0 := by
  apply Wide.Band.zero_of_dark
  intro r
  apply (thin (D:=D) (v:=v) (M:=M) (B.vertex j)).squeeze x
  intro ε hε
  refine ⟨_, y, deep, fun u hu => ?_⟩
  have pos := F.mass_pos w.val
  have ht := add_pos (div_pos (D.width_pos j) pos) hε
  obtain ⟨p,m,sp⟩ := exists_spray d w.val γ (le_max_left 0 r) ht
    ((div_lt_iff₀ pos).mp (lt_add_of_pos_right _ hε))
  rw [w.prop] at sp
  apply deep_reflect (a:=B.vertex i) (b:=B.localArc i j γ p)
    (planted_edge (different ij) m)
  exact (along ij (le_max_left 0 r) ht.le _ _ (eq u) hu sp).weaken (le_max_right ..)

end Contact
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
