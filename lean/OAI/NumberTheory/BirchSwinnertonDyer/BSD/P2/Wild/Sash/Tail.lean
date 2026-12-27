module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sash.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BasicImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights

/-!
# Replacing pins in a chart budget
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

namespace Sash

open Rx Tape Guard
open Filter Topology _root_.MeasureTheory MeasureTheory
open scoped ENNReal

variable {F : Level} {v u : Place F} {k : F.G} {P Q : Rx} {p : Profile}
variable {s r b a ε : ℝ} {c : ℝ≥0∞}

/-- Bookkeeping for tail profiles. -/
structure Tail (v : Place F) (k : F.G) (s a : ℝ) (p : Profile) : Prop where
  reg : p.Regular F
  late ⦃x : F.Time⦄ : p.down F x ≠ 0 → a ≤ x.t ∧ x.g • v = k • v
  bound : p.mu ≤ s * F.mass (k • v)
  fee (w : FPlace F) (h : v = .finite w) (x) :
    ∑' y : orbit w x, ENNReal.ofReal
      (Guard.period w / Guard.index w * p.down F y) ≤ ENNReal.ofReal s

lemma active_add (v : Place F) (S : Set F.Time) :
    active v S (P+Q) ⊆ active v S P ∪ active v S Q := by
  rintro x ⟨hx,lt⟩
  rw [depth_add] at lt
  by_cases h : 0 < Guard.depth v P x
  · exact .inl ⟨hx,h⟩
  exact .inr ⟨hx,by linarith⟩

section Finite

variable (w : FPlace F)

lemma late {x y : F.Time} (lt : y.t < x.t) :
    M w (some x) (some y) ≤ M w none (some y) := by
  by_contra! h
  apply lt_irrefl _
    (lt_M_trans w (x := none) _ h)
  rw [M_none,M_none]
  gcongr

  · exact (index_inv_pos w).ne'
  · exact ENNReal.inv_ne_top.mpr (index_pos' w).ne'
  · exact (period_pos' w).ne'
  · exact ENNReal.ofReal_ne_top
  · exact (ENNReal.ofReal_lt_ofReal_iff x.R_pos).mpr (Real.exp_lt_exp.mpr lt)

lemma finCharge_add {R : Rx} (x) (hp : 0 ≤ P) (hr : 0 ≤ R) :
    finCharge w x (P+R) Q = finCharge w x P Q + finCharge w x R Q := by
  simp only [finCharge,weight_add _ _ hp hr, add_mul, ENNReal.tsum_add]

lemma finite_tail (hp : 0 ≤ P) (n : Q.x = 0)
    (early : ∀ y : F.Time, Q.seam.down F y ≠ 0 → y.t < a)
    (hs : 0 < s) (lt : b ≤ s) (t : Tail (.finite w) k b a p)
    (bill : Bill (.finite w) k (P + pin (k • Place.finite w) s) Q c) :
    Bill (.finite w) k (P + ofSeam p) Q c := by
  classical
  intro x e
  let u := k • Place.finite w
  have hp' := Reg.ofSeam t.reg
  have hu := pin_reg u hs.le
  have tail {z y} (hz : z ∈ finPts w x (ofSeam p)) (hy : y ∈ finPts w x Q) :
      M w z y ≤ M w none y := by
    rcases z with _|z
    · exact le_rfl
    rcases y with _|y
    · have h := hy.2
      simp [Guard.depth,n] at h
    exact late w ((early y hy.2.ne').trans_le (t.late hz.2.ne').1)
  let v := x.g • Place.finite w
  have fee : (∑' z : points (orbit w x), weight w v (ofSeam p) z) ≤
      weight w v (pin u s) none := by
    rw [tsum_points,weight_none,weight_none,pin_down,_root_.ite_eq_left e]
    simp only [x_ofSeam,Pole.down_zero,ENNReal.ofReal_zero,mul_zero,
      ENNReal.zero_div,zero_add,weight_some,seam_ofSeam]
    have f := (t.fee w rfl x).trans (ENNReal.ofReal_le_ofReal lt)
    have i : (0:ℝ) < index w := by exact_mod_cast index_pos w
    simp only [ENNReal.ofReal_mul (div_nonneg (period_pos w).le i.le),
      ENNReal.ofReal_div_of_pos i,ENNReal.ofReal_natCast,ENNReal.tsum_mul_left] at f
    rw [div_eq_mul_inv,mul_right_comm, ← div_eq_mul_inv] at f
    rwa [ENNReal.le_div_iff_mul_le (Or.inl (period_pos' w).ne') (Or.inl ENNReal.ofReal_ne_top),
      mul_comm, mul_comm (index w : ℝ≥0∞), ← ENNReal.div_le_iff
        (index_pos' w).ne' (by simp)]
  refine le_trans (add_le_add ?_ ?_) (bill x e)
  · rw [finCharge_add w x hp hp'.nonneg,finCharge_add w x hp hu.nonneg]
    apply add_le_add le_rfl
    unfold finCharge
    refine le_trans ?_ (ENNReal.le_tsum (a := ⟨none,none_mem_points _⟩))
    refine le_trans ?_ (mul_le_mul' fee le_rfl)
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rcases eq_or_ne (weight w v (ofSeam p) z) 0 with e0|pos
    · rw [e0,zero_mul,zero_mul]
    have hz : (z : Point F) ∈ finPts w x (ofSeam p) :=
      ⟨z.prop,(weight_pos ..).mp (pos_iff_ne_zero.mpr pos)⟩
    exact mul_le_mul' le_rfl (iSup₂_le fun y hy => (tail hz hy).trans (le_peak w x hy _))
  refine ENNReal.tsum_le_tsum fun y => ?_
  rcases eq_or_ne (weight w v Q y) 0 with e0|pos
  · rw [e0,zero_mul,zero_mul]
  have hy : (y : Point F) ∈ finPts w x Q := ⟨y.prop,(weight_pos ..).mp (pos_iff_ne_zero.mpr pos)⟩
  refine mul_le_mul' le_rfl (iSup₂_le fun z hz => ?_)
  rcases active_add _ _ hz with h|h
  · exact le_peak w x (active_mono _ _ (le_add_of_nonneg_right hu.nonneg) h) _
  rw [M_comm]
  refine (tail h hy).trans ?_
  rw [M_comm]
  refine le_peak w x (active_mono _ _ (le_add_of_nonneg_left hp) ⟨none_mem_points _,?_⟩) _
  rw [Guard.depth,pin_down,_root_.ite_eq_left e]; exact hs

end Finite

section Arch

variable (w : IPlace F)

lemma tail_volume (t : Tail (.infinite w) k s a p) :
    (∫ x, p.down F ⟨x,k⟩) + (∫ x, p.down F ⟨x,k * w.conjOver ℚ⟩) ≤ s * 2 := by
  classical
  let := Fintype.ofFinite F.G
  have d : (0:ℝ) < F.degree := by exact_mod_cast F.degree_pos
  have m : F.mass (k • Place.infinite w) = 2 / F.degree := by
    rw [Place.smul_infinite]
    have h : (k • w).localDegree = 2 :=
      (IPlace.localDegree_eq_two_iff _).mpr
        (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (NumberField.IsTotallyComplex.isComplex _))
    change ((k • w).localDegree:ℝ) / F.degree = _
    rw [h]; norm_num
  have b := t.bound
  rw [t.reg.atLevel.mu_eq, TimeType.integral_eq_sum (p.integrable_down F),smul_eq_mul,
    ← Nat.card_eq_fintype_card,F.card_G,m,mul_div_assoc',← div_eq_inv_mul,
    div_le_div_iff_of_pos_right d] at b
  rw [← Finset.sum_pair (mul_conj_ne w k).symm (f := fun g => ∫ x, p.down F ⟨x,g⟩)]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ =>
    integral_nonneg fun _ => t.reg.nonneg _) b

lemma arch_tail (hp : 0 ≤ P) (hs : 0 < s) (hr : 0 < r) (lt : r < 1)
    (bill : Bill (.infinite w) k (P + pin (k • Place.infinite w) s) Q c) :
    ∀ᶠ a in atTop, ∀ p, Tail (.infinite w) k (s*r) a p →
      Bill (.infinite w) k (P + ofSeam p) Q c := by
  classical
  obtain ⟨f,sp,b⟩ := bill
  have z : 0 < f 0 := by
    apply sp.left (x := none)
    exact active_mono _ _ (le_add_of_nonneg_left hp)
      ⟨none_mem_points _,by rw [Guard.depth,pin_down,_root_.ite_eq_left rfl]; exact hs⟩
  have d : 0 < f 0 * r := mul_pos z hr
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds (sub_pos.mpr (mul_lt_of_lt_one_right z lt)))] with a ha p t
  have radius {x : F.Time} (hx : p.down F x ≠ 0) : f 0 * r ≤ f (coord k (some x)) := by
    have q := sp.lip.dist_le_mul 0 (coord k (some x))
    have e : |coord k (some x)| = Real.exp (-x.t) := by
      rw [coord]; split <;> simp
    rw [Real.dist_eq,Real.dist_eq, zero_sub,abs_neg,e,abs_le] at q
    norm_num at q
    change Real.exp (-a) < _ at ha
    linarith [Real.exp_le_exp.mpr (neg_le_neg (t.late hx).1)]
  have u := pin_reg (k • Place.infinite w) hs.le
  refine ⟨f,⟨sp.lip,?_,sp.right⟩, le_trans (add_le_add ?_ le_rfl) b⟩
  · intro x hx
    rcases active_add _ _ hx with h|h
    · exact sp.left (active_mono _ _ (le_add_of_nonneg_right u.nonneg) h)
    rcases x with _|x
    · exact z
    exact d.trans_le (radius h.2.ne')
  rw [archCharge_add _ _ sp.lip.continuous hp (Reg.ofSeam t.reg).nonneg,
    archCharge_add _ _ sp.lip.continuous hp u.nonneg]
  apply add_le_add le_rfl
  have m (g) : (∫⁻ x, meter k f (ofSeam p) g x) ≤
      ENNReal.ofReal (∫ x, p.down F ⟨x,g⟩) / ENNReal.ofReal (f 0 * r) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((TimeType.integrable_iff_finite.mp (p.integrable_down F)) g) (.of_forall fun _ => t.reg.nonneg _),
      div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr d).ne')]
    refine lintegral_mono fun x => ?_
    rw [meter, seam_ofSeam, ← div_eq_mul_inv]
    by_cases n : p.down F ⟨x,g⟩ = 0
    · simp [n]
    exact ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal
      ((radius n).trans (le_abs_self _)))
  rw [archCharge,archCharge,x_ofSeam,Pole.down_zero,ENNReal.ofReal_zero,ENNReal.zero_div,zero_add,
    pin_down,_root_.ite_eq_left rfl,abs_of_pos z]
  refine le_trans (ENNReal.div_le_div_right (add_le_add (m _) (m _)) _) (le_trans ?_ le_self_add)
  have nn (g) : 0 ≤ ∫ x, p.down F ⟨x,g⟩ := integral_nonneg fun _ => t.reg.nonneg _
  rw [← ENNReal.add_div,← ENNReal.ofReal_add (nn _) (nn _)]
  refine le_trans (ENNReal.div_le_div_right
    (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (tail_volume w t)) _) _) ?_
  rw [← ENNReal.ofReal_div_of_pos d, ← ENNReal.ofReal_div_of_pos z,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by field_simp; exact le_rfl)

end Arch

open H Realm

universe u
variable {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]
variable {t g w : ℝ}

lemma pin_zero (v : Place F) : pin v 0 = 0 := by simp [pin]

/-- A common pulse for a finite list of durations, with replacement
on arbitrary seam priors and the needed tail bounds. -/
lemma pulse (v : Place F) (k : F.G) (S : Set ℝ) (fin : S.Finite)
    (ht : 0 ≤ t) (hg : 0 < g) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∀ᶠ a in atTop, ∃ p, ∀ s ∈ S, 0 ≤ s →
      Tail v k (s*r) a (s • p) ∧ Replaces T (k • v) s (t • coin A F v) (s • p) g := by
  let B := palette (k • v) v
  let Near s b a ε := ∀ R : Pack F, R.Harmonic (toll v) 1 B (s*b) a ε →
    Replaces T (k • v) s (t • coin A F v) R.p g
  have lift : ∀ᶠ b in 𝓝[<] (1:ℝ), ∀ s ∈ S, 0 < s → ∀ᶠ a in atTop,
      ∀ᶠ ε in 𝓝[>] 0, Near s b a ε :=
    fin.eventually_all.mpr fun s _ => eventually_all.mpr fun hs =>
      replaces T (trueLight T) rfl hs ht hg
  obtain ⟨b,⟨pos,lt⟩,near⟩ := ((show ∀ᶠ b in 𝓝[<] (1:ℝ), 0 < b ∧ b < 1 from
    Ioo_mem_nhdsLT one_pos).and lift).exists
  obtain ⟨r,br,lt⟩ := exists_between lt
  refine ⟨r,pos.trans br,lt, ?_⟩
  filter_upwards [fin.eventually_all.mpr (fun s hs => eventually_all.mpr (near s hs))] with a ok
  have ev : ∀ᶠ ε in 𝓝[>] 0, ∀ s ∈ S, 0 < s → Near s b a ε ∧ s*b + ε ≤ s*r := by
    refine fin.eventually_all.mpr fun s hs => eventually_all.mpr fun n => ?_
    filter_upwards [ok s hs n, eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (sub_pos.mpr (mul_lt_mul_of_pos_left br n)))] with ε h e
    exact ⟨h, (le_sub_iff_add_le').mp e⟩
  obtain ⟨ε,e,good⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and ev).exists
  let W := {w : FPlace F | v = .finite w}
  have ws : W.Subsingleton :=
    fun _ hx _ hy => Place.finite.inj (hx.symm.trans hy)
  obtain ⟨p,hp⟩ := (toll_rate v).exists_pulse B a e _ (fin.image (· * b)) W ws.finite
  refine ⟨b • p, fun s hs nn => ?_⟩
  rcases nn.eq_or_lt with eq|n
  · rw [← eq,zero_smul,zero_mul]
    refine ⟨⟨.zero,by simp,by simp,by simp⟩,by simp,?_⟩
    intro d w _ _
    rw [pin_zero,add_zero,add_zero]
    exact ⟨(GLE.of_le le_rfl).weaken hg.le,(GLE.of_le le_rfl).weaken hg.le⟩
  obtain ⟨R,h,e,tax⟩ := hp _ ⟨s,hs,rfl⟩ (mul_pos n pos)
  rw [smul_smul,← e]
  obtain ⟨replace,lt⟩ := good s hs n
  refine ⟨⟨R.reg,fun _ => h.support, h.upper.trans ?_, fun w hw x =>
    (tax w hw x).trans (ENNReal.ofReal_le_ofReal lt)⟩,replace R h⟩
  unfold B
  rw [palette_volume (g := k) rfl]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left br.le n.le) (F.mass_pos _).le

variable {T}

/-- Replace whatever pin duration occurs. -/
def redo (u : Place F) (p : Profile) (P : Rx) :=
  ofSeam (P.seam + P.x.down F u • p)

lemma redo_add (u : Place F) (p) (P Q) : redo u p (P+Q) = redo u p P + redo u p Q := by
  unfold redo
  rw [seam_add,x_add,Pole.down_add,add_smul,add_add_add_comm,ofSeam_add]

lemma redo_eq (hp : P.Reg F) (cp : Chart v u P) (e : P.x.down F u = 0) (p) :
    redo u p P = P := by
  rw [redo,e,zero_smul,add_zero]
  conv_rhs => rw [pin_repr hp cp,e,pin_zero,add_zero]

abbrev Runs (v : Place F) (k : F.G) (r a : ℝ) (p : Profile) (P : Rx) :=
  Tail v k (P.x.down F (k • v)*r) a (P.x.down F (k • v) • p)

lemma Runs.reg' (h : Runs v k r a p P) (hp : P.Reg F) : (redo (k • v) p P).Reg F :=
  Reg.ofSeam (hp.reg.add h.reg)

lemma Runs.chart (h : Runs v k r a p P) (cp : Chart v (k • v) P) :
    Chart v (k • v) (redo (k • v) p P) := by
  constructor
  · intro x n
    by_cases e : P.seam.down F x = 0
    · rw [redo,seam_ofSeam,Profile.down_add,e,zero_add] at n
      exact (h.late n).2
    exact cp.seam e
  simp [redo]

lemma early (hq : Q.Reg F) :
    ∀ᶠ a in atTop, ∀ y : F.Time, Q.seam.down F y ≠ 0 → y.t < a := by
  obtain ⟨d,le⟩ := (hq.reg.compact.hasCompactSupport_down F).bddAbove_image
    TimeType.continuous_t.continuousOn
  filter_upwards [eventually_gt_atTop d] with a ha y n
  exact (le ⟨y,subset_tsupport _ n,rfl⟩).trans_lt ha

lemma Runs.apart (h : Runs v k r a p P) (hp : P.Reg F) (hq : Q.Reg F)
    (apart : P ⊓ Q = 0) (early : ∀ y : F.Time, Q.seam.down F y ≠ 0 → y.t < a) :
    redo (k • v) p P ⊓ Q = 0 := by
  apply apart_down (h.reg' hp) hq _ (by simp [redo])
  intro x hx n
  have z : min (P.seam.down F x) (Q.seam.down F x) = 0 := by
    rw [← Profile.down_inf,← seam_inf,apart]; rfl
  have e : P.seam.down F x = 0 := by grind
  rw [redo,seam_ofSeam,Profile.down_add,e,zero_add] at hx
  exact (early x n).not_ge (h.late hx).1

lemma Bill.run (bill : Bill v k P Q c) (hp : P.Reg F)
    (cp : Chart v (k • v) P) (hq : Q.Reg F) (n : Q.x = 0) (hr : 0 < r) (lt : r < 1) :
    ∀ᶠ a in atTop, ∀ p, Runs v k r a p P → Bill v k (redo (k • v) p P) Q c := by
  rcases (Pole.down_nonneg hp.x (k • v)).eq_or_lt with e|s
  · exact .of_forall fun _ p _ => by rw [redo_eq hp cp e.symm]; exact bill
  rw [pin_repr hp cp] at bill
  simp only [redo,ofSeam_add]
  have pos := (Reg.ofSeam hp.reg).nonneg
  cases v with
  | finite w =>
    exact (early hq).mono fun _ f _ h =>
      finite_tail w pos n f s (mul_lt_of_lt_one_right s lt).le h bill
  | infinite w =>
    exact (arch_tail w pos s hr lt bill).mono fun _ f _ h => f _ h

variable {D : Rx}

lemma Plain.redo_paid (h : Plain T v k s)
    (sq : Square F w D P Q)
    (cd : Chart v (k • v) D) (cp : Chart v (k • v) P) (cq : Chart v (k • v) Q)
    (e : Q.x.down F (k • v) = 0) (bill : Bill v k P Q (ENNReal.ofReal s)) :
    Paid T v w D P Q s := by
  refine paid_of_near sq fun t ht g hg => ?_
  let u := k • v
  let S : Set Rx := {P,D,D+P,D+Q,D+P+Q}
  have fin : S.Finite := by simp [S]
  have n : Q.x = 0 := by rw [← redo_eq sq.right cq e 0]; rfl
  obtain ⟨r,hr,lt,ev⟩ := pulse T v k _ (fin.image (fun R => R.x.down F u)) ht hg
  obtain ⟨a,⟨f,b⟩,p,lift⟩ :=
    (((early sq.right).and (bill.run sq.left cp sq.right n hr lt)).and ev).exists
  have lp {R} (m : R ∈ S) (reg : Reg F R) := lift _ ⟨R,m,rfl⟩ (Pole.down_nonneg reg.x _)
  have near {R} (m : R ∈ S) (reg : Reg F R) (c : Chart v u R) (wide : R.mu < w) :
      NearRed T w (t • coin A F v) R (redo u p R) g := by
    nth_rw 1 [pin_repr reg c]
    exact (lp m reg).2.2 reg.reg (by rwa [← pin_repr reg c])
  refine ⟨redo u p D,redo u p P,redo u p Q,
    near (by simp [S]) sq.prior cd sq.wide_prior,?_,?_,?_⟩
  · rw [← redo_add]
    exact near (by simp [S]) (sq.prior.add sq.left) (cd.add cp) sq.wide_left
  · rw [← redo_add]
    exact near (by simp [S]) (sq.prior.add sq.right) (cd.add cq) sq.symm.wide_left
  have cost {R} (m : R ∈ S) (reg : Reg F R) (c : Chart v u R) :
      (redo u p R).mu ≤ R.mu := by
    conv_rhs => rw [pin_repr reg c,mu_add,pin_mu,mu_ofSeam]
    rw [redo,mu_ofSeam,Profile.mu_add]
    exact add_le_add le_rfl (lp m reg).2.1
  have wide : (redo u p D + redo u p P + redo u p Q).mu < w := by
    rw [← redo_add,← redo_add]
    exact (cost (by simp [S]) ((sq.prior.add sq.left).add sq.right)
      ((cd.add cp).add cq)).trans_lt sq.wide
  rw [redo_eq sq.right cq e] at wide ⊢
  have d : Runs v k r a p D := (lp (by simp [S]) sq.prior).1
  have l : Runs v k r a p P := (lp (by simp [S]) sq.left).1
  exact h ⟨d.reg' sq.prior,l.reg' sq.left,sq.right,
    l.apart sq.left sq.right sq.apart f,wide⟩ rfl rfl n (l.chart cp) cq (b p l)

lemma one_plain (h : ∀ k, Plain T v k s) : One T v s := by
  intro k w D P Q sq d p q a c b
  by_cases e : Q.x.down F (k • v) = 0
  · exact Plain.redo_paid (h k) sq d p q e (bill sq.left sq.right p q a c b)
  have e' : P.x.down F (k • v) = 0 := by
    have z : min (P.x.down F (k • v)) (Q.x.down F (k • v)) = 0 := by
      rw [← Pole.down_inf,← x_inf,sq.apart,x_zero,Pole.down_zero]
    rcases min_choice (P.x.down F (k • v)) (Q.x.down F (k • v)) with g|g
    · exact g.symm.trans z
    · exact (e (g.symm.trans z)).elim
  exact (Plain.redo_paid (h k) sq.symm d q p e' (bill sq.right sq.left q p c a b.symm)).symm

end Sash

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
