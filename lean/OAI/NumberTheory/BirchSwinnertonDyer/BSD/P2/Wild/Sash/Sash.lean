module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sash.Bars
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sash.Tail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Chop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV

/-!
# Archimedean panel charges; the budget theorem
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

namespace Sash

open H Tape Rx Guard Displacement
open Filter Topology _root_.MeasureTheory MeasureTheory Real Set
open scoped ENNReal Pointwise Classical

variable {F : Level} {w : IPlace F} {k : F.G} {f : ℝ → ℝ} {q η : ℝ}
variable {a b I J : Strip F}

/-! The sharp two-box rate -/

def val (a : Strip F) (g : F.G) (t : ℝ) := coord g (some ⟨t,a.g⟩)

/-- Effective density for displacements between the two slabs.
May overestimate (if gamma sees no such displacement). -/
private def density (a b : Strip F) : ℝ → ℝ :=
  if a.g = b.g then idDensity else conjDensity

private lemma density_nonneg (a b : Strip F) (t) : 0 ≤ density a b t := by
  unfold density
  split
  · exact idDensity_nonneg t
  · exact (conjDensity_pos t).le

private def sliceD (a b : Strip F) (g : F.G) : Set ℝ :=
  {t | (⟨t,g⟩ : F.Time) ∈ a.set⁻¹ * b.set}

variable {g : F.G} {r : ℝ}

private lemma mem_sliceD {u} (h : u ∈ sliceD a b g) :
    b.g = a.g * g ∧ ∃ t ∈ Icc a.a a.b, ∃ s ∈ Icc b.a b.b, u = s - t := by
  obtain ⟨z,hz,y,hy,e⟩ := h
  let x := z⁻¹
  have hx : x ∈ a.set := hz
  rw [show z = x⁻¹ from (inv_inv _).symm] at e
  constructor
  · rw [← hx.2, ← hy.2]
    exact (inv_mul_eq_iff_eq_mul.mp (congrArg TimeType.g e))
  · exact ⟨_,hx.1,_,hy.1,by simpa [sub_eq_add_neg,add_comm] using congrArg TimeType.t e.symm⟩

private lemma sliceD_empty (h : b.g ≠ a.g * g) : sliceD a b g = ∅ :=
  eq_empty_iff_forall_notMem.mpr (fun _ hu => h (mem_sliceD hu).1)

private lemma gamma_sliceD (w : IPlace F) (a b : Strip F) :
    ∃ g, gamma F (.infinite w) (a.set⁻¹ * b.set) =
      ∫⁻ u in sliceD a b g, ENNReal.ofReal (density a b u) := by
  rw [gamma_infinite_apply]
  change ∃ g, (∫⁻ u in sliceD a b 1, _) + (∫⁻ u in sliceD a b (w.conjOver ℚ), _) = _
  by_cases e : a.g = b.g
  · use 1
    rw [sliceD_empty (e.symm.trans_ne (mul_conj_ne w _).symm)]
    simp [density,e]
  · use w.conjOver ℚ
    rw [sliceD_empty (by simpa using Ne.symm e : b.g ≠ a.g * 1)]
    simp [density,e]

private lemma gamma_upper (w : IPlace F) (hr : 0 ≤ r)
    (h : ∀ t ∈ Icc a.a a.b, ∀ s ∈ Icc b.a b.b, density a b (s-t) ≤ r) :
    (gamma F (.infinite w)).real (a.set⁻¹ * b.set) ≤ r * (a.len+b.len) := by
  obtain ⟨g,e⟩ := gamma_sliceD w a b
  rw [Measure.real,e]
  apply ENNReal.toReal_le_of_le_ofReal
  · exact mul_nonneg hr (add_nonneg a.len_nonneg b.len_nonneg)
  refine le_trans (setLIntegral_mono (g := fun _ => ENNReal.ofReal r) measurable_const ?_) ?_
  · rintro u hu
    obtain ⟨-,t,ht,s,hs,rfl⟩ := mem_sliceD hu
    exact ENNReal.ofReal_le_ofReal (h t ht s hs)
  · rw [setLIntegral_const,ENNReal.ofReal_mul hr]
    gcongr
    rw [show a.len+b.len = b.b-a.a-(b.a-a.b) by unfold Strip.len; ring,
      ← Real.volume_Icc]
    refine measure_mono (fun u hu => ?_)
    obtain ⟨-,t,ht,s,hs,rfl⟩ := mem_sliceD hu
    exact ⟨sub_le_sub hs.1 ht.2,sub_le_sub hs.2 ht.1⟩

lemma abs_val (a : Strip F) (g) (t) : |val a g t| = exp (-t) :=
  abs_coord_some _ _

private lemma density_gain (a b : Strip F) (g) (t s) :
    density a b (s-t) * |val a g t - val b g s| ≤ exp (-t)/2 := by
  have e : exp (-s) = exp (-t) * exp (-(s-t)) := by rw [← exp_add]; congr 1; ring
  unfold density
  split
  · rename_i h
    have : |val a g t - val b g s| = |exp (-t) - exp (-s)| := by
      simp only [val,coord,h]
      split
      · rfl
      · rw [← abs_neg (-_ - _)]; congr 1; ring
    rw [this,e,← mul_one_sub,abs_mul,abs_of_pos (exp_pos _),idDensity]
    by_cases hz : 1 - exp (-(s-t)) = 0
    · rw [hz,abs_zero,mul_zero,mul_zero,mul_zero]
      positivity
    · apply le_of_eq
      field_simp
  · refine (mul_le_mul_of_nonneg_left (abs_sub ..) (conjDensity_pos (s-t)).le).trans ?_
    rw [abs_val,abs_val,e,← mul_one_add,conjDensity]
    apply le_of_eq
    field_simp

structure Fine (a : Strip F) (g : F.G) (f : ℝ → ℝ) (q η : ℝ) : Prop where
  pos : 0 < a.len
  exp_le : exp a.len ≤ q
  gap_le (t) : t ∈ Icc a.a a.b → a.len ≤ η * f (val a g t)

lemma Fine.bound (w : IPlace F) (hη : 0 < η) (hf : LipschitzWith 1 f)
    (ha : Fine a g f q η) (hb : Fine b g (-f) q η) :
    ratio (.infinite w) a b ≤ q*η/2 := by
  have hW := add_pos ha.pos hb.pos
  let r := (η * (exp (-a.a)/2)) / (a.len+b.len)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' (t) (ht : t ∈ Icc a.a a.b) (s) (hs : s ∈ Icc b.a b.b) :
      density a b (s-t) ≤ r := by
    unfold r
    rw [le_div_iff₀ hW]
    have h' := add_le_add (ha.gap_le t ht) (hb.gap_le s hs)
    rw [← mul_add,Pi.neg_apply,← sub_eq_add_neg] at h'
    have k := hf.dist_le_mul (val a g t) (val b g s)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at k
    replace h' := h'.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans k) hη.le)
    refine (mul_le_mul_of_nonneg_left h' (density_nonneg ..)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hη.le
    exact (density_gain ..).trans (by gcongr; exact ht.1)
  refine (mul_le_mul_of_nonneg_left (gamma_upper w hr hr') (exp_pos _).le).trans ?_
  unfold r
  rw [div_mul_cancel₀ _ hW.ne',show exp a.b * (η * (exp (-a.a)/2)) =
    exp a.len * η/2 by unfold Strip.len; rw [sub_eq_add_neg,exp_add]; ring]
  gcongr
  exact ha.exp_le

/-! Paying a pair of panels -/

private lemma part (I : Strip F) {h} (hh : 0 ≤ h) {φ : ℝ → ℝ} (d : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (s : ∀ t, φ t ∈ Icc 0 1) :
    ∃ p : Profile, Cap F p h ∧ ∀ x, p.down F x = if x ∈ I.core then h * φ x.t else 0 := by
  let c := Seam.plateau (I.a - 1) I.a I.b (I.b + 1)
  obtain ⟨L,hL⟩ := show c.Compact from Seam.plateau_compact ..
  let r (z : TimeAxis) := c z * φ z.t
  have lev : Function.FactorsThrough r F.resTime :=
    fun _ _ e => congrArg₂ (·*·) (Seam.plateau_atLevel _ _ _ _ F e)
      (congrArg φ (congrArg (TimeType.t (G := F.G)) e))
  let p := Seam.ofCompact r ⟨F,lev⟩ (fun g => (c.smooth.contDiff g).mul d)
    ⟨L,fun z h => hL z (left_ne_zero_of_mul h)⟩
  have nn : 0 ≤ p := fun z => mul_nonneg (Seam.plateau_nonneg _ _ _ _ z) (s _).1
  have hp : p.toProfile.Regular F :=
    ⟨⟨⟨nn, Seam.compact_ofCompact ..⟩, p.smooth.continuous.lowerSemicontinuous⟩, p.smooth.bv, lev⟩
  have eq x : (h • (I.slat ⊓ p.toProfile)).down F x =
      if x ∈ I.core then h * φ x.t else 0 := by
    rw [Profile.down_smul,Profile.down_inf,I.slat_down]
    split_ifs with hx
    · have t : p.toProfile.down F x = φ x.t := by
        change c (F.liftTime x) * φ x.t = _
        rw [show c (F.liftTime x) = 1 from
          Seam.plateau_one (by linarith) (by linarith) (I.core_sub hx).1, one_mul]
      rw [t, min_eq_right (s _).2]
    · rw [min_eq_left (show 0 ≤ p.toProfile.down F x from nn _), mul_zero]
  refine ⟨_, ⟨(I.regular.inf hp).smul hh, fun x => ?_⟩, eq⟩
  rw [eq]
  split
  · exact mul_le_of_le_one_right hh (s _).2
  exact hh

namespace Bars

variable {G : Fence} (L R : Bars (.infinite w) k G)

def fee (f : ℝ → ℝ) (I) := archCharge w k f (L.bar I)

lemma seen (i : I ∈ L.S) (t : ℝ) : (⟨t,I.g⟩ : F.Time) ∈ Guard.chart w k :=
  chart_mem.mpr (L.loc i)

lemma cval (I : Strip F) (k) : Continuous (val I k) := by
  unfold val
  simp only [coord]
  split <;> fun_prop

lemma value (i : I ∈ L.S) (cf : Continuous f)
    (pos : ∀ t ∈ Icc I.a I.b, 0 < f (val I k t)) (fin : L.fee f I ≠ ⊤) :
    L.h I * (∫ t in I.a..I.b, (f (val I k t))⁻¹) / 2 ≤ (L.fee f I).toReal := by
  have c : Continuous (val I k) := cval ..
  have h := (L.pos i).le
  rw [← ENNReal.ofReal_le_iff_le_toReal fin, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
    ENNReal.ofReal_ofNat]
  refine le_trans (ENNReal.div_le_div_right
    (show _ ≤ ∫⁻ t, meter k f (L.bar I) I.g t from ?_) _) (le_trans ?_ le_add_self)
  · rw [intervalIntegral.integral_of_le I.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
    · refine le_trans (setLIntegral_mono (measurable_meter k cf _) fun t ht => ?_)
        (setLIntegral_le_lintegral _ _)
      rw [meter,bar,Strip.panel_down,_root_.ite_eq_left (show (⟨t,I.g⟩ : F.Time) ∈ I.core from ⟨ht,rfl⟩)]
      have p := pos t (Ioo_subset_Icc_self ht)
      unfold val at *
      rw [abs_of_pos p, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos p]
    · exact (((cf.comp c).continuousOn.inv₀ (fun t ht => (pos t ht).ne')).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg h (inv_nonneg.mpr (pos t (Ioo_subset_Icc_self ht)).le)
  · apply ENNReal.div_le_div_right
    rcases show I.g = k ∨ I.g = k * w.conjOver ℚ from L.seen i 0 with e|e <;> rw [e]
    · exact le_self_add
    exact le_add_self

def wage (I : Strip F) (q η : ℝ) := L.h I * (q*η/2)

lemma chop (i : I ∈ L.S) (cf : Continuous f)
    (pos : ∀ t ∈ Icc I.a I.b, 0 < f (val I k t))
    (fin : L.fee f I ≠ ⊤) (hq : 1 < q) :
    ∀ᶠ η in 𝓝[>] 0, ∃ (n : ℕ) (p : Fin n → Profile),
      (∑ j, ofSeam (p j)) = L.bar I ∧
      (∑ _j : Fin n, L.wage I q η) ≤ q^2 * (L.fee f I).toReal ∧
      (∀ j, Cap F (p j) (L.h I)) ∧
      (∀ j, ∃ X : Strip F, On (p j) X.set ∧ X.set ⊆ I.set ∧ Fine X k f q η) := by
  refine (smooth_chop (L.slit i).lt ((cf.comp (cval I k)).continuousOn) pos hq (log_pos hq)).mono ?_
  rintro η ⟨n,l,r,φ,num,mesh,d,s,supp,one⟩
  have h := (L.pos i).le
  have q' := one_pos.trans hq
  choose p cap eq using fun j => part I h (d j) (s j)
  refine ⟨n,p,rx_ext (reg_sum fun j _ => .ofSeam (cap j).reg) (L.ok i) ?_ ?_, ?_, cap, ?_⟩
  · intro x
    simp only [Rx.seam_sum, Profile.down_sum, seam_ofSeam, eq, bar, Strip.panel_down]
    split_ifs with hx
    · rw [← Finset.mul_sum,one x.t (I.core_sub hx).1,mul_one]
    · simp
  · simp [bar,Strip.panel]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (L.value i cf pos fin) (sq_nonneg _))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, wage]
    simp only [Function.comp_apply] at num
    linarith only [mul_le_mul_of_nonneg_left num (mul_nonneg h q'.le)]
  · intro j
    obtain ⟨a,b,c,e,u⟩ := mesh j
    refine ⟨⟨l j,r j,I.g,b.le⟩,?_,(Strip.set_subset_iff ..).mpr ⟨a,c,rfl⟩,
      sub_pos.mpr b,(exp_le_exp.mpr e.le).trans_eq (exp_log q'),u⟩
    intro x hx
    rw [eq] at hx
    split_ifs at hx with h
    · exact ⟨supp _ _ (I.core_sub h).1 (right_ne_zero_of_mul hx), h.2⟩
    exact (hx rfl).elim

lemma warm (i : I ∈ L.S) (h : Splits w k L.top R.top f) (t) (ht : t ∈ Icc I.a I.b) :
    0 < f (val I k t) :=
  h.left ⟨some_mem_points.mpr (L.seen i t), L.lit i ⟨ht,rfl⟩⟩

lemma wages (i : I ∈ L.S) {p} (c : Cap F p (L.h I)) (hq : 1 < q) (hη : 0 < η) :
    Side F (ofSeam p) (L.wage I q η) :=
  ⟨.ofSeam c.reg,rfl, mul_nonneg (L.pos i).le (half_pos (mul_pos (one_pos.trans hq) hη)).le⟩

lemma fees (cf : Continuous f) :
    ∑ I ∈ L.S, L.fee f I ≤ archCharge w k f L.top := by
  refine le_trans ?_ (archCharge_mono w k (show ∑ I ∈ L.S, L.bar I ≤ L.top from L.le))
  suffices ∀ s ⊆ L.S, ∑ I ∈ s, L.fee f I ≤ archCharge w k f (∑ I ∈ s, L.bar I) from
    this _ le_rfl
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih =>
    intro hs
    obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp hs
    rw [Finset.sum_insert n,Finset.sum_insert n,
      archCharge_add w k cf (L.ok hi).nonneg
        (Finset.sum_nonneg fun _ j => (L.ok (hs j)).nonneg)]
    exact add_le_add le_rfl (ih hs)

end Bars

universe u
variable {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]
variable {G : Fence}

lemma panel_pair (L R : Bars (.infinite w) k G)
    (i : I ∈ L.S) (j : J ∈ R.S) (disj : Disjoint I.set J.set)
    (h : Splits w k L.top R.top f)
    (fin : L.fee f I ≠ ⊤) (fin' : R.fee (-f) J ≠ ⊤) :
    Pays T (.infinite w) (L.bar I) (L.fee f I).toReal (R.bar J) (R.fee (-f) J).toReal := by
  intro a b ha hb W D sq no
  apply Paid.closed T (by positivity)
  intro t ht
  let cost (q : ℝ) := a * (q^2 * (L.fee f I).toReal) + b * (q^2 * (R.fee (-f) J).toReal)
  obtain ⟨q,hq,low⟩ := ((show ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q from self_mem_nhdsWithin).and
    (((show Continuous cost by unfold cost; fun_prop).continuousWithinAt).eventually
      (ge_mem_nhds (show cost 1 < t by simpa [cost] using ht)))).exists
  obtain ⟨η,hη,⟨n,p,sum,le,c,thin⟩,m,p',sum',le',c',thin'⟩ := (eventually_pos.and
    ((L.chop i h.lip.continuous (L.warm R i h) fin hq).and
      (R.chop j h.symm.lip.continuous (R.warm L j h.symm) fin' hq))).exists
  rw [← sum, ← sum'] at sq ⊢
  refine ((grid (fun j _ => L.wages i (c j) hq hη)
    (fun k _ => R.wages j (c' k) hq hη) ?_) ha hb sq no).more
    ((add_le_add (mul_le_mul_of_nonneg_left le ha) (mul_le_mul_of_nonneg_left le' hb)).trans low)
  intro x _ y _
  obtain ⟨X,hX,u,Fx⟩ := thin x
  obtain ⟨Y,hY,v,Fy⟩ := thin' y
  have bound := Fx.bound w hη h.lip Fy
  exact box_pays T (c x) (c' y) hX hY (disj.mono u v)
    (mul_le_mul_of_nonneg_left bound (L.pos i).le)
    (mul_le_mul_of_nonneg_left bound (R.pos j).le)

variable {s : ℝ}

lemma arch_bars (hs : 0 ≤ s) : OnBars T (.infinite w) k G s := by
  rintro L R sep ⟨f,h,le⟩ W D sq no
  rw [← archCharge_neg (P := R.top)] at le
  exact L.fee_grid R (fun _ i => i) (fun _ i => i) sq no hs
    ((add_le_add (L.fees h.lip.continuous) (R.fees h.symm.lip.continuous)).trans le)
    fun I i J j => panel_pair T L R i j (L.disjoint R sep i j) h

variable {v : Place F}

lemma one (hs : 0 ≤ s) : One T v s := by
  refine one_plain (fun k => ?_)
  cases v with
  | finite u => exact plain_finite T hs
  | infinite w => exact plain_bars one_pos (.of_forall fun _ => arch_bars T hs)

theorem budget {W : ℝ} {D P Q : Rx} (sq : Square F W D P Q)
    (b : Budget v P Q (ENNReal.ofReal s)) :
    (A.shiftAt F v).localGap ((A.shiftAt F v s).onSub (T.lat W D))
      (T.sumKernel W D P Q) = 0 := by
  rcases le_total 0 s with hs|hs
  · exact (paid_iff sq).mp ((one T hs).paid sq b)
  rw [(A.shiftAt F v).of_nonpos hs, ← (A.shiftAt F v).map_zero]
  rw [ENNReal.ofReal_of_nonpos hs,← ENNReal.ofReal_zero] at b
  exact (paid_iff sq).mp ((one T le_rfl).paid sq b)

end Sash

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
