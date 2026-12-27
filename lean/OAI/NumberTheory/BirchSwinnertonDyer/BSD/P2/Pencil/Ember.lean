module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Inversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Outside
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Swing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-!
## Eisenstein fibers

Studying auxiliary sections via a disk's power series.
Enough control on the initial coefficients gives transitivity, by
a distance computation and the norm of the local parameter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Real Filter

structure Fuel (v : AbsPlace) (F : Level) where
  r : ℝ
  pos : 0 < r
  fuel : Qbar
  mem : fuel ∈ F.toIntermediateField
  abs : v.abs fuel = exp (-r)
  step {z} : z ∈ F.toIntermediateField → v.abs z < 1 → v.abs z ≤ exp (-r)

variable {P : Pencil} {x : P.Point} {v : AbsPlace} {F : Level}

lemma fuel_exists (hv : ¬v.IsArch) (F : Level) : Nonempty (Fuel v F) := by
  obtain ⟨w,hw⟩ := AbsPlace.finite_of_not_isArch hv F
  let V := w.toPrime.valuation F
  have norm (a : F) : ‖algebraMap F w.Completion a‖ = v.abs a := by
    simpa [hw] using! v.abs_res a
  have small (a : F) : V a < 1 ↔ v.abs a < 1 := by
    rw [← norm, ← LocalFld.val_lt_one,w.val_algebraMap]
  obtain ⟨b,hb⟩ := w.toPrime.valuation_surjective F (WithZero.exp (-1))
  have ne : (b : Qbar) ≠ 0 := by
    intro e; rw [show b = 0 from Subtype.ext e,map_zero] at hb
    exact WithZero.coe_ne_zero hb.symm
  have lt : v.abs b < 1 := (small _).mp (by rw [show V b = _ from hb]; decide)
  have pos := v.abs.pos ne
  refine ⟨⟨-log (v.abs b), neg_pos.mpr (log_neg pos lt), b,b.property,by simp [exp_log pos],?_⟩⟩
  intro z hz hz1
  let a : F := ⟨z,hz⟩
  change v.abs a ≤ _
  rw [neg_neg,exp_log pos, ← norm, ← norm, ← LocalFld.val_le_val, w.val_algebraMap,
    w.val_algebraMap,hb]
  have := (small a).mpr hz1
  change V a ≤ _
  generalize V a = u at *
  induction u with
  | zero => simp
  | coe j =>
    have h : j.toAdd < 0 := WithZero.coe_lt_coe.mp this
    have le : j.toAdd ≤ -1 := by omega
    exact WithZero.coe_le_coe.mpr le

variable (f : Fuel v F)

lemma Fuel.small : exp (-f.r) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr f.pos)

open PowerSeries

structure Spark (d : P.Disk v x) (k : ℕ) (s : P.USec) : Prop where
  prim : P.Primitive v k s
  center : v.abs (coeff 0 (d.expansion k s)) = exp (-f.r)
  short (i) : i < k*P.deg → v.abs (coeff i (d.expansion k s)) ≤ exp (-f.r)

namespace Spark
variable {f} {d : P.Disk v x} {k : ℕ} {s t : P.USec} {l : ℝ}

lemma radius (h : Spark f d k s) (g : P.Sound v) (hl : 0 < l)
    (w : l * (k*P.deg : ℕ) = f.r) {y} (hy : y ∈ s.zeros.support) :
    P.chord v x y = exp (-l) := by
  have lo : f.r ≤ P.gauss v s x l := by
    refine ((g.value d h.prim.pure hl.le).mpr ?_) h.prim.ne
    intro i
    rcases lt_or_ge i (k*P.deg) with lt|le
    · refine (h.short _ lt).trans (exp_le_exp.mpr ?_)
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hl.le]
    · refine (d.integral h.prim.pure h.prim.wholeAt _).trans (one_le_exp ?_)
      rw [← w,mul_comm l]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hl.le)
  apply le_antisymm
  · by_contra! hi
    apply not_lt_of_ge lo
    rw [← w,mul_comm, ← h.prim.pure.zeros_sum h.prim.ne,
      gauss,h.prim.root_eq,zero_add]
    simp only [Finsupp.sum,Nat.cast_sum,Finset.sum_mul]
    refine Finset.sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      ⟨y,hy,mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)))⟩
    · rw [cap]; split; exact le_rfl; exact min_le_left _ _
    · rw [cap]
      rw [chord] at hi; split at hi
      · exact (not_lt_of_ge (exp_nonneg _) hi).elim
      rw [_root_.ite_eq_right ‹_›]
      exact (min_le_right ..).trans_lt (neg_lt_neg_iff.mp (exp_lt_exp.mp hi))
  · by_contra! tiny
    have pos : 0 < Sound.count v x l s.zeros :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y,hy,by
        simp only [_root_.ite_eq_left tiny]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)⟩
    have lt := (g.best d hl.le h.prim.pure h.prim.ne).strict 0 pos
    rw [h.center,Nat.cast_zero,zero_mul,zero_sub,exp_lt_exp,neg_lt_neg_iff] at lt
    exact not_lt_of_ge lo lt

private lemma ratio_loc (d : P.Disk v x) {y} (near : P.chord v x y < 1) :
    P.uVal y d.T / (P.uVal y d.E)^P.very = d.loc y := by
  have n := d.val_E y near
  rw [nVal_eq,pow_one,inv_mul_eq_one₀ (P.normalizer_ne v y)] at n
  rw [Disk.loc,nVal_eq,n,div_eq_inv_mul]

variable (h : Spark f d k s) (g : P.Sound v)
include h g

lemma orbit (hk : 0 < k) (level : P.AtLevel F)
    (t : d.T.AtLevel F) (e : d.E.AtLevel F) (hs : s.AtLevel F)
    {z} (hz : z ∈ s.zeros.support) :
    P.Simple k s ∧ ∀ y ∈ s.zeros.support, ∃ σ : GQ, F.res σ = 1 ∧ P.Moves σ z y := by
  classical
  let D := k*P.deg
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk P.deg_pos)
  let l := f.r / D
  have lp : 0 < l := div_pos f.pos dp
  have w : l * D = f.r := div_mul_cancel₀ _ dp.ne'
  let orb := s.zeros.support.filter (fun y => ∃ σ : GQ, F.res σ = 1 ∧ P.Moves σ z y)
  have sub : orb ⊆ s.zeros.support := Finset.filter_subset ..
  have pos : 0 < orb.card := Finset.card_pos.mpr
    ⟨z,Finset.mem_filter.mpr ⟨hz,1,map_one _,.refl z⟩⟩
  let a y := P.uVal y d.T / (P.uVal y d.E)^P.very
  let n := ∏ y ∈ orb, a y

  have mem : n ∈ F.toIntermediateField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F.toIntermediateField,
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have one : F.res σ = 1 := by
      refine AlgEquiv.ext (fun b => Subtype.ext ?_)
      rw [F.coe_res]
      exact hσ b
    have st : orb.image (P.swing σ) = orb := by
      apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_of_injective _
        (g.full.swing_inj level one)).ge
      intro y hy₀
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hy₀
      obtain ⟨sy,τ,ht,my⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨?_,σ*τ, by rw [map_mul,one,ht,one_mul],
        my.trans (g.full.moves level one y)⟩
      rw [At.mem_zeros_iff h.prim.pure h.prim.ne] at sy ⊢
      rw [(g.full.moves level one y).val one hs, sy,map_zero]
    dsimp only [n]
    calc
      _ = ∏ y ∈ orb.image (P.swing σ), a y := by
        rw [Finset.prod_image (g.full.swing_inj level one).injOn,map_prod]
        refine Finset.prod_congr rfl fun y _ => ?_
        let mov := g.full.moves level one y
        dsimp only [a]
        rw [mov.val one t,mov.val one e,map_div₀,map_pow]
      _ = _ := by rw [st]
  have abs : v.abs n = exp (orb.card * -l) := by
    rw [exp_nat_mul,← Finset.prod_const]
    rw [show n = _ from rfl, map_prod]
    refine Finset.prod_congr rfl fun y hy => ?_
    have r := h.radius g lp w (sub hy)
    have near := r.trans_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr lp))
    rw [show a y = _ from ratio_loc d near,d.abs_loc near,r]
  have est := f.step mem (by rw [abs,exp_lt_one_iff,mul_neg,neg_lt_zero]; positivity)
  rw [abs,exp_le_exp,mul_neg,neg_le_neg_iff,← w,mul_comm,
    mul_le_mul_iff_of_pos_right lp,Nat.cast_le] at est
  have eq := Finset.eq_of_subset_of_card_le sub
    ((h.prim.pure.zeros_card_le h.prim.ne).trans est)
  refine ⟨At.simple h.prim.pure h.prim.ne (eq ▸ est),fun y hy => ?_⟩
  exact (Finset.mem_filter.mp (eq.symm ▸ hy : y ∈ orb)).2

end Spark

namespace Spark
variable {f} {d : P.Disk v x} {k : ℕ} {s t : P.USec}


private lemma create (g : P.Sound v) (pr : P.Primitive v k s)
    (at_t : P.At k t) (wt : P.WholeAt v t)
    {z : Qbar} (tiny : v.abs z ≤ exp (-f.r))
    (small : ∀ i < k*P.deg, v.abs (coeff i (d.expansion k s)) ≤ exp (-f.r))
    (center : v.abs (coeff 0 (d.expansion k s) - z * coeff 0 (d.expansion k t)) = exp (-f.r)) :
    Spark f d k (s - z • t) := by
  refine ⟨pr.tilt g.nonarch at_t wt (tiny.trans_lt f.small),by simpa using center,?_⟩
  intro i hi
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,sub_eq_add_neg]
  refine (AbsPlace.nonarch g.nonarch ..).trans (max_le (small i hi) ?_)
  rw [AbsoluteValue.map_neg,map_mul]
  exact (mul_le_of_le_one_right (v.abs.nonneg _)
    (d.integral at_t wt i)).trans tiny

lemma move (h : Spark f d k s) (g : P.Sound v)
    (at_t : P.At k t) (wt : P.WholeAt v t)
    {z : Qbar} (tiny : v.abs z < exp (-f.r)) :
    Spark f d k (s - z • t) := by
  refine create g h.prim at_t wt tiny.le h.short ?_
  rw [NA.sub_eq g.nonarch,h.center]
  rw [map_mul,h.center]
  exact (mul_le_of_le_one_right (v.abs.nonneg _)
    (d.integral at_t wt 0)).trans_lt tiny

lemma start (g : P.Sound v) (hk : 0 < k) (pr : P.Primitive v k s)
    (near : nearCount v s x = k*P.deg) (level : s.AtLevel F)
    (short : ∀ i < k*P.deg, coeff i (d.expansion k s) ∈ F.toIntermediateField)
    (at_t : P.At k t) (wt : P.WholeAt v t)
    (level_t : t.AtLevel F) (unit : v.abs (P.nVal v k x t) = 1)
    (f : Fuel v F) :
    ∃ y, Spark f d k y ∧ y.AtLevel F := by
  have small i (hi : i < k*P.deg) : v.abs (coeff i (d.expansion k s)) ≤ exp (-f.r) :=
    f.step (short i hi) ((g.near d pr).2 i (near.symm ▸ hi))
  rcases (small 0 (Nat.mul_pos hk P.deg_pos)).eq_or_lt with eq|lt
  · exact ⟨_,⟨pr,eq,small⟩,level⟩
  refine ⟨_,create g pr at_t wt f.abs.le small ?_,level.sub (level_t.smul f.mem)⟩
  rw [coeff_zero_eq_constantCoeff_apply (d.expansion k t),d.constant]
  rw [← neg_sub, AbsoluteValue.map_neg, NA.sub_eq g.nonarch,map_mul,unit,
    mul_one,f.abs]
  rwa [map_mul,unit,mul_one,f.abs]

lemma palette (g : P.Sound v) (start : ∃ s, Spark f d k s ∧ s.AtLevel F) :
    P.Palette k fun s => Spark f d k s ∧ s.AtLevel F := by
  obtain ⟨ini,a,b⟩ := start
  refine ⟨⟨ini,a.prim.pure,a,b⟩,?_⟩
  intro s t _ ht sc tc
  have adapt : P.WholeAt v t ∧ t.AtLevel F := by
    rcases tc with ⟨c,l⟩ | ⟨m,rfl⟩
    · exact ⟨c.prim.wholeAt,l⟩
    · exact ⟨P.whole_uMon v m,.ofMon⟩
  let p (i : ℕ) := f.fuel ^ (i+2)
  have anti : StrictAnti (fun i => v.abs (p i)) := by
    simp only [p,map_pow,f.abs]
    intro i j lt
    exact pow_lt_pow_right_of_lt_one₀ (exp_pos _) f.small (by omega)
  intro bad
  apply (Set.infinite_range_of_injective (f:=p)
    (fun i j e => anti.injective (congrArg _ e)))
  refine (eventually_cofinite.mp bad).subset ?_
  rintro _ ⟨i,rfl⟩
  refine fun nope => nope ⟨sc.1.move g ht adapt.1 ?_,
    sc.2.sub (adapt.2.smul (pow_mem f.mem _))⟩
  rw [show p i = _ from rfl,map_pow,f.abs]
  simpa using pow_lt_pow_right_of_lt_one₀ (exp_pos _) f.small (show 1 < i+2 by omega)

lemma separate (g : P.Sound v) (h : Spark f d k s) (hk : 0 < k)
    (at_t : P.At k t) (wt : P.WholeAt v t)
    (unit : v.abs (P.nVal v k x t) = 1) :
    P.SeparateRed v s.zeros.support t.zeros.support := by
  have dp : 0 < ((k*P.deg : ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk P.deg_pos)
  intro y hy z hz
  have lt := div_pos f.pos dp
  have near := (h.radius g lt (div_mul_cancel₀ _ dp.ne') hy).trans_lt
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr lt))
  have low := g.metric.lip at_t wt x z
  rw [(P.nVal_eq_zero ..).mpr
    ((at_t.mem_zeros_iff (g.metric.primitive_val at_t wt x unit).ne z).mp hz),sub_zero,unit] at low
  have e : P.chord v y z = 1 :=
    (P.chord_le_one ..).antisymm
      ((le_max_iff.mp (low.trans (g.metric.ultra x y z))).resolve_left (not_le.mpr near))
  rw [chord] at e
  split at e
  · exact (zero_ne_one e).elim
  · exact ⟨‹_›,by simpa using e⟩

end Spark

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
