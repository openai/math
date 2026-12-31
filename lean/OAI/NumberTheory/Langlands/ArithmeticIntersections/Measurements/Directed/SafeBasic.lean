module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Safe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KitBasic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Basics on sizes, clocks, valid racks and safe costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Filter Real
open scoped Ac NNReal Topology

/-! ## Clock, size and duration -/

section

lemma ultra_limit {ι : Type*} (l : Ultrafilter ι) {f : ι → ℝ} {a b : ℝ}
    (h : ∀ᶠ i in (l : Filter ι), f i ∈ Set.Icc a b) :
    ∃ c ∈ Set.Icc a b, Tendsto f l (𝓝 c) :=
  isCompact_Icc.ultrafilter_le_nhds' (l.map f) h

variable {I : Type}

lemma Timer.N_ge (t : Timer I) (i) : 1 ≤ t.N i :=
  Nat.one_le_cast.mpr (t.pos i)

lemma Timer.N_pos (t : Timer I) (i) : 0 < t.N i :=
  zero_lt_one.trans_le (t.N_ge i)

lemma Timer.N_nonneg (t : Timer I) (i) : 0 ≤ t.N i :=
  (t.N_pos i).le

lemma Timer.N_top (t : Timer I) : Tendsto t.N t.fl atTop :=
  tendsto_natCast_atTop_atTop.comp t.top

variable {t : Timer I} {r s e f : I → ℝ}

lemma size_iff : Size t r e ↔
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ i in t.fl, r i * exp (-e i) ∈ Set.Icc a b := by
  constructor
  · rintro ⟨m,hm,h⟩
    exact ⟨m/2, m+1, half_pos hm, h.eventually (Icc_mem_nhds (half_lt_self hm) (lt_add_one m))⟩
  · rintro ⟨a,b,ha,h⟩
    obtain ⟨m,hm,h⟩ := ultra_limit t.u h
    exact ⟨m,ha.trans_le hm.1,h⟩

lemma Size.mul (hr : Size t r e) (hs : Size t s f) :
    Size t (fun i => r i * s i) (e+f) := by
  obtain ⟨a,ha,h⟩ := hr
  obtain ⟨b,hb,g⟩ := hs
  refine ⟨_, mul_pos ha hb, (h.mul g).congr' (.of_forall fun i => ?_)⟩
  dsimp only [Pi.add_apply]
  rw [neg_add, exp_add, mul_mul_mul_comm]

lemma size_exp (t : Timer I) (e : I → ℝ) : Size t (fun i => exp (e i)) e := by
  exact ⟨1, one_pos, by simpa only [← exp_add, add_neg_cancel, exp_zero] using
    (tendsto_const_nhds (x := (1:ℝ)) (f := t.fl))⟩

lemma Size.congr (h : Size t r e) (he : r =ᶠ[t.fl] s) : Size t s e := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, h.congr' (he.mul (EventuallyEq.refl ..))⟩

lemma size_one (t : Timer I) : Size t (fun _ => 1) 0 :=
  (size_exp t 0).congr (.of_forall fun _ => exp_zero)

lemma Size.pos (h : Size t r e) : ∀ᶠ i in t.fl, 0 < r i := by
  obtain ⟨a,ha,h⟩ := h
  filter_upwards [h.eventually (lt_mem_nhds ha)] with i hi
  exact pos_of_mul_pos_left hi (exp_pos _).le

lemma size_iff_log : Size t r e ↔
    ∃ M, ∀ᶠ i in t.fl, 0 < r i ∧ |log (r i) - e i| ≤ M := by
  constructor
  · intro h
    have hp := h.pos
    obtain ⟨a,ha,h⟩ := h
    refine ⟨|log a| + 1, ?_⟩
    filter_upwards [hp, (h.log ha.ne').abs.eventually (gt_mem_nhds (lt_add_one _))] with i hi he
    have hh : |log (r i * exp (-e i))| < _ := he
    rw [log_mul hi.ne' (exp_pos _).ne', log_exp, ← sub_eq_add_neg] at hh
    exact ⟨hi,hh.le⟩
  · rintro ⟨M,h⟩
    rw [size_iff]
    refine ⟨exp (-M), exp M, exp_pos _, ?_⟩
    filter_upwards [h] with i hi
    rw [show r i * exp (-e i) = exp (log (r i) - e i) by rw [sub_eq_add_neg, exp_add, exp_log hi.1]]
    obtain ⟨u,v⟩ := abs_le.mp hi.2
    exact ⟨exp_le_exp.mpr u, exp_le_exp.mpr v⟩

variable {A B : I → Box}

lemma WireSize.prod (ha : WireSize t A e) (hb : WireSize t B f) :
    WireSize t (fun i => (A i).prod (B i)) (e+f) := by
  constructor
  · refine (ha.size.mul hb.size).congr (.of_forall fun i => ?_)
    change _ = (Nat.card ((A i).Ix × (B i).Ix) : ℝ)
    rw [Nat.card_prod, Nat.cast_mul]
  · obtain ⟨x,hx⟩ := ha.energy
    obtain ⟨y,hy⟩ := hb.energy
    refine ⟨x+y, ?_⟩
    filter_upwards [hx,hy] with i h g
    rw [add_mul]
    exact add_le_add h g

lemma wireSize_one (t : Timer I) : WireSize t (fun _ => .one) 0 where
  size := (size_one t).congr (.of_forall fun _ => by
    change 1 = (Nat.card Unit : ℝ); simp)
  energy := ⟨0, .of_forall fun _ => by simp⟩

lemma WireSize.lower (h : WireSize t A e) : ∃ m, ∀ᶠ i in t.fl, m ≤ e i := by
  obtain ⟨M,h⟩ := size_iff_log.mp h.size
  refine ⟨-M, ?_⟩
  filter_upwards [h] with i hi
  have one : 1 ≤ (Nat.card (A i).Ix : ℝ) :=
    Nat.one_le_cast.mpr (Nat.cast_pos.mp hi.1)
  have u := (abs_le.mp hi.2).2
  exact neg_le.mp ((neg_le_sub_iff_le_add.mpr (by simpa using log_nonneg one)).trans u)

lemma WireSize.duration (h : WireSize t A e) :
    Tendsto (fun i => e i / t.N i ^ 2) t.fl (𝓝 (t.duration e)) ∧ 0 ≤ t.duration e := by
  obtain ⟨M,hi⟩ := h.energy
  obtain ⟨m,lo⟩ := h.lower
  have l : Tendsto (fun i => m / t.N i ^ 2) t.fl (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp t.N_top)
  have low : ∀ᶠ i in t.fl, m / t.N i ^ 2 ≤ e i / t.N i ^ 2 :=
    lo.mono fun _ h => div_le_div_of_nonneg_right h (sq_nonneg _)
  have hh : ∀ᶠ i in t.fl, e i / t.N i ^ 2 ∈ Set.Icc (-1) M := by
    filter_upwards [low, hi, l.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))]
      with i hl hu hv
    exact ⟨(le_of_lt hv).trans hl, (div_le_iff₀ (pow_pos (t.N_pos i) _)).mpr hu⟩
  obtain ⟨x,_,hx⟩ := ultra_limit t.u hh
  rw [Timer.duration, hx.limUnder_eq]
  exact ⟨hx, le_of_tendsto_of_tendsto l hx low⟩

end

/-! ## Kit sizes of boxes -/

section

namespace Kit

variable {C : Ac.{0}} [Tensor C] (k : Kit C)

lemma fits_box (b : Box) : k.fits (b.obj C) 0 := by
  induction b with
  | zero => exact k.fits_zero
  | one => exact k.fits_unit
  | sum _ _ a b => exact a.bip b
  | prod _ _ a b => exact (a.tensor b).mono (add_zero _).le

lemma good_box (b : Box) : k.good (b.obj C) := (k.fits_box _).good

lemma rank_box (b : Box) : k.rank (b.obj C) = (Nat.card b.Ix : ℝ) := by
  induction b with
  | zero =>
    change k.rank 0 = (Nat.card Empty : ℝ)
    simp [k.rank_zero]
  | one =>
    change k.rank (tUnit C) = (Nat.card Unit : ℝ)
    simp [k.rank_unit]
  | sum a b ha hb =>
    change k.rank (bip _ _) = (Nat.card (a.Ix ⊕ b.Ix) : ℝ)
    rw [k.rank_bip, ha, hb, Nat.card_sum, Nat.cast_add]
  | prod a b ha hb =>
    change k.rank (_ ⊗ₒ _) = (Nat.card (a.Ix × b.Ix) : ℝ)
    rw [k.rank_tensor, ha, hb, Nat.card_prod, Nat.cast_mul]

end Kit

end

/-! ## Rack validity -/

section

variable {I H : Type} {C : Ac.{0}} [Tensor C] {k : Kit C} {t : Timer I}
variable {X Y : I → C} {e f : I → ℝ} {A B : Rack I C H}

lemma Stable.nonneg (h : Stable t k X) : ∃ r : ℝ, 0 ≤ r ∧
    ∀ᶠ i in t.fl, k.fits (X i) (r * t.N i) := by
  obtain ⟨r,h⟩ := h
  refine ⟨max 0 r, le_max_left .., ?_⟩
  filter_upwards [h] with i hi
  exact hi.mono (mul_le_mul_of_nonneg_right (le_max_right ..) (t.N_nonneg i))

lemma Stable.good (h : Stable t k X) : ∀ᶠ i in t.fl, k.good (X i) := by
  obtain ⟨_,h⟩ := h
  exact h.mono fun _ hi => hi.good

lemma Stable.tensor (h : Stable t k X) (g : Stable t k Y) :
    Stable t k (fun i => X i ⊗ₒ Y i) := by
  obtain ⟨r,h⟩ := h
  obtain ⟨s,g⟩ := g
  refine ⟨r+s, ?_⟩
  filter_upwards [h,g] with i h g
  rw [add_mul]
  exact h.tensor g

lemma Healthy.tensor (h : Healthy t k X e) (g : Healthy t k Y f) :
    Healthy t k (fun i => X i ⊗ₒ Y i) (e+f) where
  sized := (h.sized.mul g.sized).congr (.of_forall fun _ => (k.rank_tensor ..).symm)
  stable := h.stable.tensor g.stable

lemma WireSize.healthy {b : I → Box} (h : WireSize t b e) (k : Kit C) :
    Healthy t k (fun i => (b i).obj C) e where
  sized := h.size.congr (.of_forall fun _ => (k.rank_box ..).symm)
  stable := ⟨0, .of_forall fun i => by rw [zero_mul]; exact k.fits_box _⟩

lemma healthy_unit (t : Timer I) (k : Kit C) : Healthy t k (fun _ => tUnit C) 0 :=
  (wireSize_one t).healthy k

namespace Rack

lemma valid_one (t : Timer I) (k : Kit C) : Valid t k (one : Rack I C H) := trivial

lemma valid_vert (h : Healthy t k X e) (c) : Valid t k (vert X e c : Rack I C H) :=
  ⟨h.sized, h.stable⟩

lemma Valid.vert_healthy {c} (h : Valid t k (vert X e c : Rack I C H)) :
    Healthy t k X e :=
  ⟨h.1,h.2⟩

lemma valid_hor (k : Kit C) {b} (h : WireSize t b e) (x : H) :
    Valid t k (hor b e x) := h

lemma Valid.pair (ha : A.Valid t k) (hb : B.Valid t k) :
    (A.pair B).Valid t k := ⟨ha,hb⟩

lemma Valid.fst (h : (A.pair B).Valid t k) : A.Valid t k := h.1
lemma Valid.snd (h : (A.pair B).Valid t k) : B.Valid t k := h.2

lemma Valid.healthy (h : A.Valid t k) : Healthy t k A.obj A.energy := by
  induction A using ind with
  | one => exact healthy_unit t k
  | vert => exact h.vert_healthy
  | hor => exact WireSize.healthy h k
  | pair _ _ a b => exact (a h.fst).tensor (b h.snd)

lemma Valid.mass_pos (h : A.Valid t k) : 0 < A.mass t k := by
  obtain ⟨_,h,l⟩ := h.healthy.sized
  rw [mass, l.limUnder_eq]; exact h

lemma Valid.size_limit (h : A.Valid t k) :
    Tendsto (fun i => k.rank (A.obj i) * exp (-A.energy i)) t.fl (𝓝 (A.mass t k)) := by
  obtain ⟨_,_,l⟩ := h.healthy.sized
  rw [mass, l.limUnder_eq]; exact l

lemma Valid.mass_pair (ha : A.Valid t k) (hb : B.Valid t k) :
    (A.pair B).mass t k = A.mass t k * B.mass t k := by
  unfold mass
  apply Tendsto.limUnder_eq
  refine (ha.size_limit.mul hb.size_limit).congr' (.of_forall fun i => ?_)
  change _ = k.rank (_ ⊗ₒ _) * exp (-(_ + _))
  rw [mul_mul_mul_comm, k.rank_tensor, neg_add, exp_add]

lemma Valid.band (h : A.Valid t k) :
    ∃ r : ℝ, ∀ᶠ i in t.fl, (A.dress i).Band k (r * t.N i) := by
  induction A using ind with
  | one =>
    exact ⟨0, .of_forall fun i => by rw [zero_mul]; exact Dress.band_one k⟩
  | vert X e c =>
    obtain ⟨r,hr,h⟩ := h.healthy.stable.nonneg
    refine ⟨c * r, ?_⟩
    filter_upwards [h] with i hi
    rw [mul_assoc]
    exact Dress.band_leaf (mul_nonneg hr (t.N_nonneg i)) hi _
  | hor =>
    exact ⟨0, .of_forall fun i => by rw [zero_mul]; exact Dress.band_leaf_zero (k.good_box _)⟩
  | pair _ _ a b =>
    obtain ⟨r,ha⟩ := a h.fst
    obtain ⟨s,hb⟩ := b h.snd
    refine ⟨r+s, ?_⟩
    filter_upwards [ha,hb] with i h g
    rw [add_mul]
    exact h.pair g

lemma Valid.dress (h : A.Valid t k) : ∀ᶠ i in t.fl, (A.dress i).Valid k := by
  obtain ⟨_,h⟩ := h.band
  exact h.mono fun _ hi => hi.valid

end Rack

end

/-! ## Basic safe compositions -/

section

variable {I H : Type} {C : Ac.{0}} [Tensor C] {t : Timer I} {k : Kit C}

section
variable {X Y Z W : I → C} {f : Arr X Y}

lemma Temp.congr {g : Arr X Y} (hf : Temp t k f) (h : ∀ᶠ i in t.fl, f i = g i) :
    Temp t k g := by
  obtain ⟨a,hf⟩ := hf
  refine ⟨a, ?_⟩
  filter_upwards [hf, h] with i hi he
  rwa [← he]

lemma Temp.of_free (hf : ∀ᶠ i in t.fl, k.Free (f i)) : Temp t k f :=
  ⟨0, hf.mono fun _ h => h.pays _⟩

lemma temp_id (t : Timer I) (k : Kit C) (X : I → C) :
    Temp t k (fun i => aid (X i)) :=
  .of_free (.of_forall fun _ => k.free_id _)

lemma temp_zero (t : Timer I) (k : Kit C) (X Y) : Temp t k (0 : Arr X Y) :=
  .of_free (.of_forall fun _ => k.free_zero ..)

lemma Temp.add {g} (hf : Temp t k f) (hg : Temp t k g) : Temp t k (f+g) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,j⟩ := hg
  refine ⟨a+b, ?_⟩
  filter_upwards [h,j] with i u v
  rw [nsmul_add]
  exact (u.left _).add (v.right _)

lemma Temp.neg (hf : Temp t k f) : Temp t k (-f) := by
  obtain ⟨a,h⟩ := hf
  exact ⟨a,h.mono fun _ z => z.neg⟩

lemma Temp.seq {g : Arr Y Z} (hf : Temp t k f) (hg : Temp t k g) :
    Temp t k (fun i => f i ≫ₐ g i) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,j⟩ := hg
  refine ⟨a+b, ?_⟩
  filter_upwards [h,j] with i u v
  rw [nsmul_add]
  exact u.seq v

lemma Temp.tensor {g : Arr Z W} (hf : Temp t k f) (hg : Temp t k g) :
    Temp t k (fun i => f i ⊗ₐ g i) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,j⟩ := hg
  refine ⟨a+b, ?_⟩
  filter_upwards [h,j] with i u v
  rw [nsmul_add]
  exact u.tensor v

end

variable {A B D E : Rack I C H} {f : Arr A.obj B.obj}

lemma Safe.congr {g} (hf : Safe t k A B f) (h : ∀ᶠ i in t.fl, f i = g i) : Safe t k A B g :=
  { hf with temp := hf.temp.congr h }

lemma safe_zero (ha : A.Valid t k) (hb : B.Valid t k) (h : A.energy = B.energy) :
    Safe t k A B 0 :=
  ⟨ha,hb,h,temp_zero ..⟩

lemma safe_id (ha : A.Valid t k) : Safe t k A A (fun _ => aid _) :=
  ⟨ha,ha,rfl,temp_id ..⟩

lemma Safe.add {g} (hf : Safe t k A B f) (hg : Safe t k A B g) :
    Safe t k A B (f+g) :=
  { hf with temp := hf.temp.add hg.temp }

lemma Safe.neg (hf : Safe t k A B f) : Safe t k A B (-f) :=
  { hf with temp := hf.temp.neg }

lemma Safe.seq {g} (hf : Safe t k A B f) (hg : Safe t k B D g) :
    Safe t k A D (fun i => f i ≫ₐ g i) :=
  ⟨hf.src,hg.tgt,hf.balance.trans hg.balance,hf.temp.seq hg.temp⟩

lemma Safe.tensor {g} (hf : Safe t k A B f) (hg : Safe t k D E g) :
    Safe t k (A.pair D) (B.pair E) (fun i => f i ⊗ₐ g i) :=
  ⟨hf.src.pair hg.src, hf.tgt.pair hg.tgt,
    congrArg₂ (fun x y : I → ℝ => x+y) hf.balance hg.balance, hf.temp.tensor hg.temp⟩

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
