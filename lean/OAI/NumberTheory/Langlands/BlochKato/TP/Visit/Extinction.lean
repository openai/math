module

public import OAI.NumberTheory.Langlands.BlochKato.TP.VolumeCloud
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Exhibit.Season.Arrive
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Thin
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Tests

/-!
# Cloud hypotheses suffice for aviation
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Set Filter NNReal

variable {E : Point}

theorem Tin.Cloud.body {T : Tin E} (h : T.Cloud) : T.Body := by
  obtain ⟨A, b⟩ := h
  refine ⟨⟨_, _, A.stone, id, fun _ _ => rfl, Function.injective_id⟩, ?_, ?_⟩
  · intro r p
    rw [b r p]
    exact A.compact _
  · intro r s p l
    rw [b r p, b s (p.trans_le l)]
    exact A.mono (Real.toNNReal_le_toNNReal l)

variable {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

theorem compactTin (r : ℝ) : E.Compact (A.tin.B r) := by
  rcases A.compact r.toNNReal with h | ⟨x,h⟩
  · exact ((A.nonempty _).ne_empty h).elim
  have hx := A.bounded (show x ∈ A.ball r.toNNReal by rw [← h]; exact MulAction.mem_orbit_self _)
  right
  refine ⟨⟨x,hx⟩, ?_⟩
  ext y
  symm
  change (y : A.tame).val ∈ A.ball _ ↔ _
  erw [← h, MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  exact exists_congr fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem bodyTin : A.tin.Body where
  solid := ⟨_, _, A.stone, _, E.equivar_linearMap A.tame.subtype, Subtype.val_injective⟩
  compact {_} _ := compactTin A _
  mono {_ _} _ l _ h := A.mono (Real.toNNReal_le_toNNReal l) h

theorem costTin {s : ℝ} (p : 0 < s) (r : ℝ) :
    E.h (A.tin.B r) (A.tin.B s) = A.H (r.toNNReal / s.toNNReal) := by
  have q : (A.tame.subtype) '' A.tin.B r = A.ball r.toNNReal := by
    ext x
    exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h => ⟨⟨_, A.bounded h⟩, h, rfl⟩⟩
  refine ((E.equivar_linearMap A.tame.subtype).h_preimage _ (A.ball s.toNNReal)).trans ?_
  rw [q, A.h_eq (Real.toNNReal_pos.mpr p)]

theorem padTin (s) (h : E.Compact s) :
    ∀ᶠ r in atTop, E.h s (A.tin.B r) ≤ .ofReal 1 := by
  rcases h with h | ⟨x,rfl⟩
  · subst s
    exact Eventually.of_forall fun _ => E.h_le.mpr fun _ hx => hx.elim
  obtain ⟨u, hu⟩ := A.mem_tame.mp (x : A.tame).property _ (ENNReal.ofReal_pos.mpr zero_lt_one)
  filter_upwards [eventually_ge_atTop (u:ℝ)] with r hr
  rw [E.h_orbit]
  exact (A.fee_anti _ (show u ≤ r.toNNReal by simpa using Real.toNNReal_le_toNNReal hr)).trans hu

variable (hf : A.rank ≠ ⊤)

include hf

theorem shrinksTin (r : ℝ) : Shrinks E (A.tin.B r) := by
  refine ⟨(compactTin A r).stable, ⟨0,A.zero _⟩, (bodyTin A).solid.tight E.compact_zero,
    {s : ℝ // 0 < s}, ⟨1,zero_lt_one⟩, fun s => A.tin.B s.val, ?_,
    fun s => (bodyTin A).tight s.property, ?_, ?_⟩
  · intro s t
    exact ⟨min s t, (bodyTin A).mono (min s t).property (min_le_left s.val _),
      (bodyTin A).mono (min s t).property (min_le_right _ t.val)⟩
  · intro s
    rw [costTin A s.property]
    exact A.H_fin hf _
  · ext x
    rw [mem_iInter, mem_singleton_iff]
    refine ⟨fun hx => Subtype.ext ?_, by rintro rfl i; exact A.zero _⟩
    change (x : A.tame).val = 0
    rw [← mem_singleton_iff, ← A.sep]
    refine A.right fun t ht => ?_
    have h : (x : A.tame).val ∈ A.ball (t:ℝ).toNNReal := hx ⟨t,ht⟩
    simpa using h

omit hf in
theorem gainTin {r : ℝ} (l : 1 ≤ r) {n : ℕ} (hn : 4 ≤ n) :
    A.tin.Gain (A.rank.toReal * (Real.log 2 / 2)) n r := by
  have p : 0 < r := by linarith
  have q : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have j := inv_pos.mpr (jump_pos n)
  refine ⟨p, ENNReal.ofReal_add_le.trans ?_⟩
  rw [Tin.bill, costTin A zero_lt_one, costTin A j, Real.toNNReal_one, div_one,
    mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine (add_le_add (ENNReal.ofReal_toReal_le.trans (A.H_upper _))
    (mul_le_mul_left ENNReal.ofReal_toReal_le _)).trans ?_
  rw [← mul_add]
  refine le_trans ?_ (A.H_lower _)
  rw [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ (by positivity), NNReal.coe_div, Real.coe_toNNReal _ p.le,
    Real.coe_toNNReal _ j.le, div_inv_eq_mul,
    ← ENNReal.ofReal_add (Real.log_nonneg (by linarith)) (by positivity)]
  gcongr
  have u := Real.log_le_log (show 0 < 1 + 2 * r by positivity) (show _ ≤ (2:ℝ)^2*r by linarith)
  rw [Real.log_mul (by norm_num) p.ne', Real.log_pow] at u
  rw [Real.log_mul p.ne' (jump_pos n).ne', jump, Real.log_pow]
  have : (4:ℝ) ≤ n := by exact_mod_cast hn
  push_cast at u
  nlinarith

theorem meterTin : A.tin.Meter where
  toBody := bodyTin A
  zero {_} _ := A.zero _
  add {r _ _} p hx hy := by
    change _ ∈ A.ball (2*r).toNNReal
    rw [two_mul, Real.toNNReal_add p.le p.le]
    exact A.add hx hy
  pad := padTin A
  shrinks {_} _ := shrinksTin A hf _
  finite {_} _ := by rw [costTin A zero_lt_one]; exact A.H_fin hf _
  slope h := by
    have z : A.rank ≠ 0 := A.rank_zero_iff.not.mpr (Submodule.nontrivial_iff_ne_bot.mp h)
    refine ⟨_, mul_pos (ENNReal.toReal_pos z hf)
      (half_pos (Real.log_pos (show 1 < (2:ℝ) by norm_num))), ?_⟩
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact ((eventually_ge_atTop 1).mono fun _ l => gainTin A l hn).frequently

omit hf

/- Variant of ACloud.ACloudJoint for probes valued in ambient clouds. -/
open scoped ENNReal
variable {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
variable (B : ∀ i, ACloud E (Y i)) (f : ∀ i, A.tame →ₗ[E.R] (Y i))

theorem joint_small (hf : A.rank ≠ ∞)
    (inj : ∀ x, (∀ i, f i x = 0) → x = 0)
    {r : ℝ≥0} (hr : 0 < r) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ (s : Finset ι) (δ : ℝ≥0), 0 < δ ∧
      ∀ x : A.tame, (x:X) ∈ A.ball 1 →
        (∀ i ∈ s, (f i x:Y i) ∈ (B i).ball δ) →
        A.fee x r < c := by
  classical
  let K (z : Finset ι × {d : ℝ≥0 // 0 < d}) :=
    A.ball 1 ∩ {x | ∀ i : z.1, ∃ h : x ∈ A.tame,
      (f i ⟨x,h⟩:Y i) ∈ (B i).ball z.2}
  have kc z : E.Compact (K z) :=
    A.compact_criterion _ (A.compact _) _ fun i =>
      A.compact_test (B i).stone _ (E.equivar_linearMap (f i)) (A.compact _) (A.ball_tame _) ((B i).compact _)
  have down (z z') (hs : z.1 ⊆ z'.1) (hd : z'.2 ≤ z.2) : K z' ⊆ K z := by
    rintro x ⟨hx,w⟩
    refine ⟨hx,fun i => ?_⟩
    obtain ⟨u,h⟩ := w ⟨i,hs i.property⟩
    exact ⟨u,(B i).mono hd h⟩
  have kd : Directed (· ⊇ ·) K := fun z z' =>
    ⟨(z.1 ∪ z'.1, min z.2 z'.2),down _ _ Finset.subset_union_left (min_le_left ..),
      down _ _ Finset.subset_union_right (min_le_right ..)⟩
  let : Nonempty {d : ℝ≥0 // 0 < d} := ⟨1,zero_lt_one⟩
  have kt : (⋂ z, K z) = {0} := by
    ext x
    constructor
    · intro w
      have hx := A.bounded (mem_iInter.mp w (Classical.arbitrary _)).1
      change x = 0
      refine congrArg Subtype.val (inj ⟨x,hx⟩ fun i => ?_)
      rw [← mem_singleton_iff, ← (B i).sep]
      refine (B i).right fun t ht => ?_
      obtain ⟨_,h⟩ := (mem_iInter.mp w ({i},⟨t,ht⟩)).2 ⟨i,by simp⟩
      exact h
    · rintro rfl
      refine mem_iInter.mpr fun z => ⟨A.zero _, fun i => ⟨A.tame.zero_mem, ?_⟩⟩
      change (f i 0:Y i) ∈ (B i).ball _
      rw [map_zero]
      exact (B i).zero _
  obtain ⟨z,w⟩ := A.thin hf kd kc (fun _ => inter_subset_left) kt hr hc
  refine ⟨z.1,z.2,z.2.property,fun x hx h => ?_⟩
  have : (x:X) ∈ K z := ⟨hx,fun i => ⟨x.property,h i i.property⟩⟩
  exact (E.le_h this _).trans_lt w

theorem joint_decay (hf : A.rank ≠ ∞)
    (inj : ∀ x, (∀ i, f i x = 0) → x = 0)
    {r : ℝ≥0} (hr : 0 < r) (hs : r ≤ 1) {k : ℕ} (p : 0 < k) (e : k * r = 1)
     {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ (s : Finset ι) (δ : ℝ≥0), 0 < δ ∧
      ∀ (n : ℕ) (x : A.tame), (x:X) ∈ A.ball 1 →
        (∀ i ∈ s, (f i x:Y i) ∈ (B i).ball (δ*r^n)) →
        A.fee x (r^n) ≤ n * c := by
  obtain ⟨s,d,hd,h⟩ := joint_small A B f hf inj hr hc
  refine ⟨s,d,hd, fun n => ?_⟩
  induction n with
  | zero =>
    intro x hx _
    simp [A.fee_free hx]
  | succ n ih =>
    intro x hx hw
    have cheap : A.fee x r ≤ c :=
      (h x hx fun i hi =>
        (B i).mono (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs)) (hw i hi)).le
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ c]
    refine E.payBind cheap fun m hm => ?_
    let y := E.of m • x
    suffices A.fee y (r^(n+1)) ≤ n*c by
      simp only [mul_smul]
      exact this
    have eq : (k : ℝ≥0) * r^(n+1) = r^n := by rw [pow_succ', ← mul_assoc, e, one_mul]
    rw [← A.fee_nsmul p, eq]
    refine ih (k • y) ?_ ?_
    · rw [← e]
      exact A.nsmul _ hm
    intro i hi
    rw [map_nsmul, ← eq, mul_left_comm]
    apply (B i).nsmul
    dsimp only [y]
    rw [(f i).map_smul]
    exact (B i).stable _ _ (hw i hi)

theorem cool {T : Tin E} (main : T.Main) {P : ι → Tin E} (cp : ∀ i, (P i).Cloud)
    (g : ∀ i, T.X →ₗ[E.R] (P i).X)
    (sep : ∀ x, (∀ i, g i x = 0) → x = 0)
    (D : ℕ) (ε : ℝ) (p : 0 < ε) :
    ∃ (s : Finset ι) (δ : ℝ), 0 < δ ∧ ∀ n,
      Fare E (T.B (jump n ^ D) ∩ {x | ∀ i ∈ s, g i x ∈ (P i).B (δ / jump n)})
        (T.B (jump n)⁻¹) (ε * n) := by
  obtain ⟨Z,_,_,C,h,rfl⟩ := main
  choose Q b using cp
  let k := 2^(D+1)
  have t : 0 < k := pow_pos (by decide) _
  let r := (k : ℝ≥0)⁻¹
  have rp : 0 < r := inv_pos.mpr (by exact_mod_cast t)
  obtain ⟨s,d,dd,bd⟩ := joint_decay C Q g h sep rp
    (inv_le_one_of_one_le₀ (by exact_mod_cast t)) t (mul_inv_cancel₀ (by positivity))
    (ENNReal.ofReal_pos.mpr p)
  refine ⟨s,d,dd,fun n => ?_⟩
  let m := (2^n)^D
  have mp : 0 < m := by unfold m; positivity
  have e : (m : ℝ≥0) * r^n = ((jump n)⁻¹).toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (inv_pos.mpr (jump_pos n)).le]
    dsimp [m, r, k, jump]
    push_cast
    rw [inv_pow, pow_right_comm (2:ℝ) (D+1) n, pow_succ, mul_inv, mul_inv_cancel_left₀ (by positivity)]
  refine Fare.mk (by positivity) ((bodyTin C).tight (inv_pos.mpr (jump_pos _))) (E.h_le.mpr ?_)
  rintro x ⟨hx,hl⟩
  have em : (jump n ^ D).toNNReal = (m : ℝ≥0) * 1 := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (pow_nonneg (jump_pos n).le _), mul_one]
    simp [jump,m]
  change _ ∈ C.ball (jump n ^ D).toNNReal at hx
  rw [em] at hx
  obtain ⟨y,hy,he⟩ := C.root mp hx
  let z : C.tin.X := ⟨y,C.bounded hy⟩
  have he' : m • z = x := Subtype.ext he
  change C.fee (x : C.tame).val _ ≤ _
  rw [← he, ← e, C.fee_nsmul mp, ENNReal.ofReal_mul p.le, ENNReal.ofReal_natCast, mul_comm]
  refine bd n z hy (fun i hi => (Q i).desmul mp ?_)
  change m • g i z ∈ (Q i).ball _
  rw [← map_nsmul, he', mul_left_comm, e]
  have u := hl i hi
  rw [b i _ (div_pos (coe_pos.mpr dd) (jump_pos n)), div_eq_mul_inv,
    Real.toNNReal_mul (coe_nonneg d),
    Real.toNNReal_coe] at u
  exact u

theorem Tin.Main.meter {T : Tin E} (h : T.Main) : T.Meter := by
  obtain ⟨_,_,_,C,t,rfl⟩ := h
  exact meterTin C t

public theorem aviation : Aviation := by
  intro E F G w
  suffices s : G.Season from s.arrive
  refine ⟨w.toOpening, fun v p => (w.x_cloud v p).body,
    fun i v p => (w.cloud i v p).body, w.main.meter, ?_⟩
  have cl (i : Probe) : ((F.Y i.1 i.2.val).T 0).Cloud :=
    w.cloud i.title _ (by simp)
  exact cool w.main cl (fun i => F.y i.1 i.2.val 0)
    (fun x h => w.separate _ (fun z k p => h (z,⟨k,p⟩)))
