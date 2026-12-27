module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Body
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BanSlice.SliceStable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
# Vanishing from two volume bounds

Use combined debt (the two log-volume deficits) instead of separate bounds.
Spread and transport fee are also controlled. Find a common scale after fixing
the tolerances for the zero test and for continuity.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
open Filter _root_.CategoryTheory CategoryTheory P3.Vol Probe RAb P3.Precision BanSlice
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {W X Y : Ban ℝ P}
open Body

structure Satchel (X Y : Ban ℝ P) where
  src : Body X
  tgt : Body Y

namespace Satchel

variable (p : Satchel X Y)

/-- Combined debt, normalized by n (for n positive). -/
def load (n : ℕ) : ℝ := X.dim - p.src.score n + p.tgt.score n

/-- Source small radius upper bound, target contains the tiny ball up to factor e. -/
structure Width (p : Satchel X Y) (n : ℕ) (w : ℝ) : Prop where
  hi : p.src.part ≤ X.ball (Real.exp w)
  low : Y.ball (Real.exp (-n-1 : ℝ)) ≤ p.tgt.part

variable {U : P.C} (f : X.over U ⟶ Y.over U)

def Ready (f : X.over U ⟶ Y.over U) : Prop :=
  ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, ∃ p : Satchel X Y,
    p.load n ≤ ε ∧ p.Width n (ε*n) ∧
    fee f p.src.part p.tgt.part ≤ ENNReal.ofReal ε

/-! ## One-scale costs -/

private def topUp (x : ℝ) := (p.src + ball X x).v
private def cap (x : ℝ) := (p.tgt ⊓ ball Y x).v

private lemma top_mono (fx : X.Finite) : Monotone p.topUp :=
  fun _ _ h => v_le _ _ fx (add_le_add le_rfl (orb_le h))

private lemma cap_mono (fy : Y.Finite) : Monotone p.cap :=
  fun _ _ h => v_le _ _ fy (inf_le_inf le_rfl (orb_le h))

private lemma source (fx : X.Finite) {x d} (hd : d ≤ x) :
    (ball X x).tax (p.src + ball X d) ≤ p.topUp (x+1) - p.topUp d := by
  rw [le_sub_iff_add_le]
  refine ((ball X x).padding_right (p.src + ball X d) fx).trans
    (v_le _ (p.src + ball X (x+1)) fx ?_)
  rw [add_part,add_part,add_left_comm]
  exact add_le_add le_rfl (orb_add le_rfl (by linarith))

private def toll (m : ℝ) := Real.log (1 + Real.exp (-m))

private lemma toll_nn (m : ℝ) : 0 ≤ toll m :=
  Real.log_nonneg (by linarith [Real.exp_pos (-m)])

private lemma toll_eq (m : ℝ) : Real.exp (m+toll m) = 1 + Real.exp m := by
  rw [Real.exp_add,toll,Real.exp_log (by positivity),mul_add,mul_one,
      ← Real.exp_add,add_neg_cancel,Real.exp_zero,add_comm]

omit [P.Saturated] in
private lemma cap_part (z m) :
    ((p.tgt ⊓ ball Y (z-m)).swell m).part =
      (p.tgt.swell m).part ⊓ (ball Y z).part := by
  rw [swell_part,swell_part,inf_part,ball_part,ball_part,Y.dilate_inf,
    Y.dilate_ball (Real.exp_pos _).le,← Real.exp_add,add_sub_cancel]

private lemma target (fy : Y.Finite) {y z} (hz : z ≤ y) (m) :
    (p.tgt ⊓ ball Y y).tax ((p.tgt ⊓ ball Y (z-m)).swell m) ≤
      p.cap (y+1-(m+toll m)) - p.cap (z-m) + Y.dim * toll m := by
  let A := p.tgt ⊓ ball Y y
  let B := p.tgt ⊓ ball Y (z-m)
  let C := p.tgt ⊓ ball Y (y+1-(m+toll m))
  have h : A.tax (B.swell m) + (B.swell m).v ≤ (C.swell (m+toll m)).v := by
    refine (A.padding_right _ fy).trans (v_le _ _ fy ?_)
    rw [add_part,cap_part,cap_part]
    refine le_inf ?_ ((add_le_add inf_le_right inf_le_right).trans (orb_add le_rfl (by linarith)))
    refine (add_le_add inf_le_left inf_le_left).trans ?_
    rw [swell_part,swell_part,toll_eq,p.tgt.disk.add_factor zero_le_one (Real.exp_pos _).le,
      Y.dilate_one]
  rw [swell_v _ fy, swell_v _ fy] at h
  unfold cap
  linarith only [h]

omit [P.Saturated] in
/-- Input from r-ball in U + δr-ball has a decomposition with U-witness
in U ∩ er-ball. -/
private lemma cut {x d} (hd : d ≤ x) :
    h (ball X x).part
      ((p.src.part ⊓ (ball X (x+1)).part) + (ball X d).part) ≤
    h (ball X x).part (p.src.part + (ball X d).part) := by
  rw [← h_inf_self _ (p.src.part + _)]
  apply h_anti_right
  intro V v hv
  apply Part.of_loc
  refine ((Part.add_apply ..).mp hv.2).mono ?_
  rintro W b ⟨y,z,hy,hz,e⟩
  rw [← e]
  refine Part.mem_add ⟨hy,?_⟩ hz
  rw [eq_sub_of_add_eq e,sub_eq_add_neg]
  have hz' : (ball X d).part (-z) := by
    rw [← (ball X d).disk.neg, Part.neg_apply, neg_neg]
    exact hz
  exact orb_add le_rfl (add_le_add hd le_rfl)
    (Part.mem_add ((ball X x).part.res b hv.1) hz')

private lemma scale (fx : X.Finite) (fy : Y.Finite)
    (x C s t m ε : ℝ) (hst : s+1 ≤ t) (hd : x+s-C ≤ x)
    (h₁ : (ball X x).tax (p.src + ball X (x+s-C)) ≤ ε)
    (h₂ : (p.tgt ⊓ ball Y (C+(x+1))).tax ((p.tgt ⊓ ball Y (x+s-m)).swell m) ≤ ε)
    (hc : raw _ _ f.hom C ≤ ENNReal.ofReal ε)
    (hf : fee f p.src.part p.tgt.part ≤ ENNReal.ofReal ε) :
    raw _ _ f.hom t ≤ 5 * ENNReal.ofReal ε := by
  let w := ENNReal.ofReal ε
  let Q := (p.tgt ⊓ ball Y (x+s-m)).swell m
  have cont r : fee f (ball X r).part (ball Y (C+r)).part ≤ w := by
    rw [ball_part,ball_part,Real.exp_add]
    exact (fee_bound f C (Real.exp_pos _)).trans hc
  suffices h : fee f (ball X x).part (ball Y (t+x)).part ≤ w + (((w+w)+w)+w) by
    rw [ball_part,ball_part,Real.exp_add,fee_le_iff] at h
    rw [show 5*w = w+(((w+w)+w)+w) by ring,raw_scaled_le_iff f.linear (Real.exp_pos x)]
    exact fun _ a _ hx => h a hx
  refine (fee_change_source ..).trans (add_le_add ((p.cut hd).trans ?_) ?_)
  · change h _ (p.src + ball X (x+s-C)).part ≤ _
    rw [← of_tax _ _ fx]
    exact ENNReal.ofReal_le_ofReal h₁
  have land : Q.part + (ball Y (C+(x+s-C))).part ≤ (ball Y (t+x)).part := by
    rw [cap_part]
    exact (add_le_add inf_le_right le_rfl).trans (orb_add (by linarith) (by linarith))
  refine (fee_mono _ le_rfl land).trans ((fee_add_add ..).trans (add_le_add ?_ (cont _)))
  refine (fee_change_target ..).trans (add_le_add ((fee_inf_inf ..).trans
    (add_le_add hf (cont _))) ?_)
  change h (p.tgt ⊓ ball Y (C+(x+1))).part Q.part ≤ _
  rw [← of_tax _ _ fy]
  exact ENNReal.ofReal_le_ofReal h₂

/-! ## Finding low variation -/

private lemma flat (g : ℝ → ℝ) (mono : Monotone g) (n R ε : ℝ)
    (hR : 0 < R) (he : 0 < ε) (hn : 2*R ≤ n)
    (h : g 0 - g (-n) < ε/(2*R)*n) :
    ∃ z, g (z+R) - g z ≤ ε := by
  by_contra! bad
  have inc (k : ℕ) : g (-n) + k*ε ≤ g (-n+k*R) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,add_mul,← add_assoc (-n),one_mul R]
      linarith [bad (-n+k*R)]
  let k := ⌊n/R⌋₊
  have le : (k:ℝ)*R ≤ n := (le_div_iff₀ hR).mp (Nat.floor_le
    (div_nonneg (by linarith) hR.le))
  have gt : n < ((k:ℝ)+1)*R := (div_lt_iff₀ hR).mp (Nat.lt_floor_add_one _)
  have lt : k*ε < ε/(2*R)*n := by
    have := (inc k).trans (mono (show -n+k*R ≤ 0 by linarith))
    linarith
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at lt
  have : k*(2*R) < n := (mul_lt_mul_iff_right₀ he).mp (by linarith)
  linarith

omit [P.Saturated] in
lemma load_eq {n : ℕ} (hn : 0 < (n:ℝ)) :
    p.load n * n = -p.src.v + p.tgt.v + Y.dim*n := by
  unfold load score
  field_simp
  ring

private lemma total (fx : X.Finite) (fy : Y.Finite) {n : ℕ} (hn : 0 < (n:ℝ))
    {w : ℝ} (hw : 0 ≤ w) (h : p.Width n w) :
    p.topUp 0 + p.cap 0 - (p.topUp (-n) + p.cap (-n)) ≤
      p.load n * n + X.dim*(w+1) + Y.dim := by
  have s₁ : p.src.v ≤ p.topUp (-n) := v_le _ _ fx (Part.le_add_l ..)
  have s₂ : p.topUp 0 ≤ X.dim*(w+1) := by
    rw [← ball_v fx]
    exact v_le _ _ fx ((add_le_add h.hi le_rfl).trans (orb_add le_rfl (by linarith)))
  have t₁ : Y.dim*(-n-1) ≤ p.cap (-n) := by
    rw [← ball_v fy]
    exact v_le _ _ fy (le_inf h.low (orb_le (by linarith)))
  have t₂ : p.cap 0 ≤ p.tgt.v := v_le _ _ fy inf_le_left
  rw [p.load_eq hn]
  linarith

private lemma find (fx : X.Finite) (fy : Y.Finite) (h : Ready f)
    (R ε : ℝ) (hR : 0 < R) (he : 0 < ε) :
    ∃ (p : Satchel X Y) (z : ℝ), fee f p.src.part p.tgt.part ≤ ENNReal.ofReal ε ∧
      p.topUp (z+R) - p.topUp z ≤ ε ∧ p.cap (z+R) - p.cap z ≤ ε := by
  let c := ε / (2*R)
  have hc : 0 < c := by unfold c; positivity
  let δ := min ε (c/2/(X.dim+1))
  have hx := dn X
  have hd : 0 < δ := by unfold δ; positivity
  have le : δ * (X.dim+1) ≤ c/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨n,⟨p,debt,width,hf⟩,hn,b⟩ := ((h δ hd).and_eventually
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*R))).and
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop ((X.dim+Y.dim)/(c/2)))))).exists
  have hn' : 0 < (n:ℝ) := by linarith
  obtain ⟨z,v⟩ : ∃ z, (p.topUp (z+R) + p.cap (z+R)) - (p.topUp z + p.cap z) ≤ ε :=
    flat _ ((p.top_mono fx).add (p.cap_mono fy)) n R ε hR he hn (by
      refine (p.total fx fy hn' (by positivity) width).trans_lt ?_
      change _ < c*n
      linarith only [(div_lt_iff₀ (by positivity)).mp b,
        mul_le_mul_of_nonneg_right le hn'.le, mul_le_mul_of_nonneg_right debt hn'.le])
  have le' : z ≤ z+R := by linarith
  exact ⟨p,z,hf.trans (ENNReal.ofReal_le_ofReal (min_le_left ..)),
    by linarith only [v,p.cap_mono fy le'], by linarith only [v,p.top_mono fx le']⟩

lemma vanish (fx : X.Finite) (fy : Y.Finite) (h : Ready f) : f = 0 := by
  apply BanSlice.hom_ext
  apply raw_sep
  intro t
  let s := min 0 (t-1)
  have hs : s ≤ 0 := min_le_left ..
  have hst : s+1 ≤ t := (le_sub_iff_add_le).mp (min_le_right ..)
  have t0 : Tendsto (fun ε => 5 * ENNReal.ofReal ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul (a := 5)
      (ENNReal.tendsto_ofReal (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0)))) (.inr (by simp)))
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto t0
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  obtain ⟨C,hC,hc⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (f.cont.eventually (ge_mem_nhds (show 0 < ENNReal.ofReal ε by positivity)))).exists
  have tm : Tendsto (fun m => Y.dim * toll m) atTop (𝓝 0) := by
    simpa [toll] using (((Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1).log
      (by norm_num)).const_mul Y.dim)
  obtain ⟨m,hm,small⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (tm.eventually (ge_mem_nhds (half_pos he)))).exists
  let R := C+m-s + C+2
  obtain ⟨p,z,hf,a,b⟩ := find f fx fy h R (ε/2) (by unfold R; linarith) (half_pos he)
  let x := z + (C+m-s)
  have hd : x+s-C ≤ x := by linarith
  refine p.scale f fx fy x C s t m ε hst hd ?_ ?_ hc
    (hf.trans (ENNReal.ofReal_le_ofReal (half_le_self he.le)))
  · refine (p.source fx hd).trans ((sub_le_sub (p.top_mono fx ?_) (p.top_mono fx ?_)).trans
      (a.trans (half_le_self he.le)))
    · unfold x R; linarith
    · unfold x; linarith
  · refine (p.target fy (by linarith) m).trans ?_
    nth_rw 1 [← add_halves ε]
    refine add_le_add ((sub_le_sub (p.cap_mono fy ?_) (p.cap_mono fy ?_)).trans b) small
    · unfold x R; linarith [toll_nn m]
    · unfold x; linarith

end Satchel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
