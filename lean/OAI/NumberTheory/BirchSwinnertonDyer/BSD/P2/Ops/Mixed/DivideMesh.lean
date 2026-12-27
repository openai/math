module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Test


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

open Real Canvas Twist

variable {m : ℕ} {S : Fin m → Bend}
    {K : Type} [Fintype K] {P : K → Pencil}
    {σ u v : TSec P}

lemma la (J : Bend) : (J.l : ℝ) = J.a := by exact_mod_cast J.coe_l
lemma rb (J : Bend) : (J.r : ℝ) = J.b := by exact_mod_cast J.coe_r

public lemma debit_enlarge (he : σ.s = u.s + v.s) (J : Bend) (t : Twist P) (r : ℚ≥0) (M : ℝ) :
    (J.debit u v r).1 + (t + J.side u v r).enlarge (M - J.fee u v r (log 2)) =
      (t + twist σ r).enlarge M := by
  obtain ⟨hu, hv⟩ := TSec.weight_eq_add he
  unfold enlarge
  refine Prod.ext ?_ ?_
  · exact (add_smul _ _ _).symm.trans (by rw [add_sub_cancel])
  · simp only [Bend.side, Bend.debit, Prod.snd_add, Bar.rent, width_add, width_twist]
    ext i
    simp [TSec.width, ←hu, ←hv, Bend.gap]
    ring

public lemma fee_side [DecidableEq K] (J : Bend) {t : Twist P} {r : ℚ≥0} {M : ℝ}
    (h : t.fee + (r:ℝ) * (log 2 + max (coarse u) (coarse v)) ≤ M) :
    (t + J.side u v r).fee ≤ M - J.fee u v r (log 2) := by
  let H := max (coarse u) (coarse v)
  have a : 0 ≤ (J.a:ℝ) := by exact_mod_cast J.a_nonneg
  have b : 0 ≤ (J.b:ℝ) := by exact_mod_cast J.b_nonneg
  have c : 0 ≤ (J.gap:ℝ) := by exact_mod_cast J.gap_pos.le
  rw [le_sub_iff_add_le]
  apply le_trans _ h
  simp [Bend.side, Bend.fee, la, rb]
  calc
    _ ≤ t.fee + ((r:ℝ)*J.a*H + (r:ℝ)*J.b*H) + (r:ℝ) * (log 2 + J.gap * H) := by
      gcongr
      · exact le_max_left ..
      · exact le_max_right ..
      · exact max_le_max (height_le_coarse _) (height_le_coarse _)
    _ = _ := by unfold Bend.gap H; push_cast; ring

namespace Split

lemma pick (hc : ClosedCover S) {k} (s : Finset (Fin k)) :
    ∃ j, k * ((S j).a:ℝ) ≤ s.card ∧ k * ((S j).b:ℝ) ≤ sᶜ.card := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨j, _⟩ := hc 0 (by simp)
    exact ⟨j, by simp⟩
  have h : 0 < (k:ℝ) := by positivity
  have e : (s.card:ℝ) + sᶜ.card = k := by
    exact_mod_cast s.card_add_card_compl.trans (Fintype.card_fin _)
  obtain ⟨j, ha, hb⟩ := hc ((s.card:ℝ) / k)
    ⟨by positivity, (div_le_one h).mpr (by linarith)⟩
  rw [one_sub_div h.ne', le_div_iff₀ h] at hb
  rw [le_div_iff₀ h] at ha
  exact ⟨j, by linarith, by linarith⟩

def g (J : Bend) : ℚ≥0 := ⟨_, J.gap_pos.le⟩

variable (hc : ClosedCover S) (j : Fin m) (u v) (r : ℚ≥0)

def tray (n) : Finset (Finset (Fin (takes r n))) :=
  Finset.univ.filter (fun s => (pick hc s).choose = j)

def left (J : Bend) (r : ℚ≥0) (n) (s : Finset (Fin (takes r n))) :=
  s.card - takes (r*J.l) n

def right (J : Bend) (r : ℚ≥0) (n) (s : Finset (Fin (takes r n))) :=
  sᶜ.card - takes (r*J.r) n

lemma large (J : Bend) : (g J:ℝ) = J.gap := by
  exact_mod_cast (show (g J:ℚ) = J.gap from rfl)

lemma shares : ∀ᶠ n in atTop, ∀ s ∈ tray hc j r n,
    left (S j) r n s + takes (r*(S j).l) n = s.card ∧
    right (S j) r n s + takes (r*(S j).r) n = sᶜ.card ∧
    left (S j) r n s + right (S j) r n s = takes (r*g (S j)) n := by
  filter_upwards [takes_real r, takes_real (r*(S j).l), takes_real (r*(S j).r),
    takes_real (r*g (S j))] with n e a b c s hs
  obtain ⟨ha, hb⟩ := (pick hc s).choose_spec
  rw [(Finset.mem_filter.mp hs).2, e] at ha hb
  rw [NNRat.cast_mul, la, ←mul_assoc] at a
  rw [NNRat.cast_mul, rb, ←mul_assoc] at b
  rw [NNRat.cast_mul, large, Bend.gap] at c
  push_cast at c
  have l : takes (r*(S j).l) n ≤ s.card := by exact_mod_cast a.trans_le ha
  have p : takes (r*(S j).r) n ≤ sᶜ.card := by exact_mod_cast b.trans_le hb
  refine ⟨Nat.sub_add_cancel l, Nat.sub_add_cancel p, ?_⟩
  have t : (s.card:ℝ) + sᶜ.card = takes r n := by
    exact_mod_cast s.card_add_card_compl.trans (Fintype.card_fin _)
  rw [← Nat.cast_inj (R:=ℝ), left, right, Nat.cast_add, Nat.cast_sub l, Nat.cast_sub p]
  linarith

def rest (n) :=
  ∑ s ∈ tray hc j r n, u.s ^ left (S j) r n s * v.s ^ right (S j) r n s

lemma expand (he : σ.s = u.s + v.s) :
    (twist σ r).play =ᶠ[atTop] ∑ j, rest u v hc j r * ((S j).side u v r).play := by
  filter_upwards [eventually_all.mpr (fun j => shares hc j r)] with n hn
  let f (s : Finset (Fin (takes r n))) := u.s ^ s.card * v.s ^ sᶜ.card
  have : (twist σ r).play n = ∑ s, f s := by
    simpa [he, f] using
      Fintype.prod_add (fun _ : Fin (takes r n) => u.s) (fun _ => v.s)
  rw [this, ← Finset.sum_fiberwise _ (fun s => (pick hc s).choose), Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.mul_apply, Bend.side, play_add, play_twist, rest, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨a, b, -⟩ := hn j s hs
  unfold f
  rw [mul_mul_mul_comm (_ ^ left ..), ←pow_add, ←pow_add, a, b]

lemma estimate {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w : AbsPlace, w.IsArch →
    norm w (rest u v hc j r n) ≤
      exp (n.factorial * ((S j).fee u v r (log 2) + ε)) := by
  let h := max u.height v.height
  let d := r * g (S j)
  filter_upwards [shares hc j r, takes_real r, takes_real d,
    power_norm u d (half_pos hε), power_norm v d (half_pos hε)] with n hsh e ed hu hv w hw
  let B := exp (takes d n * h + n.factorial * ε)
  apply (norm_sum ..).trans
  calc
    _ ≤ (tray hc j r n).card * B := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro s hs
      have d' : left (S j) r n s + right (S j) r n s = takes d n := (hsh s hs).2.2
      apply (norm_mul ..).trans
      apply (mul_le_mul (hu _ ?_ w hw) (hv _ ?_ w hw) (norm_nonneg ..) (exp_nonneg _)).trans
      · unfold B
        rw [←exp_add, exp_le_exp, ←d', Nat.cast_add, add_mul]
        have a : u.height ≤ h := le_max_left ..
        have b : v.height ≤ h := le_max_right ..
        nlinarith
      · rw [←ed, ←d', Nat.cast_add]; simp
      · rw [←ed, ←d', Nat.cast_add]; simp
    _ ≤ 2 ^ takes r n * B := by
      have card := (tray hc j r n).card_le_univ
      simp at card
      unfold B; gcongr; exact_mod_cast card
    _ = _ := by
      have logeq : (2:ℝ) ^ takes r n = exp (takes r n * log 2) := by
        rw [exp_nat_mul, exp_log (by norm_num)]
      unfold B
      rw [logeq, ←exp_add, e, ed]
      congr 1
      simp [d, h, Bend.fee, large]; ring

lemma paid (he : σ.s = u.s + v.s) : ∀ᶠ F in atTop,
    Receipt F (rest u v hc j r) ((S j).debit u v r).1 := by
  obtain ⟨a, b⟩ := TSec.weight_eq_add he
  filter_upwards [u.s.eventually_atLevel, v.s.eventually_atLevel, pen_lvl P] with F hu hv hp
  constructor
  · let d := r * g (S j)
    have e : ((S j).debit u v r).1.2 = fun i => (d:ℚ) * u.width i := by
      simp [d, g, Bend.debit, Bar.rent]
    rw [e]
    refine ⟨fun i => by positivity, ?_⟩
    filter_upwards [shares hc j r, takes_degrees u d] with n hn hd
    rw [hd]
    apply Sec.pure_sum
    intro s hs
    rw [← (hn s hs).2.2, add_smul]
    exact (u.pure.pow _).mul ((b.symm.trans a) ▸ v.pure.pow _)
  · exact Eventually.of_forall fun n => Sec.AtLevel.sum fun _ _ =>
      (hu.pow hp _).mul hp (hv.pow hp _)
  · exact Eventually.of_forall fun n w hw => by
      simp [Bend.debit, Bar.rent, Pole.H_inl, hw]
      exact norm_entire hw (Sec.entire_sum fun _ _ => (u.entire.pow _).mul (v.entire.pow _))
  · intro ε hε
    filter_upwards [estimate u v hc j r hε] with n hn w hw
    simpa [Bend.debit, Bar.rent, Pole.H_inl, hw] using hn w hw

variable (X Y : Rectangle K) (t : Twist P)

lemma partition (he : σ.s = u.s + v.s) :
    (padded X Y (t + twist σ r)).play =ᶠ[atTop]
      ∑ j, rest u v hc j r *
        (padded (X + ((S j).debit u v r).1) Y (t + (S j).side u v r)).play := by
  filter_upwards [expand u v hc r he] with n hn
  rw [padded, play_add, play_add, Pi.mul_apply, Pi.mul_apply, hn, Finset.sum_apply,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ((S j).debit u v r).1.2 + (t + (S j).side u v r).width =
      (t + twist σ r).width :=
    congrArg Prod.snd (debit_enlarge he (S j) t r 0)
  rw [Pi.mul_apply, Pi.mul_apply, padded, play_add, play_add, Prod.snd_add,
    add_assoc X.2, e, Pi.mul_apply, Pi.mul_apply]
  ring

end Split

public lemma mu_split [DecidableEq K]
    (c : Factorial) {X Y : Rectangle K} {t : Twist P} {r : ℚ≥0}
    (hc : ClosedCover S) (he : σ.s = u.s + v.s)
    (h : ∀ j, Maps (X + ((S j).debit u v r).1) Y (t + (S j).side u v r)) :
    ∀ᶠ F in atTop, imageSubobject (mu c F X Y (t + twist σ r)) ≤
      ⨆ j, imageSubobject (mu c F (X + ((S j).debit u v r).1) Y (t + (S j).side u v r)) := by
  let Z (j) := X + ((S j).debit u v r).1
  let side (j) := padded (Z j) Y (t + (S j).side u v r)
  let delta (X Y : Rectangle K) : Rectangle K := (std Y.1 - std X.1, Y.2 - X.2)
  have hs (j) : ∀ᶠ F in atTop, Receipt F (Split.rest u v hc j r) (delta X (Z j)) := by
    have e : delta X (Z j) = ((S j).debit u v r).1 := by
      simp [delta, Z, Bend.debit, Bar.rent, std_pin (Pole.isPin_H.smul _)]
    rw [e]
    exact Split.paid u v hc j r he
  filter_upwards [pen_lvl P, std_valid X.1, std_valid Y.1,
    eventually_all.mpr (fun j => std_valid (Z j).1), eventually_all.mpr hs,
    eventually_all.mpr (fun j => (h j).padded_fit)] with F hp vx vy vz hs hg
  rw [mu, stamp_congr (Split.partition u v hc r X Y t he)]
  refine stamp_sum_le ?_ ?_
  · intro j _
    have a : Receipt F (side j).play (delta (Z j) Y) := hg j
    apply ((hs j).mul hp a).ready hp vx vy _ _
    simp [delta, sub_add_sub_cancel']
  · intro j _
    have s : Ready c F X (Z j) _ := (hs j).ready hp vx (vz j) le_rfl _
    have g : Ready c F (Z j) Y _ := (hg j).ready hp (vz j) vy le_rfl _
    rw [← s.stamp_comp (hs j).girth g]
    exact le_iSup_of_le j (imageSubobject_comp_le ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
