module
public import OAI.NumberTheory.BSD.RADCOM.C15.Support
public import OAI.NumberTheory.BSD.RADCOM.C15.Tick
import OAI.NumberTheory.BSD.RADCOM.C15.ShortCharge
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
import OAI.NumberTheory.BSD.RADCOM.Mix.RayEnergy
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Forcing a coordinate

With no candidate to give support, the key cheap cut stays alive
throughout successive ticks, long enough to incur a contradictory
total loss.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open C15 LitMult Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter

section
variable {T : Tower} {W : Coh} [W.Zonal] {a : ℕ}
  {M : Mix T W a} {v : W.Place} {R : ℝ} {c : ℚ} {f k x y : Post a}

namespace Found

private structure Trial (b : M.Found v R c f k x y) where
  d : Coord
  no : ¬ ∃ α, b.Located d α
  ρ : ℝ
  rho_pos : 0 < ρ
  l : ℕ
  F : Form
  supply : ∀ q ∈ F.S, b.Ranging ρ q
  long : b.n₀ ≤ l
  long_q : ∀ q ∈ F.S, q.val * b.n₀ ≤ l
  stop : NoChain 0.0001 ρ (Form.cost T.E) R ((c:ℝ)^2) F.S b.n₀ F.L l

variable {b : M.Found v R c f k x y}

namespace Trial
variable (t : Trial b)

abbrev N := 2*t.l
abbrev m := b.mK t.N

def shape (j : ℕ) : HMat ℕ :=
  (t.m : ℚ) • k.ray c - (j : ℚ) • k.sq

def w (j : ℕ) : ℚ := t.m - (j : ℚ)

abbrev obj (j : ℕ) := M.obj k.fr (t.shape j)

def cut : ℕ → W.G.Back.Cut
  | 0 => b.key t.N
  | j+1 => (M.tickShort t.F t.d k (t.shape j)).map (cut j)

def duration (q : Nat.Primes) := t.ρ * logPrime q

def deg (j : ℕ) := -W.cost (t.obj j) (t.cut j)

def rank := len (b.key t.N)

def fee (j : ℕ) (q : Nat.Primes) :=
  let v := W.place q
  let h := t.duration q
  W.bmass (v.bar h (t.obj j) (t.cut j) ⊓
    (M.redShort v h k.fr (t.shape j) k.sq (tick t.F t.d k T.E)).ker)

variable {j : ℕ}

lemma nn (q) : 0 ≤ t.duration q := mul_nonneg t.rho_pos.le (logPrime_pos q).le

lemma le_N : t.l ≤ t.N := Nat.le_mul_of_pos_left _ (by decide)

lemma N_big : b.n₀ ≤ t.N := t.long.trans t.le_N

lemma cheap : M.Cheap R c k t.N t.m (b.key t.N) := b.key_cheap t.N_big

lemma lower : 2*t.l ≤ t.m := t.cheap.lower

lemma upper : t.m ≤ 4*t.l := by
  convert t.cheap.upper using 1
  unfold N
  omega

lemma wide (hj : j ≤ t.l) : t.l ≤ t.w j := by
  rw [w, le_sub_iff_add_le]
  exact_mod_cast (show t.l+j ≤ t.m by have := t.lower; omega)

lemma large (hj : j ≤ t.l) : 20 < t.w j :=
  b.twenty.trans_le ((Nat.cast_le.mpr t.long).trans (t.wide hj))

lemma lt_m (hj : j ≤ t.l) : (j : ℚ) < t.m :=
  sub_pos.mp (lt_trans (by norm_num) (t.large hj))

lemma ok (hj : j ≤ t.l) : k.OK (t.shape j) (t.w j) :=
  k.ok_ray_sub c (t.lt_m hj)

lemma fits (hj : j ≤ t.l) : k.fr.Fits (t.shape j) k.sq :=
  fits_tick (t.ok hj) (lt_trans (by norm_num) (t.large hj))

lemma room {r : ℕ} (h : j+r ≤ t.l) : r < t.w j := by
  rw [w, lt_sub_iff_add_lt']
  exact_mod_cast (show j+r < t.m by exact_mod_cast t.lt_m h)

lemma start : t.shape 0 = (b.courtK t.N).shape := by
  rw [shape, Nat.cast_zero, zero_smul, sub_zero]

lemma next (j) : t.shape (j+1) = t.shape j - k.sq := by
  rw [shape, Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← sub_sub, shape]

lemma w_next (j) : t.w (j+1) = t.w j - 1 := by simp [w,sub_sub]

lemma initial : W.Regular (t.obj 0) (t.cut 0) := by
  rw [obj,t.start,cut]
  exact t.cheap.toRegular

lemma lower_deg : -R * t.m * t.rank ≤ t.deg 0 := by
  rw [deg,obj,t.start,cut,neg_mul,neg_mul,neg_le_neg_iff]
  exact t.cheap.cost

variable [Arithmetic]

lemma good : Good k.sq (tick t.F t.d k T.E) (Form.cost T.E) :=
  tick_good ..

section
variable [M.Alignment]

omit [M.Alignment] in
lemma adm : Adm ((1:ℚ) • k.sq) (tick t.F t.d k T.E) := by
  rw [one_smul]
  exact t.good.adm

lemma bond (hj : j ≤ t.l) : b.Bond (t.shape j) (t.cut j) := by
  induction j with
  | zero =>
    rw [t.start,cut]
    exact b.bond_key t.N_big
  | succ j ih =>
    have h := Nat.le_of_lt hj
    rw [t.next,cut]
    intro n
    simpa only [one_smul] using Bond.step (ih h) (t.ok h) zero_le_one
      (lt_trans (by norm_num) (t.large h)) t.adm

lemma clear (hj : j ≤ t.l) : b.Clear t.N k (t.shape j) (t.w j) (t.cut j) := by
  induction j with
  | zero =>
    rw [t.start,w,Nat.cast_zero,sub_zero,cut]
    exact b.clear_key t.N
  | succ j ih =>
    have h := Nat.le_of_lt hj
    rw [t.next,t.w_next,cut]
    intro n
    simpa only [one_smul] using Clear.step (ih h) (t.ok h) zero_le_one t.adm

end

variable [M.Action] [BackAPI] [BackLocal]

section
variable [M.Alignment] [M.Transfer]

lemma step (hj : j ≤ t.l) (r : W.Regular (t.obj j) (t.cut j)) :
    W.Regular (t.obj (j+1)) (t.cut (j+1)) ∧
    len (t.cut (j+1)) = len (t.cut j) ∧
    t.deg j + ∑ q ∈ t.F.S, t.fee j q ≤ t.deg (j+1) + Form.cost T.E * len (t.cut j) := by
  have h := Bond.tick t.F t.d (t.bond hj) (t.ok hj)
    (lt_trans (by norm_num) (t.large hj)) t.no
  rw [deg,deg,obj,t.next,cut]
  exact M.charge_short r (t.fits hj) t.good h t.F.S t.duration t.nn

lemma regular (hj : j ≤ t.l) : W.Regular (t.obj j) (t.cut j) := by
  induction j with
  | zero => exact t.initial
  | succ j ih =>
    have h := Nat.le_of_lt hj
    exact (t.step h (ih h)).1

lemma len_eq (hj : j ≤ t.l) : len (t.cut j) = t.rank := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := Nat.le_of_lt hj
    exact (t.step h (t.regular h)).2.1.trans (ih h)

lemma upper_deg [M.Energy] : t.deg t.l ≤ (c:ℝ)^2 * t.m * t.rank := by
  have r := t.regular le_rfl
  let m : ℝ := t.m
  let l : ℝ := t.l
  have low : 2*l ≤ m := by unfold l m; exact_mod_cast t.lower
  have pos : 0 < l := by unfold l; exact_mod_cast b.n_pos.trans_le t.long
  have semi : W.Semi (t.obj t.l) (-m*l/(m-l)*(c:ℝ)^2) := by
    simpa only [Rat.cast_natCast, obj, shape, m,l] using (M.semi_ray_sub k c (t.lt_m le_rfl))
  have s := semi.le r.reg
  rw [r.len_orth] at s
  rw [deg,cost,semi.eq,← t.len_eq le_rfl]
  have d : m*l/(m-l) ≤ m := by
    rw [div_le_iff₀ (by linarith : 0 < m-l)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  apply le_trans (b := (c:ℝ)^2 * (m*l/(m-l)) * len (t.cut t.l))
  · rw [neg_mul,neg_div] at s ⊢
    linarith only [s]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (sq_nonneg _)) (Cut.len_nonneg _)

end

variable [M.Laws]

abbrev bar (q : Nat.Primes) (j) :=
  (W.place q).bar (t.duration q) (t.obj j) (t.cut j)

def through (q : Nat.Primes) (j r : ℕ) :=
  M.redShort (W.place q) (t.duration q) k.fr (t.shape j)
    ((r : ℚ) • k.sq) (tick t.F t.d k T.E ^ r)

/-- The block kernel length is at most the sum of the fees. -/
lemma bound (q : Nat.Primes) {r} (h : j+r ≤ t.l) {X}
    (hx : X ≤ t.bar q j) (kill : X ≤ (t.through q j r).ker) :
    W.bmass X ≤ ∑ i ∈ Finset.range r, t.fee (j+i) q := by
  induction r generalizing j X with
  | zero =>
    rw [add_zero] at h
    rw [through,Nat.cast_zero,zero_smul,pow_zero,M.redShort_one q (t.nn q) (t.ok h).ok,
      Ob.ker_id,le_bot_iff] at kill
    simp [kill]
  | succ r ih =>
    let g := M.redShort (W.place q) (t.duration q) k.fr (t.shape j)
      k.sq (tick t.F t.d k T.E)
    have hj : j ≤ t.l := by omega
    have h' : j+1+r ≤ t.l := by omega
    have hz := (W.place q).bar_le (t.duration q) (t.obj j) (t.cut j)
    have comp : t.through q j (r+1) = t.through q (j+1) r ⊚ g := by
      have fit := (t.ok (j := j+1) (by omega)).fits (t.room h')
      rw [t.next] at fit
      rw [through, Nat.cast_add, Nat.cast_one, add_comm _ (1:ℚ), add_smul, one_smul, pow_succ',
        M.redShort_mul q (t.nn q) (t.fits hj) fit t.good.adm (period_adm ..),
        ← t.next]
      rfl
    rw [comp,Arr.ker_comp (by simp [g,through,t.next])] at kill
    have next_kill : g.map X ≤ (t.through q (j+1) r).ker :=
      Arr.map_le_iff_inf_le_comap.mpr (inf_le_left.trans kill)
    have next_le : g.map X ≤ t.bar q (j+1) := by
      rw [bar,obj,t.next,cut]
      exact (Arr.map_mono g hx).trans
        (M.map_redShort_bar_le q (t.nn q) (t.fits hj) t.good.adm _)
    have fee' : W.bmass (X ⊓ g.ker) ≤ t.fee j q :=
      ((W.place q).strict_bred (t.nn q) _).mono_le (inf_le_left.trans hz)
        (inf_le_inf hx le_rfl)
    rw [← W.bmass.map g (by unfold g; rw [M.src_redShort]; exact hx.trans hz),
      Finset.sum_range_succ',add_zero]
    refine add_le_add ((ih h' next_le next_kill).trans ?_) fee'
    exact Finset.sum_le_sum fun i _ => by rw [add_assoc,add_comm 1 i]

variable [M.Alignment] [M.Transfer]

lemma charge_block {q} (hq : q ∈ t.F.S) (h : j + block b.n₀ t.F.L q ≤ t.l) :
    0.0001 * (t.rank * t.duration q) ≤
      ∑ i ∈ Finset.range (block b.n₀ t.F.L q), t.fee (j+i) q := by
  have hj : j ≤ t.l := by omega
  obtain ⟨s,rfl,hs,sp⟩ := t.supply q hq
  have wide : s.q.val * (b.n₀ : ℚ) ≤ t.w j :=
    le_trans (by exact_mod_cast t.long_q s.q hq) (t.wide hj)
  have caught := sp t.d (t.ok hj) (t.clear hj) ((t.long_q _ hq).trans t.le_N) wide
  have fee := caught.period t.F t.d hq b.n_pos (t.ok hj) wide (t.room h)
  rw [t.len_eq hj,Session.bar,Session.ker,Session.arr,hs] at fee
  exact fee.trans (t.bound s.q h inf_le_left inf_le_right)

include t in
lemma impossible [M.Energy] : False := by
  apply t.stop t.rank t.m t.deg t.fee _ t.upper t.lower_deg t.upper_deg
  · intro j hj
    rw [← t.len_eq hj.le]
    exact (t.step hj.le (t.regular hj.le)).2.2
  · exact fun _ h _ => t.charge_block h
  · simpa [rank] using strictMono_len (bot_lt_iff_ne_bot.mpr t.cheap.ne_bot)

end Trial

variable [Arithmetic] [M.Action] [BackAPI] [BackLocal]
  [M.Laws] [M.Alignment] [M.Transfer] [M.Energy]

lemma locate (r : 0 < R) {ρ} (pos : 0 < ρ)
    (ev : ∀ᶠ q in cofinite, b.Ranging ρ q) (d : Coord) :
    ∃ α, b.Located d α := by
  by_contra no
  obtain ⟨L,-,S,supply,⟨h,g,small⟩,freq⟩ :=
    exists_noChain (Form.cost T.E) (by norm_num : (0:ℝ)<0.0001) pos r.le
      (sq_nonneg (c:ℝ)) b.n_pos ev
  let F : Form := ⟨S,L,h,g,small⟩
  let bound := max b.n₀ (S.sup fun q => q.val * b.n₀)
  obtain ⟨l,stop,hl⟩ := (freq.and_eventually (eventually_ge_atTop bound)).exists
  have t : Nonempty (Trial b) :=
    ⟨⟨d,no,ρ,pos,l,F,supply,(le_max_left ..).trans hl,
      fun _ hq => (Finset.le_sup hq).trans ((le_max_right ..).trans hl),stop⟩⟩
  obtain ⟨t⟩ := t
  exact t.impossible

include b in
public lemma support (r : 0 < R) (xy : x.Apart y) (cmp : M.Comparable v R c x y) :
    M.SupportedAt f R c := by
  obtain ⟨ρ,pos,ev⟩ := b.exists_ranging xy cmp
  exact b.finish ev (locate r pos ev)

end Found
end

public theorem provideSupport [Arithmetic] [BackAPI] [BackLocal] [AlignAPI] :
    SupportThm where
  support := by
    intros
    rename_i r xy cmp prop
    obtain ⟨b⟩ := prop
    exact Found.support (b := b) r xy cmp

end OAI.NumberTheory.BSD.RADCOM.Mix
