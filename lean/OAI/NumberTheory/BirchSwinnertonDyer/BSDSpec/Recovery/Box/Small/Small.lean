module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Tall
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small squares
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set FP
open Complex (I)

namespace Small

def divisor (M P u : ℕ) := scale M u * (P+1)
def digits (l : ℚ) := bits (bin l)
def radius (M P u : ℕ) (l : ℚ) :=
  bin (constant M P u * l / (32*digits l))

def tune (z : Settings) (y l : ℚ) : Band :=
  { y
    b := radius z.1 z.2.2.1 z.2.2.2 l
    d := radius z.1 z.2.2.1 z.2.2.2 l
    h := digits l / divisor z.1 z.2.2.1 z.2.2.2
    g := z.2.1
    fuel := 1
    core := z.2.2.1 }

abbrev Inputs := Settings × ℚ × ℚ × Tape × Query

@[local fun_prop] theorem digits_fp {α : Type} [Code α] {l : α → ℚ} (h : F l) :
    F (fun i => digits (l i)) := (bin_fast h).bitsZ

theorem fast : Band.Fast (fun i : Inputs => tune i.1 i.2.1 i.2.2.1) := by
  constructor <;> dsimp only [tune,divisor,radius,constant,scale]
  · fun_prop
  · exact bin_fast (by fun_prop)
  · exact bin_fast (by fun_prop)
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop

theorem speed {L v : ℝ} {l : ℚ} (e : exp v = L) (v8 : 8 ≤ v)
    (lo : L/2 ≤ l) (hi : (l:ℝ) ≤ 2*L) :
    v/4 ≤ digits l ∧ (digits l:ℝ) ≤ 4*v := by
  have m := add_one_le_exp v
  have m' : 0 < L := by linarith
  obtain ⟨a,b⟩ := bin_range l (u := L/4) (by linarith) (by linarith) hi
  have p : 0 < bin l := by exact_mod_cast (show (0:ℝ) < bin l by linarith)
  have low : L ≤ 4 * (2:ℝ) ^ digits l := by
    grw [← show (bin l:ℝ) ≤ 2 ^ digits l by
      exact_mod_cast (Nat.lt_log2_self (n := bin l)).le.trans (by simp [digits,bits])]
    linarith
  have high : (2:ℝ) ^ digits l ≤ 4 * L := by
    rw [digits,bits,Int.natAbs_natCast,pow_succ]
    grw [show (2:ℝ) ^ (bin l).log2 ≤ bin l by exact_mod_cast Nat.log2_self_le p.ne']
    linarith
  have ll := log_le_log m' low
  have hh := log_le_log (by positivity) high
  rw [log_mul (by norm_num) (by positivity),log_pow, ←e, log_exp] at ll
  rw [log_mul (by norm_num) m'.ne',log_pow, ←e, log_exp] at hh
  have log4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  constructor <;> nlinarith [log_two_lt_d9,log_two_gt_d9]

theorem radius_bounds {M P u : ℕ} {L v C : ℝ} {l : ℚ}
    (e : exp v = L) (vp : 0 < v) (ec : (constant M P u:ℝ) = C)
    (c : 512 ≤ C) (lo : L/2 ≤ l) (hi : (l:ℝ) ≤ 2*L)
    (z : v/4 ≤ digits l) (z' : (digits l :ℝ) ≤ 4*v) :
    C*L/v/512 ≤ radius M P u l ∧ (radius M P u l:ℝ) ≤ C*L/v/4 := by
  have m := add_one_le_exp v
  have lp : 0 < L := by linarith
  have cp : 0 < C := by linarith
  have lpos : (0:ℝ) < l := by linarith
  have zz : (0:ℝ) < digits l := by linarith
  apply bin_range
  · field_simp; nlinarith
  · push_cast; rw [ec]
    grw [← lo,z']
    field_simp
    norm_num
  · push_cast; rw [ec]
    grw [hi,← z]
    field_simp
    norm_num

theorem slow {d z : ℕ} {v : ℝ} (p : (0:ℝ) < d) (vd : 800*d ≤ v)
    (a : v/4 ≤ z) (b : (z:ℝ) ≤ 4*v) :
    v/(8*d) ≤ ((z/d:ℕ):ℝ) ∧ ((z/d:ℕ):ℝ) ≤ 4*v/d := by
  refine ⟨?_, Nat.cast_div_le.trans (div_le_div_of_nonneg_right b p.le)⟩
  have : (z:ℝ) < ((z/d:ℕ):ℝ)*d + d := by
    exact_mod_cast Nat.lt_div_mul_add (show 0 < d by exact_mod_cast p)
  field_simp
  linarith


theorem core {v d u : ℝ} {p h g : ℕ} (vp : 0 < v) (up : 0 < u)
    (dhi : 4096 * u * (p+1) ≤ d)
    (ch : h ≤ 4*v/d) (gs : (g:ℝ) ≤ v/d) :
    (p:ℝ) ^ (8*h + 4*g) ≤ exp (v/(8*u)) := by
  have dp : 0 < d := lt_of_lt_of_le (by positivity) dhi
  grw [show (p:ℝ) ≤ exp p by linarith [add_one_le_exp (p:ℝ)], ← exp_nat_mul]
  apply exp_le_exp.mpr; push_cast
  grw [ch,gs]
  field_simp; nlinarith

theorem noise {v u h L : ℝ} (e : exp v = L)
    (u10 : 10 ≤ u) (vu : (16*u)^2 ≤ v)
    (hs : h ≤ v/(32*u)) :
    let Z := v/(8*u)
    let k := L ^ (1 - 1/u)
    1 ≤ k ∧ L ≤ k^2 ∧
    k * exp (5*h + Z) ≤ L/v ∧ k * Z * exp (5*h + 3*Z/2) ≤ L/v := by
  intro Z k
  have up : 0 < u := by linarith
  have vp : 0 < v := lt_of_lt_of_le (by positivity) vu
  have lp : 0 < L := by rw [←e]; positivity
  have zp : 0 < Z := by unfold Z; positivity
  have zv : 80*Z ≤ v := by unfold Z; field_simp; linarith
  have hz : h ≤ Z/4 := by unfold Z; exact hs.trans_eq (by field_simp; norm_num)
  have ke : k = exp (v - 8*Z) := by
    unfold k Z
    rw [←e,←exp_mul]
    congr 1
    field_simp
  have vl : v ≤ exp Z := by
    calc
      _ ≤ (Z/2)^2 := by unfold Z; field_simp; nlinarith
      _ ≤ (exp (Z/2))^2 := by gcongr; linarith [add_one_le_exp (Z/2)]
      _ = _ := by rw [sq,← exp_add,add_halves]
  have le : exp (v-Z) ≤ L/v := by
    rw [exp_sub,e]
    exact div_le_div_of_nonneg_left lp.le vp vl
  rw [ke]
  refine ⟨one_le_exp_iff.mpr (by linarith),?_,le_trans ?_ le,le_trans ?_ le⟩
  · rw [←e,sq,← exp_add]; apply exp_le_exp.mpr; linarith
  · rw [← exp_add]; apply exp_le_exp.mpr; linarith
  · calc
      _ ≤ exp (v-8*Z) * exp Z * exp (5*h+3*Z/2) := by gcongr; linarith [add_one_le_exp Z]
      _ ≤ _ := by rw [←exp_add,←exp_add]; apply exp_le_exp.mpr; linarith

theorem divisor_hi {M P u : ℕ} : (4096:ℝ)*u*(P+1) ≤ divisor M P u := by
  unfold divisor scale
  push_cast
  gcongr
  linarith

theorem gain {M P u : ℕ} :
    4096*Lens.bulk M * divisor M P u ≤ (constant M P u:ℝ) ∧
    (800:ℝ)*divisor M P u ≤ constant M P u := by
  rw [show constant M P u = scale M 1 * divisor M P u from rfl,Nat.cast_mul]
  unfold Lens.bulk scale
  push_cast
  constructor <;> gcongr 1 <;> linarith

theorem speed_factors {u v d p C g : ℝ} (up : 10 ≤ u) (pp : 0 ≤ p) (gp : 0 ≤ g)
    (dhi : 4096*u*(p+1) ≤ d) (dc : 800*d ≤ C)
    (cv : C^2*(g+1) ≤ v) :
    0 < d ∧ 512 ≤ C ∧ C ≤ v ∧ (16*u)^2 ≤ v ∧ g ≤ v/d ∧
      4*v/d ≤ v / (32*u) := by
  have du : 4096*u ≤ d := by nlinarith
  have cd : d ≤ C := by linarith
  have dp : 0 < d := by linarith
  have cs : C ≤ C^2 := by nlinarith
  have sq : C^2 ≤ v := by nlinarith
  have vp : 0 < v := by linarith
  have up' : 0 < u := by linarith
  refine ⟨dp,by linarith,cs.trans sq,?_,?_,?_⟩
  · apply le_trans _ sq
    gcongr; linarith
  · rw [le_div_iff₀ dp]
    grw [cd,cs]
    linarith
  · field_simp
    linarith

theorem terrain {L v d C b h price : ℝ} (e : exp v = L) (c : 512 ≤ C)
    (cv : C ≤ v) (dp : 0 < d) (dv : 800*d ≤ v)
    (lo : C*L/v/512 ≤ b) (hi : b ≤ C*L/v/4)
    (ch : v/(8*d) ≤ h) (pass : 4096*price*d ≤ C) :
    100 ≤ h ∧ b+1 ≤ C*L/v ∧ b ≤ L ∧ L/v ≤ b ∧ price*L ≤ b*h := by
  have vp : 0 < v := by linarith
  have vL : v ≤ L := by linarith [add_one_le_exp v]
  have lp : 0 < L := vp.trans_le vL
  have cp : 0 < C := by linarith
  have lev : C ≤ C*L/v := by field_simp; assumption
  have hp : 0 < h := lt_of_lt_of_le (by positivity) ch
  refine ⟨le_trans ?_ ch, by linarith, hi.trans ?_,le_trans ?_ lo,?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · grw [←lo,←ch]
    field_simp
    linarith

theorem square (detectors : Lens.Detectors) : SmallSquares := by
  obtain ⟨f, ff, ok⟩ := detectors
  refine ⟨_, fast.decode ff (d := fun i => i.2.2.2) (by fun_prop), ?_⟩
  intro M g P u Y L C R k hu hi y l co
  let v := log L
  let s : Scene := ⟨M,Y,L,R,R,k,k⟩
  let t := tune (M,g,P,u) y l
  suffices h : t.Margin s 0 (v/(8*u)) from h.ready.reads ok le_rfl
  have u10 : (10:ℝ) ≤ u := by exact_mod_cast hu
  have up : (0:ℝ) < u := by linarith
  have lp : 0 < L := (exp_pos _).trans_le hi
  have e : exp v = L := exp_log lp
  let d := divisor M P u
  have dhi : (4096:ℝ)*u*(P+1) ≤ d := divisor_hi
  have dc : (800:ℝ)*d ≤ C := gain.2
  obtain ⟨dp,c,cv,vu,gs,slow⟩ :=
    speed_factors u10 (by positivity) (by positivity) dhi dc ((le_log_iff_exp_le lp).mpr hi)
  have vp : 0 < v := by change C ≤ v at cv; linarith
  obtain ⟨z,z'⟩ := speed e (c.trans' (by norm_num) |>.trans cv) co.2.1 co.2.2
  obtain ⟨ch,sh⟩ : v/(8*d) ≤ t.h ∧ (t.h:ℝ) ≤ 4*v/d := Small.slow dp (dc.trans cv) z z'
  obtain ⟨rl,rh⟩ : R / 512 ≤ t.b ∧ t.b ≤ R / 4 := radius_bounds e vp rfl c co.2.1 co.2.2 z z'
  obtain ⟨h100,edge,height,large,price⟩ := terrain e c cv dp (dc.trans cv) rl rh ch gain.1
  obtain ⟨k1,fuel,sparse,cost⟩ := noise e u10 vu (sh.trans slow)
  refine ⟨h100,k1,zero_le_one.trans k1,?_,le_rfl,co.1,edge,?_,?_,price,.inl le_rfl,
    core vp up dhi sh gs,(exp_pos _).le,sparse.trans large,cost.trans large⟩
  · change _ ≤ ((1:ℕ):ℝ) * _
    rw [Nat.cast_one,one_mul]
    exact height.trans fuel
  · exact le_trans (le_add_of_nonneg_right zero_le_one) edge
  · exact height.trans (show L ≤ exp L by linarith only [add_one_le_exp L])

end Small

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
