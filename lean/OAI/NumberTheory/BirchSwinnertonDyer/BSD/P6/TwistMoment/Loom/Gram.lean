module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom.Book

/-!
# The positive gramian

The enlarged gramian has, instead of χ_m(n) χ_l(n), the Jacobi
symbol with the common gcd erased on both sides. This helps
with both positivity and the transform: we do not have extra
cutouts at the primes of that gcd.

We obtain the coarse estimate (for a sufficiently rough list
of rows).
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
open Filter
open scoped Topology Real Complex ComplexConjugate Classical
open Finset

def tail (d r : ℕ+) := if h : d ∣ r then Classical.choose h else 1

variable {d r s l : ℕ+}

lemma tail_mul (h : d ∣ r) : d * tail d r = r := by
  rw [tail,_root_.dite_eq_left h]
  exact (Classical.choose_spec h).symm

lemma tail_ht (h : d ∣ r) : ht d + ht (tail d r) = ht r := by rw [← ht_mul, tail_mul h]

lemma tail_tail (h : d ∣ r) (k : r ∣ s) :
    tail d r * tail r s = tail d s :=
  mul_left_cancel (a := d) (by rw [tail_mul (h.trans k), ← mul_assoc, tail_mul h, tail_mul k])

lemma smaller (h : d ∣ r) (hs : Squarefree r.val) : Squarefree d.val :=
  hs.squarefree_of_dvd (PNat.dvd_iff.mp h)

lemma tail_gcd (h : d ∣ r) (k : d ∣ s) :
    r.gcd s = d ↔ (tail d r).Coprime (tail d s) := by
  have gcd : r.gcd s = d * (tail d r).gcd (tail d s) := by
    nth_rw 1 [← tail_mul h,← tail_mul k]
    exact PNat.coe_inj.mp (Nat.gcd_mul_left ..)
  rw [gcd]
  exact ⟨fun e => mul_left_cancel (e.trans (mul_one d).symm),
    fun e => by unfold PNat.Coprime at e; rw [e,mul_one]⟩

lemma tail_avoid (h : d ∣ r) (k : d ∣ s) (hr : Squarefree r.val) :
    s.Coprime (tail d r) ↔ r.gcd s = d := by
  have cp : d.Coprime (tail d r) := by
    have hh : Squarefree (d * tail d r).val := by rw [tail_mul h]; exact hr
    exact PNat.coprime_coe.mp (Nat.squarefree_mul_iff.mp hh).1
  rw [tail_gcd h k]
  nth_rw 1 [← tail_mul k]
  rw [cp_mul₁, and_iff_right cp]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

def clean (r s : ℕ+) := tail (r.gcd s) r * tail (r.gcd s) s

def feat (r l d : ℕ+) := if d ∣ r then chi (tail d r) l else 0

lemma feat_one (r l : ℕ+) : feat r l 1 = chi r l := by
  have h := tail_mul (one_dvd r)
  rw [one_mul] at h
  rw [feat, _root_.ite_eq_left (one_dvd _), h]

lemma dot (hr : Squarefree r.val) (s l : ℕ+) :
    chi (clean r s) l = ∑ d : Dvs l, conj (feat r l d.1) * feat s l d.1 := by
  let g := r.gcd s
  have gr : g ∣ r := r.gcd_dvd_left s
  have gs : g ∣ s := r.gcd_dvd_right s
  let t : Dvs l := ⟨_,g.gcd_dvd_right l⟩
  have tg : t.1 ∣ g := g.gcd_dvd_left l
  have reduce (d : ℕ+) (hd : d ∣ g) :
      conj (feat r l d) * feat s l d =
        (chi (tail d g) l * chi (tail d g) l) * chi (clean r s) l := by
    rw [feat,feat,_root_.ite_eq_left (hd.trans gr),_root_.ite_eq_left (hd.trans gs),
      show conj (chi (tail d r) l) = chi (tail d r) l by simp [chi]]
    change _ = _ * chi (tail g r * tail g s) _
    rw [← tail_tail hd gr,← tail_tail hd gs,mul_chi,mul_chi,mul_chi]
    ring
  rw [sum_eq_single t]
  · rw [reduce _ tg,chi_sq_one ((tail_avoid tg t.2 (smaller gr hr)).mpr rfl),one_mul]
  · intro d _ hd
    by_cases dr : d.1 ∣ r
    · by_cases ds : d.1 ∣ s
      · have h := PNat.dvd_gcd dr ds
        have z : chi (tail d.1 g) l = 0 := by_contra fun e =>
          hd (Subtype.ext ((tail_avoid h d.2 (smaller gr hr)).mp (chi_ne.mp e)).symm)
        rw [reduce _ h,z,zero_mul,zero_mul]
      · simp [feat,ds]
    · simp [feat,dr]
  · simp

variable {a b η C M N : ℝ}
variable {I J : Type} {m : I → ℕ+} {n : J → ℕ+}

section quadratic

variable [Fintype I]

def energy (m : I → ℕ+) (x : I → ℂ) (l : ℕ+) :=
  ∑ d : Dvs l, ‖∑ i, feat (m i) l d.1 * x i‖^2

lemma leap (m : I → ℕ+) (x : I → ℂ) (l : ℕ+) :
    ‖∑ i, chi (m i) l * x i‖^2 ≤ energy m x l := by
  simp only [← feat_one]
  have h := single_le_sum (f := fun d : Dvs l => ‖∑ i, feat (m i) l d.1 * x i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ (⟨1,one_dvd _⟩ : Dvs l))
  exact h

lemma energy_eq (h : SetUp m M) (x : I → ℂ) (l : ℕ+) :
    (energy m x l : ℂ) = ∑ i, ∑ j,
      conj (x i) * (chi (clean (m i) (m j)) l * x j) := by
  simp only [energy, Complex.ofReal_sum, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, map_sum,map_mul,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [dot (h.sqf i), sum_mul,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

def gram (m : I → ℕ+) (N : ℝ) :=
  fun i j => yarn (clean (m i) (m j)) N

lemma energy_sum (h : SetUp m M) (N : ℝ) (x : I → ℂ) :
    HasSum (fun l : Core => energy m x l.1 * dye (ht l.1 - N))
      (∑ i, ∑ j, conj (x i) * (gram m N i j * x j)).re := by
  have hc : HasSum (fun l : Core => ((energy m x l.1 * dye (ht l.1 - N) : ℝ) : ℂ))
      (∑ i, ∑ j, conj (x i) * (gram m N i j * x j)) := by
    refine (hasSum_sum (fun _ _ => hasSum_sum (fun _ _ =>
      ((yarn_sum ..).mul_right _).mul_left _))).congr_fun (fun l => ?_)
    rw [Complex.ofReal_mul,energy_eq h,sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_mul]
    exact sum_congr rfl (fun j _ => by ring)
  exact Complex.reCLM.hasSum hc

lemma cost_gram [Fintype J] (hm : SetUp m M) (hn : SetUp n N)
    (h : Cost (gram m N) C) :
    Cost (mat m n) ((C+10)/2) := by
  suffices Cost (fun j i => mat m n i j) ((C+10)/2) from this.transpose
  intro x
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) (wt_nonneg _), ?_⟩
  let ι (j : J) : Core := ⟨n j,hn.sqf j⟩
  have hi : Function.Injective ι := fun _ _ e => hn.inj (congrArg Subtype.val e)
  have pos (l : ℕ+) : 0 ≤ energy m x l := (sq_nonneg _).trans (leap ..)
  have hh := sum_le_hasSum (univ.image ι)
    (fun _ _ => mul_nonneg (pos _) (dye_nonneg _)) (energy_sum hm N x)
  rw [sum_image hi.injOn] at hh
  have ht := hh.trans ((Complex.re_le_norm _).trans (h.test (fun i => conj (x i)) x))
  rw [wt_conj] at ht
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right ht (Real.exp_nonneg 10)).trans ?_)
  · rw [sum_mul]
    refine sum_le_sum (fun j _ => (leap m x (n j)).trans ?_)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (pos _) (dye_payment (sub_nonpos.mpr (hn.high j)))
  · rw [mul_pow, sq (rexp _), ← Real.exp_add, add_halves, Real.exp_add]
    exact le_of_eq (by ring)

end quadratic

/-! ## Gcd blocks -/

lemma SetUp.divide (hm : SetUp m M) (h : ∀ i, d ∣ m i) (hd : ht d ≤ M) :
    SetUp (fun i => tail d (m i)) (M-ht d) where
  nonneg := sub_nonneg.mpr hd
  inj := fun i j e => hm.inj
    (((tail_mul (h i)).symm.trans (congrArg (d * ·) e)).trans (tail_mul (h j)))
  sqf i := smaller (dv' (tail_mul (h i))) (hm.sqf i)
  high i := by linarith [tail_ht (h i),hm.high i]

lemma Rows.divide (hm : Rows m M) (h : ∀ i, d ∣ m i) (hd : ht d ≤ M) :
    Rows (fun i => tail d (m i)) (M-ht d) where
  toSetUp := hm.toSetUp.divide h hd
  odd i := odd_down (dv' (tail_mul (h i))) (hm.odd i)

variable {K B : ℝ}

lemma Rough.smaller (h : Rough r K) (e : s ∣ r) : Rough s K := by
  rintro d ⟨k,hd⟩
  exact h d ⟨k,hd.trans (pow_dvd_pow_of_dvd e k)⟩

lemma Band.block (hm : Band m B K) (hd : ht d ≤ B) :
    Band (fun i : Screen m d => tail d (m i.1)) (B-ht d) K where
  toRows := (hm.toRows.sub _).divide (fun i => i.2) hd
  rough i := (hm.rough i.1).smaller (dv' (tail_mul i.2))
  low i := by linarith [tail_ht i.2, hm.low i.1]
  pair i j := by
    have e := hm.pair i.1 j.1
    have f : m i.1 * m j.1 = d^2 * (tail d (m i.1) * tail d (m j.1)) := by
      rw [sq,mul_mul_mul_comm d,tail_mul i.2,tail_mul j.2]
    rwa [f,shade_mul,shade_sq (odd_down i.2 (hm.odd _)),one_mul] at e

lemma block_eq (h : d ∣ r) (k : d ∣ s) (N : ℝ) :
    (if r.gcd s = d then yarn (clean r s) N else 0) =
      mask (tail d r) (tail d s) (yarn (tail d r * tail d s) N) := by
  unfold mask
  split
  · rename_i e
    rw [_root_.ite_eq_left ((tail_gcd h k).mp e), clean, e]
  · rename_i e
    rw [_root_.ite_eq_right (mt (tail_gcd h k).mpr e)]

def shadeBit (m : ℕ+) : Bool := decide (shade m = 1)

lemma shade_bit (or' : Odd r.val) (os : Odd s.val) (e : shadeBit r = shadeBit s) :
    shade r = shade s := by
  rcases shade_pm or' with e₁|e₁ <;> rcases shade_pm os with e₂|e₂ <;>
    simp [shadeBit,e₁,e₂] at e ⊢

namespace Book

variable (w : Book a b η C)
variable [Fintype I] [Fintype J]

include w

lemma gram_cost (g : Fielding M N K) (bnd : Band m B K) (hb : B ≤ M) :
    Cost (gram m N) (target a b M N K + 23*(C+η*N)) := by
  refine ((w.few (bnd.toSetUp.mono (hb.trans g.le))).gcd
    (A := target a b M N K + 22*(C+η*N)) (fun d => ?_)).mono (by linarith)
  cases isEmpty_or_nonempty (Screen m d) with
  | inl h => exact (Cost.zero _).congr (fun i => isEmptyElim i)
  | inr h =>
    obtain ⟨i⟩ := h
    have hd := (ht_le i.2).trans (bnd.high _)
    exact (w.yarn_cost g (bnd.block hd) (by linarith [ht_nonneg d])).congr
      (fun i j => block_eq i.2 j.2 N)

private lemma narrow (g : Fielding M N K) (hm : Rows m B)
    (low : ∀ i, B-1 ≤ ht (m i)) (rough : ∀ i, Rough (m i) K)
    (hb : B ≤ M) (hn : SetUp n N) :
    Cost (mat m n) (target a b M N K / 2 + 13*(C+η*N)) := by
  refine (Cost.patches (fun i => shadeBit (m i))
    (C := (target a b M N K + 23*(C+η*N) + 10)/2) (fun k _ => ?_)).mono ?_
  · have h := hm.sub (fun i => shadeBit (m i) = k)
    have bnd : Band (fun i : {i // shadeBit (m i) = k} => m i.1) B K := by
      refine ⟨h,fun _ => rough _,fun _ => low _, fun i j => ?_⟩
      have e := shade_bit (h.odd i) (h.odd j) (i.2.trans j.2.symm)
      rw [shade_mul,e,← shade_mul,← sq]
      exact shade_sq (h.odd j)
    exact cost_gram h.toSetUp hn (w.gram_cost g bnd hb)
  · linarith [w.big,mul_nonneg w.e0.le g.high]

lemma coarse (g : Fielding M N K) (hm : Rows m M) (rough : ∀ i, Rough (m i) K)
    (hn : SetUp n N) :
    Cost (mat m n) (target a b M N K / 2 + 20*(C+η*N)) := by
  have nn := mul_nonneg w.e0.le g.high
  refine (Cost.patch (pays_dust w.e0) (fun i => bin (m i))
    (target a b M N K / 2 + 15*(C+η*N)) ?_).mono (by linarith [w.dust_fee,w.big])
  rintro k ⟨j,hj⟩
  have hk : (k : ℝ) ≤ N+1 :=
    sub_le_iff_le_add.mp (((bin_bounds hj).1.trans (hm.high j)).trans g.le)
  have h := hm.sub (fun i => bin (m i) = k)
  have sm : Rows (fun i : {i // bin (m i) = k} => m i.1) (min k M) :=
    ⟨⟨le_min (by positivity) g.base,h.inj,h.sqf,
      fun i => le_min (bin_bounds i.2).2 (h.high i)⟩,h.odd⟩
  refine (w.narrow g sm (fun i => ?_) (fun _ => rough _) (min_le_right ..) hn).mono ?_
  · exact (sub_le_sub_right (min_le_left ..) _).trans (bin_bounds i.2).1
  · unfold dust
    linarith [w.big,mul_le_mul_of_nonneg_left hk w.e0.le,w.e1]

end Book

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
