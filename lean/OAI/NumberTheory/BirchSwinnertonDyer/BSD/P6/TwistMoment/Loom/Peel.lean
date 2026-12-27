module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom.Gram

/-!
# Gaining at the ridge

The coarse estimate is the analytic part of the proof. This file
does the remaining bootstrap.

Close to the ridge we peel off a small divisor of each modulus.
This either saves by itself or leaves a rough cofactor, to which
we give an extra gap. The price for partitioning into peeled
groups is exactly within our savings.

Off the ridge we already have enough. Also exploit reciprocity,
then iterate.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
open Filter
open scoped Topology Real Complex ComplexConjugate Classical
open Finset

variable {a b η C M N : ℝ}
variable {I J : Type} {m : I → ℕ+} {n : J → ℕ+}

lemma peel {L : ℝ} (hl : 0 ≤ L) (r : ℕ+) :
    ∃ d, d ∣ r ∧ ht d ≤ 3*L ∧ (ht d < L → Rough (tail d r) (2*L)) := by
  let s := univ.filter (fun d : Dvs r => ht d.1 ≤ 3*L)
  have hs : s.Nonempty :=
    ⟨⟨_,one_dvd _⟩,mem_filter.mpr ⟨mem_univ _,by simpa using (by positivity : 0 ≤ 3*L)⟩⟩
  obtain ⟨d,hd,maximal⟩ := exists_max_image s Subtype.val hs
  refine ⟨_,d.2,(mem_filter.mp hd).2,fun h k hk hn => ?_⟩
  let g := k.gcd (tail d.1 r)
  by_contra! e
  have dvd : d.1 * g ∣ r :=
    dvd_trans (mul_dvd_mul_left _ (k.gcd_dvd_right _)) (dvd_of_eq (tail_mul d.2))
  have high : ht g ≤ ht k := ht_le (k.gcd_dvd_left _)
  have bad : d.1*g ≤ d.1 :=
    maximal ⟨_,dvd⟩ (mem_filter.mpr ⟨mem_univ _,by rw [ht_mul]; linarith⟩)
  have eq := le_antisymm bad (PNat.le_of_dvd (dvd_mul_right ..))
  have t : g = 1 := mul_left_cancel (eq.trans (mul_one _).symm)
  exact hn (hk.eq_one t)

def charge (a t M N : ℝ) := max N (a*M+t*(N-M))

def nextRate (a b t : ℝ) := a - b*t/2

structure Step (a b t : ℝ) : Prop where
  b0 : 0 ≤ b
  bt : b ≤ t
  t8 : t ≤ 1/8
  ta : 1+4*t ≤ a
  a2 : a ≤ 2

variable {t D L : ℝ}

namespace Step

variable (s : Step a b t)
include s

lemma t0 : 0 ≤ t := s.b0.trans s.bt

lemma margin : 1+2*t ≤ nextRate a b t := by
  unfold nextRate
  linarith [s.ta,s.t0,mul_le_mul_of_nonneg_right (s.bt.trans s.t8) s.t0]

lemma far (m0 : 0 ≤ M) (h : M + t*M/2 ≤ N) :
    target a b M N 0 ≤ charge (nextRate a b t) t M N := by
  refine max_le_max le_rfl ?_
  have h1 : 0 ≤ t*M/2 := by have := s.t0; positivity
  have h2 := mul_le_mul_of_nonneg_right s.bt h1
  have h3 := mul_le_mul_of_nonneg_left (show t*M/2 ≤ N-M by linarith) s.t0
  unfold nextRate
  linarith

/-- Either stick or raise the column-scale. -/
lemma near (dl : 0 ≤ D) (dr : D ≤ M) (le : M ≤ N)
    (hL : L = t*M/2) (dh : D ≤ 3*L) (close : N ≤ M+L) :
    ∃ X K, Fielding (M-D) X K ∧ N ≤ X ∧ X ≤ 2*N ∧
      (K = 0 ∨ D < L ∧ K = 2*L) ∧
      D + target a b (M-D) X K ≤ charge (nextRate a b t) t M N := by
  have base := sub_nonneg.mpr dr
  have m0 := dl.trans dr
  have pad : nextRate a b t * M ≤ charge (nextRate a b t) t M N :=
    (le_add_of_nonneg_right (mul_nonneg s.t0 (sub_nonneg.mpr le))).trans (le_max_right ..)
  have ml : M+4*L ≤ nextRate a b t*M := by
    linarith [mul_le_mul_of_nonneg_right s.margin m0]
  have ab : b ≤ a-1 := by linarith [s.t0,s.ta,s.bt]
  subst L
  rcases lt_or_ge D (t*M/2) with small|big
  · have extend := mul_le_mul_of_nonneg_right s.t8 m0
    refine ⟨M-D+t*M,_,⟨base,by linarith,Or.inr ?_⟩,
      by linarith,by linarith,Or.inr ⟨small,rfl⟩,?_⟩
    · ring
    rw [target,add_max]
    refine (max_le (by linarith) ?_).trans pad
    have dwin := mul_nonneg (s.b0.trans ab) dl
    have bwin := mul_nonneg s.b0 (mul_nonneg s.t0 m0)
    unfold nextRate
    linarith
  · refine ⟨N,0,⟨base,by linarith,Or.inl rfl⟩,le_rfl,by linarith,Or.inl rfl,?_⟩
    rw [target,add_max]
    refine (max_le (by linarith) ?_).trans pad
    unfold nextRate
    linarith [mul_le_mul_of_nonneg_right ab dl,mul_le_mul_of_nonneg_left big s.b0]

lemma rent₁ (h : M ≤ N) :
    charge (nextRate a b t) t M N ≤ rent (nextRate a b t) t M N := by
  refine max_le_max (le_max_right ..) ?_
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [mul_le_mul_of_nonneg_right s.t8 (sub_nonneg.mpr h)]

lemma rent₂ (h : M ≤ N) :
    charge (nextRate a b t) t M N ≤ rent (nextRate a b t) t N M := by
  refine max_le_max (le_max_left ..) ?_
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith [mul_le_mul_of_nonneg_right s.margin (sub_nonneg.mpr h)]

end Step

variable {d : ℕ+} [Fintype I] [Fintype J]

lemma divide_left (hd : ∀ i, d ∣ m i)
    (h : Cost (mat (fun i => tail d (m i)) n) C) :
    Cost (mat m n) C := by
  refine ((h.mulRight (fun j => tab_chi d (n j))).congr (fun i j => ?_)).mono (by simp)
  rw [mul_comm]
  simp [mat,← mul_chi,tail_mul (hd i)]

lemma divide_right (hd : ∀ j, d ∣ n j)
    (h : Cost (mat m (fun j => tail d (n j))) C) :
    Cost (mat m n) C := by
  refine ((h.mulLeft (fun i => tab_chi (m i) d)).congr (fun i j => ?_)).mono (by simp)
  simp [mat,← chi_mul,← Nat.cast_mul,← PNat.mul_coe,tail_mul (hd j)]

lemma rough_zero (r : ℕ+) : Rough r 0 := fun _ _ _ => ht_nonneg _

namespace Book

variable (w : Book a b η C) (s : Step a b t)
include w s

lemma direction (hm : Rows m M) (hn : SetUp n N) (le : M ≤ N) :
    Cost (mat m n) (charge (nextRate a b t) t M N / 2 + 50*(C+η*N)) := by
  have nn := mul_nonneg w.e0.le hn.nonneg
  rcases le_total (M+t*M/2) N with far|close
  · refine (w.coarse ⟨hm.nonneg,le,Or.inl rfl⟩ hm (fun _ => rough_zero _) hn).mono ?_
    linarith [s.far hm.nonneg far,w.big]
  let L := t*M/2
  have hl : 0 ≤ L := div_nonneg (mul_nonneg s.t0 hm.nonneg) (by norm_num)
  choose f dv high rough using fun i => peel hl (m i)
  refine (Cost.patch (pays_dusk w.e0) f
    (charge (nextRate a b t) t M N / 2 + 45*(C+η*N)) ?_).mono
      (by linarith [w.dusk_fee,w.big])
  rintro d ⟨i,hid⟩
  have dr : ht d ≤ M := hid ▸ (ht_le (dv i)).trans (hm.high i)
  obtain ⟨X,K,g,left,right,gap,win⟩ :=
    s.near (ht_nonneg d) dr le (L := L) rfl (hid ▸ high i) close
  have hd (j : {j // f j = d}) : d ∣ m j.1 := by have h := dv j.1; rwa [j.2] at h
  refine (divide_left hd (w.coarse g ((hm.sub _).divide hd dr) ?_ (hn.mono left))).mono ?_
  · intro j
    rcases gap with rfl|⟨lt,rfl⟩
    · exact rough_zero _
    · have p := rough j.1
      rw [j.2] at p
      exact p lt
  · unfold dusk
    linarith [mul_le_mul_of_nonneg_left (dr.trans le) w.e0.le,
      mul_le_mul_of_nonneg_left right w.e0.le,w.big]

lemma back_odd (hm : Rows m M) (hn : Rows n N) (le : N ≤ M) :
    Cost (mat m n) (charge (nextRate a b t) t N M / 2 + 50*(C+η*M)+1) := by
  apply Cost.patches (fun i => shadeBit (m i))
  rintro k ⟨i,hi⟩
  refine ((((w.direction s hn (hm.toSetUp.sub _) le).transpose).mulRight
    (fun j => tab_chi (n j) (shade (m i)))).congr (fun l j => ?_)).mono (by simp)
  unfold mat
  rw [chi_rec (hm.odd l.1) (hn.odd j),
    shade_bit (hm.odd l.1) (hm.odd i) (l.2.trans hi.symm), mul_comm]

lemma back (hm : Rows m M) (hn : SetUp n N) (le : N ≤ M) :
    Cost (mat m n) (charge (nextRate a b t) t N M / 2 + 50*(C+η*M)+1+1) := by
  suffices Cost (fun j i => mat m n i j)
      (charge (nextRate a b t) t N M / 2 + 50*(C+η*M)+1+1) from this.transpose
  let f j := decide (2 ∣ n j)
  apply Cost.patches f
  rintro (_|_) ⟨j,hj⟩
  · refine (w.back_odd s hm ⟨hn.sub _,fun k => ?_⟩ le).transpose
    have nd : ¬ 2 ∣ n k.1 := of_decide_eq_false k.2
    exact Nat.not_even_iff_odd.mp
      (mt even_iff_two_dvd.mp (fun e => nd (PNat.dvd_iff.mpr e)))
  · have hd (k : {k // f k = true}) : 2 ∣ n k.1 := of_decide_eq_true k.2
    have smaller := (hn.sub _).divide hd ((ht_le (hd ⟨_,hj⟩)).trans (hn.high j))
    refine (divide_right hd (w.back_odd s hm
      ⟨smaller.mono (sub_le_self _ (ht_nonneg _)), fun k => ?_⟩ le)).transpose
    have h : Squarefree (2 * tail 2 (n k.1)).val := by rw [tail_mul (hd k)]; exact hn.sqf _
    exact Nat.coprime_two_left.mp (Nat.squarefree_mul_iff.mp h).1

end Book

lemma improve (h : Good a b) (s : Step a b t) : Good (nextRate a b t) t := by
  intro ε he
  let η := min (ε/50) (1/8)
  obtain ⟨C,w⟩ := h.book (by linarith [s.ta,s.t0]) s.a2 s.b0 (by linarith [s.bt,s.t8])
    (η := η) (lt_min (by positivity) (by norm_num)) (min_le_right ..)
  have e : 50*η ≤ ε := by linarith [show η ≤ ε/50 from min_le_left ..]
  refine ⟨50*C+2, ?_⟩
  intro I J _ _ m n M N hm hn
  rcases le_total M N with l|l
  · refine (w.direction s hm hn l).mono ?_
    linarith [s.rent₁ l,mul_le_mul_of_nonneg_right e hn.nonneg,mul_nonneg he.le hm.nonneg]
  · refine (w.back s hm hn l).mono ?_
    linarith [s.rent₂ l,mul_le_mul_of_nonneg_right e hm.nonneg,mul_nonneg he.le hn.nonneg]

lemma settled (t0 : 0 < t) (t8 : t ≤ 1/8) :
    ∃ a, 1 ≤ a ∧ a ≤ 1+4*t ∧ Good a t := by
  have h0 : Good 2 t := by
    have s : Step 2 0 t := ⟨le_rfl,t0.le,t8,by linarith,le_rfl⟩
    rw [show (2:ℝ) = nextRate 2 0 t by simp [nextRate]]
    intro η he
    exact improve good_start s he
  by_contra! no
  let R (n : ℕ) := 2 - n*(t*t/2)
  have h (n : ℕ) : 1 ≤ R n ∧ Good (R n) t := by
    induction n with
    | zero => rw [show R 0 = 2 by simp [R]]; exact ⟨by norm_num,h0⟩
    | succ n ih =>
      have s : Step (R n) t t :=
        ⟨t0.le,le_rfl,t8,(not_le.mp (fun e => no _ ih.1 e ih.2)).le,
          sub_le_self _ (by positivity)⟩
      rw [show R (n+1) = nextRate (R n) t t by unfold nextRate R; push_cast; ring]
      exact ⟨by linarith [s.margin],improve ih.2 s⟩
  obtain ⟨n,e⟩ := exists_nat_gt (1/(t*t/2))
  rw [div_lt_iff₀ (by positivity)] at e
  have hn := (h n).1
  unfold R at hn; linarith

lemma optimal {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ {I J : Type} [Fintype I] [Fintype J] {m : I → ℕ+} {n : J → ℕ+} {M N : ℝ},
    Rows m M → SetUp n N → Cost (mat m n) (C+(1/2+ε)*max M N) := by
  let t := min (ε/4) (1/8)
  have t0 : 0 < t := lt_min (by positivity) (by norm_num)
  have t4 : 4*t ≤ ε := by linarith [show t ≤ ε/4 from min_le_left ..]
  obtain ⟨a,a1,a2,g⟩ := settled t0 (min_le_right ..)
  obtain ⟨C,h⟩ := g t0
  refine ⟨C,?_⟩
  intro I J _ _ m n M N hm hn
  let R := max M N
  have mr : M ≤ R := le_max_left ..
  have nr : N ≤ R := le_max_right ..
  have r0 := hm.nonneg.trans mr
  have h1 : rent a t M N ≤ a*R := by
    refine max_le (le_mul_of_one_le_left r0 a1) ?_
    linarith [mul_le_mul_of_nonneg_left mr (sub_nonneg.mpr a1),mul_nonneg t0.le (abs_nonneg (N-M))]
  refine (h hm hn).mono ?_
  change _ ≤ C + _ * R
  linarith [mul_le_mul_of_nonneg_right a2 r0,mul_le_mul_of_nonneg_right t4 r0,
    mul_le_mul_of_nonneg_left (add_le_add mr nr) t0.le]

lemma of_square_sum {I : Finset ℕ+} {x : ℕ+ → ℂ}
    (h : ∑ i ∈ I, ‖x i‖^2 ≤ rexp (2*C)) :
    wt (fun i : I => x i.1) ≤ rexp C := by
  rw [← sum_attach,two_mul,Real.exp_add,← sq] at h
  exact Real.sqrt_le_iff.mpr ⟨by positivity,h⟩

lemma bill {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, ∀ {M N : ℝ},
    0 ≤ M → 0 ≤ N →
    ∀ (I J : Finset ℕ+) (a b : ℕ+ → ℂ) {A B : ℝ},
    (∀ m ∈ I, Odd m.val ∧ Squarefree m.val ∧ ht m ≤ M) →
    (∀ n ∈ J, Squarefree n.val ∧ ht n ≤ N) →
    ∑ m ∈ I, ‖a m‖^2 ≤ Real.exp (2*A) →
    ∑ n ∈ J, ‖b n‖^2 ≤ Real.exp (2*B) →
    Tab (∑ m ∈ I, ∑ n ∈ J, a m * b n * chi m n) (A+B+C+(1/2+ε)*max M N) := by
  obtain ⟨C,h⟩ := optimal he
  refine ⟨C,?_⟩
  intro M N hm hn I J a b A B hi hj ha hb
  have i : Rows (fun i : I => i.1) M :=
    ⟨⟨hm,Subtype.val_injective,fun i => (hi _ i.2).2.1,fun i => (hi _ i.2).2.2⟩,
      fun i => (hi _ i.2).1⟩
  have j : SetUp (fun j : J => j.1) N :=
    ⟨hn,Subtype.val_injective,fun j => (hj _ j.2).1,fun j => (hj _ j.2).2⟩
  have e : (∑ m ∈ I, ∑ n ∈ J, a m * b n * chi m n) =
      ∑ m : I, ∑ n : J, a m.1 * (chi m.1 n.1 * b n.1) := by
    rw [← sum_attach]
    refine sum_congr rfl (fun m _ => ?_)
    rw [← sum_attach]
    exact sum_congr rfl (fun n _ => by ring)
  rw [e]
  refine ((h i j).test (fun m => a m.1) (fun n => b n.1)).trans ?_
  rw [show A+B+C+(1/2+ε)*max M N = A+((C+(1/2+ε)*max M N)+B) by ring,
    Real.exp_add A,Real.exp_add _ B]
  exact mul_le_mul (of_square_sum ha)
    (mul_le_mul_of_nonneg_left (of_square_sum hb) (by positivity))
    (mul_nonneg (by positivity) (wt_nonneg _)) (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
