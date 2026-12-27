module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Factors

/-!
# Inductive bookkeeping and the two-face estimate

We use the asymmetric schedule `rent`. In effect the third branch
is a ridge with a small downward corner along X = R; after dualization
the linear X−R will cancel. `Book` records a single instance of
`Good` at the chosen small loss η, also keeping track of other
constants. All the objects in question (sieve, scales, parameters)
can vary **after** we have our book.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
open Filter
open scoped Topology Real Complex ComplexConjugate Classical
open Finset

variable {a b η C M N : ℝ}
variable {I J : Type} {m : I → ℕ+} {n : J → ℕ+}

def rent (a b R X : ℝ) :=
  max (max R X) (a*R - b*|X-R| + X - R)

structure SetUp (m : I → ℕ+) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  inj : Function.Injective m
  sqf (i) : Squarefree (m i).val
  high (i) : ht (m i) ≤ M

structure Rows (m : I → ℕ+) (M : ℝ) : Prop extends SetUp m M where
  odd (i) : Odd (m i).val

lemma SetUp.sub (h : SetUp m M) (w : I → Prop) :
    SetUp (fun i : Subtype w => m i.1) M :=
  ⟨h.nonneg,h.inj.comp Subtype.val_injective,fun _ => h.sqf _,fun _ => h.high _⟩

lemma Rows.sub (h : Rows m M) (w : I → Prop) :
    Rows (fun i : Subtype w => m i.1) M :=
  ⟨h.toSetUp.sub w,fun _ => h.odd _⟩

lemma SetUp.mono (h : SetUp m M) (e : M ≤ N) : SetUp m N :=
  ⟨h.nonneg.trans e,h.inj,h.sqf,fun i => (h.high i).trans e⟩

lemma SetUp.card [Fintype I] (h : SetUp m M) : (Fintype.card I : ℝ) ≤ rexp M :=
  card_region univ m h.inj.injOn (fun i _ => h.high i)

def mat (m : I → ℕ+) (n : J → ℕ+) := fun i j => chi (m i) (n j)

def Lease (a b η C : ℝ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {m : I → ℕ+} {n : J → ℕ+} {M N : ℝ},
    Rows m M → SetUp n N → Cost (mat m n) (rent a b M N / 2 + C + η*(M+N))

def Good (a b : ℝ) :=
  ∀ {η : ℝ}, 0 < η → ∃ C, Lease a b η C

lemma good_start : Good 2 0 := by
  intro η he
  refine ⟨0, ?_⟩
  intro I J _ _ m n M N hm hn
  refine (Cost.trivial (fun _ _ => tab_chi ..) hm.card hn.card).mono ?_
  have h : M+N ≤ rent 2 0 M N := le_trans (by linarith) (le_max_right ..)
  linarith [mul_nonneg he.le (add_nonneg hm.nonneg hn.nonneg)]

def dust (η : ℝ) (i : ℕ) := -η*i
def dustPair (η : ℝ) (i : ℕ × ℕ) := dust η i.1 + dust η i.2
def dusk (η : ℝ) (i : ℕ+) := (-1-η)*ht i

def Quick (x C : ℝ) :=
  ∀ z : ℂ, z.re = x → Tab (ink z) (C - 2*wind z.im)

lemma quick_eventually {x : ℝ} (hx : 0 < x) : ∀ᶠ C in atTop, Quick x C := by
  obtain ⟨C,h⟩ := ink_rapid hx
  filter_upwards [eventually_ge_atTop C] with c hc z e
  exact (h z e).mono (by linarith)

structure Book (a b η C : ℝ) : Prop where
  a1 : 1 ≤ a
  a2 : a ≤ 2
  b0 : 0 ≤ b
  b1 : b ≤ 1
  e0 : 0 < η
  e1 : η ≤ 1/8
  big : 100 ≤ C
  lease : Lease a b η C
  thin : Quick (2*η) C
  thick : Quick (2*η+1) C
  medium : Quick ((1+η)/2) C
  dust_fee : fee (dust η) ≤ C
  pair_fee : fee (dustPair η) ≤ C
  dusk_fee : fee (dusk η) ≤ C
  divisor (r : ℕ+) : (Fintype.card (Dvs r) : ℝ) ≤ rexp (C+η*ht r)
  tops (r : ℕ+) (D : ℕ) : (Fintype.card (Tops r D) : ℝ) ≤ rexp (C+η*ht r + η*D)

lemma divisor_eventually (he : 0 < η) :
    ∀ᶠ C in atTop, ∀ r : ℕ+, (Fintype.card (Dvs r) : ℝ) ≤ rexp (C+η*ht r) := by
  obtain ⟨C,h⟩ := tau_exp he
  filter_upwards [eventually_ge_atTop C] with c hc r
  refine le_trans (Nat.cast_le.mpr (card_fee (α := Dvs r) univ _
    Subtype.val_injective.injOn r (fun d _ => d.2))) ((h r).trans ?_)
  gcongr

lemma tops_eventually (he : 0 < η) :
    ∀ᶠ C in atTop, ∀ (r : ℕ+) (D : ℕ),
      (Fintype.card (Tops r D) : ℝ) ≤ rexp (C+η*ht r + η*D) := by
  obtain ⟨C,h⟩ := sparse_soft (neg_neg_of_pos he) he
  filter_upwards [eventually_ge_atTop C] with c hc r D
  rw [← sub_neg_eq_add, Real.exp_sub, le_div_iff₀ (by positivity)]
  have hh := (h r).1.fee_inj (d := fun _ : Tops r D => -(η*D)) _ Subtype.val_injective
    (fun d => by
      have := (bin_bounds d.2).2
      rw [neg_mul]; gcongr)
  refine le_trans ?_ (hh.trans ((h r).2.trans ?_))
  · simp [fee, tsum_fintype]
  · gcongr

lemma Good.book (g : Good a b) (a1 : 1 ≤ a) (a2 : a ≤ 2) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (he : 0 < η) (he' : η ≤ 1/8) : ∃ C, Book a b η C := by
  obtain ⟨C,h⟩ := g he
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 100,
    quick_eventually (x := 2*η) (by positivity),
    quick_eventually (x := 2*η+1) (by positivity),
    quick_eventually (x := (1+η)/2) (by positivity),
    eventually_ge_atTop (fee (dust η)), eventually_ge_atTop (fee (dustPair η)),
    eventually_ge_atTop (fee (dusk η)), divisor_eventually he, tops_eventually he]
    with c hc big k l j d f e dv tp
  refine ⟨a1,a2,b0,b1,he,he',big,?_,k,l,j,d,f,e,dv,tp⟩
  intro _ _ _ _ _ _ _ _ hm hn
  exact (h hm hn).mono (by linarith)

lemma pays_dust (he : 0 < η) : Pays (dust η) :=
  (summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos he))).congr (fun n => by rw [← Real.exp_nat_mul,dust,mul_comm])

lemma pays_pair (he : 0 < η) : Pays (dustPair η) :=
  (pays_dust he).prod (pays_dust he)

lemma pays_dusk (he : 0 < η) : Pays (dusk η) :=
  pays_ht _ (by linarith)

namespace Book
variable (w : Book a b η C)
include w

lemma few (h : SetUp m M) : Few m (C+η*M) := by
  have := w.e0
  intro i
  refine (w.divisor _).trans ?_
  gcongr
  exact h.high i

lemma crude (q : ℕ+) (N : ℝ) :
    Tab (yarn q N) (N+η*N+2*C) := by
  rw [← (yarn_sum ..).tsum_eq]
  refine (((pays_dusk w.e0).sub _).total (N+η*N+C) (fun n => ?_)).mono ?_
  · refine ((tab_chi ..).mul ((dye_line (a := (1+η)/2) (by linarith [w.e0]) _).tab
      (C-(1+η)*(ht n.1-N)) (fun z e =>
        ((w.medium z e).mul (tab_pw ..)).mono (by rw [e]; linarith)))).mono ?_
    unfold dusk
    linarith
  · have h := (pays_dusk w.e0).fee_inj (d := fun n : Core => dusk η n.1) _
      Subtype.val_injective (fun _ => le_rfl)
    linarith [w.dusk_fee]

end Book

/-! ## Numerics

In a rectangle keep a gap K, chosen to be zero or exactly the
disparity N−M. This gap will also be a roughness parameter.
-/

variable {R K D E V X : ℝ}

structure Fielding (M N K : ℝ) : Prop where
  base : 0 ≤ M
  le : M ≤ N
  gap : K = 0 ∨ K = N-M

def target (a b M N K : ℝ) := max N (a*M-b*K)

lemma Fielding.high (h : Fielding M N K) : 0 ≤ N := h.base.trans h.le

lemma Fielding.shift (h : Fielding M N K)
    (d0 : 0 ≤ D) (e0 : 0 ≤ E) (hd : D = 0 ∨ K ≤ D) (he : E = 0 ∨ K ≤ E)
    (hv : V = N-2*D-2*E) : K ≤ |V-M| := by
  rcases h.gap with rfl|rfl
  · positivity
  have pos := le_abs_self (V-M)
  have neg := neg_le_abs (V-M)
  rcases hd with rfl|l
  · rcases he with rfl|l <;> linarith
  linarith

namespace Book
variable (w : Book a b η C)
include w

lemma primal (r0 : 0 ≤ R) (hv : V ≤ 0) : rent a b R V ≤ R := by
  have h := mul_nonneg w.b0 (abs_nonneg (V-R))
  exact max_le (max_le le_rfl (hv.trans r0))
    (by linarith [mul_le_mul_of_nonneg_right w.a2 r0])

lemma dual (hr : R ≤ M) (hm : M ≤ N) (hv : V ≤ N)
    (hg : K ≤ |V-M|) :
    V-R + rent a b R (2*R-V) ≤ target a b M N K := by
  have h : K ≤ M-R + |2*R-V-R| := by
    apply hg.trans
    rw [abs_sub_comm V]
    exact (abs_sub_le M R V).trans (by rw [abs_of_nonneg (by linarith : 0 ≤ M-R)]; ring_nf; rfl)
  have hl := mul_le_mul_of_nonneg_left h w.b0
  have hh := mul_le_mul_of_nonneg_right (w.b1.trans w.a1) (sub_nonneg.mpr hr)
  rw [rent,target,add_max,add_max]
  exact max_le ((max_le (by linarith) (by linarith)).trans (le_max_left ..))
    (le_trans (by linarith) (le_max_right ..))

/-- The variable Mellin line: charge rent at U instead of X. -/
lemma shift_lease (R U X : ℝ) :
    ∃ x, 0 < x ∧ x ≤ 2 ∧ Quick x C ∧
      2*x*(U-X) + rent a b R X ≤ 4*η*(U-X) + rent a b R U := by
  have ht := abs_sub_le U X R
  rcases le_total X U with h|h
  · refine ⟨_,by linarith [w.e0],by linarith [w.e1],w.thin,?_⟩
    rw [show (2:ℝ)*(2*η) = 4*η by ring]
    refine add_le_add le_rfl (max_le_max (max_le_max le_rfl h) ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at ht
    linarith [mul_le_mul_of_nonneg_left ht w.b0,
      mul_le_mul_of_nonneg_right w.b1 (sub_nonneg.mpr h)]
  refine ⟨_,by linarith [w.e0],by linarith [w.e1],w.thick,?_⟩
  rw [rent,rent,add_max,add_max,add_max,add_max]
  refine max_le_max (max_le_max (by linarith) (by linarith)) ?_
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at ht
  linarith [mul_le_mul_of_nonneg_left ht w.b0,
    mul_le_mul_of_nonneg_right w.b1 (sub_nonneg.mpr h)]

lemma twins (g : Fielding M N K) (r0 : 0 ≤ R) (hr : R ≤ M)
    (hs : 0 ≤ D+E) (hv : V = N-2*D-2*E) (hg : K ≤ |V-M|) (X : ℝ) :
    ∃ x, 0 < x ∧ x ≤ 2 ∧ Quick x C ∧
      p V N R D + p V N R E + (2*x*(u V N R D + u V N R E-X) + rent a b R X) ≤
        target a b M N K + η*(10*N-2*(D+E)-4*X) := by
  obtain ⟨x,x0,x2,hq,hx⟩ := w.shift_lease R (u V N R D + u V N R E) X
  refine ⟨x,x0,x2,hq,(add_le_add le_rfl hx).trans ?_⟩
  have lt := hr.trans g.le
  unfold p u
  split
  · rename_i pos
    rw [show N/2-2*D-R/2 + (N/2-2*E-R/2) = V-R by linarith,
      show R-(N/2-2*D)+(R-(N/2-2*E)) = 2*R-V by linarith]
    rw [add_comm (4*η*_),← add_assoc]
    refine add_le_add (w.dual hr g.le (by linarith) hg) ?_
    rw [mul_comm 4,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) w.e0.le
  · rename_i pos
    rw [show N/2-2*D + (N/2-2*E) = V by linarith,zero_add,zero_add,add_comm]
    refine add_le_add (((w.primal r0 (le_of_not_gt pos)).trans lt).trans (le_max_left ..)) ?_
    rw [mul_comm 4,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) w.e0.le

end Book

/-!
## The two-face estimate

We estimate the matrix of `yarn (r*s) N` on coprime pairs.
Each box (D,E,X) separates by sides, so on a Mellin line we can
use the inductive sieve. The `rent` in the bound therefore depends
on X. Our choice of Mellin line effectively pegs it not to X,
but to the scale of that face of the box. Note the use of a
very thin positive abscissa (so it mattered to have the
`dye` expansion all the way to the edge).
-/

def Rough (r : ℕ+) (K : ℝ) := ∀ d : ℕ+, Soft r d → d ≠ 1 → K ≤ ht d


structure Band (m : I → ℕ+) (R K : ℝ) : Prop extends Rows m R where
  rough (i) : Rough (m i) K
  low (i) : R-1 ≤ ht (m i)
  pair (i j) : shade (m i * m j) = 1

lemma marker {D : ℕ} {r : ℕ+} (h : Rough r K) (d : Tops r D) :
    (D : ℝ) = 0 ∨ K ≤ D := by
  by_cases e : d.1.1 = 1
  · left; rw [← d.2,e]; simp [bin]
  · exact .inr ((h _ d.1.2 e).trans (bin_bounds d.2).2)

lemma line_mask {f : ℂ → ℂ} {c : ℂ} {r s : ℕ+} {x : ℝ}
    (h : r.Coprime s → Line x f c) :
    Line x (fun z => mask r s (f z)) (mask r s c) := by
  by_cases hc : r.Coprime s
  · simpa only [mask,_root_.ite_eq_left hc] using h hc
  · simp [mask,hc,Line,scan]

lemma sum_mask {f : I → ℂ} {c : ℂ} {r s : ℕ+}
    (h : r.Coprime s → HasSum f c) :
    HasSum (fun i => mask r s (f i)) (mask r s c) := by
  by_cases hc : r.Coprime s
  · simpa only [mask,_root_.ite_eq_left hc] using h hc
  · simp [mask,hc]

lemma pool [Fintype I] {A B : ℝ} {f : I → ℂ}
    (hc : (Fintype.card I : ℝ) ≤ rexp A) (h : ∀ i, Tab (f i) B) :
    Tab (∑ i, f i) (A+B) := by
  rw [Tab,Real.exp_add]
  refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ _ (fun i _ => h i)).trans ?_)
  rw [card_univ,nsmul_eq_mul]; gcongr

private lemma wobble {r d D x : ℝ} (x0 : 0 ≤ x) (x2 : x ≤ 2) (hr : r ≤ R) (lr : R-1 ≤ r)
    (hd : d ≤ D) (ld : D-1 ≤ d) (V N : ℝ) :
    p V N r d + x*(2*u V N r d) ≤ p V N R D + 2*x*u V N R D + 20 := by
  have s : u V N r d ≤ u V N R D + 3 := by unfold u; split <;> linarith
  have l : p V N r d ≤ p V N R D + 3 := by unfold p; split <;> linarith
  linarith [mul_le_mul_of_nonneg_left s x0]

namespace Book
variable (w : Book a b η C)
include w

lemma soap_tab {z : ℂ} (hz : 0 ≤ z.re) (r : ℕ+) :
    Tab (soap r z) (C+η*ht r) := by
  rw [← add_zero (C+η*ht r)]
  refine pool (w.divisor _) (fun d => ((tab_mob _).mul (tab_pw ..)).mono ?_)
  rw [zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos hz (by linarith [ht_nonneg d.1])

lemma arm_tab (bnd : Band m R K) {z : ℂ} (hz : 0 ≤ z.re) (hz' : z.re ≤ 2)
    (V N : ℝ) (D : ℕ) (i : I) :
    Tab (arm V N D z (m i))
      (p V N R D + 2*z.re*u V N R D + 3*C + 2*η*R + η*D) := by
  have er := mul_le_mul_of_nonneg_left (bnd.high i) w.e0.le
  refine (pool (w.tops ..)
    (B := p V N R D + 2*z.re*u V N R D + 2*C + η*R) (fun d => ?_)).mono (by linarith)
  refine (((tab_exp _).mul (tab_pw ..)).mul (w.soap_tab hz _)).mono ?_
  rw [Complex.ofReal_re]
  obtain ⟨l,h⟩ := bin_bounds d.2
  linarith [w.big, wobble hz hz' (bnd.high i) (bnd.low i) h l V N]

variable [Fintype I]

lemma comb_cost (hm : Rows m R) {z : ℂ} (hz : 0 ≤ z.re) (hz' : z.re ≤ 2) (X : ℕ) :
    Cost (fun i j => comb X z (m i) (m j))
      (rent a b R X - 2*z.re*X + 3*C + 2*η*(R+X)) := by
  have h : SetUp (fun n : Cell X => n.1.1) X :=
    ⟨by positivity,Subtype.val_injective.comp Subtype.val_injective,
      fun n => n.1.2,fun n => (bin_bounds n.2).2⟩
  have f (n : Cell X) :
      Tab (pw z (-2*ht n.1.1)) (-2*z.re*X+C) :=
    (tab_pw ..).mono (by linarith [w.big,
      mul_le_mul_of_nonneg_left (bin_bounds n.2).1 hz])
  have k := w.lease hm h
  exact ((k.mulRight f).mul k.transpose).mono (by linarith)

lemma comb_mask (hm : Rows m R) {z : ℂ} (hz : 0 ≤ z.re) (hz' : z.re ≤ 2) (X : ℕ) :
    Cost (fun i j => mask (m i) (m j) (comb X z (m i) (m j)))
      (rent a b R X - 2*z.re*X + 4*C + 3*η*R + 2*η*X) :=
  ((w.few hm.toSetUp).mask (T := fun i j => comb X z (m i) (m j))
    (fun _ => w.comb_cost (hm.sub _) hz hz' X)).mono (by linarith)

/-- Estimate for one Mellin line. -/
lemma box_lease (bnd : Band m R K) (V N : ℝ) (D E X : ℕ)
    {x : ℝ} (x0 : 0 < x) (x2 : x ≤ 2) (q : Quick x C) :
    Cost (fun i j => mask (m i) (m j) (box (m i) (m j) V N D E X))
      (p V N R D + p V N R E + (2*x*(u V N R D + u V N R E-X) + rent a b R X)
        + 11*C + η*(7*R + 2*X + D + E)) := by
  refine Cost.line (fun _ _ => line_mask (fun hc => box_line x0 hc V N D E X)) (fun z e => ?_)
  subst x
  have k := w.comb_mask bnd.toRows x0.le x2 X
  have h := (k.mulLeft (w.arm_tab bnd x0.le x2 V N D)).mulRight
    (w.arm_tab bnd x0.le x2 V N E)
  have vf : Tab (flip V) 0 := by unfold flip; split <;> simp [Tab]
  refine ((h.mulLeft (fun _ => vf.mul (q z rfl))).congr (fun i j => ?_)).mono (by linarith)
  unfold mask
  split <;> ring

lemma box_cost (g : Fielding M N K) (bnd : Band m R K) (hr : R ≤ M)
    (D E X : ℕ) (hv : V = N-2*D-2*E) :
    Cost (fun i j => mask (m i) (m j) (box (m i) (m j) V N D E X))
      (target a b M N K + 20*(C+η*N) + dustPair η (D,E) + dust η X) := by
  by_cases hg : K ≤ |V-M|
  · obtain ⟨x,x0,x2,q,h⟩ := w.twins g bnd.nonneg hr (by positivity) hv hg X
    refine (w.box_lease bnd V N D E X x0 x2 q).mono ?_
    have hn := mul_nonneg w.e0.le g.high
    have hx := mul_nonneg w.e0.le (Nat.cast_nonneg (α := ℝ) X)
    simp only [dustPair,dust]
    linarith [w.big,mul_le_mul_of_nonneg_left (hr.trans g.le) w.e0.le]
  refine (Cost.zero _).congr (fun i j => ?_)
  unfold mask
  split
  · refine sum_eq_zero (fun d _ => sum_eq_zero (fun e _ => False.elim (hg ?_)))
    exact g.shift (by positivity) (by positivity) (marker (bnd.rough i) d)
      (marker (bnd.rough j) e) hv
  · rfl

lemma fold_cost (g : Fielding M N K) (bnd : Band m R K) (hr : R ≤ M) (bigR : 1 < R)
    (D E : ℕ) :
    Cost (fun i j => mask (m i) (m j) (fold (m i) (m j) N D E))
      (target a b M N K + 21*(C+η*N) + dustPair η (D,E)) := by
  let v := N-2*D-2*E
  have sqf (i j : I) (hc : (m i).Coprime (m j)) : Squarefree (m i * m j).val :=
    (Nat.squarefree_mul (PNat.coprime_coe.mpr hc)).mpr ⟨bnd.sqf i,bnd.sqf j⟩
  have ne (i j : I) : m i * m j ≠ 1 := by
    intro e
    have h := bnd.low i
    rw [(PNat.dvd_one_iff _).mp (dv e), ht_one] at h
    linarith
  refine (Cost.series (pays_dust w.e0) (fun i j =>
    sum_mask (fun hc => box_sum ((bnd.odd i).mul (bnd.odd j)) (sqf i j hc)
      (bnd.pair i j) (ne i j) v N D E)) _ (fun X => w.box_cost g bnd hr D E X rfl)).mono ?_
  linarith [w.dust_fee,mul_nonneg w.e0.le g.high]

lemma yarn_cost (g : Fielding M N K) (bnd : Band m R K) (hr : R ≤ M) :
    Cost (fun i j => mask (m i) (m j) (yarn (m i * m j) N))
      (target a b M N K + 22*(C+η*N)) := by
  have nn := mul_nonneg w.e0.le g.high
  rcases lt_or_ge 1 R with l|s
  · refine (Cost.series (pays_pair w.e0) (fun _ _ =>
      sum_mask (fun hc => fold_sum hc N)) (target a b M N K + 21*(C+η*N))
      (fun i => w.fold_cost g bnd hr l i.1 i.2)).mono ?_
    linarith [w.pair_fee]
  refine (Cost.trivial (C := N+η*N+2*C) (fun i j => ?_) bnd.card bnd.card).mono ?_
  · unfold mask; split
    · exact w.crude ..
    · exact tab_zero _
  · have t : N ≤ target a b M N K := le_max_left ..
    linarith [w.big]

end Book

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
