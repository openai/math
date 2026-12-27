module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Act
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Generate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

variable {K : Subgroup (Gp p)}

namespace B
open IsUltrametricDist
variable {J : Band}

/-- Fill from A_inf with a Frobenius root. -/
def tap (J : Band) (n : ℕ) : AInf p →+* B p J :=
  (W J).comp (AInf.phi ^ (-(n:ℤ))).toRingHom

lemma tap_gal (J : Band) (n : ℕ) (g : Gp p) (x : AInf p) :
    tap J n (g • x) = g • tap J n x := by
  change W _ ((AInf.phi ^ (-(n:ℤ))) (g • x)) = _
  rw [AInf.phi_zpow_smul,← gal_W]
  rfl

lemma tap_const (J : Band) (n : ℕ) (a : ℤ_[p]) :
    tap J n (algebraMap _ (AInf p) a) = algebraMap ℚ_[p] _ a := by
  change W _ ((AInf.phi ^ (-(n:ℤ))) (algebraMap _ (AInf p) a)) = _
  rw [AInf.phi_zpow_algebraMap]
  refine PadicInt.denseRange_natCast.induction_on a
    (isClosed_eq ((continuous_W _).comp (continuous_algebraMap _ _))
      ((continuous_algebraMap _ _).comp continuous_subtype_val)) ?_
  simp

lemma tap_bound (J : Band) (n : ℕ) (x : AInf p) : ‖tap J n x‖ ≤ 1 := W_bound _ _

lemma tap_inv (J : Band) (x : AInf p) (hne : AInf.red x ≠ 0)
    (b : ℝ) (hb : 1 < b) :
    ∃ n y, tap J n x * y = 1 ∧ ‖y‖ ≤ b := by
  let a := (AInf.red x).val
  let w := T J (a⁻¹)
  have hw : T J a * w = 1 := by
    have ha : a ≠ 0 := fun h => hne (Subtype.ext h)
    rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  have t : Tendsto (fun n => tap J n x ^ (p.val^n) * w) atTop (𝓝 1) :=
    hw ▸ (recover J x).mul_const w
  have t' := (tendsto_pow_atTop_atTop_of_one_lt hb).comp
    (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt)
  obtain ⟨n,hn,bd⟩ := ((t.eventually (Metric.ball_mem_nhds _ zero_lt_one)).and
    (t'.eventually (eventually_ge_atTop ‖w‖))).exists
  rw [dist_eq_norm] at hn
  obtain ⟨u,-,hu⟩ := inv_mem ⊤ isClosed_univ trivial hn
  have pos : p.val^n ≠ 0 := pow_ne_zero _ p.property.ne_zero
  have unit : IsUnit (tap J n x) := (isUnit_pow_iff pos).mp
    (.of_mul_eq_one (w*u) (by rw [← mul_assoc,mul_comm, hu]))
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp unit
  refine ⟨n,y,hy,?_⟩
  have hbound : ‖y^(p.val^n)‖ ≤ b^(p.val^n) := by
    rw [← norm_mul_near _ _ hn,mul_comm _ w,mul_assoc,← mul_pow,hy,one_pow,mul_one]
    exact bd
  have he (s : Rad) (h : Band.pt s ≤ J) : ‖res h y‖ ≤ b :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (zero_lt_one.trans hb).le pos).mp (by
      rw [← norm_pow,← map_pow]
      exact (norm_res ..).trans hbound)
  rw [norm_boundary]
  exact max_le (he ..) (he ..)

variable {ι : Type} [Fintype ι]

lemma mulVec_bound {b : ℝ} (hb : 0 ≤ b) {N : Matrix ι ι (B p J)}
    (h : ∀ i j, ‖N i j‖ ≤ b) (x) : ‖N.mulVec x‖ ≤ b * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le ..).trans ?_
  exact mul_le_mul (h ..) (norm_le_pi_norm x j) (norm_nonneg _) hb

variable [DecidableEq ι]

lemma inverse_near {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (r : c*b < 1)
    {L N : Matrix ι ι (B p J)} (e : L * N = 1) (h : ∀ i j, ‖N i j‖ ≤ b)
    (M : Matrix ι ι (B p J)) (near : ∀ i j, ‖L i j - M i j‖ ≤ c) :
    ∃ P, M * P = 1 ∧ ∀ i j, ‖P i j‖ ≤ b := by
  have solve (x : ι → B p J) : ∃ y, M.mulVec y = x ∧ ‖y‖ ≤ b * ‖x‖ := by
    obtain ⟨y,hy,ey⟩ := improve (fun y => ‖x - M.mulVec y‖)
      (by fun_prop) (fun _ => norm_nonneg _) b (c*b) hb (by positivity) r (by
        intro y
        let w := N.mulVec (x - M.mulVec y)
        have bw := mulVec_bound hb h (x - M.mulVec y)
        have ew : L.mulVec w = x - M.mulVec y := by simp [w,Matrix.mulVec_mulVec,e]
        refine ⟨y+w, by rw [dist_eq_norm,add_sub_cancel_left]; exact bw, ?_⟩
        rw [Matrix.mulVec_add,← sub_sub, mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left bw hc)
        conv_lhs => rw [← ew, ← Matrix.sub_mulVec]
        exact mulVec_bound hc near w)
    exact ⟨y, (sub_eq_zero.mp (norm_eq_zero.mp ey)).symm, by simpa using hy⟩
  choose y hy dy using solve
  let e (j : ι) : ι → B p J := Pi.single j 1
  refine ⟨Matrix.of (fun i j => y (e j) i), ?_, fun i j =>
    (norm_le_pi_norm _ i).trans ((dy (e j)).trans (by simp [e,Pi.norm_single]))⟩
  ext i j
  change M.mulVec (y (e j)) i = _
  simp [hy,e,Matrix.one_apply,Pi.single_apply]

lemma tap_matrix (J : Band) (U : Matrix ι ι (AInf p)) (hne : AInf.red U.det ≠ 0)
    (b : ℝ) (hb : 1 < b) :
    ∃ n N, (tap J n).mapMatrix U * N = 1 ∧ ∀ i j, ‖N i j‖ ≤ b := by
  obtain ⟨n,y,e,hy⟩ := tap_inv J _ hne b hb
  refine ⟨n,y • (tap J n).mapMatrix U.adjugate, ?_, fun i j =>
    (norm_mul_le y (tap J n _)).trans ((mul_le_of_le_one_right (norm_nonneg _) (tap_bound ..)).trans hy)⟩
  rw [Matrix.mul_smul,← map_mul,Matrix.mul_adjugate]
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.one_apply]
  split
  · rw [mul_comm,e]
  · simp

end B
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

variable {K : Subgroup (Gp p)}

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

/-!
# Approximately orthonormal invariant basis

Take traces to find almost invariant columns over the integers A_inf with
determinant nonzero mod p. Using a large Frobenius root to map into B, we
obtain almost invariant, almost orthonormal columns. Then correct exactly.
-/

open IsUltrametricDist

section Integral
variable (h : c.Integral)
include h

def matZ (h : c.Integral) (g : Gp p) : Matrix c.ι c.ι ℤ_[p] :=
  Matrix.of fun i j => ⟨c.ρ g i j, h g i j⟩

def matA (h : c.Integral) (g : Gp p) : Matrix c.ι c.ι (AInf p) :=
  (algebraMap _ _).mapMatrix (c.matZ h g)

lemma mul_mat (g : Gp p) : c.matA h g * c.matA h g⁻¹ = 1 := by
  unfold matA
  rw [← map_mul]
  suffices c.matZ h g * c.matZ h g⁻¹ = 1 by rw [this,map_one]
  let f := algebraMap ℤ_[p] ℚ_[p]
  have hf : Function.Injective f := Subtype.val_injective
  have hm (g) : f.mapMatrix (c.matZ h g) = c.ρ g := by ext; rfl
  have hm' : Function.Injective (f.mapMatrix (m:=c.ι)) := Matrix.map_injective hf
  apply hm'
  rw [map_mul,map_one,hm,hm,← ρ_mul,mul_inv_cancel,ρ_one]

def column (h : c.Integral) (F : Grid (H' p)) (j : c.ι) (a : TiltInt p) :
    c.ι → AInf p :=
  ∑ i, AInf.teich (F.rep i • a) • (c.matA h (F.rep i)).col j

def GoodCol (h : c.Integral) (F : Grid (H' p)) (j : c.ι) (u : c.ι → AInf p) : Prop :=
  ∃ a, (∀ k ∈ F.N, k • a = a) ∧ u = c.column h F j a

variable (F : Grid (H' p))

lemma column_exists (j : c.ι) (M : Matrix c.ι c.ι (AInf p))
    (ne : AInf.red M.det ≠ 0) (t : F.Ix)
    (col : M.col j = (c.matA h (F.rep t)).col j) :
    ∃ u, c.GoodCol h F j u ∧ AInf.red (M.updateCol j u).det ≠ 0 := by
  by_contra! hn
  have zero := F.independent (fun i => AInf.red (M.cramer ((c.matA h (F.rep i)).col j) j))
    (fun a ha => by
      have z := hn _ ⟨a,ha,rfl⟩
      rw [← Matrix.cramer_apply,column] at z
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_mul,
        AInf.red_teich] at z
      simpa only [mul_comm (_ • a)] using z)
    t
  rw [← col,M.cramer_row_self (M.col j) j (fun _ => rfl),Pi.single_eq_same] at zero
  exact ne zero

lemma columns :
    ∃ M : Matrix c.ι c.ι (AInf p), AInf.red M.det ≠ 0 ∧ ∀ j, c.GoodCol h F j (M.col j) := by
  let t : F.Ix := ↑(1 : H' p)
  let g := (F.rep t).val
  suffices ∀ S : Finset c.ι, ∃ M : Matrix c.ι c.ι (AInf p),
      AInf.red M.det ≠ 0 ∧ ∀ j, if j ∈ S then c.GoodCol h F j (M.col j)
        else M.col j = (c.matA h g).col j by simpa using this Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    refine ⟨c.matA h g, ?_, by simp⟩
    have e : AInf.red (c.matA h g).det * AInf.red (c.matA h g⁻¹).det = 1 := by
      rw [← map_mul,← Matrix.det_mul,mul_mat, Matrix.det_one,map_one]
    exact (IsUnit.of_mul_eq_one _ e).ne_zero
  | insert j S hj ih =>
    obtain ⟨M,hM,col⟩ := ih
    obtain ⟨u,hu,ne⟩ := c.column_exists h F j M hM t (by simpa [hj] using col j)
    refine ⟨_,ne,fun k => ?_⟩
    by_cases hk : k = j
    · subst k
      rw [_root_.ite_eq_left (Finset.mem_insert_self ..),
        show (M.updateCol j u).col j = u from funext fun _ => Matrix.updateCol_self]
      exact hu
    · rw [show (M.updateCol j u).col k = M.col k from funext fun _ => Matrix.updateCol_ne hk]
      simpa [hk] using col k
end Integral

variable [IsModuleTopology ℚ_[p] V] {J : Band}

def diagAct (J : Band) : Act (Gp p) (c.ι → B p J) where
  a g := {
    toFun := c.diag g
    map_zero' := by simpa using c.diag_smul g 0 (0 : c.ι → B p J)
    map_add' := c.diag_add g
  }
  one := c.diag_one
  mul := c.diag_mul
  continuous := c.continuous_diag'

def diagSoft (J : Band) (K : Subgroup (Gp p)) :
    ((c.diagAct J).sub K).Soft J 1 where
  w := {
    toFun a := {
      toFun := (a • ·)
      map_zero' := smul_zero _
      map_add' := smul_add _
    }
    map_zero' := AddMonoidHom.ext fun _ => zero_smul ..
    map_add' _ _ := AddMonoidHom.ext fun _ => add_smul ..
  }
  one := one_smul _
  action g := c.diag_smulB g.val
  nonneg := zero_le_one
  norm z x := by
    rw [one_mul]
    exact norm_smul_le z x

omit [IsModuleTopology ℚ_[p] V] in
lemma diag_single (g : Gp p) (j i : c.ι) :
    c.diag (J:=J) g (Pi.single j 1) i = algebraMap ℚ_[p] _ (c.ρ g i j) := by
  simp [diag, etAct_apply, Pi.single_apply, Algebra.algebraMap_eq_smul_one]

lemma tap_defect (h : c.Integral) (F : Grid (H' p)) (d : ℝ) (hd : 0 ≤ d)
    (j : c.ι) (u : c.ι → AInf p) (hu : c.GoodCol h F j u) (n : ℕ)
    (small : ∀ k ∈ F.N, ‖c.diag (J:=J) k (Pi.single j 1) - Pi.single j 1‖ ≤ d)
    (g : H' p) :
    ‖c.diag g (B.tap J n ∘ u) - (B.tap J n ∘ u)‖ ≤ d := by
  obtain ⟨a,ha,rfl⟩ := hu
  let z := B.tap J n (AInf.teich a)
  let A := (c.diagAct J).sub (H' p)
  let x : c.ι → B p J := z • Pi.single j 1
  have zgal (k : H' p) :
      k.val • z = B.tap J n (AInf.teich (k • a)) := by
    rw [← B.tap_gal,← AInf.teich_smul]
    rfl
  have col : B.tap J n ∘ c.column h F j a = ∑ i, A.a (F.rep i) x := by
    funext k
    rw [Function.comp_apply,column,Finset.sum_apply,map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change B.tap J n (AInf.teich _ * algebraMap _ (AInf p) (c.matZ h _ k j)) =
      c.diag _ (z • Pi.single j 1) k
    rw [diag_smulB,Pi.smul_apply,zgal,diag_single,map_mul,B.tap_const]
    rfl
  have small' (k) (hk : k ∈ F.N) : ‖A.a k x - x‖ ≤ d := by
    change ‖c.diag k.val (z • Pi.single j 1) - z • _‖ ≤ d
    have hz : k.val • z = z := by rw [zgal, ha k hk]
    rw [diag_smulB,hz, ← smul_sub]
    exact (norm_smul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (B.tap_bound J n _)).trans (small k hk))
  rw [col]
  change ‖A.a g _ - _‖ ≤ d
  have perm (f : F.Ix → c.ι → B p J) : (∑ i, f (g • i)) = ∑ i, f i :=
    Equiv.sum_comp (MulAction.toPerm g) _
  rw [map_sum, ← perm (fun i => A.a (F.rep i) x), ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg hd (fun i _ => ?_)
  have iso (k y) : ‖A.a k y‖ = ‖y‖ := c.norm_diag h ..
  rw [← A.mul,← iso (F.rep (g • i))⁻¹,map_sub,← A.mul,← A.mul,inv_mul_cancel,A.one]
  exact small' _ (F.step g i)

-- useful elsewhere
instance compactH' (p : Nat.Primes) : CompactSpace (H' p) :=
  have h : IsClosed (H' p : Set (Gp p)) := inferInstance
  isCompact_iff_compactSpace.mp h.isCompact

lemma invariant_basis_impl (hc : c.Integral) (J : Band)
    (b : ℝ) (hb : 1 < b) :
    ∃ M N : Matrix c.ι c.ι (B p J), M * N = 1 ∧ N * M = 1 ∧
      (∀ i j, ‖M i j‖ ≤ b) ∧ (∀ i j, ‖N i j‖ ≤ b) ∧
      ∀ j, (fun i => M i j) ∈ c.D J := by
  have bp : 0 < b := zero_lt_one.trans hb
  obtain ⟨d,hd,hr⟩ : ∃ d : ℝ, 0 < d ∧ 2*d*b < 1 := by
    refine ⟨1 / (4*b), by positivity, ?_⟩
    field_simp
    norm_num
  let A := (c.diagAct J).sub (H' p)
  obtain ⟨F,hF⟩ := grid_small (K:=H' p) le_rfl
    (show ∀ᶠ k in 𝓝 1, ∀ j, ‖A.a k (Pi.single j 1) - Pi.single j 1‖ ≤ d by
      rw [eventually_all]
      intro j
      have t := (A.δ (Pi.single j 1)).continuous.norm.tendsto 1
      simp only [Act.δ_apply,A.one,sub_self,norm_zero] at t
      exact t.eventually (ge_mem_nhds hd))
  obtain ⟨U,ne,col⟩ := c.columns hc F
  obtain ⟨n,N,e,bd⟩ := B.tap_matrix J U ne b hb
  let L := (B.tap J n).mapMatrix U
  have step (j) : ∃ u ∈ c.D J, ‖L.col j - u‖ ≤ 2*d := by
    obtain ⟨y,ey,by'⟩ := (c.diagSoft J _).solve le_rfl 2 (by norm_num) _
      (A.cross_delta (L.col j))
    refine ⟨L.col j - y, ?_, ?_⟩
    · intro g hg
      apply sub_eq_zero.mp
      have z : A.δ (L.col j - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr ey.symm
      have hz := DFunLike.congr_fun z ⟨g,hg⟩
      rw [Act.δ_apply] at hz
      exact hz
    · rw [sub_sub_cancel]
      rw [one_mul] at by'
      refine by'.trans (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hd.le).mpr
        (c.tap_defect hc F d hd.le j _ (col j) n (fun k hk => hF k hk j))) (by norm_num))
  choose u hu du using step
  let M := Matrix.of (fun i j => u j i)
  have near (i j) : ‖L i j - M i j‖ ≤ 2*d :=
    (norm_le_pi_norm (L.col j - u j) i).trans (du j)
  obtain ⟨P,e',bP⟩ := B.inverse_near bp.le (by positivity) hr e bd M near
  refine ⟨M,P,e',mul_eq_one_comm.mp e',fun i j => ?_,bP,hu⟩
  apply le_trans _ hb.le
  rw [← sub_sub_cancel (L i j) (M i j), sub_eq_add_neg]
  refine (norm_add_le_max ..).trans (max_le (B.tap_bound ..) ?_)
  rw [norm_neg]
  exact (near ..).trans ((le_mul_of_one_le_right (by positivity) hb.le).trans hr.le)

end Coord
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
