module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PeakSection

/-!
# Transformation law of the sections
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate PurePeriod Filter Topology Analytic

namespace Peak

open scoped Matrix.Norms.Operator

variable {s : PureDomain} {L M : FlagLine s} {p : Peak L}
variable {Γ : Subgroup s.G} {h : s.G} (q : p.Major Γ h) {d : ℕ}

lemma raw_scalar (p : Peak L) (h : s.G) (d : ℕ) (r : Γ) (g) :
    p.raw h d (fun _ : Γ => 1) (r.val * g) = p.raw h d (fun _ : Γ => 1) g := by
  rw [raw,raw,← (Equiv.mulRight r).tsum_eq (p.term h d _ g)]
  exact tsum_congr fun k => by simp [term,mul_assoc]

lemma Major.scalar [CManifold s.D] (t : FlagLinePower L M d) (hd : q.m ≤ d) :
    M.Form Γ (p.reach t h (fun _ : Γ => 1)) where
  mem := q.reach_mem t hd (small_one Γ)
  hol := q.reach_hol t hd (small_one Γ)
  moderate := q.reach_mod t hd (small_one Γ)
  eqvt k hk x := by
    obtain ⟨g,-,rfl⟩ := s.trans s.o x
    rw [← mul_smul,q.reach_eq t hd (small_one Γ),q.reach_eq t hd (small_one Γ),
      spark_mul,travel,mulVecLin_apply,t.eqv,mulVec_smul]
    exact congrArg (· • _) (p.raw_scalar h d (⟨k,hk⟩ : Γ) g)

def coef (Γ : Subgroup s.G) (j i : s.n) (k : Γ) := s.r k.val⁻¹ i j

lemma small_coef (Γ : Subgroup s.G) (j i) : Small (coef Γ j i) := by
  intro k
  rw [← s.size_inv]
  refine le_trans ?_ (s.norm_le_size _)
  -- as Pure.TunnelLower.entry_norm_bound
  simpa [coef,Pi.norm_single] using
    (norm_le_pi_norm (s.r k.val⁻¹ *ᵥ Pi.single j 1) i).trans (linfty_opNorm_mulVec ..)

def column (p : Peak L) (Γ : Subgroup s.G) (h : s.G) (d : ℕ) (j : s.n) (g : s.G) (i : s.n) :=
  p.raw h d (coef Γ j i) g

def choir (p : Peak L) (Γ : Subgroup s.G) (h : s.G) (t : FlagLinePower L M d) (j : s.n) (x : s.D) :=
  Matrix.of (fun i => p.reach t h (coef Γ j i) x)

namespace Major

lemma column_act (hd : q.m ≤ d) (j : s.n) (r : Γ) (g : s.G) :
    p.column Γ h d j (r.val * g) = s.r r.val *ᵥ p.column Γ h d j g := by
  funext i
  have hs := hasSum_sum (s := Finset.univ) fun k _ =>
    (q.hasSum hd (small_coef Γ j k) g).mul_left (s.r r.val i k)
  refine (q.hasSum hd (small_coef Γ j i) (r.val * g)).unique
    (((Equiv.mulRight r).hasSum_iff.mpr hs).congr_fun fun k => ?_)
  simp only [Function.comp_apply,Equiv.coe_mulRight,term,coef,Subgroup.coe_mul,
    ← mul_div_assoc,← Finset.sum_div, mul_assoc]
  rw [← Matrix.mul_apply, ← map_mul]
  simp

lemma choir_eq (t : FlagLinePower L M d) (hd : q.m ≤ d) (j) (g) :
    p.choir Γ h t j (g • s.o) = vecMulVec (p.column Γ h d j g) (t.f (spark L g)) :=
  Matrix.ext fun i k => congrFun (q.reach_eq t hd (small_coef Γ j i) g) k

lemma vector [CManifold s.D] (t : FlagLinePower L M d) (hd : q.m ≤ d) (j) :
    M.VForm Γ (p.choir Γ h t j) where
  row x i := q.reach_mem t hd (small_coef Γ j i) x
  hol x i k := (q.reach_hol t hd (small_coef Γ j i) x).apply k
  moderate := s.mod_iff.mpr (.matrix (fun i k =>
    (s.mod_iff.mp (q.reach_mod t hd (small_coef Γ j i))).apply k))
  eqvt k hk x := by
    obtain ⟨g,-,rfl⟩ := s.trans s.o x
    rw [← mul_smul,q.choir_eq t hd,q.choir_eq t hd,mul_vecMulVec,vecMulVec_mul,vecMul_transpose,
      spark_mul,travel,mulVecLin_apply,t.eqv]
    exact congrArg (vecMulVec · _) (q.column_act hd j ⟨k,hk⟩ g)
