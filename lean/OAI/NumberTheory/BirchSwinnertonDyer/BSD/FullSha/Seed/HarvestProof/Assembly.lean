module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.HarvestProof.Flood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.FieldClose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.GeoAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.CRT

@[expose] public noncomputable section

/-!
# Correcting to small coefficients

Within a fixed degree, construct a spanning family of corrections with
small coefficients over F, vanishing to order k+1 in the haze sense on
the p tubes and mod q² everywhere over q. Use this family to round any
integral global form.

-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha.Seed

namespace HarvestProof

open P2

variable {X : Surface} {p q : Nat.Primes} {F : Level} {u : Above p}
variable {m d k : ℕ} {x : Fin m → Above p → X.Pt} {P : Projection X} {H : ℝ}

open MvPolynomial

def Noise (x : Fin m → Above p → X.Pt) (q : Nat.Primes) (k : ℕ) (f : Poly X.I) : Prop :=
  (∀ n u, Haze u (x n u) (k+1) f) ∧ ∀ v : Above q, CoeffBound v (r q^2) f

namespace Noise
variable {f g : Poly X.I}

lemma zero : Noise x q k 0 :=
  ⟨fun _ _ => .zero,fun _ => .zero (sq_nonneg _)⟩

lemma add (h : Noise x q k f) (l : Noise x q k g) : Noise x q k (f+g) :=
  ⟨fun n u => (h.1 n u).add (l.1 n u),fun v => (h.2 v).add (l.2 v)⟩

lemma zsmul (h : Noise x q k f) (z : ℤ) : Noise x q k (z • f) := by
  refine ⟨fun n u => (h.1 n u).zsmul z, fun v m => ?_⟩
  rw [coeff_smul,zsmul_eq_mul,mul_comm]
  exact v.mul_le (h.2 v m) (AbsPlace.abs_intCast_le_one v.not_isArch z)

lemma neg (h : Noise x q k f) : Noise x q k (-f) := by
  simpa using h.zsmul (-1)

def scale (p q : Nat.Primes) : ℕ := p.val * q.val ^ 2

lemma correction (h : ∀ n u, Haze u (x n u) k f) (hf : Small H f)
    {B : ℝ} {a : Qbar} (ha : House B a) :
    Noise x q k (((scale p q : Qbar)*a) • f) := by
  constructor
  · intro n u
    have g : u.abs ((scale p q : Qbar)*a) ≤ r p := by
      apply u.mul_le _ (ha.above u)
      rw [scale,Nat.cast_mul]
      exact u.mul_le (abs_p u).le (abs_nat_le _ _)
    rw [smul_eq_C_mul,mul_comm]
    exact (h n u).mul (.of_coeff (by rw [pow_one]; exact CoeffBound.C g))
  · intro v m
    rw [coeff_smul,smul_eq_mul]
    apply v.mul_le _ (hf.coeffBound v m)
    apply v.mul_le _ (ha.above v)
    rw [scale,Nat.cast_mul,mul_comm]
    apply v.mul_le _ (abs_nat_le _ _)
    rw [Nat.cast_pow,map_pow,abs_p]

end Noise

open Noise

abbrev Vec (F : Level) (X : Surface) (d : ℕ) := Index X.I d → F

def realize : Vec F X d →ₗ[ℚ] Poly X.I where
  toFun z := form (fun i => (z i : Qbar))
  map_add' _ _ := form.map_add _ _
  map_smul' r z := map_rat_smul form r (fun i => (z i : Qbar))

lemma hom (z : Vec F X d) : (realize z).IsHomogeneous d :=
  hom_form _

lemma coeff (z : Vec F X d) (i : Index X.I d) : (realize z).coeff i.1 = z i :=
  coeff_form _ _

lemma based (z : Vec F X d) : Based F.toIntermediateField (realize z) := by
  intro m
  by_cases h : m.degree = d
  · have e : (realize z).coeff m = z ⟨m,h⟩ := coeff z ⟨_,h⟩
    exact e.symm ▸ (z ⟨m,h⟩).property
  rw [coeff_hom_eq_zero (hom _) h]
  exact zero_mem _

def coord (i : Index X.I d) : Vec F X d →ₗ[ℚ] Qbar :=
  F.toIntermediateField.val.toLinearMap.comp (LinearMap.proj i)

def directions (_T : Tests F x d k H P q) (B : ℝ) : Set (Vec F X d) :=
  {z | (∀ i, House (Real.log (scale p q) + B + H) (coord i z)) ∧ Noise x q k (realize z)}

lemma contains (T : Tests F x d k H P q) {B : ℝ} (z : Vec F X d)
    (hf : Small H (realize z)) (h : ∀ n u, Haze u (x n u) k (realize z))
    (a : F) (ha : House B (a:Qbar)) :
    ((scale p q : F)*a) • z ∈ directions T B := by
  have e : realize (((scale p q : F)*a) • z) = ((scale p q : Qbar)*(a:Qbar)) • realize z := by
    change form _ = _ • form _
    rw [← map_smul]
    rfl
  refine ⟨fun i => ?_, by rw [e]; exact correction h hf ha⟩
  change House _ (((((scale p q : F)*a) • z) i):Qbar)
  rw [← coeff, e, coeff_smul]
  exact ((House.natCast _).mul ha).mul (hf _)

lemma contains_span (T : Tests F x d k H P q) {B : ℝ} (z : Vec F X d)
    (hf : Small H (realize z)) (h : ∀ n u, Haze u (x n u) k (realize z))
    (hb : Submodule.span ℚ {a : F | House B (a:Qbar)} = ⊤) (a : F) :
    a • z ∈ Submodule.span ℚ (directions T B) := by
  have hs : (scale p q:F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero p.prop.ne_zero (pow_ne_zero _ q.prop.ne_zero))
  obtain ⟨a,rfl⟩ := (Equiv.mulLeft₀ (scale p q:F) hs).surjective a
  change ((scale p q:F)*a) • z ∈ _
  have ha : a ∈ Submodule.span ℚ {a : F | House B (a:Qbar)} := hb.symm ▸ trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span (contains T z hf h a ha)
  | zero => simp
  | add _ _ _ _ ih ik => rw [mul_add,add_smul]; exact add_mem ih ik
  | smul _ _ _ ih => rw [mul_smul_comm,smul_assoc]; exact Submodule.smul_mem _ _ ih

lemma span_directions (T : Tests F x d k H P q) {B : ℝ}
    (hb : Submodule.span ℚ {a : F | House B (a:Qbar)} = ⊤) :
    Submodule.span ℚ (directions T B) = ⊤ := by
  have aux (f : Poly X.I) (hf : f.IsHomogeneous d) : ∀ L : Qbar →ₗ[F] F,
      (fun i => L (f.coeff i.1)) ∈ Submodule.span ℚ (directions T B) := by
    have hr := T.full hf
    clear hf
    induction hr using Submodule.span_induction with
    | mem f h =>
      intro L
      let z : Vec F X d := fun i => ⟨_,h.2.1 i.1⟩
      have e : realize z = f := form_coeff h.1
      have g : (fun i => L (f.coeff i.1)) = L 1 • z := by
        funext i
        change L (z i) = L 1 * z i
        rw [mul_comm]
        simpa only [Algebra.smul_def, mul_one] using! L.map_smul (z i) (1:Qbar)
      rw [g]
      exact contains_span T z (e.symm ▸ h.2.2.1) (e.symm ▸ h.2.2.2) hb _
    | zero =>
      intro L
      simp
      exact zero_mem _
    | add _ _ _ _ ih ik =>
      intro L
      simp
      exact add_mem (ih L) (ik L)
    | smul a _ _ ih =>
      intro L
      simp only [coeff_smul]
      exact ih (L.comp (LinearMap.mul F Qbar a))
  obtain ⟨L,e⟩ := (Algebra.linearMap F Qbar).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F Qbar).injective)
  rw [eq_top_iff]
  intro z _
  have g : (fun i => L ((realize z).coeff i.1)) = z :=
    funext fun i => (congrArg L (coeff z i)).trans (LinearMap.congr_fun e _)
  exact g ▸ aux _ (hom z) L

lemma log_dim :
    Real.log (Module.finrank ℚ (Vec F X d)) ≤
      X.n * (d:ℝ) + Real.log (Module.finrank ℚ F) := by
  have pos : 0 < (Module.finrank ℚ F:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  by_cases h : Module.finrank ℚ (Vec F X d) = 0
  · rw [h,Nat.cast_zero, Real.log_zero]
    exact add_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Module.finrank ℚ F from Module.finrank_pos)))
  refine le_trans (b := Real.log (((d:ℝ)+1)^X.n * Module.finrank ℚ F)) ?_ ?_
  · apply Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
    rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    have l : Fintype.card (Index X.I d) ≤ (d+1)^X.n := by
      simpa using Index.card_le (ι:=X.I) d
    exact_mod_cast Nat.mul_le_mul_right _ l
  · rw [Real.log_mul (by positivity) pos.ne',Real.log_pow]
    gcongr
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

lemma budget (T : Tests F x d k H P q) (C : ℝ) :
    Real.log (scale p q) + C * (1 + Real.log (Module.finrank ℚ F) + F.logRootDisc) + H +
      Real.log (Module.finrank ℚ (Vec F X d)) ≤ (5 + |C| + X.n) * H := by
  have pl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)
  have ql : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have nl : 0 ≤ Real.log (Module.finrank ℚ F) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Module.finrank ℚ F from Module.finrank_pos))
  have dl := F.logRootDisc_nonneg
  have hl := T.lower
  have f : C * (1 + Real.log (Module.finrank ℚ F) + F.logRootDisc) ≤ |C| * H :=
    mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)
  have g : (X.n:ℝ)*d ≤ X.n*H := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [scale,Nat.cast_mul,Nat.cast_pow,Real.log_mul,Real.log_pow]
  · norm_num; linarith [log_dim (F:=F) (X:=X) (d:=d)]
  · exact Nat.cast_ne_zero.mpr p.prop.ne_zero
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr q.prop.ne_zero)

def CanRound (F : Level) (x : Fin m → Above p → X.Pt) (d k : ℕ) (B : ℝ)
    (q : Nat.Primes) : Prop :=
  ∀ z : Vec F X d, (∀ i l (u : Above l), u.abs (coord i z) ≤ 1) →
    ∃ w : Vec F X d, Small B (realize w) ∧ Noise x q k (realize w - realize z)

theorem canRound (X : Surface) (P : Projection X) (m : ℕ) :
    ∃ C : ℝ, ∀ (p q : Nat.Primes) (F : Level) (x : Fin m → Above p → X.Pt) d k H,
      Tests F x d k H P q → CanRound F x d k (C*H) q := by
  obtain ⟨C,hC⟩ := small_basis
  refine ⟨5 + |C| + X.n,?_⟩
  intro p q F x d k H T z hz
  obtain ⟨y,hy,g⟩ := round_tuple coord (span_directions T (hC F)) (fun _ h => h.1) z hz
  refine ⟨z-y, Small.of_coeff (hom _) (fun i => by rw [coeff]; exact (g i).mono (budget T C)),?_⟩
  rw [map_sub,sub_right_comm,sub_self,zero_sub]
  apply Noise.neg
  clear g
  induction hy using Submodule.span_induction with
  | mem _ h => exact h.2
  | zero => rw [map_zero]; exact .zero
  | add _ _ _ _ ih ik => rw [map_add]; exact ih.add ik
  | smul _ _ _ ih => rw [map_zsmul]; exact ih.zsmul _

end HarvestProof
end BSD.FullSha.Seed

/-!
# Staircase at q

The auxiliary-place projection recurrence forces a large orbit for
every root individually, by a fractional valuation argument.
-/

namespace BSD.FullSha.Seed

namespace HarvestProof

open P2

variable {X : Surface} {p q : Nat.Primes} {F : Level} {u : Above p}
variable {m d k : ℕ} {x : Fin m → Above p → X.Pt} {P : Projection X} {H : ℝ}

namespace Staircase

/-- Use the first projection component as denominator, and climb
π_{i+1}^d ≡ c_i π_i π₀^{d-1} where c₀=q, other c_i=1. -/
def factor (q : Nat.Primes) (i : ℕ) : ℕ := if i = 0 then q else 1

def target (P : Projection X) (d : ℕ) (q : Nat.Primes) (i : Fin X.g) :=
  P.π i.succ ^ d - (P.π i.castSucc * (factor q i : Poly X.I)) * P.π 0 ^ (d-1)

variable {v : Above q} {n : ℕ}

def c (q : Nat.Primes) (z : Fin (n+1) → Qbar) (i : Fin (n+1)) : Qbar :=
  z i * (factor q i : Qbar)

structure Sequence (v : Above q) (d : ℕ) {n : ℕ} (z : Fin (n+1) → Qbar) : Prop where
  bound (i) : v.abs (z i) ≤ 1
  unit : ∃ i, v.abs (z i) = 1
  eq (i : Fin n) : v.abs (z i.succ ^ d - c q z i.castSucc * z 0 ^ (d-1)) ≤ r q ^ 2

variable {z : Fin (n+1) → Qbar}

lemma c_succ (i : Fin n) : c q z i.succ = z i.succ := by simp [c, factor]

lemma rsq : r q ^ 2 < r q := by
  simpa [pow_two] using mul_lt_mul_of_pos_right (rlt (p:=q)) (rpos (p:=q))

namespace Sequence

lemma small (g : Sequence v d z) (i) : v.abs (c q z i) < 1 := by
  induction i using Fin.induction with
  | zero =>
    rw [c,map_mul,show factor q _ = q.val by simp [factor],abs_p]
    exact (mul_le_of_le_one_left rpos.le (g.bound _)).trans_lt rlt
  | succ i ih =>
    rw [c_succ]
    suffices v.abs (z i.succ ^ d) < 1 from
      lt_of_not_ge fun e => this.not_ge (by rw [map_pow]; exact one_le_pow₀ e)
    have h : v.abs (c q z i.castSucc * z 0 ^ (d-1)) < 1 := by
      rw [map_mul,map_pow]
      exact (mul_le_of_le_one_right (v.abs.nonneg _) (pow_le_one₀ (v.abs.nonneg _) (g.bound 0))).trans_lt ih
    simpa using v.add_lt ((g.eq i).trans_lt (rsq.trans rlt)) h

lemma head (g : Sequence v d z) : v.abs (z 0) = 1 := by
  obtain ⟨i,h⟩ := g.unit
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact ((g.small i.succ).ne (by rwa [c_succ])).elim

lemma law (g : Sequence v d z) (dpos : 0 < d) (i) :
    v.abs (c q z i) ^ (d ^ i.val) = r q := by
  induction i using Fin.induction with
  | zero => simp [c, factor, abs_p, g.head]
  | succ i ih =>
    rw [c_succ, Fin.val_succ, pow_succ', pow_mul, ← map_pow]
    have l : r q ≤ v.abs (c q z i.castSucc) :=
      ih.ge.trans (pow_le_of_le_one (v.abs.nonneg _) (g.small _).le (pow_pos dpos _).ne')
    have e : v.abs (c q z i.castSucc * z 0 ^ (d-1)) = v.abs (c q z i.castSucc) := by
      rw [map_mul,map_pow,g.head,one_pow,mul_one]
    rw [abs_eq_of_sub_lt ((g.eq i).trans_lt ((rsq.trans_le l).trans_eq e.symm)), e]
    exact ih

end Sequence

section
variable (T : Tests F x d k H P q) (v : Above q)
include T

lemma ready_proj (i) : Ready F v 1 (P.π i) :=
  let ⟨_,h⟩ := P.small i
  ⟨P.hom i,h.coeffBound v, fun σ hs _ =>
    (P.based i).fixed ⟨σ,Gal.antitone T.over hs⟩⟩

lemma ready (i) : Ready F v d (target P d q i) := by
  refine ((ready_proj T v _).power_one _).sub ?_
  have e := ((ready_proj T v i.castSucc).mul (Ready.nat (factor q i))).mul
    ((ready_proj T v 0).power_one (d-1))
  rwa [show 1+0+(d-1) = d by have := d_large T; omega] at e

lemma seq {b : Batch X d}
    (hb : ∀ i, CoeffBound v (r q^2) (b.f i - target P d q i))
    {y : X.Pt} (hy : y ∈ b.roots) {w} (hw : X.Normal v y w) :
    Sequence v d (fun i => (P.π i).eval w) where
  bound i := (ready_proj T v i).small.eval hw.small
  unit := T.proj v hw
  eq i := by
    have h := (hb i).eval hw.small
    rw [map_sub, (b.mem_roots hw.coords).mp hy i, zero_sub, AbsoluteValue.map_neg, target,
      map_sub,map_pow,map_mul,map_mul,map_natCast,map_pow] at h
    exact h

end
end Staircase

open Staircase

lemma barrier (T : Tests F x d k H P q) (v : Above q) :
    ∃ a : Batch X d, (∀ i, Ready F v d (a.f i)) ∧ Barrier F P v a := by
  refine ⟨⟨_,fun i => (ready T v i).hom⟩,ready T v,fun b hb => ⟨?_,?_⟩⟩
  · intro y hy z hz e
    obtain ⟨w,hw⟩ := X.exists_normal v y
    have h := (seq T v hb hy hw).head
    rw [(eval_coords_iff (P.hom 0) hz hw.coords).mp e,map_zero] at h
    exact zero_ne_one h
  · rintro S sub fin ⟨y,hy⟩ g
    obtain ⟨w,i,hw,hi⟩ := X.exists_unit v y
    have l := seq T v hb (sub hy) hw
    have dp : 0 < d := by have := d_large T; omega
    refine Surface.orbit_gap T.over (T.unram v) ?_ (l.small (Fin.last _))
      (l.law dp (Fin.last _)).ge fin (fun σ hs => g σ hs y hy)
    intro σ _ he
    have e : (fun j => σ.val (w j)) = w := funext (hw.coords.coord_fixed hi σ he)
    rw [c,map_mul,map_natCast, ← (P.based _).eval_map σ, e]

end HarvestProof
end BSD.FullSha.Seed

/-!
# Local harvest

Combine local batches, CRT on the coefficients, and small-house rounding.
-/

namespace BSD.FullSha.Seed

namespace HarvestProof

open P2

variable {X : Surface} {p q : Nat.Primes} {F : Level} {u : Above p}
variable {m d k : ℕ} {x : Fin m → Above p → X.Pt} {P : Projection X} {H : ℝ}

/-- Integral CRT for local batches. The target predicate `good` needn't
respect conjugation: instead, the conclusion asks to hit it only at *some*
place in each orbit. -/
lemma local_crt (F : Level) (S : Finset Nat.Primes) (ε : Nat.Primes → ℝ)
    (hε : ∀ l, 0 < ε l)
    (good : ∀ l, Above l → Batch X d → Prop)
    (hg : ∀ l ∈ S, ∀ u : Above l,
      ∃ a : Batch X d, (∀ i, Ready F u d (a.f i)) ∧ good l u a) :
    ∃ z : Fin X.g → Vec F X d,
      (∀ i j l (u : Above l), u.abs (coord j (z i)) ≤ 1) ∧
      ∀ l ∈ S, ∀ u : Above l, ∃ σ ∈ Gal F, ∃ a : Batch X d,
        good l (σ • u) a ∧
        ∀ i, CoeffBound (σ • u) (ε l) (realize (z i) - a.f i) := by
  let Q l (u : Above l) (t : Fin X.g × Index X.I d → Qbar) : Prop :=
    ∃ σ ∈ Gal F, ∃ a : Batch X d, good l (σ • u) a ∧
      ∀ i j, σ (t (i,j)) = (a.f i).coeff j.1
  obtain ⟨t,field,small,h⟩ := crt_orbit F.toIntermediateField S ε (fun l _ => hε l) Q (by
    intro l hl u
    obtain ⟨a,ready,g⟩ := hg l hl u
    refine ⟨fun i => (a.f i.1).coeff i.2.1,
      fun σ hs => ⟨σ⁻¹,inv_mem hs,a,by simpa, fun i j => by simp⟩,
      fun i => (ready _).small _,?_⟩
    intro σ hs hu i
    change σ.toRingHom _ = _
    rw [← MvPolynomial.coeff_map,(ready _).fixed σ hs hu])
  let z (i) : Vec F X d := fun j => ⟨_,field (i,j)⟩
  refine ⟨z,fun i j l u => small l u _,fun l hl u => ?_⟩
  obtain ⟨b,⟨σ,hs,a,g,w⟩,hb⟩ := h l hl u
  refine ⟨σ,hs,a,g,fun i m => ?_⟩
  rw [MvPolynomial.coeff_sub]
  by_cases hm : m.degree = d
  · let j : Index X.I d := ⟨_,hm⟩
    change (σ • u).abs (((realize (z i)).coeff j.1) - (a.f i).coeff j.1) ≤ _
    rw [coeff, ← w]
    have fix : σ (t (i,j)) = t (i,j) :=
      (IntermediateField.mem_fixingSubgroup_iff ..).mp hs _ (field _)
    change (σ • u).abs (t (i,j) - _) ≤ _
    rw [← fix, ← map_sub, Above.abs_smul_apply]
    exact (hb _).le
  · rw [coeff_hom_eq_zero (hom _) hm, coeff_hom_eq_zero (a.hom i) hm,
      sub_self,map_zero]
    exact (hε l).le

theorem harvest (X : Surface) (P : Projection X) (m : ℕ) :
    ∃ C : ℝ, ∀ (p q : Nat.Primes) (F : Level)
      (x : Fin m → Above p → X.Pt) d k H,
      Tests F x d k H P q →
      ∃ b : Batch X d, Harvest F x b k (C*H) P := by
  obtain ⟨C,rounds⟩ := canRound X P m
  refine ⟨C,?_⟩
  intro p q F x d k H T
  let good l (u : Above l) (a : Batch X d) : Prop :=
    (∀ e : l = p, Flood x k (e ▸ u) a) ∧
    (∀ _ : l = q, Barrier F P u a)
  obtain ⟨z,hz,h⟩ := local_crt F {p,q} (fun l => r l ^ (k+1)) (fun l => pow_pos rpos _) good (by
    intro l hl u
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl
    · obtain ⟨a,h,g⟩ := flood (equations X).some T u
      exact ⟨a,h,fun _ => g,fun e => (T.qm e.symm).elim⟩
    · obtain ⟨a,h,g⟩ := barrier T u
      exact ⟨a,h,fun e => (T.qm e).elim, fun _ => g⟩)
  choose w hw noise using fun i => rounds p q F x d k H T (z i) (hz i)
  let b : Batch X d := ⟨fun i => realize (w i),fun i => hom _⟩
  have hb (i) : Based F.toIntermediateField (b.f i) := based _
  have reg : b.Regular P ∧ BigOrbit F b := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (Above q))
    obtain ⟨σ,_,a,g,l⟩ := h q (by simp) v
    apply g.2 rfl b
    intro i
    rw [← sub_add_sub_cancel _ (realize (z i))]
    exact ((noise i).2 _).add ((l i).mono (pow_le_pow_of_le_one rpos.le rlt.le
      (by have := T.kp; omega)))
  refine ⟨b,hb,hw,reg.1,@reg.2,?_⟩
  intro fin i u
  obtain ⟨σ,hs,a,g,l⟩ := h p (by simp) u
  refine rich_transport T b hb σ hs (g.1 rfl b ?_) fin i
  intro n j
  rw [← sub_add_sub_cancel _ (realize (z j))]
  exact ((noise j).1 n _).add (.of_coeff (l j))

end HarvestProof
end BSD.FullSha.Seed

end OAI.NumberTheory.BirchSwinnertonDyer
