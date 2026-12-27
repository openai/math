module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Steinberg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mini
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Expr

/-!
# Setting sparks

A polynomial selecting on characteristic-zero packets; also
controlling its value on synthetic test points. `Spark X C P`:
to select predicate P, can attain the reduction of some nonzero p-adic
on any mod p^n test lift in C. The selector may depend on
the test point; the value (hence valuation cost) is uniform.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open B
open Nat (Primes)

variable {p q : Primes}

abbrev Trial (p : Primes) := (n : ℕ) → GRep Gℚ (Mini p n) → Prop
abbrev Goal (p : Primes) := GRep Gℚ (Cp p) → Prop

def Selects (X : Start p) (F : Expr p Gℚ) (P : Goal p) : Prop :=
  ∀ ρ, X.Lift ρ → F.eval ρ.tr ≠ 0 → P ρ

def Spark (X : Start p) (C : Trial p) (P : Goal p) : Prop :=
  ∃ d : ℤ_[p], d ≠ 0 ∧ ∀ n ρ, X.MiniLift ρ → C n ρ →
    ∃ F, Selects X F P ∧ F.eval ρ.tr = algebraMap ℤ_[p] (Mini p n) d

variable {X : Start p} {F F' : Expr p Gℚ} {C : Trial p} {P P' : Goal p}

lemma Selects.imp (h : Selects X F P) (hp : ∀ ρ, X.Lift ρ → P ρ → P' ρ) :
    Selects X F P' :=
  fun ρ l e => hp ρ l (h ρ l e)

lemma Selects.and (h : Selects X F P) (h' : Selects X F' P') :
    Selects X (F*F') (fun ρ => P ρ ∧ P' ρ) := by
  intro ρ l e
  rw [Expr.eval_mul,mul_ne_zero_iff] at e
  exact ⟨h ρ l e.1,h' ρ l e.2⟩


lemma pow_multiple {d : ℤ_[p]} (hd : d ≠ 0) : ∃ k : ℕ, d ∣ (p.val : ℤ_[p])^k := by
  refine ⟨d.valuation, ((PadicInt.unitCoeff hd)⁻¹).val, ?_⟩
  rw [mul_comm]
  exact (congrArg (((PadicInt.unitCoeff hd)⁻¹).val * ·) (PadicInt.unitCoeff_spec hd) |>.trans
    (Units.inv_mul_cancel_left _ _)).symm

namespace Spark

lemma imp (h : Spark X C P) (hp : ∀ ρ, X.Lift ρ → P ρ → P' ρ) :
    Spark X C P' := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d,hd,fun n ρ l t => ?_⟩
  obtain ⟨F,hF,e⟩ := h n ρ l t
  exact ⟨F,hF.imp hp,e⟩

lemma narrow (h : Spark X C P) {C' : Trial p} (e : ∀ n ρ, X.MiniLift ρ → C' n ρ → C n ρ) :
    Spark X C' P := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,fun n ρ l t => h n ρ l (e n ρ l t)⟩

lemma and (h : Spark X C P) (h' : Spark X C P') :
    Spark X C (fun ρ => P ρ ∧ P' ρ) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨d',hd',h'⟩ := h'
  refine ⟨_,mul_ne_zero hd hd',fun n ρ l t => ?_⟩
  obtain ⟨F,hF,e⟩ := h n ρ l t
  obtain ⟨F',hF',e'⟩ := h' n ρ l t
  exact ⟨_,hF.and hF',by rw [Expr.eval_mul,e,e',map_mul]⟩

lemma basic (h : ∀ ρ, X.Lift ρ → P ρ) : Spark X C P :=
  ⟨1,one_ne_zero,fun _ _ _ _ => ⟨1,fun ρ l _ => h ρ l,by rw [Expr.eval_one,map_one]⟩⟩

lemma finset {ι : Type*} (s : Finset ι) {Q : ι → Goal p} (h : ∀ i ∈ s, Spark X C (Q i)) :
    Spark X C (fun ρ => ∀ i ∈ s, Q i ρ) := by
  classical
  induction s using Finset.induction with
  | empty => exact basic (by simp)
  | insert i s _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)

lemma real {η : GRep Gℚ ℤ_[p]} (h : Spark X C P) (hy : X.Restore η)
    (ht : ∀ n, C n (η.extend (Mini p n))) :
    ∃ F, Selects X F P ∧ F.eval η.tr ≠ 0 := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨n,hn,hn'⟩ : ∃ n, 0 < n ∧ algebraMap ℤ_[p] (Mini p n) d ≠ 0 := by
    obtain ⟨k,hk⟩ := pow_multiple hd
    refine ⟨k+1,Nat.succ_pos _,fun he => ?_⟩
    have h := ((Mini.eq_zero d).mp he).trans hk
    obtain ⟨a,ha⟩ := h
    rw [pow_succ,mul_assoc,eq_comm,mul_eq_left₀
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))] at ha
    have e := congrArg (algebraMap ℤ_[p] (ZMod p)) ha
    simp at e
  obtain ⟨F,hF,e⟩ := h n _ (hy.miniLift hn) (ht n)
  refine ⟨F,hF,fun he => hn' ?_⟩
  rw [← e,← Expr.map_eval η.tr F (Algebra.ofId _ _) _ (fun g => (η.extend_tr ..).symm),he,map_zero]

end Spark

variable {n : ℕ} {ρ : GRep Gℚ (Mini p n)}

private lemma span (h : X.MiniLift ρ) (M : Mat (Mini p n)) :
    M ∈ Submodule.span (Mini p n) (Set.range ρ) := by
  let S := Submodule.span (Mini p n) (Set.range ρ)
  have mem g : ρ g ∈ S := Submodule.subset_span ⟨g,rfl⟩
  have mul {A B} (ha : A ∈ S) (hb : B ∈ S) : A * B ∈ S := by
    induction ha using Submodule.span_induction with
    | zero => rw [zero_mul]; exact S.zero_mem
    | add _ _ _ _ ha ha' => rw [add_mul]; exact S.add_mem ha ha'
    | smul _ _ _ ha => rw [smul_mul_assoc]; exact S.smul_mem _ ha
    | mem _ ha =>
      obtain ⟨a,rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | zero => rw [mul_zero]; exact S.zero_mem
      | add _ _ _ _ hb hb' => rw [mul_add]; exact S.add_mem hb hb'
      | smul _ _ _ hb => rw [mul_smul_comm]; exact S.smul_mem _ hb
      | mem _ hb =>
        obtain ⟨b,rfl⟩ := hb
        rw [← map_mul]
        exact mem _
  have one : (1 : Mat (Mini p n)) ∈ S := map_one ρ ▸ mem 1
  have c : signMat _ ∈ S := h.conj ▸ mem _
  obtain ⟨v,hv⟩ := ((Mini.isUnit_iff h.pos 2).mpr (by rw [map_ofNat]; exact X.two_ne)).dvd
    (a := 1)
  have d (i : Fin 2) : Matrix.single i i 1 ∈ S := by
    fin_cases i
    · convert S.smul_mem v (S.add_mem one c) using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single,signMat]
      linear_combination hv
    · convert S.smul_mem v (S.sub_mem one c) using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single,signMat]
      linear_combination hv
  refine Matrix.induction_on M (fun _ _ => S.add_mem) (fun i j a => ?_)
  obtain ⟨g,hg⟩ : ∃ g, X.r g i j ≠ 0 := by
    fin_cases i <;> fin_cases j
    · exact ⟨1,by simp⟩
    · exact X.upper
    · exact X.lower
    · exact ⟨1,by simp⟩
  obtain ⟨u,hu⟩ : ρ g i j ∣ a := ((Mini.isUnit_iff h.pos _).mpr (by rwa [h.red])).dvd
  simpa [Matrix.single_mul_mul_single,Matrix.smul_single,hu,mul_comm] using
    S.smul_mem u (mul (mul (d i) (mem g)) (d j))

private lemma diff_expr (h : X.MiniLift ρ) (g : Gℚ) (M : Mat (Mini p n)) :
    ∃ F : Expr p Gℚ, (∀ η : GRep Gℚ (Cp p), η g = 1 → F.eval η.tr = 0) ∧
      F.eval ρ.tr = ((ρ g-1)*M).trace := by
  induction span h M using Submodule.span_induction with
  | zero => exact ⟨0,fun _ _ => Expr.eval_zero _,by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨F,hF,e⟩ := h₁
    obtain ⟨G,hG,e'⟩ := h₂
    exact ⟨F+G,fun η h => by rw [Expr.eval_add,hF η h,hG η h,add_zero],
      by rw [Expr.eval_add,e,e',mul_add,Matrix.trace_add]⟩
  | smul a _ _ h₁ =>
    obtain ⟨F,hF,e⟩ := h₁
    obtain ⟨a,rfl⟩ := Mini.onto _ _ a
    exact ⟨Expr.C a * F,fun η h => by rw [Expr.eval_mul,hF η h,mul_zero],
      by rw [Expr.eval_mul,Expr.eval_C,e,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]⟩
  | mem _ h =>
    obtain ⟨b,rfl⟩ := h
    exact ⟨Expr.X (g*b)-Expr.X b,
      fun η h => by simp [GRep.tr,h],by simp [GRep.tr,sub_mul]⟩

abbrev Place (p q : Primes) := GRep (Gq q) ℤ_[p]

def near (y : Place p q) : Trial p := fun _ η => Mini.Fits η y

variable {y : Place p q} {τ : Gq q}

lemma spark_diff (X : Start p) (hy : y τ ≠ 1) :
    Spark X (near y) (fun η => η (loc q τ) ≠ 1) := by
  obtain ⟨i,j,he⟩ : ∃ i j, (y τ - 1) i j ≠ 0 := by
    by_contra! h; exact sub_ne_zero.mpr hy (Matrix.ext h)
  refine ⟨_,he,fun n ρ h t => ?_⟩
  obtain ⟨u,hu⟩ := t
  obtain ⟨F,hF,e⟩ := diff_expr h (loc q τ) (u.val * Matrix.single j i 1 * (u⁻¹).val)
  refine ⟨F,fun η _ hne hh => hne (hF η hh),?_⟩
  have dd : (ρ (loc q τ)-1) * u.val =
      u.val * (y.extend (Mini p n) τ - 1) := by rw [sub_mul,one_mul,mul_sub,mul_one,hu]
  rw [e,← mul_assoc,← mul_assoc,dd,Matrix.trace_mul_cycle,Units.inv_mul_cancel_left,
    Matrix.trace_mul_single,MulOpposite.op_one,one_smul]
  simp [Matrix.one_apply]

lemma spark_ram (X : Start p) (hy : ¬ y.Unram) :
    Spark X (near y) (fun η => ¬ η.UnramAt q) := by
  unfold GRep.Unram at hy
  push Not at hy
  obtain ⟨τ,ht,hy⟩ := hy
  exact (spark_diff X hy).imp (fun _ _ h u => h (u τ ht))

lemma near_extend (η : GRep Gℚ ℤ_[p]) (q : Primes) (n : ℕ) :
    near (η.loc q) n (η.extend (Mini p n)) :=
  ⟨1,fun _ => by rw [Units.val_one,mul_one,one_mul]; rfl⟩

lemma near_tr (h : near y n ρ) (g : Gq q) :
    ρ.tr (loc q g) = algebraMap ℤ_[p] (Mini p n) (y.tr g) := by
  obtain ⟨u,hu⟩ := h
  rw [GRep.tr,← u.mul_inv_cancel_right (ρ _),hu, Matrix.trace_mul_cycle,
    Units.inv_mul,one_mul]
  exact y.extend_tr ..

open Polynomial

private lemma unary (g : Gℚ) (f : Polynomial ℤ_[p]) :
    ∃ F : Expr p Gℚ, ∀ {R : Type} [CommRing R] [Algebra ℤ_[p] R] (x : Gℚ → R),
      F.eval x = aeval (x g) f := by
  induction f using Polynomial.induction_on' with
  | add f f' h h' =>
    obtain ⟨F,h⟩ := h
    obtain ⟨F',h'⟩ := h'
    exact ⟨F+F',fun _ => by rw [Expr.eval_add,h,h',map_add]⟩
  | monomial n a =>
    exact ⟨Expr.C a * Expr.X g ^ n, fun _ => by
      rw [Expr.eval_mul,Expr.eval_C,Expr.eval_pow,Expr.eval_X,← C_mul_X_pow_eq_monomial,
        map_mul,map_pow,aeval_X,aeval_C]⟩

private lemma up {R : Type} [CommRing R] [Algebra ℤ_[p] R] (f : Polynomial ℤ_[p])
    (t : ℤ_[p]) :
    aeval (algebraMap ℤ_[p] R t) f = algebraMap ℤ_[p] R (f.eval t) := by
  rw [aeval_def, eval₂_at_apply]

private lemma spark_unary (f : Polynomial ℤ_[p]) (hf : f.eval (y.tr τ) ≠ 0)
    (h : ∀ η, X.Lift η → aeval (η.tr (loc q τ)) f ≠ 0 → P η) :
    Spark X (near y) P := by
  obtain ⟨F,e⟩ := unary (loc q τ) f
  refine ⟨_,hf,fun _ _ _ t => ⟨F,fun η l s => h η l ?_,?_⟩⟩
  · rwa [← e]
  · rw [e, near_tr t, up]

def Detect (X : Start p) (P : Goal p) : Prop :=
  ∃ F : Expr p Gℚ, ∀ ρ, X.Lift ρ → (F.eval ρ.tr ≠ 0 ↔ P ρ)

lemma Detect.finset {ι : Type*} (s : Finset ι) {Q : ι → Goal p}
    (h : ∀ i ∈ s, Detect X (Q i)) :
    Detect X (fun ρ => ∀ i ∈ s, Q i ρ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1,by simp⟩
  | insert i s _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨F,hF⟩ := h.1
    obtain ⟨G,hG⟩ := ih h.2
    exact ⟨F*G,fun ρ l => by rw [Expr.eval_mul,mul_ne_zero_iff,hF ρ l,hG ρ l]⟩

def fitsGoal (c : Mode p q) : Goal p := fun η => c.Allows (η.loc q)

lemma detect_tone (hq : q ≠ p) (ha : (X.r.loc q).AbelianInertia)
    (ht : τ ∈ Iq q) (t : ℤ_[p]) :
    Detect X (fitsGoal (.tone τ t)) := by
  obtain ⟨f,hf,h⟩ := exists_selector hq ha ht t
  obtain ⟨F,e⟩ := unary (loc q τ) f
  refine ⟨F,fun η l => ?_⟩
  rw [e]
  exact ⟨h _ (l.loc _),fun h => by
    rw [show η.tr (loc q τ) = algebraMap _ _ t from h,up]
    exact (map_ne_zero_iff _ (zcp_injective p)).mpr hf⟩

lemma spark_tone (hq : q ≠ p) (ha : (X.r.loc q).AbelianInertia)
    (ht : τ ∈ Iq q) (y : Place p q) :
    Spark X (near y) (fitsGoal (.tone τ (y.tr τ))) := by
  obtain ⟨f,hf,h⟩ := exists_selector hq ha ht (y.tr τ)
  exact spark_unary _ hf (fun _ l => h _ (l.loc _))

private lemma spark_skip (X : Start p) (a : ℤ_[p]) (hy : y.tr τ ≠ a) :
    Spark X (near y) (fun η => (η.loc q).tr τ ≠ algebraMap ℤ_[p] (Cp p) a) := by
  apply spark_unary (τ := τ) (Polynomial.X - Polynomial.C a) (by simpa [sub_ne_zero] using hy)
  intro η _ h
  rw [map_sub,aeval_X,aeval_C,sub_ne_zero] at h
  exact h

section
variable (hq : q ≠ p) (hu : (X.r.loc q).Unram)
include hq hu

private lemma spark_unip (ht : IsTameGen τ) (ht' : y.tr τ = 2) :
    Spark X (near y) (fun η => (η.loc q).tr τ = 2) :=
  (spark_tone hq hu.tame.abelian ht.mem y).imp fun η _ h =>
    (show (η.loc q).tr τ = algebraMap _ _ _ from h).trans (by rw [ht',map_ofNat])

lemma spark_ur (hy : y.Unram) (hp : y.tr (Fq q)^2 ≠ (q.val+1 : ℤ_[p])^2) :
    Spark X (near y) (fitsGoal (.ur (q:=q))) := by
  obtain ⟨τ,ht⟩ := exists_isTameGen q
  rw [Ne,sq_eq_sq_iff_eq_or_eq_neg,not_or] at hp
  refine ((spark_unip hq hu ht (by rw [GRep.tr,hy τ ht.mem,Mat.trace_one])).and
    ((spark_skip X _ hp.1).and (spark_skip X _ hp.2))).imp ?_
  rintro η l ⟨he,h₁,h₂⟩
  rw [map_neg] at h₂
  simp only [map_add,map_natCast,map_one] at h₁ h₂
  by_contra hr
  have ge := ((l.loc q).tame hq hu.tame).tr_Fq hq (l.cyclo.loc _) ht he hr
  exact h₁ ((sq_eq_sq_iff_eq_or_eq_neg.mp ge).resolve_right h₂)

lemma spark_st (ht : IsTameGen τ) {σ : ℤ} (hs : σ^2 = 1)
    (hy : y.St τ σ) (hr : ¬ y.Unram) :
    Spark X (near y) (fitsGoal (.st τ σ)) := by
  have hp : y.tr (Fq q) ≠ -((σ : ℤ_[p]) * (q.val+1)) := by
    have hn : σ ≠ 0 := fun e => by simp [e] at hs
    rw [hy.trace]
    exact fun h => mul_ne_zero (Int.cast_ne_zero.mpr hn) (cast_add_one_ne q)
      (neg_eq_self.mp h.symm)
  refine ((spark_unip hq hu ht hy.unip).and ((spark_ram X hr).and (spark_skip X _ hp))).imp ?_
  rintro η l ⟨he,hr,hn⟩
  rw [map_neg,map_mul,map_intCast,map_add,map_natCast,map_one] at hn
  have tame := (l.loc q).tame hq hu.tame
  refine tame.st hq (l.cyclo.loc _) ht he ((sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_right hn)
  rw [mul_pow, ← Int.cast_pow,hs,Int.cast_one,one_mul]
  exact tame.tr_Fq hq (l.cyclo.loc _) ht he hr

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
