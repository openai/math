module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Poly
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public noncomputable section

/-!
# Local tools

Congruence and pair bounds, TubeZero noise conditions, and admissibility
for local construction at a single place (integrality and decomposition
invariance of the coefficients).

-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha.Seed

namespace HarvestProof

open P2

variable {X : Surface} {p q : Nat.Primes} {F : Level} {u : Above p}
variable {m d k : ℕ} {x : Fin m → Above p → X.Pt} {P : Projection X} {H : ℝ}

def r (p : Nat.Primes) := (p : ℝ)⁻¹

theorem rpos : 0 < r p := inv_pos.mpr (Nat.cast_pos.mpr p.prop.pos)

theorem rlt : r p < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)

theorem abs_int (u : Above p) (i : ℤ) : u.abs i = ‖(i : ℚ_[p])‖ := by
  have h := u.val.abs_base i
  rw [u.property, Rat.cast_intCast] at h
  change u.abs i = ‖((i:ℚ):ℚ_[p])‖ at h
  simpa using h

theorem abs_nat (u : Above p) (i : ℕ) : u.abs i = ‖(i : ℚ_[p])‖ := by
  simpa using abs_int u i

theorem abs_p (u : Above p) : u.abs p = r p :=
  (abs_nat u _).trans Padic.norm_p

theorem abs_nat_le (u : Above p) (i : ℕ) : u.abs i ≤ 1 :=
  AbsPlace.abs_natCast_le_one u.not_isArch i

theorem abs_sub_nat (u : Above p) (hk : k < p.val) {i j : Fin k} (hne : i ≠ j) :
    u.abs (i.val - (j.val : Qbar)) = 1 := by
  wlog h : j.val < i.val generalizing i j
  · rw [← neg_sub, AbsoluteValue.map_neg]
    exact this hne.symm (by omega)
  rw [← Nat.cast_sub h.le, abs_nat, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]
  exact fun g => (Nat.le_of_dvd (by omega) g).not_gt (by omega)

theorem abs_eq_of_sub_lt {a b : Qbar} (h : u.abs (a-b) < u.abs b) :
    u.abs a = u.abs b := by
  simpa [max_eq_right h.le] using u.nonarch.add_eq_max_of_ne u.abs.map_neg h.ne

theorem d_large (T : Tests F x d k H P q) : 2 ≤ d :=
  ((show 2 ≤ k+1 by have := T.kp; omega).trans (Nat.le_mul_of_pos_left _ (by omega))).trans T.ample

def Haze (u : Above p) (x : X.Pt) (k : ℕ) (f : Poly X.I) : Prop := TubeZero u x k f

namespace Haze

variable {a : X.Pt} {f g : Poly X.I} {l : ℕ}

lemma zero : Haze u a k 0 := by
  intro _ _ _ _ _ _ _ _ t hp _ _
  rw [map_zero,map_zero]
  exact PairBound.zero hp.le (pow_nonneg rpos.le _)

lemma add (hf : Haze u a k f) (hg : Haze u a k g) : Haze u a k (f+g) := by
  intro _ _ c c' _ _ n n' _ hp ht h
  rw [map_add,map_add]
  exact (hf _ _ c c' _ _ n n' _ hp ht h).add (hg _ _ c c' _ _ n n' _ hp ht h)

lemma sub (hf : Haze u a k f) (hg : Haze u a k g) : Haze u a k (f-g) := by
  intro _ _ c c' _ _ n n' _ hp ht h
  rw [map_sub,map_sub]
  exact (hf _ _ c c' _ _ n n' _ hp ht h).minus (hg _ _ c c' _ _ n n' _ hp ht h)

lemma sum {ι : Type} {s : Finset ι} {f : ι → Poly X.I}
    (hf : ∀ i ∈ s, Haze u a k (f i)) : Haze u a k (∑ i ∈ s, f i) := by
  intro _ _ c c' _ _ n n' _ hp ht h
  rw [map_sum,map_sum]
  exact PairBound.sum hp.le (pow_nonneg rpos.le _) (fun i hi => hf i hi _ _ c c' _ _ n n' _ hp ht h)

lemma mul (hf : Haze u a k f) (hg : Haze u a l g) : Haze u a (k+l) (f*g) := by
  intro _ _ c c' _ _ n n' _ hp ht h
  rw [map_mul,map_mul,pow_add]
  exact (hf _ _ c c' _ _ n n' _ hp ht h).mul (hg _ _ c c' _ _ n n' _ hp ht h)

lemma pow_one (hf : Haze u a 1 f) (l : ℕ) : Haze u a l (f^l) := by
  intro _ _ c c' _ _ n n' _ hp ht h
  rw [map_pow,map_pow]
  have e := hf _ _ c c' _ _ n n' _ hp ht h
  rw [_root_.pow_one] at e
  exact e.pow l hp.le

lemma of_coeff (hf : CoeffBound u (r p ^ k) f) : Haze u a k f := by
  intro _ _ _ _ _ _ n n' _ hp _ h
  exact hf.pair_eval hp.le fun i =>
    ⟨n.small i,n'.small i,(h i).trans (mul_le_mul_of_nonneg_right rlt.le hp.le)⟩

lemma of_unit (hf : CoeffBound u 1 f) : Haze u a 0 f := of_coeff (by simpa)

lemma mul_right (hf : Haze u a k f) (hg : CoeffBound u 1 g) : Haze u a k (f*g) :=
  hf.mul (of_unit hg)

lemma zsmul (hf : Haze u a k f) (n : ℤ) : Haze u a k (n • f) := by
  rw [zsmul_eq_mul, mul_comm]
  apply hf.mul_right
  simpa using (CoeffBound.C (ι:=X.I) (AbsPlace.abs_intCast_le_one u.not_isArch n))

end Haze

open MvPolynomial

structure Ready (F : Level) (u : Above p) (d : ℕ) {ι : Type} (f : Poly ι) : Prop where
  hom : f.IsHomogeneous d
  small : CoeffBound u 1 f
  fixed : ∀ σ ∈ Gal F, σ ∈ u.decomp → map σ.toRingHom f = f

namespace Ready

variable {ι : Type} {f g : Poly ι}

lemma cnst {a} (ha : u.abs a ≤ 1) (h : ∀ σ ∈ Gal F, σ ∈ u.decomp → σ a = a) :
    Ready F u 0 (C a : Poly ι) where
  hom := isHomogeneous_C _ _
  small := .C ha
  fixed σ hs hu := by rw [map_C]; exact congrArg C (h σ hs hu)

lemma var (i : ι) : Ready F u 1 (MvPolynomial.X i) :=
  ⟨isHomogeneous_X .., .X _, fun _ _ _ => map_X ..⟩

lemma nat (n : ℕ) : Ready F u 0 (n : Poly ι) := by
  simpa using (cnst (F:=F) (ι:=ι) (abs_nat_le u n) (fun _ _ _ => map_natCast ..))

lemma one : Ready F u 0 (1 : Poly ι) := by
  simpa using (nat (F:=F) (u:=u) (ι:=ι) 1)

lemma zero : Ready F u d (0 : Poly ι) :=
  ⟨isHomogeneous_zero .., .zero zero_le_one, fun _ _ _ => map_zero _⟩

lemma plus (hf : Ready F u d f) (hg : Ready F u d g) : Ready F u d (f+g) :=
  ⟨hf.hom.add hg.hom, hf.small.add hg.small,
    fun σ hs hu => by rw [map_add,hf.fixed σ hs hu,hg.fixed σ hs hu]⟩

lemma sub (hf : Ready F u d f) (hg : Ready F u d g) : Ready F u d (f-g) :=
  ⟨hf.hom.sub hg.hom, hf.small.sub hg.small,
    fun σ hs hu => by rw [map_sub,hf.fixed σ hs hu,hg.fixed σ hs hu]⟩

lemma mul (hf : Ready F u d f) (hg : Ready F u k g) : Ready F u (d+k) (f*g) :=
  ⟨hf.hom.mul hg.hom, by simpa using hf.small.mul hg.small,
    fun σ hs hu => by rw [map_mul,hf.fixed σ hs hu,hg.fixed σ hs hu]⟩

lemma power (hf : Ready F u d f) (n : ℕ) : Ready F u (n*d) (f^n) := by
  induction n with
  | zero => rw [zero_mul,pow_zero]; exact one
  | succ _ ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul hf

lemma power_one (hf : Ready F u 1 f) (n : ℕ) : Ready F u n (f^n) := by
  simpa using hf.power n

lemma sum {κ : Type} [Fintype κ] {f : κ → Poly ι}
    (hf : ∀ i, Ready F u d (f i)) : Ready F u d (∑ i, f i) := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert _ _ hi ih => rw [Finset.sum_insert hi]; exact (hf _).plus ih

lemma prod {κ : Type} {f : κ → Poly ι} (hf : ∀ i, Ready F u d (f i)) (s : Finset κ) :
    Ready F u (s.card*d) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact one
  | @insert _ _ hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact (hf _).mul ih

end Ready

section pair

variable {a b : Qbar} {R t : ℝ}

lemma pair_prod {ι : Type} {s : Finset ι} {f g : ι → Qbar} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, PairBound u t R (f i) (g i)) :
    PairBound u t (R^s.card) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  simpa using PairBound.prod ht h

lemma pair_unit (ht : 0 ≤ t) (hab : u.abs (a-b) ≤ r p*t)
    (ha : u.abs a ≤ 1) (hb : u.abs b ≤ 1) :
    PairBound u t 1 a b :=
  ⟨ha,hb,hab.trans (mul_le_mul_of_nonneg_right rlt.le ht)⟩

lemma pair_inv (h : PairBound u t R a b) (hp : 0 < R) (ha : u.abs a = R)
    (hb : u.abs b = R) : PairBound u t R⁻¹ a⁻¹ b⁻¹ := by
  have na : a ≠ 0 := u.abs.pos_iff.mp (ha.symm ▸ hp)
  have nb : b ≠ 0 := u.abs.pos_iff.mp (hb.symm ▸ hp)
  refine ⟨by rw [map_inv₀,ha],by rw [map_inv₀,hb],?_⟩
  rw [show a⁻¹ - b⁻¹ = -(a-b)/(a*b) by field_simp; ring, map_div₀, AbsoluteValue.map_neg,
    map_mul, ha, hb, div_le_iff₀ (mul_pos hp hp)]
  exact h.sub.trans_eq (by field_simp)

end pair

def Rich (x : Fin m → Above p → X.Pt) (k : ℕ) (u : Above p) (b : Batch X d) : Prop :=
  b.roots.Finite → ∀ i, k ^ X.g ≤ Set.ncard {y ∈ b.roots | X.Close u (r p) (x i u) y}

/-- Local target property at p, stable to haze perturbation. -/
def Flood (x : Fin m → Above p → X.Pt) (k : ℕ) (u : Above p) (a : Batch X d) : Prop :=
  ∀ b : Batch X d, (∀ i j, Haze u (x i u) (k+1) (b.f j - a.f j)) → Rich x k u b

def BigOrbit (F : Level) (b : Batch X d) : Prop :=
  ∀ {T : Set X.Pt}, T ⊆ b.roots → T.Finite → T.Nonempty →
    (∀ σ : Gal X.K, σ.val ∈ Gal F → ∀ y ∈ T, X.act σ y ∈ T) →
    d ^ X.g ≤ T.ncard

/-- Local target property at q, stable to perturbation mod q². -/
def Barrier (F : Level) (P : Projection X) (u : Above q) (a : Batch X d) : Prop :=
  ∀ b : Batch X d, (∀ i, CoeffBound u (r q ^ 2) (b.f i - a.f i)) →
    b.Regular P ∧ BigOrbit F b

section transport

lemma rich_transport (T : Tests F x d k H P q) (b : Batch X d)
    (hb : ∀ i, Based F.toIntermediateField (b.f i))
    (σ : GQ) (hs : σ ∈ Gal F) (h : Rich x k (σ • u) b) : Rich x k u b := by
  intro fin i
  apply (h fin i).trans
  let s : Gal X.K := ⟨σ,Gal.antitone T.over hs⟩
  refine Set.ncard_le_ncard_of_injOn (X.act s⁻¹) ?_ ?_ (fin.subset fun _ hy => hy.1)
  · intro y hy
    refine ⟨Batch.act_mem_roots hy.1 hb (inv_mem hs), (Surface.close_act s).mp ?_⟩
    rw [← T.equivariant s hs, X.act_act_inv]
    exact hy.2
  · intro _ _ _ _ e
    simpa using congrArg (X.act s) e

end transport

end HarvestProof
end BSD.FullSha.Seed

/-!
# Approximation implies solvability

Given polynomial equations with finite common zero set, approximate
solvability to every precision (on a fixed box) implies exact solvability
there. This is useful since the algebraic closure field isn't complete.

We use Nullstellensatz to avoid passing to completion.

-/

namespace BSD.FullSha.Seed

namespace HarvestProof

open P2

variable {X : Surface} {p q : Nat.Primes} {F : Level} {u : Above p}
variable {m d k : ℕ} {x : Fin m → Above p → X.Pt} {P : Projection X} {H : ℝ}

open MvPolynomial

section general
variable {ι : Type}

lemma coeff_exists (u : Above p) (f : Poly ι) : ∃ A > 0, CoeffBound u A f := by
  let g m := u.abs (f.coeff m)
  obtain ⟨a,ha⟩ := (f.support.finite_toSet.image g).bddAbove
  have p := lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) a)
  refine ⟨_,p,fun m => ?_⟩
  by_cases h : m ∈ f.support
  · exact (ha ⟨_,h,rfl⟩).trans (le_max_right ..)
  rw [notMem_support_iff.mp h,map_zero]
  exact p.le

lemma span_bound (u : Above p) (S : Set (Poly ι)) (f : Poly ι) (hf : f ∈ Ideal.span S) :
    ∃ A > 0, ∀ z : ι → Qbar, (∀ i, u.abs (z i) ≤ 1) →
      ∀ ε : ℝ, 0 < ε → (∀ g ∈ S, u.abs (g.eval z) ≤ ε) → u.abs (f.eval z) ≤ A*ε := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨1, zero_lt_one, fun _ _ _ _ h => by simpa using h _ hf⟩
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ hp _ => by simpa using hp.le⟩
  | add f g _ _ ih ik =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := ik
    refine ⟨max A B,by positivity,fun z hz ε hp h => ?_⟩
    rw [map_add]
    exact u.add_le ((ha z hz ε hp h).trans (by gcongr; exact le_max_left ..))
      ((hb z hz ε hp h).trans (by gcongr; exact le_max_right ..))
  | smul g _ _ ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := coeff_exists u g
    refine ⟨B*A,mul_pos hB hA,fun z hz ε hp h => ?_⟩
    rw [smul_eq_mul,map_mul,map_mul,mul_assoc]
    exact mul_le_mul (hb.eval hz) (ha _ hz _ hp h) (u.abs.nonneg _) hB.le

/-- A domain cut out by finitely or infinitely many coordinate distance
constraints. -/
def Cell (u : Above p) (D : (ι → Qbar) → Prop) : Prop :=
  ∀ w, ¬D w → ∃ i, ∃ c > (0:ℝ), ∀ z, D z → c ≤ u.abs (z i - w i)

lemma Cell.and {D E : (ι → Qbar) → Prop} (h : Cell u D) (g : Cell u E) :
    Cell u (fun z => D z ∧ E z) := by
  intro w hw
  by_cases d : D w
  · obtain ⟨i,c,hp,he⟩ := g w (fun e => hw ⟨d,e⟩)
    exact ⟨i,c,hp,fun _ hz => he _ hz.2⟩
  obtain ⟨i,c,hp,he⟩ := h w d
  exact ⟨i,c,hp,fun _ hz => he _ hz.1⟩

lemma Cell.box {κ : Type} {v : κ → ι} {c : κ → Qbar} {R : ℝ} (h : 0 < R) :
    Cell u (fun z => ∀ i, u.abs (z (v i)-c i) ≤ R) := by
  intro w hw
  push Not at hw
  obtain ⟨i,hi⟩ := hw
  refine ⟨v i,R,h,fun z hz => le_of_not_gt fun e => hi.not_ge ?_⟩
  rw [show _ - _ = (z (v i)-c i)-(z (v i)-w (v i)) by ring]
  exact u.sub_le (hz i) e.le

lemma cell_root [Finite ι] (S : Set (Poly ι))
    (fin : {w | ∀ g ∈ S, eval w g = 0}.Finite)
    {D : (ι → Qbar) → Prop} (sep : Cell u D)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ z, D z ∧ (∀ i, u.abs (z i) ≤ 1) ∧
      ∀ g ∈ S, u.abs (g.eval z) ≤ ε) :
    ∃ w, D w ∧ ∀ g ∈ S, eval w g = 0 := by
  classical
  by_contra h
  let R : Set (ι → Qbar) := {w | ∀ g ∈ S, eval w g = 0}
  have : Fintype R := fin.fintype
  choose i c hp he using fun w : R => sep w (fun d => h ⟨w,d,w.property⟩)
  let f := ∏ w : R, (MvPolynomial.X (i w) - C (w.val (i w)))
  have mem : f ∈ (Ideal.span S).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=Qbar), mem_vanishingIdeal_iff]
    intro w hw
    have rw' : w ∈ R := by
      intro g hg
      rw [← aeval_eq_eval]
      exact (mem_zeroLocus_iff.mp hw) g (Ideal.subset_span hg)
    rw [aeval_eq_eval]
    unfold f; rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨w,rw'⟩ : R))
    simp
  obtain ⟨n,hn⟩ := mem
  obtain ⟨A,hA,ha⟩ := span_bound u S _ hn
  have cp : 0 < (∏ w, c w)^n := pow_pos (Finset.prod_pos fun w _ => hp w) n
  obtain ⟨ε,hε,lt⟩ := exists_between (div_pos cp hA)
  obtain ⟨z,hz,hb,hg⟩ := approx ε hε
  apply ((lt_div_iff₀' hA).mp lt).not_ge
  refine le_trans ?_ (ha z hb ε hε hg)
  rw [map_pow,map_pow]
  refine pow_le_pow_left₀ (Finset.prod_nonneg fun w _ => (hp w).le) ?_ n
  unfold f
  simp_rw [map_prod,map_sub,eval_X,eval_C]
  exact Finset.prod_le_prod₀ (fun w _ => (hp w).le) (fun w _ => he w z hz)

end general

lemma batch_root (E : Equations X) (B : Batch X d) (fin : B.roots.Finite) (b : X.I)
    {D : (X.I → Qbar) → Prop} (sep : Cell u D)
    (approx : ∀ ε : ℝ, 0 < ε →
      ∃ y z, X.Normal u y z ∧ z b = 1 ∧ D z ∧ ∀ i, u.abs ((B.f i).eval z) ≤ ε) :
    ∃ y ∈ B.roots, ∃ z, X.Coords y z ∧ z b = 1 ∧ D z := by
  let L : Poly X.I := MvPolynomial.X b - 1
  let S := insert L (E.set ∪ Set.range B.f)
  let Z : Set (X.I → Qbar) := {w | ∀ g ∈ S, eval w g = 0}
  have hit (w) (hw : w ∈ Z) : ∃ y : B.roots, X.Coords y w ∧ w b = 1 := by
    have wb : w b = 1 := sub_eq_zero.mp (by simpa [L] using hw L (Set.mem_insert _ _))
    have wn : w ≠ 0 := by intro e; simp [e] at wb
    obtain ⟨y,hy⟩ := (E.locus wn).mp (fun g hg => hw g (Or.inr (Or.inl hg)))
    have root : y ∈ B.roots :=
      (B.mem_roots hy).mpr (fun i => hw _ (Or.inr (Or.inr ⟨i,rfl⟩)))
    exact ⟨⟨y,root⟩,hy,wb⟩
  have finite : Z.Finite := by
    choose f hc hb using fun w : Z => hit w w.property
    have := fin.fintype
    apply Set.finite_coe_iff.mp
    refine Finite.of_injective f fun w z h =>
      Subtype.ext ((hc w).eq ?_ (hb w) (hb z))
    rw [h]; exact hc z
  obtain ⟨w,wd,hw⟩ := cell_root S finite sep (by
    intro ε hε
    obtain ⟨y,z,hn,hb,hd,hg⟩ := approx ε hε
    refine ⟨z,hd,hn.small,?_⟩
    rintro g (rfl|hg'|⟨i,rfl⟩)
    · simpa [L,hb] using hε.le
    · rw [(E.locus hn.coords.ne_zero).mpr ⟨y,hn.coords⟩ g hg',map_zero]
      exact hε.le
    · exact hg i)
  obtain ⟨y,hy,hb⟩ := hit w hw
  exact ⟨y,y.property,w,hy,hb,wd⟩

/-- A mark and its coordinate chart on the radius-r tube. -/
structure Chart (u : Above p) (a : X.Pt) where
  b : X.I
  z : X.I → Qbar
  v : Fin X.g → X.I
  n : X.Normal u a z
  base : z b = 1
  lift (t : Fin X.g → Qbar) (ht : ∀ i, u.abs (t i-z (v i)) ≤ r p) :
    ∃ y w, X.Close u (r p) a y ∧ X.Normal u y w ∧ w b = 1 ∧ ∀ i, w (v i) = t i
  lip (y y' w w') : X.Close u (r p) a y → X.Close u (r p) a y' →
    X.Normal u y w → X.Normal u y' w' → w b = 1 → w' b = 1 →
      ∀ t : ℝ, (∀ i, u.abs (w (v i)-w' (v i)) ≤ t) → ∀ j, u.abs (w j-w' j) ≤ t

namespace Chart

lemma exists_chart (tubes : Tubes X p) (u : Above p) (a : X.Pt) :
    Nonempty (Chart u a) := by
  obtain ⟨z,b,n,hb⟩ := X.exists_unit u a
  obtain ⟨v,lift,lip⟩ := tubes u a z b n hb (r p) rpos rlt
  exact ⟨⟨b,z,v,n,hb,lift,lip⟩⟩

variable {a : X.Pt}

structure Box (C : Chart u a) (c : Fin X.g → Qbar) (y : X.Pt) (w : X.I → Qbar) : Prop where
  close : X.Close u (r p) a y
  n : X.Normal u y w
  base : w C.b = 1
  center (i) : u.abs (w (C.v i) - c i) ≤ r p ^ 2

variable {C : Chart u a} {y y' : X.Pt} {c : Fin X.g → Qbar} {w w' : X.I → Qbar}

lemma Box.coarse (h : C.Box c y w) (j) : u.abs (w j - C.z j) ≤ r p :=
  h.close.symm.sub_le h.n C.n h.base C.base j

lemma Box.lip (h : C.Box c y w) (h' : C.Box c y' w') {t}
    (ht : ∀ i, u.abs (w (C.v i)-w' (C.v i)) ≤ t) :
    ∀ j, u.abs (w j-w' j) ≤ t :=
  C.lip _ _ _ _ h.close h'.close h.n h'.n h.base h'.base t ht

lemma approx (E : Equations X) (B : Batch X d) (fin : B.roots.Finite)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y w, C.Box c y w ∧ ∀ i, u.abs ((B.f i).eval w) ≤ ε) :
    ∃ y ∈ B.roots, ∃ w, C.Box c y w := by
  let D (w : X.I → Qbar) :=
    (∀ j, u.abs (w j-C.z j) ≤ r p) ∧ (∀ i, u.abs (w (C.v i)-c i) ≤ r p^2)
  have sep : Cell u D := Cell.and (Cell.box (v:=id) rpos) (Cell.box (pow_pos rpos _))
  obtain ⟨y,hy,w,wn,wb,hc,he⟩ := batch_root E B fin C.b sep (fun ε hp =>
    let ⟨_,_,g,hg⟩ := h ε hp
    ⟨_,_,g.n,g.base,⟨g.coarse,g.center⟩,hg⟩)
  have n : X.Normal u y w := by
    refine ⟨wn,fun i => ?_,C.b, by rw [wb,map_one]⟩
    rw [← sub_add_cancel (w i) (C.z i)]
    exact u.add_le ((hc i).trans rlt.le) (C.n.small _)
  exact ⟨y,hy,w,(Surface.Close.of_sub n C.n hc).symm,n,wb,he⟩

lemma square_lt : r p ^ 2 < r p := by
  simpa [pow_two] using mul_lt_mul_of_pos_right (rlt (p:=p)) (rpos (p:=p))

lemma box_lift (hc : ∀ i, u.abs (c i-C.z (C.v i)) ≤ r p) {t : Fin X.g → Qbar}
    (ht : ∀ i, u.abs (t i-c i) ≤ r p^2) :
    ∃ y w, C.Box c y w ∧ ∀ i, w (C.v i) = t i := by
  obtain ⟨y,w,close,n,b,h⟩ := C.lift t (fun i => by
    rw [← sub_add_sub_cancel _ (c i)]
    exact u.add_le ((ht i).trans square_lt.le) (hc i))
  exact ⟨y,w,⟨close,n,b,fun i => by rw [h]; exact ht i⟩,h⟩

lemma contraction (E : Equations X) (B : Batch X d) (fin : B.roots.Finite)
    (hc : ∀ i, u.abs (c i-C.z (C.v i)) ≤ r p)
    (err : Fin X.g → (X.I → Qbar) → Qbar)
    (herr : ∀ i, ∀ {y w y' w'}, C.Box c y w → C.Box c y' w' →
      ∀ t, 0 < t → t ≤ 1 → (∀ j, u.abs (w j-w' j) ≤ r p*t) →
      PairBound u t (r p^2) (err i w) (err i w'))
    (hb : ∀ {y w}, C.Box c y w → ∀ i,
      u.abs ((B.f i).eval w) ≤ u.abs (w (C.v i) - c i + err i w)) :
    ∃ y ∈ B.roots, ∃ w, C.Box c y w := by
  have es {y w} (h : C.Box c y w) (i) : u.abs (err i w) ≤ r p^2 :=
    (herr i h h 1 zero_lt_one le_rfl (fun j => by simpa using (rpos (p:=p)).le)).left
  have step (n : ℕ) : ∃ y w, C.Box c y w ∧
      ∀ i, u.abs (w (C.v i) - c i + err i w) ≤ r p * r p^n := by
    induction n with
    | zero =>
      obtain ⟨y,w,h,g⟩ := box_lift hc (t:=c) (fun i => by rw [sub_self,map_zero]; positivity)
      exact ⟨y,w,h,fun i => by simpa [g] using (es h i).trans square_lt.le⟩
    | succ n ih =>
      obtain ⟨y,w,h,g⟩ := ih
      obtain ⟨y',w',h',g'⟩ := box_lift hc (t:=fun i => c i - err i w)
        (fun i => by simpa using es h i)
      have hw : ∀ j, u.abs (w' j-w j) ≤ r p * r p^n :=
        h'.lip h (fun i => by
          rw [← neg_sub, AbsoluteValue.map_neg,g',sub_sub_eq_add_sub]
          simpa only [sub_add_eq_add_sub] using g i)
      refine ⟨y',w',h',fun i => ?_⟩
      have e := (herr i h' h _ (pow_pos rpos _) (pow_le_one₀ rpos.le rlt.le) hw).sub
      rw [g', show _ + _ = err i w' - err i w by ring]
      exact e.trans_eq (by ring)
  apply approx E B fin
  intro ε hp
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hp rlt
  obtain ⟨y,w,h,g⟩ := step n
  exact ⟨y,w,h,fun i => (hb h i).trans ((g i).trans ((mul_le_of_le_one_left
    (pow_pos rpos _).le rlt.le).trans hn.le))⟩

def center (C : Chart u a) (i : Fin X.g) (j : Fin k) : Qbar :=
  C.z (C.v i) + (p:Qbar)*(j.val:Qbar)

def centers (C : Chart u a) (J : Fin X.g → Fin k) (i : Fin X.g) : Qbar :=
  C.center i (J i)

lemma center_sub (i) (j : Fin k) :
    u.abs (C.center i j - C.z (C.v i)) ≤ r p := by
  rw [center,add_sub_cancel_left]
  exact u.mul_le (abs_p u).le (abs_nat_le _ _)

lemma center_gap (hk : k < p.val) (i) {j l : Fin k} (hne : j ≠ l) :
    u.abs (C.center i j - C.center i l) = r p := by
  rw [center,center,add_sub_add_left_eq_sub,← mul_sub,map_mul, abs_p,
    abs_sub_nat u hk hne,mul_one]

variable {J : Fin X.g → Fin k}

lemma Box.gap (h : C.Box (C.centers J) y w) (hk : k < p.val)
    (i) {j} (hne : j ≠ J i) :
    u.abs (w (C.v i) - C.center i j) = r p := by
  have e := center_gap (C:=C) hk i hne.symm
  refine (abs_eq_of_sub_lt ?_).trans e
  rw [e,sub_sub_sub_cancel_right]
  exact (h.center i).trans_lt square_lt

lemma Box.unique (h : C.Box (C.centers J) y w) {J'}
    (h' : C.Box (C.centers J') y w') (hk : k < p.val) : J = J' := by
  obtain rfl := h.n.coords.eq h'.n.coords h.base h'.base
  exact funext fun i => by_contra fun g =>
    ((h.center i).trans_lt square_lt).ne (h'.gap hk i g)

lemma count (hk : k < p.val) (B : Batch X d) (fin : B.roots.Finite)
    (hit : ∀ J : Fin X.g → Fin k, ∃ y ∈ B.roots, ∃ w, C.Box (C.centers J) y w) :
    k ^ X.g ≤ Set.ncard {y ∈ B.roots | X.Close u (r p) a y} := by
  choose y hy w hw using hit
  have e : (Set.univ : Set (Fin X.g → Fin k)).ncard = k ^ X.g := by simp
  rw [← e]
  refine Set.ncard_le_ncard_of_injOn y (fun _ _ => ⟨hy _, (hw _).close⟩) ?_
    (fin.subset fun _ h => h.1)
  intro i _ j _ g
  exact (hw i).unique (g.symm ▸ hw j) hk

end Chart
end HarvestProof
end BSD.FullSha.Seed

/-!
# Many roots near every mark

At each mark choose chart coordinates and center grid of spacing p. Target
one equation per coordinate: selector times product of linear factors for
the k desired coordinate values. The selector kills this term near every
other mark, allowing simultaneous targets by adding up. A higher-order
functional error near the mark still allows all roots by contraction.

-/

namespace BSD.FullSha.Seed

namespace HarvestProof

open P2

variable {X : Surface} {p q : Nat.Primes} {F : Level} {u : Above p}
variable {m d k : ℕ} {x : Fin m → Above p → X.Pt} {P : Projection X} {H : ℝ}

open MvPolynomial

lemma Chart.fixed (T : Tests F x d k H P q) {n : Fin m} (c : Chart u (x n u))
    (σ) (hs : σ ∈ Gal F) (hu : σ ∈ u.decomp) (i) :
    σ (c.z i) = c.z i := by
  let s : Gal X.K := ⟨σ,Gal.antitone T.over hs⟩
  apply c.n.coords.coord_fixed c.base s
  rw [← T.equivariant s hs, show s.val • u = u from hu]

namespace Selector

lemma linear (T : Tests F x d k H P q) {n l : Fin m} (c : Chart u (x n u))
    (c' : Chart u (x l u)) :
    ∃ f : Poly X.I, Ready F u 1 f ∧ u.abs (f.eval c.z) = 1 ∧
      (n ≠ l → Haze u (x l u) 1 f) := by
  rcases eq_or_ne n l with rfl|hne
  · exact ⟨_,Ready.var c.b, by simp [c.base],fun h => (h rfl).elim⟩
  let a (ij : X.I × X.I) := u.abs (c.z ij.1*c'.z ij.2 - c.z ij.2*c'.z ij.1)
  obtain ⟨⟨i,j⟩,h⟩ := Finite.exists_max a
  let f := MvPolynomial.X i * C (c'.z j) - MvPolynomial.X j * C (c'.z i)
  have cnst (v) : Ready F u 0 (C (c'.z v) : Poly X.I) :=
    .cnst (c'.n.small v) (fun σ hs hu => c'.fixed T σ hs hu v)
  have ready : Ready F u 1 f :=
    ((Ready.var _).mul (cnst _)).sub ((Ready.var _).mul (cnst _))
  refine ⟨f,ready,le_antisymm (ready.small.eval c.n.small) ?_,fun _ => ?_⟩
  · simp only [f,map_sub,map_mul,eval_X,eval_C]
    exact le_of_not_gt (fun hlt => T.separate u hne hlt (Surface.Close.mk c.n c'.n (fun s t => h (s,t))))
  · intro y y' g g' w w' b b' t tp _ hw
    rw [pow_one]
    have lip := ready.small.pair_eval (mul_pos (rpos (p:=p)) tp).le
      (fun v => ⟨b.small v,b'.small v,by simpa [r] using hw v⟩)
    refine ⟨?_,?_,by simpa [r] using lip.sub⟩
    · simpa [f] using g.symm b c'.n i j
    · simpa [f] using g'.symm b' c'.n i j

lemma polynomial (T : Tests F x d k H P q) (charts : ∀ l, Chart u (x l u)) (n : Fin m) :
    ∃ s : Poly X.I, Ready F u (d-k) s ∧ u.abs (s.eval (charts n).z) = 1 ∧
      ∀ l, n ≠ l → Haze u (x l u) (k+1) s := by
  choose f ready hunit haze using fun l => linear T (charts n) (charts l)
  let D := d - k - m*(k+1)
  have eq : m*(k+1) + D = d-k := by
    have h := T.ample
    rw [add_mul,one_mul] at h
    omega
  have base : Ready F u m (∏ l, f l) := by simpa using Ready.prod ready Finset.univ
  have pad := (Ready.var (F:=F) (u:=u) (charts n).b).power_one D
  refine ⟨(∏ l, f l)^(k+1) * MvPolynomial.X (charts n).b ^ D, ?_,?_,?_⟩
  · rw [← eq,Nat.mul_comm]
    exact (base.power _).mul pad
  · simp [hunit,(charts n).base]
  · intro l hne
    apply Haze.mul_right _ pad.small
    apply Haze.pow_one
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact (haze l hne).mul_right (Ready.prod ready _).small

end Selector

namespace Chart

variable {a : X.Pt} {y : X.Pt} {w : X.I → Qbar}
variable {c : Chart u a} {J : Fin X.g → Fin k} {s : Poly X.I}

/-- One factor of the main degree-k polynomial for one chart, one output. -/
def factor (c : Chart u a) (i : Fin X.g) (j : Fin k) : Poly X.I :=
  MvPolynomial.X (c.v i) - MvPolynomial.X c.b * C (c.center i j)

def main (c : Chart u a) (k : ℕ) (i : Fin X.g) : Poly X.I :=
  ∏ j : Fin k, c.factor i j

lemma ready_factor (T : Tests F x d k H P q) {n} (c : Chart u (x n u))
    (i : Fin X.g) (j : Fin k) : Ready F u 1 (c.factor i j) := by
  refine (Ready.var _).sub ((Ready.var _).mul (.cnst ?_ ?_))
  · exact u.add_le (c.n.small _) (u.mul_le (abs_nat_le ..) (abs_nat_le ..))
  · intro σ hs hu
    simp [center,c.fixed T σ hs hu]

lemma ready_main (T : Tests F x d k H P q) {n} (c : Chart u (x n u))
    (i : Fin X.g) : Ready F u k (c.main k i) := by
  simpa [main] using Ready.prod (c.ready_factor T i) Finset.univ

def denom (c : Chart u a) (s : Poly X.I) (J : Fin X.g → Fin k)
    (i : Fin X.g) (w : X.I → Qbar) : Qbar :=
  s.eval w * ∏ j ∈ Finset.univ.erase (J i), (w (c.v i) - c.center i j)

lemma main_eval (h : c.Box (c.centers J) y w) (i) :
    (s * c.main k i).eval w =
      c.denom s J i w * (w (c.v i)-c.centers J i) := by
  rw [main, map_mul, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (J i))]
  simp [factor,h.base,denom,centers,mul_assoc]

lemma denom_abs (hk : k < p.val) (hs : CoeffBound u 1 s) (unit : u.abs (s.eval c.z) = 1)
    (h : c.Box (c.centers J) y w) (i) :
    u.abs (c.denom s J i w) = r p ^ (k-1) := by
  have seen := hs.pair_eval (rpos (p:=p)).le
    (fun v => ⟨h.n.small v,c.n.small v,by simpa using h.coarse v⟩)
  have e : u.abs (s.eval w) = 1 :=
    (abs_eq_of_sub_lt (seen.sub.trans_lt (by rw [unit,one_mul]; exact rlt))).trans unit
  rw [denom,map_mul,e,one_mul,map_prod,
    Finset.prod_congr rfl (fun j hj => h.gap hk i (Finset.mem_erase.mp hj).1)]
  simp

lemma denom_pair (hk : k < p.val) (hs : CoeffBound u 1 s)
    (h : c.Box (c.centers J) y w) {y' w'} (h' : c.Box (c.centers J) y' w') (i)
    {t : ℝ} (ht : 0 ≤ t) (hw : ∀ j, u.abs (w j-w' j) ≤ r p*t) :
    PairBound u t (r p^(k-1)) (c.denom s J i w) (c.denom s J i w') := by
  have seen := hs.pair_eval ht (fun j => pair_unit ht (hw j) (h.n.small _) (h'.n.small _))
  rw [denom,denom, ← one_mul (r p^(k-1))]
  apply seen.mul
  rw [← show (Finset.univ.erase (J i)).card = k-1 by simp]
  refine pair_prod ht (fun j hj => ?_)
  exact ⟨(h.gap hk i (Finset.mem_erase.mp hj).1).le,
    (h'.gap hk i (Finset.mem_erase.mp hj).1).le,
    by rw [sub_sub_sub_cancel_right]; exact hw _⟩

lemma hit_main (E : Equations X) (B : Batch X d) (fin : B.roots.Finite)
    (c : Chart u a) (kp : 0 < k) (hk : k < p.val) (hs : CoeffBound u 1 s)
    (unit : u.abs (s.eval c.z) = 1)
    (perturb : ∀ i, Haze u a (k+1) (B.f i - s * c.main k i)) :
    k ^ X.g ≤ Set.ncard {y ∈ B.roots | X.Close u (r p) a y} := by
  apply count (C:=c) hk B fin
  intro J
  let err (i) (w : X.I → Qbar) := (B.f i - s*c.main k i).eval w * (c.denom s J i w)⁻¹
  have pos : 0 < r p^(k-1) := pow_pos rpos _
  refine contraction E B fin (fun i => center_sub ..) err ?_ ?_
  · intro i _ _ _ _ h h' t tp t1 hw
    have bound := perturb i _ _ h.close h'.close _ _ h.n h'.n t tp t1 hw
    have inv := pair_inv (denom_pair hk hs h h' i tp.le hw) pos
      (denom_abs hk hs unit h i) (denom_abs hk hs unit h' i)
    rw [show r p ^ 2 = r p^(k+1) * (r p^(k-1))⁻¹ from by
      rw [← div_eq_mul_inv, eq_div_iff pos.ne', ← pow_add]; congr 1; omega]
    exact bound.mul inv
  · intro y w h i
    have e := denom_abs hk hs unit h i
    have hn := u.abs.pos_iff.mp (pos.trans_eq e.symm)
    have eq : (B.f i).eval w =
        c.denom s J i w * (w (c.v i)-c.centers J i + err i w) := by
      unfold err
      rw [mul_add, mul_left_comm _ _ (_⁻¹), mul_inv_cancel₀ hn,mul_one,
        ← main_eval h, map_sub, add_sub_cancel]
    rw [eq,map_mul,e]
    exact mul_le_of_le_one_left (u.abs.nonneg _) (pow_le_one₀ rpos.le rlt.le)

end Chart

lemma flood (E : Equations X) (T : Tests F x d k H P q) (u : Above p) :
    ∃ a : Batch X d, (∀ i, Ready F u d (a.f i)) ∧ Flood x k u a := by
  let c (n) : Chart u (x n u) := (Chart.exists_chart T.tubes u _).some
  choose s ready unit haze using Selector.polynomial T c
  have kd : k ≤ d := by
    have h := T.ample
    rw [add_mul,one_mul] at h; omega
  let f (i) (n) := s n * (c n).main k i
  have h (i) : Ready F u d (∑ n, f i n) := by
    rw [← Nat.sub_add_cancel kd]
    exact Ready.sum fun n => (ready n).mul ((c n).ready_main T i)
  refine ⟨⟨_, fun i => (h i).hom⟩,h,?_⟩
  intro b perturb fin n
  apply Chart.hit_main E b fin (c n) T.kp T.klt (ready n).small (unit n)
  intro i
  have g : Haze u (x n u) (k+1) (∑ l ∈ Finset.univ.erase n, f i l) :=
    Haze.sum fun l hl => (haze l n (Finset.mem_erase.mp hl).1).mul_right
      ((c l).ready_main T i).small
  change Haze u (x n u) (k+1) (b.f i - f i n)
  rw [← show (b.f i - ∑ l, f i l) + ∑ l ∈ Finset.univ.erase n, f i l = b.f i - f i n by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]; abel]
  exact (perturb n i).add g

end HarvestProof
end BSD.FullSha.Seed

end OAI.NumberTheory.BirchSwinnertonDyer
