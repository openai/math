module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Funnel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.Literal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Stylus.Palette
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Plume.Defect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.FunnelTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Funnel
open CategoryTheory P3.Vol Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Plume

/-! Moments of literal exponentials give both synthesis identities. -/

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {J D : Type} {M : PMBase W (J × D)}
variable {O : Stylus J} {A : Base W J}

open Polynomial

private theorem synthesis_of_coeff {H R : Type*} [Ring H] [Ring R] [Algebra ℝ R]
    (φ : H →+ R) (mul : ∀ a b, φ (a*b) = φ a * φ b)
    (u : H) (a : ℕ → H) (h : ∀ k, k.factorial • a k = (-u) ^ k)
    (f : ℝ[X] →ₗ[ℝ] R)
    (hf : ∀ k, f (X^k) = ((-1:ℝ)^k * k.factorial) • φ (a k)) :
    ∃ s : Synthesis R (φ 1) (φ u), s.run = f := by
  have g (k : ℕ) : f (X^k) = φ (u^k) := by
    rw [hf, ← smul_smul, Nat.cast_smul_eq_nsmul, ← map_nsmul, h]
    obtain hk|hk := Nat.even_or_odd k <;> simp [hk.neg_pow]
  refine ⟨⟨f, by simpa using g 0, ?_, ?_⟩, rfl⟩
  · intro p
    induction p using Polynomial.induction_on' with
    | add => simp only [mul_add, map_add, *]
    | monomial => rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm,
        ← pow_succ', map_smul, g, pow_succ', mul, map_smul, g, mul_smul_comm]
  · intro p
    induction p using Polynomial.induction_on' with
    | add => simp only [mul_add, map_add, add_mul, *]
    | monomial => rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm,
        ← pow_succ', map_smul, g, pow_succ, mul, map_smul, g, smul_mul_assoc]

private def run {s : Type} (z : Matrix s s (End (Formal.of W))) :
    ℝ[X] →ₗ[ℝ] Matrix s s (End W) where
  toFun p := .of fun i j => moment (z i j) p
  map_add' _ _ := Matrix.ext fun i j => map_add (moment (z i j)) _ _
  map_smul' _ _ := Matrix.ext fun i j => map_smul (moment (z i j)) _ _

private theorem synthesize {V : M.arch.exact.Cat}
    (a : Series V V) (u : End V) (h : ∀ k, k.factorial • a k = (-u) ^ k)
    (i : J × D) :
    ∃ s : Synthesis _ (V.e i) (u.mat i), s.run = run (M.repack a i) := by
  let φ : End V →+ Matrix (V.n i) (V.n i) (End W) := {
    toFun := fun f => f.mat i
    map_zero' := by erw [Proj.Hom.mat_zero]; rfl
    map_add' := by intros; erw [Proj.Hom.mat_add]; rfl
  }
  have hE : V.e i = φ 1 := by simp [φ, End.one_def]
  rw [hE]
  refine synthesis_of_coeff φ (by simp [φ, End.mul_def]) u a h _ (fun k => Matrix.ext fun j l => ?_)
  exact moment_X_pow (M.repack a i j l) k

/-! Choose an interval and obtain controlled operators
for the row and column of basis polynomials. -/

variable {lo hi : ℝ}

private abbrev WeightOn (A : Base W J) (lo hi : ℝ)
    {m : J × D → Log.Shape} (z : PMMF W m m) :=
  PMMWeight (fun i => A.u i.1) (fun _ => lo) (fun _ => hi) (fun _ => 0) z

variable (F : Funnel M id O A)

include F in
private theorem chooseInterval (hn : ∀ i, M.neg i ≤ 1) (hm : ∀ i, M.pos i ≤ 1)
    {m : J × D → Log.Shape} {z : PMMF W m m} (h : M.Good z) :
    ∃ lo hi : ℝ, 1 ≤ hi - lo ∧ (O.bend = true → 0 ≤ lo) ∧ WeightOn A lo hi z := by
  obtain ⟨v, hv, hz⟩ := h.wt
  refine ⟨if O.bend then 0 else -v, v+1, ?_, by simp +contextual, (hz.mono F.poly).relax ?_ ?_⟩
  · split <;> linarith
  · intro i
    split
    · rw [show M.neg i = 0 from F.positive ‹_› i, mul_zero]
    · nlinarith [hn i]
  · intro i
    nlinarith [hm i]

section Basis
variable {V : A.FCat D} {e u : V ⟶ V} {z : PMMF W V.n V.n}
variable (P : Panel A lo hi) (hz : M.Good z) (hw : WeightOn A lo hi z)
variable (s : ∀ i, Synthesis _ (e.mat i) (u.mat i)) (hs : ∀ i, (s i).run = run (z i))

include F hz hw hs

private theorem synthesizeTest {m n : J → Log.Shape} (hm : A.Static m) (hn : A.Static n)
    (p : ∀ j, Matrix (m j) (n j) ℝ[X])
    (hp : ∀ j r c, IsTest lo hi (p j r c) ∧ (p j r c).natDegree ≤ P.order j) :
    ∃ f : A.copies hn V ⟶ A.copies hm V, ∀ i, f.mat i = tile ((s i).form (p i.1)) := by
  refine ⟨⟨(fun i => .of fun x y => moment (z i x.1 y.1) (p i.1 x.2 y.2)), ?_⟩, ?_⟩
  · refine ⟨(A.copies hm V).size, (A.copies hn V).size, fun i x y => ?_, ?_⟩
    · exact F.support i (Formal.moment_mem (hz.mem _ _ _) _)
    · let K := Σ i, ((A.copies hm V).n i) × ((A.copies hn V).n i)
      refine (hw.entryAt (fun k : K => k.1) (fun k => k.2.1.1) (fun k => k.2.2.1)).test
        (fun k => (hp k.1.1 k.2.1.2 k.2.2.2).1)
        ((P.moderate.comp (fun k : K => k.1.1)).of_le' (fun k => ?_))
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (hp ..).2
  · intro i
    rw [Synthesis.form, hs]
    rfl

private theorem synthesize_row :
    ∃ f : A.copies (P.size F.size) V ⟶ A.copies F.size V,
      ∀ i, f.mat i = tile ((s i).row (P.nodes i.1) (O.shape i.1)) := by
  obtain ⟨f, hf⟩ := F.synthesizeTest P hz hw s hs F.size (P.size F.size)
    (fun j => .of fun r c => if r = c.1 then (P.nodes j).basis c.2 else 0) (by
      intro j r c
      rw [Matrix.of_apply]
      split
      · exact ⟨(P.nodes j).test _, (P.nodes j).degree _⟩
      · exact ⟨.zero, by simp⟩)
  refine ⟨f, fun i => (hf i).trans (congrArg tile (Matrix.ext fun r c => ?_))⟩
  erw [Synthesis.form, Synthesis.row, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    apply_ite (⇑(s i).run), map_zero]

private theorem synthesize_col :
    ∃ f : A.copies F.size V ⟶ A.copies (P.size F.size) V,
      ∀ i, f.mat i = tile ((s i).col (P.nodes i.1) (O.shape i.1)) := by
  obtain ⟨f, hf⟩ := F.synthesizeTest P hz hw s hs (P.size F.size) F.size
    (fun j => .of fun r c => if r.1 = c then (P.nodes j).basis r.2 else 0) (by
      intro j r c
      rw [Matrix.of_apply]
      split
      · exact ⟨(P.nodes j).test _, (P.nodes j).degree _⟩
      · exact ⟨.zero, by simp⟩)
  refine ⟨f, fun i => (hf i).trans (congrArg tile (Matrix.ext fun r c => ?_))⟩
  erw [Synthesis.form, Synthesis.col, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    apply_ite (⇑(s i).run), map_zero]

end Basis

/-! At the test precision replace jets by palette polynomials,
to which the divided difference argument applies. -/

variable [CostLinear ℝ C]

private theorem rawExp (G : EdgeKit W D)
    (hp : Moderate A.u A.prec)
    (hn : ∀ i, M.neg i ≤ 1) (hm : ∀ i, M.pos i ≤ 1)
    {V : A.FCat D} (a : (G.raw A).Hom V V)
    {z : PMMF W V.n V.n} (hz : M.Good z)
    {e u : V ⟶ V}
    (he : (G.raw A).pre e a = a)
    (he' : (G.raw A).post a e = a)
    (hu : (G.raw A).Equivar u a a)
    (hs : ∀ i, ∃ s : Synthesis _ (e.mat i) (u.mat i), s.run = run (z i)) :
    (G.raw A).Equivar (F.send hz) (F.repeatEdge G a) (F.repeatEdge G a) := by
  choose s hs using hs
  obtain ⟨lo, hi, hw, hb, ht⟩ := F.chooseInterval hn hm hz
  obtain ⟨P⟩ := F.tame.palette W (.const _ lo) (.const _ hi) (fun h _ => hb h) hp
  let panel : Panel A lo hi := ⟨hw, P.depth, P.depth_moderate⟩
  have test : Test panel (J := O.shape) (fun j => .of (P.ink j)) :=
    ⟨P.degree, _, P.load_moderate, P.bound⟩
  obtain ⟨L, mL⟩ := F.synthesize_row panel hz ht s hs
  obtain ⟨R, mR⟩ := F.synthesize_col panel hz ht s hs
  obtain ⟨f, hf, mf⟩ := intertwine G a he he' hu s F.size test L R mL mR
  suffices rel : (A.arch D).ctrl.Rel (F.send hz).mat f.mat by
    exact ((G.precise A).post rel _).trans (hf.trans ((G.precise A).pre rel _).symm)
  refine ⟨(A.arch D).good_sub (F.send hz).good f.good, ?_, fun h => by cases F.strict.symm.trans h⟩
  let n := (A.copies F.size V).n
  let K := Σ i, (n i) × (n i)
  have tail := P.tail (F := fun k : K => z k.1 k.2.1.1 k.2.2.1)
    (w := fun _ => 0) (fun k : K => k.1.1)
    (ht.entryAt (fun k : K => k.1) (fun k => k.2.1.1) (fun k => k.2.2.1))
    (fun k => k.2.1.2) (fun k => k.2.2.2)
  simp only [zero_sub] at tail
  refine ScaledWeight.congr tail (fun k => ?_)
  rw [MF.sub_apply, mf, Synthesis.form, hs]
  rfl

variable {X : M.arch.exact.Cat}

public lemma via_plume (F : Funnel M id O A) (G : EdgeKit W D)
    (hp : Moderate A.u A.prec)
    (hn : ∀ i, M.neg i ≤ 1) (hm : ∀ i, M.pos i ≤ 1)
    (a : (F.plain G).Hom (M.arch.fromExact.functor.obj X) (M.arch.fromExact.functor.obj X))
    {u : End X} {g} (h : M.Exponential u g)
    (q : (F.plain G).Equivar (M.arch.fromExact.functor.map u) a a) :
    (F.jet G).Equivar g ((F.embed G).edge a) ((F.embed G).edge a) := by
  obtain ⟨b, hb, r, hr, rfl⟩ := h
  let v := F.reindex.mapRep (M.arch.fromExact.mapRep u.rep)
  have hu := ((G.raw A).square_arrow_iff (G.precise A) a a v v).mp (by
    dsimp only [v]
    erw [← Reindex.map_arrow, ← Reindex.map_arrow, Proj.Hom.arrow_rep]
    exact q)
  refine (F.arrow_iff G a a r).mpr (F.rawExp G hp hn hm a.val r.good
    a.property.1 a.property.2 hu (fun i => ?_))
  erw [hr]
  exact synthesize b u hb i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Funnel
