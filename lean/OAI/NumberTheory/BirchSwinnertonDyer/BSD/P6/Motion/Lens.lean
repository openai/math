module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Walks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.FunnelTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Lenses for the finite-model walks test

A lens specifies the test, jet-length and precision parameters,
and size bound on placement cost. We establish the jet Funnel
for this test on the moment categories over all placements
and depth cutoffs.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

open Log

/-- Nominal parameter at a Lens chamber. -/
abbrev lamp (n : ℕ) : ℝ := ell n

/-- Jet parameters for a walk test. -/
structure Lens where
  t : ℝ
  O : Stylus ℕ
  prec : ℕ → ℕ
  tame : O.Tame lamp
  order : ExpLin lamp (fun n => O.order n)
  budget : ExpLin lamp (fun n => prec n)
  ample (n) : n ≤ prec n

/-- Joint parameters and tester on the corresponding placement chamber. -/
structure Ray (W : C) extends Lens where
  G : EdgeKit W (Cab t)

/-- Closed support for a PM category used in the walk test. -/
@[ext]
structure Region (W : C) where
  S : Subalgebra ℝ (End W)
  closed : IsClosed (S : Set (End W))

abbrev walkParam (i : Place × ℕ) : ℝ :=
  |i.1.cost| + ell i.2

namespace Lens

/-- Affine tests for bilateral, possibly chart tests for positive. -/
abbrev optic (L : Lens) (bi : Bool) : Stylus ℕ :=
  { L.O with bend := !bi && L.O.bend }

abbrev depth (L : Lens) (n : ℕ) := testDepth (L.prec n)

abbrev sample (L : Lens) (p : ℕ × Cab L.t) := (p.2.val,L.depth p.1)

/-- The row base of the walk test, in a region. -/
abbrev row (L : Lens) (s : Region W) : Base W ℕ where
  u := lamp
  prec n := L.prec n
  strict := false
  S := s.S

lemma id_budget : ExpLin lamp (fun n => (n : ℝ)) := Lin.refl _

lemma square_budget : ExpLin lamp (fun n => ((n^2 : ℕ) : ℝ)) := by
  simpa only [sq, Nat.cast_mul] using id_budget.mul id_budget

lemma quadratic_tame (x : ℂ) : (quadratic x).Tame lamp :=
  ⟨Poly.const lamp x.re, Moderate.const lamp ‖x‖, square_budget.moderate⟩

/-- The test for extracting walks. -/
abbrev activate (t : ℝ) (x : ℂ) : Lens where
  t := t
  O := quadratic x
  prec := id
  tame := quadratic_tame x
  order := square_budget
  budget := id_budget
  ample _ := le_rfl

end Lens

namespace Region

instance : PartialOrder (Region W) := .lift S (fun _ _ => Region.ext)

lemma le_def {s t : Region W} : s ≤ t ↔ s.S ≤ t.S := Iff.rfl

instance : OrderTop (Region W) where
  top := ⟨⊤, isClosed_univ⟩
  le_top _ := le_def.mpr le_top

@[simp] lemma top_S : (⊤ : Region W).S = ⊤ := rfl

/-- Hypothesis for joint tensor operations. -/
structure Joint (s t u : Region W) : Prop where
  left : s ≤ u
  right : t ≤ u
  comm : ∀ a ∈ s.S, ∀ b ∈ t.S, Commute a b

lemma Joint.swap {s t u : Region W} (h : s.Joint t u) : t.Joint s u :=
  ⟨h.right, h.left, fun b hb a ha => (h.comm a ha b hb).symm⟩

/-- The PM category. Positive (`bi = false`) or bilateral (`true`). -/
abbrev pm (s : Region W) (bi : Bool) : PMBase W (Place × ℕ) where
  u := walkParam
  prec i := i.2
  S _ := s.S
  neg _ := if bi then 1 else 0
  prec_nonneg _ := Nat.cast_nonneg _
  neg_nonneg _ := by split <;> norm_num

abbrev arch (s : Region W) := (s.pm false).arch

variable {s t u : Region W}

lemma row_change (h : s ≤ t) (L : Lens) : (L.row s).Change (fun i => i) (L.row t) :=
  (L.row s).changeSupport h

lemma Joint.external (h : s.Joint t u) (L : Lens) : (L.row s).External (L.row t) (L.row u) :=
  ⟨row_change h.left _, row_change h.right _, h.comm⟩

lemma arch_reindex (h : s ≤ t) : Reindex s.arch.ctrl (fun i => i) t.arch.ctrl :=
  Arch.weaken _ _ (.refl _) (fun _ => h) (fun _ => ⟨rfl, fun _ => le_rfl⟩)

lemma exact_reindex (h : s ≤ t) :
    Reindex s.arch.exact.ctrl (fun i => i) t.arch.exact.ctrl :=
  Arch.weaken _ _ (.refl _) (fun _ => h) (fun h => by cases h)

lemma Joint.kArch (h : s.Joint t u) : Kronecker s.arch.ctrl t.arch.ctrl u.arch.ctrl :=
  Arch.kronecker _ _ _ (arch_reindex h.left) (arch_reindex h.right) (fun _ => h.comm)

lemma Joint.kExact (h : s.Joint t u) :
    Kronecker s.arch.exact.ctrl t.arch.exact.ctrl u.arch.exact.ctrl :=
  Arch.kronecker _ _ _ (exact_reindex h.left) (exact_reindex h.right) (fun _ => h.comm)

variable [CostLinear ℝ C]

lemma reindex (bi : Bool) (h : s ≤ t) :
    Reindex (s.pm bi).ctrl (fun i => i) (t.pm bi).ctrl :=
  PMBase.weaken _ _ (.refl _) (fun _ => h) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)

lemma bilateral (s : Region W) :
    Reindex (s.pm false).ctrl (fun i => i) (s.pm true).ctrl :=
  PMBase.weaken _ _ (.refl _) (fun _ => le_rfl) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun _ => le_rfl)

lemma Joint.kPM (h : s.Joint t u) (bi : Bool) :
    Kronecker (s.pm bi).ctrl (t.pm bi).ctrl (u.pm bi).ctrl :=
  PMBase.kronecker _ _ _ (reindex bi h.left) (reindex bi h.right) (fun _ => h.comm)

end Region

lemma testDepth_prec (c : ℝ) (hc : 0 < c) :
    ∃ b : ℝ, ∀ n : ℕ, (n : ℝ) ≤ c * testDepth n + b := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  refine ⟨(k^2 : ℕ), fun n => ?_⟩
  by_cases hn : k^2 ≤ n
  · apply le_add_of_le_of_nonneg _ (Nat.cast_nonneg _)
    rw [testDepth, Nat.cast_mul, mul_comm (n : ℝ), ← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) <|
      (div_le_iff₀' hc).mp (hk.le.trans (Nat.cast_le.mpr (Nat.le_sqrt'.mpr hn)))
  · exact le_add_of_nonneg_of_le (by positivity) (Nat.cast_le.mpr (not_le.mp hn).le)

namespace Lens
variable (L : Lens)

lemma testDepth_ge (n : ℕ) : n ≤ testDepth n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Nat.zero_le _
  · exact Nat.le_mul_of_pos_right n (Nat.sqrt_pos.mpr hn)

lemma depth_ge (n : ℕ) : n ≤ L.depth n := (L.ample n).trans (testDepth_ge _)

lemma depth_expLin : ExpLin lamp (fun n => L.depth n) := by
  simp only [depth,testDepth,Nat.cast_mul]
  refine L.budget.mul (L.budget.of_le' (fun n => ?_))
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Nat.sqrt_le_self _)

-- Adapted from sampleLin (Shaft)
lemma sample_lin : Lin (lamp ∘ Prod.fst) (walkParam ∘ L.sample) := by
  apply Lin.add _ (L.depth_expLin.ell.comp Prod.fst)
  exact (Lin.const _ L.t).of_le' (fun p =>
    (abs_abs _).trans_le ((abs_of_nonneg p.2.val.cost_nonneg).trans_le p.2.prop))

lemma tame_optic (bi : Bool) : (L.optic bi).Tame lamp :=
  ⟨L.tame.real,L.tame.norm,L.tame.order⟩

lemma funnel (s : Region W) (bi : Bool) :
    Funnel (s.pm bi) L.sample (L.optic bi) (L.row s) where
  poly := L.sample_lin.poly
  neg := Poly.const ..
  pos := Poly.const ..
  prec c hc := (testDepth_prec c hc).imp (fun _ h p => h (L.prec p.1))
  support _ := le_rfl
  closed := s.closed
  tame := L.tame_optic bi
  positive := by
    intro h p
    cases bi
    · rfl
    · cases h
  strict := rfl

end Lens

abbrev Region.hard (s : Region W) := s.arch.fromExact.functor

abbrev Region.static [CostLinear ℝ C] (s : Region W) (bi : Bool) :
    s.arch.Cat ⥤ (s.pm bi).Cat :=
  (s.pm bi).static.functor

namespace Ray

variable (R : Ray W)

/-- Edge bimodule for the input actions in the jet test. -/
abbrev plain (s : Region W) : Bimod s.arch.Cat :=
  (R.funnel s false).plain R.G

/-- An input action. -/
abbrev Act (s : Region W) (X : s.arch.Cat) :=
  (R.plain s).Hom X X

/-- External product of edges for the test. -/
abbrev tensor {s t u : Region W} (h : s.Joint t u) :
    Bimod.Map₂ (R.plain s) (R.plain t) (R.plain u) h.kArch.obj h.kArch.map :=
  (R.funnel s false).tensorPlain (R.funnel t false) (R.funnel u false) R.G
    h.kArch (h.external R.toLens)

/-- Standard edge on the identity wire. -/
abbrev unit (s : Region W) : R.Act s (Proj.one _) :=
  R.G.unit (R.row s)

variable [CostLinear ℝ C]

/-- Edge bimodule of jets. -/
abbrev jet (s : Region W) (bi : Bool) : Bimod (s.pm bi).Cat :=
  (R.funnel s bi).jet R.G

/-- Embedding from hard precision. -/
abbrev embed (s : Region W) (bi : Bool) :
    Bimod.Map (R.plain s) (R.jet s bi) (s.static bi) :=
  (R.funnel s bi).embed R.G

/-- Equivariance on the lens test. -/
abbrev Test (s : Region W) (bi : Bool)
    {X Y : s.arch.Cat} (a : R.Act s X) (b : R.Act s Y)
    (f : (s.static bi).obj X ⟶ (s.static bi).obj Y) : Prop :=
  (R.jet s bi).Square ((R.embed s bi).edge a) ((R.embed s bi).edge b) f f

lemma Test.tensor {R : Ray W} {s t u : Region W} {bi : Bool} (h : s.Joint t u)
    {X X' : s.arch.Cat} {Y Y' : t.arch.Cat}
    {a : R.Act s X} {a' : R.Act s X'} {b : R.Act t Y} {b' : R.Act t Y'}
    {f g} (hf : R.Test s bi a a' f) (hg : R.Test t bi b b' g) :
    R.Test u bi ((R.tensor h).edge a b) ((R.tensor h).edge a' b')
      (PMBase.staticMap (h.kPM bi) h.kArch f g) :=
  (R.funnel s bi).tensor_square (R.funnel t bi) (R.funnel u bi) R.G
    (h.external R.toLens) h.kArch (h.kPM bi) hf hg

end Ray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
