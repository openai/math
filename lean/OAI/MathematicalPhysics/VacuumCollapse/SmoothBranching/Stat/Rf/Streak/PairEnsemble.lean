module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairNaturalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairVenue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairRapid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Streak.PairVoices

/-!
# Marking the covariance basis

The natural covariance in Rf7. We have a
macroscopically smooth family of pairs solving frozen algebraic
equations to two orders (see `CovBasisAPI`). To handle an
additional low field, we will take these same coefficients but
mark them with the appropriate components of the lower arguments.

We check that this preserves principal cancellations with the
low-input operators, in rapid pair norms and at the needed sharp
price. We then specialize to the system and estimate residuals on
paths. Main results:

* `Harmony.full`: given abstract coefficient cancellations
  (`Harmony`) obtain cancellations with low fields, once and
  twice marked.
* `candidate_residual`: residual estimate for a natural
  covariance built this way (path at a point).
* `insertion_residual`: residual for a correction involving
  a second field, using the one-marker calculation.
* `addLin_cOne`, `addQuad_cOne`, `handle_step`: time regularity
  by the entrywise product rule.
* Finally specialize to the regularity of low fields on the
  feedback trajectory, proving the natural and cubic contracts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Streak

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Micro Ultra
open scoped FastInstances
open Freq (N)

variable {𝓥 : Venue} {I J : Type}

section

/-- Mark the first slot. -/
abbrev mark (n : ℝ) (y : FSeq 3 J) (j : J) :
    FPair I I →ₗ[ℂ] FPair I I :=
  onFst (Port I) (stamp n (pr j y))

variable [Fintype J]

def playLin (n : ℝ) (y : FSeq 3 J) (W : J → FPair I I) :=
  ∑ j, mark n y j (W j)

def playQuad (n : ℝ) (y z : FSeq 3 J) (U : J → J → FPair I I) :=
  ∑ j, ∑ k, mark n z k (mark n y j (U j k))

attribute [irreducible] playLin playQuad

/-- Data at one time: the linear operator, quadratic and cubic
terms with the low inputs to come, and pairs at orders 0, 1, 2. -/
structure Score (I J : Type) where
  H : FOp 3 I I
  R : FOp 3 I J
  F : Quadratic I
  G : Cubic I
  f : J → FOp 3 I I
  g : J → J → FOp 3 I I
  Z : FPair I I
  W : J → FPair I I
  U : J → J → FPair I I

def Score.first (S : Score I J) (j : J) :=
  lyap S.H (S.W j) + lyap (S.f j) S.Z

def Score.second (S : Score I J) (j k : J) :=
  lyap S.H (S.U j k) + lyap (S.f j) (S.W k) + lyap (S.g j k) S.Z

variable [Fintype I] [Freq]

/-- Good coefficients at three orders, and cancellation
at the two positive orders. -/
structure Harmony (𝓥 : Venue) (S : Hy (Score I J)) : Prop where
  H : InkOp 𝓥.narrow sharp 1 S.H
  R : Input 𝓥.wide (-1) S.R
  fountain : Fountain 𝓥 S.R
  F : Duet 𝓥 S.R S.F S.f
  G : Trio 𝓥 S.R S.G S.g
  Z : Chime 𝓥 S.Z
  W (j : J) : Chime 𝓥 (S.W j)
  U (j k : J) : Chime 𝓥 (S.U j k)
  first (j : J) : Weighs .strong (S.first j) 1
  second (j k : J) : Weighs .strong (S.second j k + S.second k j) 1

variable [QTAPI] {X Y : Hy ℝ} {x : Hy (FSeq 3 I)} {y z : Hy (FSeq 3 J)}

theorem weighs_playLin {W : Hy (J → FPair I I)} (hw : ∀ j : J, Weighs .strong (W j) 1)
    (s : Tier) (hy : Low s.s y X) :
    Weighs s (playLin N y W) X := by
  simp only [playLin]
  refine Weighs.sum fun j _ => ?_
  exact ((hw j).left ((hy.pr j).act_stamp s) .right).trans (by fgrow [])

theorem weighs_playQuad {U : Hy (J → J → FPair I I)} (hu : ∀ j k : J, Weighs .strong (U j k) 1)
    (s : Tier) (hy : Low s.s y X) (hz : Low high z Y) :
    Weighs s (playQuad N y z U) (X*Y) := by
  simp only [playQuad]
  refine Weighs.sum fun j _ => Weighs.sum fun k _ => ?_
  have h := (hu j k).left ((hy.pr j).act_stamp s) .right
  exact (h.left ((hz.pr k).act_stamp .strong) .left).trans (by fgrow [])

theorem weighs_playQuad' {U : Hy (J → J → FPair I I)} (hu : ∀ j k : J, Weighs .strong (U j k) 1)
    (s : Tier) (hy : Low high y Y) (hz : Low s.s z X) :
    Weighs s (playQuad N y z U) (X*Y) := by
  simp only [playQuad]
  refine Weighs.sum fun j _ => Weighs.sum fun k _ => ?_
  have h := (hu j k).left ((hy.pr j).act_stamp .strong) .left
  exact (h.left ((hz.pr k).act_stamp s) .right).trans (by fgrow [])

section

variable {s : Tier}
omit [QTAPI] [Fintype I]

theorem Weighs.of_sub {A B : Hy (FPair I I)}
    (h : Weighs s (A-B) X) (g : Weighs s B X) : Weighs s A X := by
  simpa only [sub_add_cancel] using h.add g

theorem Weighs.of_right {A B : Hy (FPair I I)}
    (g : Weighs s B X) (h : Weighs s (A-B) X) : Weighs s A X :=
  h.of_sub g

theorem Weighs.plus {A B C D : Hy (FPair I I)}
    (h : Weighs s (A-B) X) (g : Weighs s (C-D) X) :
    Weighs s (A+C-(B+D)) X := by
  simpa only [add_sub_add_comm] using h.add g

end

namespace Harmony

variable {S : Hy (Score I J)}

/-! ## Order one -/

theorem float (h : Harmony 𝓥 S) (s : Tier) (hx : Low s.s x X) (j : J) :
    Floats 𝓥 s (stamp (I := I) N (pr j (S.R x))) X :=
  ((h.R.minus hx).pr j).floats s (h.fountain x j)

theorem lin_piece (h : Harmony 𝓥 S) (s : Tier) (hx : Low s.s x X) (j : J) :
    Weighs s (lyap S.H (mark N (S.R x) j (S.W j)) +
      lyap (S.f j ∘ₗ stamp N (pr j (S.R x))) S.Z) X := by
  have f := h.float s hx j
  refine Weighs.of_right
    (((h.first j).left f.lift .right).trans (by fgrow [])) ?_
  simp only [Score.first, map_add]
  exact (f.pass (h.W j) h.H).plus (f.pull h.Z (h.F.ink j))

theorem lin_play (h : Harmony 𝓥 S) (s : Tier) (hx : Low s.s x X) :
    Weighs s (lyap S.H (playLin N (S.R x) S.W) + lyap (playOne N S.f (S.R x)) S.Z) X := by
  simp only [playLin, playOne, map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  exact Weighs.sum fun j _ => h.lin_piece s hx j

/-- Order-one cancellation for the marked coefficients. -/
theorem lin (h : Harmony 𝓥 S) (s : Tier) (hx : Low s.s x X) :
    Weighs s (lyap S.H (playLin N (S.R x) S.W) + lyap (S.F x) S.Z) X := by
  refine (h.lin_play s hx).of_right ?_
  simp only [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub]
  exact (h.Z.weighs.act (h.F.leading s hx) .right).trans (by fgrow [])

/-! ## Order two -/

theorem second_crude (h : Harmony 𝓥 S) (j k : J) :
    Weighs .strong (S.second j k) N := by
  simp only [Score.second]
  have a := (h.U j k).weighs.act (acts_one h.H) .left
  have b := (h.W k).weighs.act (acts_one (h.F.ink j)) .left
  have c := h.Z.weighs.act (acts_one (h.G.ink j k)) .left
  exact ((a.add b).add c).trans (by fgrow [])

end Harmony

/-- Individual term indexed by j,k in the marked second-order
combination. -/
def knot (S : Score I J) (n : ℝ) (y : FSeq 3 J) (j k : J) :=
  lyap S.H (mark n y k (mark n y j (S.U j k))) +
    lyap (S.f j ∘ₗ stamp n (pr j y)) (mark n y k (S.W k)) +
    lyap (S.g j k ∘ₗ stamp n (pr k y) ∘ₗ stamp n (pr j y)) S.Z

attribute [irreducible] knot

namespace Harmony

variable {S : Hy (Score I J)}

theorem carry (h : Harmony 𝓥 S) (hy : Low (high-1) x Y) (j : J) :
    Acts .strong (stamp (I := I) N (pr j (S.R x))) Y :=
  ((h.R.minus' hy).pr j).act_stamp .strong

section

variable (h : Harmony 𝓥 S) (s : Tier) (hx : Low s.s x X) (hy : Low (high-1) x Y)
include h s hx hy

theorem clash (j k : J) :
    Acts s (bracket (I := I)
      (stamp N (pr k (S.R x))) (stamp N (pr j (S.R x)))) (N⁻¹ * (X*Y)) := by
  simpa only [Real.rpow_neg_one] using
    (((h.R.minus hx).lower (le_add_of_nonneg_right zero_le_one)).pr k).stamp_bracket (I := I)
      s ((h.R.minus' hy).pr j) (-1)

theorem float_two (j k : J) :
    Floats 𝓥 s (stamp (I := I) N (pr k (S.R x)) ∘ₗ stamp N (pr j (S.R x))) (X*Y) :=
  (h.float s hx k).product (h.float s hx j) (h.carry hy k) (h.carry hy j)
    (h.clash s hx hy j k)

/-- Pull off the two stamps, leaving the original combination. -/
theorem quad_piece (j k : J) :
    Weighs s
      (knot S N (S.R x) j k - onFst (Port I)
        (stamp N (pr k (S.R x)) ∘ₗ stamp N (pr j (S.R x))) (S.second j k)) (X*Y) := by
  have f := h.float_two s hx hy j k
  have a := f.pass (h.U j k) h.H
  have b := (h.float s hx k).mixed (h.float s hx j) (h.carry hy k) (h.carry hy j)
    (h.clash s hx hy j k) (h.W k) (h.F.ink j)
  have c := f.pull h.Z (h.G.ink j k)
  simpa only [knot, Score.second, map_add, onFst_comp, LinearMap.comp_apply] using (a.plus b).plus c

/-- Add the term with j,k reversed, commuting the stamps. -/
theorem quad_double (j k : J) :
    Weighs s (knot S N (S.R x) j k + knot S N (S.R x) k j) (X*Y) := by
  have a := (h.second j k).left (h.float_two s hx hy j k).lift .right
  have b := (h.second_crude k j).left (h.clash s hx hy k j) .right
  refine ((h.quad_piece s hx hy j k).plus (h.quad_piece s hx hy k j)).of_sub ?_
  refine (a.trans (by fgrow [])).of_right ?_
  simp only [map_add, add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub]
  exact b.trans (by fgrow [Freq.huge.pos])

theorem quad_sum :
    Weighs s (∑ j, ∑ k, knot S N (S.R x) j k) (X*Y) := by
  have g : Weighs s (∑ j, ∑ k, (knot S N (S.R x) j k + knot S N (S.R x) k j)) (X*Y) :=
    Weighs.sum fun j _ => Weighs.sum fun k _ => h.quad_double s hx hy j k
  refine (g.smul_const (2 : ℂ)⁻¹).congr (.of_forall ?_)
  intro
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
      one_smul, Finset.sum_comm]

theorem quad_play :
    Weighs s (lyap S.H (playQuad N (S.R x) (S.R x) S.U) +
      lyap (playOne N S.f (S.R x)) (playLin N (S.R x) S.W) +
      lyap (playTwo N S.g (S.R x)) S.Z) (X*Y) := by
  refine (h.quad_sum s hx hy).congr (.of_forall ?_)
  intro
  rw [playOne, map_sum, LinearMap.sum_apply]
  simp only [knot, playQuad, playLin, playTwo, map_sum, LinearMap.sum_apply,
    Finset.sum_add_distrib]

theorem quad :
    Weighs s (lyap S.H (playQuad N (S.R x) (S.R x) S.U) +
      lyap (S.F x) (playLin N (S.R x) S.W) + lyap (S.G x x) S.Z) (X*Y) := by
  refine (h.quad_play s hx hy).of_right ?_
  have hl : Weighs .strong (playLin N (S.R x) S.W) Y :=
    weighs_playLin (fun j => (h.W j).weighs) .strong (h.R.minus' hy)
  apply Weighs.plus
  · simp only [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub]
    exact hl.act (h.F.leading s hx) .right
  · simp only [← LinearMap.sub_apply, ← map_sub]
    exact (h.Z.weighs.act (h.G.leading s hx hy) .right).trans (by fgrow [])

end

/-! ## The full cancellation -/

omit [Freq] [QTAPI] [Fintype I] in
theorem expand (H A B : FOp 3 I I) (Z l q : FPair I I) :
    lyap (H + (A + B)) (Z + l + q) - lyap H Z =
      (lyap H l + lyap A Z) +
      (lyap H q + lyap A l + lyap B Z) +
      (lyap A q + lyap B l + lyap B q) := by
  simp only [map_add, LinearMap.add_apply]
  abel

/-- Preservation of the cancellation to cost X. The low field
has cost X at regularity s; at regularity high-1 we charge Y,
where NY² is bounded (all with the sharp budget). -/
theorem full (h : Harmony 𝓥 S) (s : Tier)
    (hx : Low s.s x X) (hy : Low (high-1) x Y)
    (small : N * Y^2 ≲[sharp] 1) :
    Weighs s (lyap (S.H + (S.F x + S.G x x))
        (S.Z + playLin N (S.R x) S.W + playQuad N (S.R x) (S.R x) S.U) -
      lyap S.H S.Z) X := by
  have m := (h.R.minus hx).lower (le_add_of_nonneg_right zero_le_one)
  have l := weighs_playLin (fun j => (h.W j).weighs) s m
  have q := weighs_playQuad (fun j k => (h.U j k).weighs) s m (h.R.minus' hy)
  have F := h.F.cost h.R .strong hy
  have G := h.G.cost h.R .strong hy hy
  simp only [expand]
  refine ((h.lin s hx).add ((h.quad s hx hy).trans ?_)).add
    ((((q.act F .left).trans ?_).add ((l.act G .left).trans ?_)).add ((q.act G .left).trans ?_))
  all_goals fgrow [small, Freq.huge.one_lt]

end Harmony

end

/-! ## The path to use -/

section

variable [Fintype J]

/-- First correction, including intended derivative. -/
def addLin (n : ℝ) (c : CovBasis I J) (y y' : ℝ → FSeq 3 J) : PairPath I :=
  (fun t => playLin n (y t) (fun j => (c.lin j).1 t),
   fun t => playLin n (y' t) (fun j => (c.lin j).1 t) +
            playLin n (y t) (fun j => (c.lin j).2 t))

/-- Second correction. -/
def addQuad (n : ℝ) (c : CovBasis I J) (y y' : ℝ → FSeq 3 J) : PairPath I :=
  (fun t => playQuad n (y t) (y t) (fun j k => (c.quad j k).1 t),
   fun t => playQuad n (y t) (y' t) (fun j k => (c.quad j k).1 t) +
            playQuad n (y' t) (y t) (fun j k => (c.quad j k).1 t) +
            playQuad n (y t) (y t) (fun j k => (c.quad j k).2 t))

/-- The natural covariance, given lower fields y. -/
def naturalCov (n : ℝ) (c : CovBasis I J) (y y' : ℝ → FSeq 3 J) : PairPath I :=
  c.base + addLin n c y y' + addQuad n c y y'

end

variable {X Y : Indices}

def score (σ : PairSheet I X Y) (n t : ℝ) (c : CovBasis I X.L) : Score I X.L where
  H := σ.base.lin n t
  R := σ.L.inGal n t
  F := (2 : ℂ) • σ.sys.q n t
  G := crew σ n t
  f := σ.base.prefOne n t
  g := σ.base.prefTwo n t
  Z := c.base.1 t
  W j := (c.lin j).1 t
  U j k := (c.quad j k).1 t

/-- Lower arguments coming from field x. -/
def handle (σ : PairSheet I X Y) (n : ℝ) (x : ℝ → FSeq 3 I) : ℝ → FSeq 3 X.L :=
  fun t => σ.L.inGal n t (x t)

/-- The low field of r for the natural covariance. -/
def substrate (n : ℝ) (r : ℝ → FSeq 3 I) : ℝ → FSeq 3 I :=
  fun t => low .hard n (r t)

/-- Candidate along history r, given also the intended derivative
of the lower arguments. -/
def candidate (σ : PairSheet I X Y) (n : ℝ) (c : CovBasis I X.L)
    (r : ℝ → FSeq 3 I) (y' : ℝ → FSeq 3 X.L) : PairPath I :=
  naturalCov n c (handle σ n (substrate n r)) y'

theorem pot_crew (σ : PairSheet I X Y) (n t : ℝ) (u : FSeq 3 I) :
    σ.sys.pot n t u = (2 : ℂ) • σ.sys.q n t u + crew σ n t u u := by
  rw [Sys.pot, crew_twice]

open Set

section
variable [QTAPI] [Freq] [Fintype I] {σ : Hy (PairSheet I X Y)}
variable {t : Hy ℝ} {q : Hy (Spectrum I)} {c : Hy (CovBasis I X.L)}

theorem cheap {Z : Hy (FPair I I)} (h : Pearl 𝓥.wide 0 Z) : Weighs .strong Z 1 := by
  simpa only [Real.rpow_zero] using! h.cost

theorem cheaper {Z : Hy (FPair I I)} (h : Pearl 𝓥.wide (-1) Z) (s : Tier) : Weighs s Z N⁻¹ := by
  simpa only [Real.rpow_neg_one] using Weighs.down h.cost s

theorem harmony (hσ : PairSheet.Valid 𝓥 σ) (hc : BasisValid 𝓥 σ.base q c)
    (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    Harmony 𝓥 (score σ N t c) where
  H := by
    simp only [score, Sys.lin]
    exact ((InkOp.of_std standard_cut).comp
      (((hσ.base.smooth_H 0).ink t).comp (.of_std standard_cut))).cong_order (by norm_num)
  R := slot_in hσ.L le_rfl t
  fountain := hσ.coh t
  F := duet_system hσ t
  G := trio_system hσ t
  Z := hc.base.chime ht
  W j := (hc.lin j).chime ht
  U j k := (hc.quad j k).chime ht
  first j := cheap (hc.first ht j)
  second j k := cheap (hc.second ht j k)

variable {A B : Hy ℝ} {y y' : Hy (ℝ → FSeq 3 X.L)}

section

variable (hc : BasisValid 𝓥 σ.base q c) (ht : Ev (t ∈ Icc (0:ℝ) 1))
include hc ht

theorem addLin_size (s : Tier) (hy : Low s.s (y t) A) :
    Weighs s ((addLin N c y y').1 t) A :=
  weighs_playLin (fun j => cheap ((hc.lin j).pearl ht)) s hy

theorem addLin_deriv (s : Tier) (hy : Low s.s (y t) A) (hy' : Low s.s (y' t) A) :
    Weighs s ((addLin N c y y').2 t) A :=
  (weighs_playLin (fun j => cheap ((hc.lin j).pearl ht)) s hy').add
    (weighs_playLin (fun j => cheap ((hc.lin j).pearl' ht)) s hy)

theorem addQuad_size (s : Tier) (hy : Low s.s (y t) A) (h : Low high (y t) B) :
    Weighs s ((addQuad N c y y').1 t) (A*B) :=
  weighs_playQuad (fun j k => cheap ((hc.quad j k).pearl ht)) s hy h

theorem addQuad_deriv (s : Tier) (hy : Low s.s (y t) A) (hy' : Low s.s (y' t) A)
    (h : Low high (y t) B) :
    Weighs s ((addQuad N c y y').2 t) (A*B) := by
  have f (j k : X.L) := cheap ((hc.quad j k).pearl ht)
  exact ((weighs_playQuad' f s h hy').add (weighs_playQuad f s hy' h)).add
    (weighs_playQuad (fun j k => cheap ((hc.quad j k).pearl' ht)) s hy h)

theorem natural_close (s : Tier) (hy : Low s.s (y t) A) (h : Low high (y t) B)
    (ha : N⁻¹ ≲[sharp] A) (hb : B ≲[sharp] 1) :
    Weighs s ((naturalCov N c y y').1 t - target N (qsum q t)) A := by
  simp only [naturalCov, Prod.fst_add, Pi.add_apply, add_sub_right_comm]
  exact (((cheaper (hc.close ht) s).trans ha).add (addLin_size hc ht s hy)).add
    ((addQuad_size hc ht s hy h).trans (by fgrow [hb]))

theorem natural_top (h : Low high (y t) B) (hb : B ≲[sharp] 1) :
    Weighs .strong ((naturalCov N c y y').1 t) 1 :=
  ((cheap (hc.base.pearl ht)).add
    ((addLin_size hc ht .strong h).trans hb)).add
      ((addQuad_size hc ht .strong h h).trans (by fgrow [hb]))

end

/-! ## Gating -/

variable {r : Hy (ℝ → FSeq 3 I)}

theorem pot_carry (hσ : PairSheet.Valid 𝓥 σ) (t : Hy ℝ) (s : Tier)
    {u : Hy (FSeq 3 I)} (hu : Low (s.s-1) u A) (h : Low (high-1) u B)
    (hb : B ≲[sharp] 1) :
    Acts s (σ.sys.pot N t u) (N*A) := by
  have l := slot_in hσ.L le_rfl t
  simp only [pot_crew]
  exact ((duet_system hσ t).cost l s hu).add
    (((trio_system hσ t).cost l s hu h).trans (by fgrow [hb]))

theorem gate_error (hσ : PairSheet.Valid 𝓥 σ) (s : Tier)
    (hu : Low (s.s-1) (substrate N r t) A) (h : Low (high-1) (substrate N r t) B)
    (hb : B ≲[sharp] 1) :
    Acts s (σ.sys.ins N .hard t (r t) - σ.sys.pot N t (substrate N r t)) A := by
  have g := (pot_carry hσ t s hu h hb).comp (carries_gate Tier.strong.s (-1)).acts .right
  refine (g.neg.trans (by fgrow [Freq.huge.pos])).congr (.of_forall ?_)
  intro
  simp only [Sys.ins, gate, Flavor.nu, substrate, LinearMap.comp_sub,
    show (1 : FOp 3 I I) = LinearMap.id from rfl, LinearMap.comp_id]
  abel

theorem insertion_high (hσ : PairSheet.Valid 𝓥 σ) (h : Low (high-1) (substrate N r t) B)
    (hb : B ≲[sharp] 1) :
    Acts .strong (σ.sys.ins N .hard t (r t)) (N * B) := by
  simpa only [sub_add_cancel] using
    ((gate_error hσ .strong h h hb).trans (by fgrow [Freq.huge.one_lt])).add
      (pot_carry hσ t .strong h h hb)

/-! ## Residual -/

theorem candidate_balance (hσ : PairSheet.Valid 𝓥 σ)
    (hc : BasisValid 𝓥 σ.base q c) (ht : Ev (t ∈ Icc (0:ℝ) 1))
    (s : Tier) (hu : Low s.s (substrate N r t) A) (h : Low (high-1) (substrate N r t) B)
    (small : N * B^2 ≲[sharp] 1) :
    Weighs s (lyap (σ.sys.gen N .hard r t) ((candidate σ N c r y').1 t) -
      lyap (σ.base.lin N t) (c.base.1 t)) A := by
  have a : Weighs s (lyap (σ.base.lin N t + σ.sys.pot N t (substrate N r t))
        ((candidate σ N c r y').1 t) -
      lyap (σ.base.lin N t) (c.base.1 t)) A := by
    simp only [pot_crew]
    exact (harmony hσ hc ht).full s hu h small
  refine Weighs.sub_trans ?_ a
  have hb : B ≲[sharp] 1 := by fgrow [small, Freq.huge.one_lt]
  have u : Weighs .strong ((candidate σ N c r y').1 t) 1 :=
    natural_top hc ht ((slot_in hσ.L le_rfl t).minus' h) hb
  simp only [Sys.gen, PairSheet.lin, ← LinearMap.sub_apply, ← map_sub, add_sub_add_left_eq_sub]
  exact (u.act (gate_error hσ s (hu.lower (sub_le_self _ zero_le_one)) h hb) .right).trans
    (by fgrow [])

theorem candidate_residual (hσ : PairSheet.Valid 𝓥 σ)
    (hc : BasisValid 𝓥 σ.base q c) (ht : Ev (t ∈ Icc (0:ℝ) 1))
    (s : Tier) (hu : Low s.s (substrate N r t) A) (h : Low (high-1) (substrate N r t) B)
    (hy' : Low s.s (y' t) A)
    (small : N * B^2 ≲[sharp] 1) (ha : N⁻¹ ≲[sharp] A) :
    Weighs s ((candidate σ N c r y').resid (σ.sys.gen N .hard r t) t) A := by
  refine Weighs.sub_trans ?_ (candidate_balance hσ hc ht s hu h small).symm
  have l := slot_in hσ.L le_rfl t
  have hy : Low s.s (handle σ N (substrate N r) t) A :=
    (l.minus hu).lower (le_add_of_nonneg_right zero_le_one)
  simp only [candidate, naturalCov, Prod.snd_add, Pi.add_apply, add_sub_right_comm]
  exact (((cheaper (hc.resid ht) s).trans ha).add (addLin_deriv hc ht s hy hy')).add
    ((addQuad_deriv hc ht s hy hy' (l.minus' h)).trans (by fgrow [small, Freq.huge.one_lt]))

variable {z : Hy (ℝ → FSeq 3 I)}

theorem insertion_balance (hσ : PairSheet.Valid 𝓥 σ)
    (hc : BasisValid 𝓥 σ.base q c) (ht : Ev (t ∈ Icc (0:ℝ) 1))
    (s : Tier) (hz : Low s.s (z t) A) :
    Weighs s (lyap (σ.base.lin N t) ((addLin N c (handle σ N z) y').1 t) +
      lyap ((2 : ℂ) • σ.sys.q N t (z t)) (target N (qsum q t))) A := by
  have a : Weighs s (lyap (σ.base.lin N t) ((addLin N c (handle σ N z) y').1 t) +
      lyap ((2 : ℂ) • σ.sys.q N t (z t)) (c.base.1 t)) A :=
    (harmony hσ hc ht).lin s hz
  refine a.of_right ?_
  simp only [add_sub_add_left_eq_sub, ← map_sub]
  have hu := (duet_system hσ t).cost (slot_in hσ.L le_rfl t) s
    (hz.lower (sub_le_self _ zero_le_one))
  exact ((cheaper (hc.close ht) .strong).symm.act hu .right).trans (by fgrow [Freq.huge.pos])

theorem insertion_residual (hσ : PairSheet.Valid 𝓥 σ)
    (hc : BasisValid 𝓥 σ.base q c) (ht : Ev (t ∈ Icc (0:ℝ) 1))
    (s : Tier) (hz : Low s.s (z t) A)
    (hy' : Low s.s (y' t) A) (h : Low (high-1) (substrate N r t) B)
    (hb : B ≲[sharp] 1) (ha : A ≲[sharp] N⁻¹) (hsmall : N*B*A ≲[sharp] N⁻¹) :
    Weighs s ((addLin N c (handle σ N z) y').resid (σ.sys.gen N .hard r t) t -
      lyap ((2 : ℂ) • σ.sys.q N t (z t)) (target N (qsum q t))) N⁻¹ := by
  have hy : Low s.s (handle σ N z t) A :=
    ((slot_in hσ.L le_rfl t).minus hz).lower (le_add_of_nonneg_right zero_le_one)
  simp only [Sys.gen, PairSheet.lin, PairPath.resid, map_add, LinearMap.add_apply]
  have e (a b c d : FPair I I) : a - (b+c) - d = a - (b+d+c) := by
    rw [sub_sub, add_right_comm]
  simp only [e]
  exact ((addLin_deriv hc ht s hy hy').trans ha).sub
    (((insertion_balance hσ hc ht s hz).trans ha).add
     (((addLin_size hc ht s hy).act (insertion_high hσ h hb) .left).trans hsmall))

end

/-! ## Time regularity of the corrections

The stamp depends on its field one matrix entry at a time.
So weak (entrywise) C¹ regularity of the field suffices,
since the only application is to finitely supported pairs.
-/

section

variable {D : Set ℝ} {n : ℝ}

theorem mark_mat (n : ℝ) (y : FSeq 3 J) (j : J) (p q : Port I × Port I) :
    mat (mark n y j) p q =
      (↑(lpLowSym (n ^ 2) (freq p.1.1)) : ℂ) *
        (y (p.1.1 - q.1.1, j) * unit q.1.2 p.1.2) * unit q.2 p.2 := by
  rw [mark, mat_onFst, stamp, mat, LinearMap.comp_apply, lpLow_apply]
  rw [← mat, mat_marker, pr_apply]

theorem mark_cap (hn : 1 ≤ n) (y : FSeq 3 J) (j : J) {T : FPair I I}
    (ht : PairCapped n T) : PairCapped n (mark n y j T) := by
  intro p hp
  rw [mark, onFst_apply]
  by_cases hk : p.2 ∈ cap n
  · exact capped_lpLow hn _ _ (fun g => hp ⟨g, hk⟩)
  · have hz : (fun i => T (i, p.2)) = 0 :=
      funext fun _ => ht _ (fun g => hk g.2)
    rw [hz, map_zero, Pi.zero_apply]

variable {y y' : ℝ → FSeq 3 J} [Fintype I]

/-- Mark a pair path. -/
private def tap (n : ℝ) (y y' : ℝ → FSeq 3 J) (j : J) (w : PairPath I) : PairPath I :=
  (fun t => mark n (y t) j (w.1 t),
   fun t => mark n (y' t) j (w.1 t) + mark n (y t) j (w.2 t))

private theorem tap_cOne (hn : 1 ≤ n) (hy : Step D y y')
    (j : J) {w : PairPath I} (hw : PairCOne n D w) :
    PairCOne n D (tap n y y' j w) := by
  have g : Step D (tap n y y' j w).1 (tap n y y' j w).2 := by
    refine Step.apply ⟨hw.deriv, hw.cont'⟩ ((finite_cap n).prod (finite_cap n))
      hw.cap hw.cap' ?_ ?_
    · intro p q t ht
      simp only [mark_mat]
      exact (((hy.deriv _ t ht).mul_const _).const_mul _).mul_const _
    · intro p q
      simp only [mark_mat]
      exact (continuousOn_const.mul ((continuousOn_pi.mp hy.cont' _).mul
        continuousOn_const)).mul continuousOn_const
  exact ⟨g.deriv, g.cont',
    fun t ht => mark_cap hn _ _ (hw.cap t ht),
    fun t ht => (mark_cap hn _ _ (hw.cap t ht)).add (mark_cap hn _ _ (hw.cap' t ht))⟩

variable [Fintype J] {c : CovBasis I J}

theorem addLin_cOne (hn : 1 ≤ n) (hy : Step D y y')
    (hc : ∀ j, PairCOne n D (c.lin j)) :
    PairCOne n D (addLin n c y y') := by
  have e : addLin n c y y' = ∑ j, tap n y y' j (c.lin j) := by
    refine Prod.ext (funext fun t => ?_) (funext fun t => ?_) <;>
      simp only [addLin, playLin, tap, Prod.fst_sum, Prod.snd_sum,
        Finset.sum_apply, Finset.sum_add_distrib]
  rw [e]
  exact PairCOne.sum fun j _ => tap_cOne hn hy j (hc j)

theorem addQuad_cOne (hn : 1 ≤ n) (hy : Step D y y')
    (hc : ∀ j k, PairCOne n D (c.quad j k)) :
    PairCOne n D (addQuad n c y y') := by
  have e : addQuad n c y y' =
      ∑ j, ∑ k, tap n y y' k (tap n y y' j (c.quad j k)) := by
    refine Prod.ext (funext fun t => ?_) (funext fun t => ?_) <;>
      simp only [addQuad, playQuad, tap, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
        map_add, Finset.sum_add_distrib, add_assoc]
  rw [e]
  exact PairCOne.sum fun j _ =>
    PairCOne.sum fun k _ => tap_cOne hn hy k (tap_cOne hn hy j (hc j k))

end

theorem Low.add [Freq] {x y : Hy (FSeq 3 I)} {s : ℝ} {A : Hy ℝ}
    (hx : Low s x A) (hy : Low s y A) :
    Low s (x+y) A :=
  fun d hd => (hx d hd).add (hy d hd)

/-- Supply the derivative of the lower arguments, also giving
the pointwise cost rule we need for it. -/
theorem handle_step [Freq] [QTAPI] [Fintype I]
    {σ : Hy (PairSheet I X Y)} (hσ : PairSheet.Valid 𝓥 σ)
    {x x' : Hy (ℝ → FSeq 3 I)} {D : Hy (Set ℝ)}
    (hx : Ev (Step D x x'))
    (h : Ev (∀ t ∈ D, Capped N (x t))) (h' : Ev (∀ t ∈ D, Capped N (x' t))) :
    ∃ y' : Hy (ℝ → FSeq 3 X.L), Ev (Step D (handle σ N x) y') ∧
      ∀ (s : ℝ) (t A : Hy ℝ), Low (s-1) (x t) A → Low (s-1) (x' t) A →
        Low s (y' t) A := by
  have hL : OpSmooth (-1) 2 (σ.L.inGal N) 𝓥.wide :=
    ((hσ.L.smooth _).comp (.steady (.of_std standard_cut))).cong_order (add_zero _)
  obtain ⟨L', hd, hl⟩ := hL.next
  refine ⟨fun t => L' t (x t) + σ.L.inGal N t (x' t), ?_, fun s t A g g' => ?_⟩
  · filter_upwards [hx, h, h', hd, hl.continuous] with _ hx h h' hd hl
    exact hx.apply (finite_cap _) h h' (hd.mono (subset_univ _))
      (fun j i => (hl j i).mono (subset_univ _))
  · simpa only [sub_neg_eq_add, sub_add_cancel] using
      (g.ord (hl.ink t).ord).add (g'.ord (hL.ink t).ord)

end

/-!
## The natural covariance and insertion

Assemble the marking estimates, using precise regularity of
the low fields available on the feedback trajectory (Rf7).
-/

open scoped FilterAll

open Micro Ultra Set
open scoped FastInstances
open Freq (N)

variable [Freq] {I : Type}

theorem low_band {x : Hy (FSeq 3 I)} {s : ℝ} {A : Hy ℝ}
    (hs : Ev (Supported (fball (3 * μ N)) x))
    (h : OBall sharp (vsob s) x A) :
    Low s x A := by
  intro d hd
  refine (h.fball_shift hs (le_add_of_nonneg_right hd)).trans ?_
  simp only [add_sub_cancel_left]
  apply Budget.Bound.mul _ .rfl
  have e : Ev ((3 * μ N)^d = (3:ℝ)^d * μ N^d) :=
    μpos.mono fun p => Real.mul_rpow (by norm_num) p.le
  exact (Budget.Bound.of_ev_eq e).trans (by fgrow [μpos])

theorem sub_low {r : Hy (ℝ → FSeq 3 I)} {s : ℝ} {t A : Hy ℝ}
    (h : Ev (Ball (vsob s) (r t) A)) :
    Low s (substrate N r t) A := by
  refine low_band (Freq.huge.one_lt.mono fun p => supported_low .hard p.le _) (.of_ball ?_)
  filter_upwards [h] with _ h
  simpa only [substrate, one_mul] using (low_bd .hard N (vsob s)).ap h

theorem Low.sharper {x : Hy (FSeq 3 I)} {s : ℝ} {A : Hy ℝ}
    (h : Low s x A) : Low (s+1) x (μ N * A) := by
  intro d hd
  simp only [add_assoc]
  refine (h _ (add_nonneg zero_le_one hd)).trans (.of_ev_eq ?_)
  filter_upwards [μpos] with _ p
  rw [Real.rpow_add p, Real.rpow_one]
  ac_rfl

local notation "τ" => N ^ (-0.99999:ℝ)
local notation "η" => N ^ (-0.00005:ℝ)

variable [Fintype I] {r r' : Hy (ℝ → FSeq 3 I)} {T t : Hy ℝ}

/-- Low estimates available along feedback. -/
private structure Store (r r' : Hy (ℝ → FSeq 3 I)) (t : Hy ℝ) : Prop where
  time : Ev (t ∈ Icc (0:ℝ) 1)
  shape : Low 0 (substrate N r t) (shapeCost N (r t))
  vel : Low (-1) (substrate N r' t) (evoCost N (r t) (r' t))
  light : Low (high-1) (substrate N r t) τ
  small : Low high (substrate N r t) η
  small' : Low (high-1) (substrate N r' t) η

theorem store (hr : Ev (StrongHist N T r r')) (ht : Ev (t ∈ Icc 0 T)) :
    Store r r' t := by
  have h : Low (high-1) (substrate N r t) τ := by
    rw [show high-1 = 0.505 by norm_num [high]]
    exact (sub_low (filter_all _i => (¡hr).ball _ ¡ht)).trans
      (by fgrow [Freq.huge.pos, Freq.large, radius_soft])
  have h' : Low (high-1-1) (substrate N r' t) τ := by
    rw [show high-1-1 = -0.495 by norm_num [high]]
    exact (sub_low (filter_all _i => (¡hr).bound' ¡ht)).trans
      (by fgrow [Freq.huge.pos, Freq.large, radius_soft])
  have g : μ N * τ ≲[sharp] η := by unfold μ; fgrow [Freq.huge.one_lt]
  refine ⟨filter_all _i => ⟨(¡ht).1, (¡ht).2.trans (¡hr).time.2⟩,
    sub_low ?_, sub_low ?_, h, ?_, ?_⟩
  · filter_upwards [hr, ht, Freq.huge.pos] with _ hr ht p
    rw [vsob_zero, shapeCost]
    exact (((hr.capped ht).finSupp (finite_cap _)).fits _).ball_iff.mpr
      (le_add_of_nonneg_left (inv_nonneg.mpr p.le))
  · filter_upwards [hr, ht, Freq.huge.pos] with _ hr ht p
    exact (((hr.capped' ht).finSupp (finite_cap _)).fits _).ball_iff.mpr
      (le_add_of_nonneg_left (add_nonneg (inv_nonneg.mpr p.le) (wnorm_nonneg ..)))
  · simpa only [sub_add_cancel] using h.sharper.trans g
  · simpa only [sub_add_cancel] using h'.sharper.trans g

omit [Fintype I] in
theorem shape_le (u v : Hy (FSeq 3 I)) :
    N⁻¹ ≲[sharp] shapeCost N u ∧ shapeCost N u ≲[sharp] evoCost N u v := by
  have p := Freq.huge.pos.mono (fun p => (inv_pos.mpr p).le)
  exact ⟨.of_le p (.of_forall (le_add_of_nonneg_right (wnorm_nonneg ..))),
    .of_le (p.mono fun p => add_nonneg p (wnorm_nonneg ..))
      (.of_forall (le_add_of_nonneg_right (wnorm_nonneg ..)))⟩

omit [Fintype I] in
theorem Weighs.toLittle [Later] {Z : Hy (FPair I I)} (h : Weighs .strong Z η) :
    PairLittle Z := by
  intro d e
  obtain ⟨s, hs, g⟩ := h.pairOp.mono sharp_le d e
  refine ⟨s, hs, .inr ?_⟩
  have p := Freq.huge.pos.mono (fun h => Real.rpow_pos_of_pos h (d+e))
  fgrow [g, p, Freq.large, Freq.huge.pos]

variable [QTAPI] [PairBoundsAPI] {𝓥 : Venue} {X Y : Indices} {σ : Hy (PairSheet I X Y)}
    {c : Hy (CovBasis I X.L)} {q : Hy (Spectrum I)}

theorem q_stress (hσ : PairSheet.Valid 𝓥 σ) (t : Hy ℝ)
    {Z : Hy (FPair I I)} (hc : Ev (PairCapped N Z)) {A : Hy ℝ} (h : Light 𝓥 Z A) :
    OBall sharp (vsob 0.9) (imprint N (σ.sys.q N t) Z) A := by
  have g := (duet_system hσ t).stress
    (hc.mono fun h => h.finSupp ((finite_cap _).prod (finite_cap _))) h
  have a : ‖(2 : ℂ)⁻¹‖ ≲[sharp] 1 := .const _
  simpa only [map_smul, LinearMap.smul_apply, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0), one_smul, one_mul] using g.smul a

omit [QTAPI] [PairBoundsAPI] in
theorem Light.pair {T : Hy (FPair I I)} {A : Hy ℝ} (h : Light 𝓥 T A) : PairCost sharp T A := by
  have g := h.cross .id .id (.of_forall RealOp.id) (.of_forall RealOp.id) (.inl .id)
  simpa only [crossOp_id, onFst_id, LinearMap.id_apply, add_zero, Real.rpow_zero, one_mul] using
    g.weighs.pair

omit [PairBoundsAPI] in
theorem lin_light (hσ : PairSheet.Valid 𝓥 σ) (hc : BasisValid 𝓥 σ.base q c)
    (ht : Ev (t ∈ Icc (0:ℝ) 1))
    {x : Hy (ℝ → FSeq 3 I)} {y' : Hy (ℝ → FSeq 3 X.L)}
    {A : Hy ℝ} (hy : Low 1 (handle σ N x t) A) :
    Light 𝓥 ((addLin N c (handle σ N x) y').1 t) A := by
  simp only [addLin, playLin]
  exact Light.sum fun j _ => ((hc.lin j).chime ht).light (.of_pearl ((hc.lin j).pearl ht))
    (hy.pr j) (hσ.coh t (x t) j)

theorem natural_at [Later] (hσ : PairSheet.Valid 𝓥 σ) (hc : BasisValid 𝓥 σ.base q c)
    (h : Store r r' t)
    {y' : Hy (ℝ → FSeq 3 X.L)} (hy : ∀ (s : ℝ) (A : Hy ℝ),
      Low (s-1) (substrate N r t) A → Low (s-1) (substrate N r' t) A → Low s (y' t) A)
    (hw : Ev (PairCapped N ((candidate σ N c r y').1 t))) :
    NaturalAt σ.sys q r r' (candidate σ N c r y') t := by
  have l := slot_in hσ.L le_rfl t
  have light := l.minus' h.light
  have one : τ ≲[sharp] 1 := by fgrow [Freq.huge.one_lt]
  have small : N * τ ^ 2 ≲[sharp] 1 := by fgrow [Freq.huge.one_lt]
  obtain ⟨price, vel⟩ := shape_le (r t) (r' t)
  have inv : N⁻¹ ≲[sharp] η := by fgrow [Freq.huge.one_lt]
  have hy₁ : Low 1 (handle σ N (substrate N r) t) (shapeCost N (r t)) := by
    simpa only [handle, zero_add] using l.minus h.shape
  have near : Light 𝓥
      ((candidate σ N c r y').1 t - target N (qsum q t)) (shapeCost N (r t)) := by
    simp only [candidate, naturalCov, Prod.fst_add, Pi.add_apply, add_sub_right_comm]
    refine (((Light.of_pearl (hc.close h.time)).trans ?_).add
      (lin_light hσ hc h.time hy₁)).add (.dim ?_)
    · simpa only [Real.rpow_neg_one] using price
    · exact (addQuad_size hc h.time .weak (hy₁.lower zero_le_one) light).trans
        (by fgrow [Freq.huge.one_lt])
  refine ⟨near.pair, Weighs.toLittle ?_, q_stress hσ t ?_ near,
    Weighs.pair (a := .weak) ?_, Weighs.toLittle ?_⟩
  · refine natural_close hc h.time .strong (l.minus' ?_) light inv one
    exact h.small.lower (sub_le_self _ zero_le_one)
  · filter_upwards [hw, Freq.huge.one_lt] with _ hw hn
    exact hw.sub (target_capped hn.le _)

  · have e := h.shape.trans vel
    refine candidate_residual hσ hc h.time .weak e h.light (hy 0 _ (e.lower (by norm_num)) ?_)
      small (price.trans vel)
    simpa only [zero_sub] using h.vel
  · exact candidate_residual hσ hc h.time .strong h.small h.light
      (hy _ _ (h.small.lower (sub_le_self _ zero_le_one)) h.small') small inv

omit [QTAPI] [PairBoundsAPI] [Freq] [Fintype I] in
theorem substrate_step {n T : ℝ} {u v : ℝ → FSeq 3 I}
    (h : StrongHist n T u v) :
    Step (Icc 0 T) (substrate n u) (substrate n v) where
  cont' := (continuous_low .hard n).comp_continuousOn h.cont'
  deriv i a ha := by
    simp only [substrate, low, lpLow_apply]
    exact (h.deriv i a ha).const_mul _

theorem build_covariance [Later] (hσ : PairSheet.Valid 𝓥 σ) (hc : BasisValid 𝓥 σ.base q c)
    (hr : Ev (StrongHist N T r r')) :
    ∃ w : Hy (PairPath I), Ev (PairCOne N (Icc 0 T) w) ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → NaturalAt σ.sys q r r' w t := by
  have cap (x : Hy (ℝ → FSeq 3 I)) : Ev (∀ t ∈ Icc 0 T, Capped N (substrate N x t)) :=
    Freq.huge.one_lt.mono fun p _ _ => capped_low .hard p.le _
  obtain ⟨y', step, price⟩ := handle_step hσ (hr.mono fun h => substrate_step h) (cap r) (cap r')
  have lin : Ev (∀ j, PairCOne N (Icc 0 1) (c.lin j)) :=
    Filter.eventually_all.mpr fun j => (hc.lin j).path
  have quad : Ev (∀ j k, PairCOne N (Icc 0 1) (c.quad j k)) :=
    Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun k => (hc.quad j k).path
  have p : Ev (PairCOne N (Icc 0 T) (candidate σ N c r y')) := by
    filter_upwards [Freq.huge.one_lt, hr, step, hc.base.path, lin, quad]
      with _ hn hr step base lin quad
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) hr.time.2
    exact ((base.mono sub).add (addLin_cOne hn.le step (fun j => (lin j).mono sub))).add
      (addQuad_cOne hn.le step (fun j k => (quad j k).mono sub))
  exact ⟨_, p, fun t ht => natural_at hσ hc (store hr ht)
    (fun s A => price s t A) (filter_all _i => (¡p).cap _ ¡ht)⟩

/-! ## Cubic -/

theorem cubic_atom (hσ : PairSheet.Valid 𝓥 σ) (h : Store r r' t)
    {Z T : Hy (FPair I I)} (hz : Gloss 𝓥 Z) (hzcap : Ev (PairCapped N Z))
    (ht : Ev (PairCapped N T)) (he : PairCost sharp (T-Z) τ) :
    OBall sharp (vsob 0.9) (imprint N (crew σ N t (substrate N r t)) T)
      (shapeCost N (r t)) := by
  have g := trio_system hσ t
  have a := g.stress h.shape
    (hzcap.mono fun h => h.finSupp ((finite_cap _).prod (finite_cap _))) hz
  have cap : Ev (FinSupp (T-Z)) := filter_all _i =>
    ((¡ht).sub ¡hzcap).finSupp ((finite_cap _).prod (finite_cap _))
  have b := g.fee h.light cap he (by norm_num : (0:ℝ) ≤ 0.9)
  have p := (shape_le (r t) (r' t)).1
  simpa only [map_sub, sub_add_cancel] using
    (b.trans (by fgrow [p, Freq.huge.one_lt])).add a

omit [Freq] [Fintype I] [QTAPI] [PairBoundsAPI] in
theorem crew_pair (σ : PairSheet I X Y) (n t : ℝ) (x : FSeq 3 I)
    (T : FPair I I) (ht : FinSupp T) :
    imprint n (σ.sys.c n t x) T = (6:ℂ)⁻¹ •
      (imprint n (crew σ n t x) T + imprint n (crew σ n t x) (swapPair T)) := by
  have e : σ.sys.c n t x = (3:ℂ)⁻¹ • sym₂ (crew σ n t x) := by
    rw [← crew_once, smul_smul, inv_mul_cancel₀ (by norm_num : (3:ℂ) ≠ 0), one_smul]
  rw [e, map_smul, LinearMap.smul_apply, imprint_sym₂ _ _ ht, smul_smul,
    show (3:ℂ)⁻¹ * 2⁻¹ = 6⁻¹ by norm_num]

omit [QTAPI] [PairBoundsAPI] [Fintype I] in
theorem pair_bump {T : Hy (FPair I I)} (h : PairCost subpow T N⁻¹) :
    PairCost sharp T τ := by
  intro d e
  obtain ⟨s, hs, g⟩ := h d e
  refine ⟨s, hs, ?_⟩
  have p := Freq.huge.pos.mono (fun h => Real.rpow_pos_of_pos h (d+e))
  unfold bern at *
  fgrow [p, Freq.huge.pos, Freq.large, g]

omit [Freq] in
public theorem cubicPairTheory [Engine] [Spectral] [CovBasisAPI] : CubicPairAPI where
  estimate := by
    intro _ _ I _ X σ hσ q hq T r r' hr t ht y hc he
    have hzcap := Freq.huge.one_lt.mono
      (fun p => target_capped p.le (qsum q t))
    have h := store hr ht
    obtain ⟨𝓥, Y, p, c, rfl, hp, hb⟩ := CovBasisAPI.exists_basis hσ hq
    have hz : Gloss 𝓥 (target N (qsum q t)) := .of_pearl <|
      (hb.base.pearl h.time).of_sub ((hb.close h.time).sub_symm.mono_order (by norm_num))
    have a := cubic_atom hp h hz hzcap hc (pair_bump he)
    have e := (pair_bump he).swapHS
    simp only [map_sub] at e
    have b := cubic_atom hp h hz.swap (hzcap.mono fun h => swapPair_supported h)
      (hc.mono fun h => swapPair_supported h) e
    have g := (a.add b).smul (a := (6:ℂ)⁻¹) (.const _)
    simp only [one_mul] at g
    exact g.congr (hc.mono fun h =>
      (crew_pair p _ _ _ _ (h.finSupp ((finite_cap _).prod (finite_cap _)))).symm)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.Streak.cubicPairTheory

/-! ## Insertion -/

local notation "rate" => N ^ (-1.01 : ℝ)

section
omit [QTAPI] [PairBoundsAPI]

local notation "box" => 3 * N ^ (0.97 : ℝ)

omit [Fintype I] in
theorem cappedBox {x : Hy (FSeq 3 I)} (hs : Ev (Supported (fball box) x)) :
    Ev (Capped N x) := by
  have p : Ev (box ≤ 3 * N^2) := by fgrow [Freq.huge.one_lt]
  exact filter_all _i => (¡hs).mono (fball_mono ¡p)

omit [Fintype I] in
theorem boxLow {x : Hy (FSeq 3 I)} (hs : Ev (Supported (fball box) x))
    (s : ℝ)
    (h : ∀ p : Hy ℝ, Dyad p →
      OBall subpow (vsob s) (lpBand p x) (p ^ (0.5:ℝ) * N ^ (-1.5:ℝ))) :
    Low s x rate := by
  refine low_band ?_ ?_
  · have g : Ev (box ≤ 3 * μ N) := by unfold μ; fgrow [Freq.huge.one_lt]
    exact filter_all _i => (¡hs).mono (fball_mono ¡g)
  suffices v : OBall subpow (vsob s) x (N ^ (-1.015:ℝ)) by
    obtain ⟨r, hr, g⟩ := v
    exact ⟨r, hr, by fgrow [Freq.large, Freq.huge.pos, g]⟩
  refine RBall.of_dyads_soft (cappedBox hs) fun p hp => ?_
  by_cases far : Ev (box < p / 3)
  · refine RBall.zero.congr ?_
    filter_upwards [far, hs, hp.one_le] with _ f hs hp
    have e : EqOn x 0 (ann 3 p) :=
      fun k hk => hs k fun g => (f.trans_le hk.1).not_ge g
    rw [(inSupp_lpBand hp).read e, map_zero]
  · exact (h p hp).trans (by fgrow [Freq.huge.pos, hp.pos, far])

end

variable [VertexAPI] {z z' : Hy (ℝ → FSeq 3 I)}

omit [QTAPI] [PairBoundsAPI] in
theorem insert_low (hz : InsertLow T z z') (ht : Ev (t ∈ Icc 0 T)) :
    Low 0 (z t) rate ∧ Low (-1) (z' t) rate := by
  refine ⟨boxLow (filter_all _i => (¡hz.supp) _ ¡ht) _ (fun p hp => ?_),
    boxLow (filter_all _i => (¡hz.supp') _ ¡ht) _ (fun p hp => ?_)⟩
  · simp only [vsob_zero]
    exact (hz.peak ht hp).ball
  · have g := (hz.peak' ht hp).ball.lpBand_up hp.one_le (-1)
    simp only [Piece.size] at g
    exact g.trans (by fgrow [hp.pos, Freq.huge.pos])

theorem build_insert (hσ : PairSheet.Valid 𝓥 σ) (hc : BasisValid 𝓥 σ.base q c)
    (hr : Ev (StrongHist N T r r')) (hz : InsertLow T z z') :
    ∃ w : Hy (PairPath I), Ev (PairCOne N (Icc 0 T) w) ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → NaturalInsertAt σ.sys q r z w t := by
  have g : Ev (∀ x : FSeq 3 I, Supported (fball (3 * N ^ (0.97:ℝ))) x → Capped N x) :=
    (show Ev (3 * N ^ (0.97:ℝ) ≤ 3 * N^2) from by fgrow [Freq.huge.one_lt]).mono
      fun p _ h => h.mono (fball_mono p)
  have e : Ev (Step (Icc 0 T) z z') := filter_all _i => ⟨¡hz.deriv, ¡hz.cont⟩
  obtain ⟨y', step, price⟩ := handle_step hσ e
    (filter_all _i => fun t ht => (¡g) _ ((¡hz.supp) t ht))
    (filter_all _i => fun t ht => (¡g) _ ((¡hz.supp') t ht))
  have p : Ev (PairCOne N (Icc 0 T) (addLin N c (handle σ N z) y')) := by
    filter_upwards [hr, step, Freq.huge.one_lt,
      Filter.eventually_all.mpr fun j => (hc.lin j).path] with _ hr step hn lin
    exact addLin_cOne hn.le step fun j =>
      (lin j).mono (Icc_subset_Icc le_rfl hr.time.2)
  refine ⟨_, p, fun t ht => ?_⟩
  have h := store hr ht
  obtain ⟨a, b⟩ := insert_low hz ht
  have cheap : rate ≲[sharp] N⁻¹ := by fgrow [Freq.huge.one_lt]
  have m : Low 1 (handle σ N z t) N⁻¹ := by
    simpa only [handle, zero_add] using ((slot_in hσ.L le_rfl t).minus a).trans cheap
  have d := price 0 t rate (a.lower (by norm_num)) (by simpa only [zero_sub] using b)
  have v := lin_light (y' := y') hσ hc h.time m
  refine ⟨v.pair,
    q_stress hσ t (filter_all _i => (¡p).cap _ ¡ht) v,
    (insertion_residual hσ hc h.time .weak a d h.light ?_ cheap ?_).pair⟩
  all_goals fgrow [Freq.huge.one_lt]

omit [Freq] in
public theorem naturalTheory [Engine] [Spectral] [CovBasisAPI] : NaturalAPI where
  covariance hσ _ hq _ _ _ hr := by
    obtain ⟨_, _, _, _, rfl, hp, hc⟩ := CovBasisAPI.exists_basis hσ hq
    exact build_covariance hp hc hr
  insert hσ _ hq _ _ _ hr _ _ hz := by
    obtain ⟨_, _, _, _, rfl, hp, hc⟩ := CovBasisAPI.exists_basis hσ hq
    exact build_insert hp hc hr hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.Streak.naturalTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Streak
