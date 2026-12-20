module

public import OAI.NumberTheory.BSD.C10.Match.Film
public import OAI.NumberTheory.BSD.C10.Match.Normalize
public import OAI.NumberTheory.BSD.C10.Pair.OK
public import OAI.NumberTheory.BSD.C10.Top.Audit
public import OAI.NumberTheory.BSD.C10.Variation.API
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.RankCircuits.Cash

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10

set_option autoImplicit false

namespace Engine

/-- Seed tolerance before preparing the patch. -/
def tolerance (e : Engine) (ε : ℝ) := ε / (1 + 4 * (e.a : ℝ))

variable (e : Engine) {ε : ℝ}

theorem tolerance_pos (h : 0 < ε) : 0 < e.tolerance ε := div_pos h (by positivity)

theorem tolerance_le (h : 0 < ε) : e.tolerance ε ≤ ε := by
  rw [tolerance, div_le_iff₀ (by positivity)]
  exact le_mul_of_one_le_right h.le (le_add_of_nonneg_right (by positivity))

theorem variance_le (h : 0 < ε) : 2 * (2 * e.a * e.tolerance ε) ≤ ε := by
  rw [tolerance, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  cash only [h]

end Engine

namespace PairSeed.OK
open Filter Match QHerm
open scoped Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace

variable {e : Engine} [DSL] [e.Good] [e.N.Master]
    {s : PairSeed e} {δ ε : ℝ} (h : s.OK δ)
include h

/-- Normalized mass germs over all pair counts. -/
@[expose] def counts : Counts where
  norm P _ _ := s.normalized P
  good P _ _ := (h.good (s.batch P)).const_mul _
  reindex := h.toCore.normalized_reindex

/-- Patch prepared at the seed, before any choice of layout or profile. -/
@[expose] def patch : Patch := h.counts.patch s.q

theorem patch_q : h.patch.q = s.q := rfl

theorem compatible : h.counts.Compatible s.onePair where
  mixed {P} _ _ i j := by
    obtain ⟨r, hr⟩ := h.mixed (s.batch P) i j
    exact ⟨_, hr.const_mul (h.good _) _⟩
  same := h.toCore.normalized_same
  diff := h.toCore.normalized_diff

theorem onePair_deriv (X : QHerm Bool) :
    fderiv ℝ s.onePair 0 X = ⟪s.q, X⟫ := by
  refine ((h.good s.pair).fderiv_apply_const_mul s.tiny⁻¹ X).self_of_nhds.trans ?_
  dsimp only
  rw [h.mean]
  exact inv_mul_cancel_left₀ h.toCore.tiny_pos.ne' _

theorem ready_of_le (hle : δ ≤ ε) : h.patch.Ready e.a ε where
  nonneg := h.nonneg
  upper := h.upper
  offdiag := h.offdiag
  toClose := by
    refine h.compatible.close ((h.good s.pair).const_mul s.tiny⁻¹) ?_ ?_
    · intro i
      rw [axis, h.onePair_deriv, inner_rankOne, eval_e]
    · intro i j
      obtain ⟨r, hr, hr'⟩ := h.accurate i j
      refine ⟨_, hr.const_mul (h.good s.pair) s.tiny⁻¹, le_trans ?_ hle⟩
      rw [← div_eq_inv_mul]
      exact hr'

theorem generalized_panel {R P : Type} [Fintype R] [Fintype P] [DecidableEq P]
    (I : Idx) (E : e.External) (d : Layout s.duo.lim E.lim R P I) :
    generalized (s.mass (s.panel I E d)) = d.hess s.tiny h.patch := by
  rw [patch, ← h.counts.patch_layout]
  apply generalized_congr
  filter_upwards [(s.root.pow I).legal_zero.eventually] with Z hZ
  exact h.toCore.panel_normalized d hZ

end PairSeed.OK

namespace PairSeed.OK
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage QHerm
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

variable {e : Engine} [e.Good] [DSL] [e.N.Master]
    {s : PairSeed e} {X : XSystem e s.noise.sample}
    {M : Stage} [M.Tensor] [M.Full] [M.TensorVol] [M.TensorFlat]
    {c : Carrier e.L M}
    {O : Outer X c} [O.Good] {π : c.Profile}
    [CubeAPI]
    {R P : Type} [Fintype R] [Fintype P] [DecidableEq P]
    {i : X.Sel}

/-- Each endpoint has a root formula whose rank is differentiable
in every direction at 0, matching the degree. -/
theorem sharp {δ : ℝ} (h : s.OK δ) (hf : O.Film π) (j : s.root.Emb (X.stage i))
    (I : Idx) [Nonempty I] (E : e.External)
    (d : Layout s.duo.lim E.lim R P I) (u)
    (hu : u = (d.interval c (s.stagePair O j)).lo ∨ u = (d.interval c (s.stagePair O j)).hi) :
    ∃ t : Formula e (s.root.pow I).cfg E,
      O.start j t = u ∧
      ∀ Y, HasLineDerivAt ℝ (fun Z => (s.root.pow I).rho Z t)
        ⟪(π.D I E.lim).d u, Y⟫ 0 Y := by
  rw [← s.start_bot_panel O j I E d, ← s.start_top_panel O j I E d] at hu
  have hc := h.caps (s.panel I E d)
  rcases hu with rfl|rfl
  · exact ⟨_, rfl, hc.line_lo (hf.lit_start j) (h.good _)⟩
  · exact ⟨_, rfl, hc.line_hi (hf.lit_start j)⟩

variable {ε : ℝ} (h : s.OK (e.tolerance ε)) (hε : 0 < ε)
include h hε

omit [CubeAPI] in
theorem ready : h.patch.Ready e.a ε := h.ready_of_le (e.tolerance_le hε)

variable [c.Good] (hf : O.Film π) (g : π.Good) (j : s.root.Emb (X.stage i))
include hf g

omit [e.Good] [DSL] [e.N.Master] [CubeAPI] in
private theorem band : π.Band (.of Bool) (s.stagePair O j) s.tiny s.q ε := by
  have hδ := e.tolerance_pos hε
  have box := g.box (.of Bool) s.duo.lim
  have hl := hf.reg_start j (s.bot s.pair)
  have hu := hf.reg_start j (s.top s.pair)
  have hv := s.len_stagePair O j
  refine ⟨hl, hu, box.concentrated_pair hl (s.stagePair O j).le hu hv ?_
    (e.variance_le hε) ?_⟩
  · positivity
  intro x hx
  have ends := (h.caps s.pair).ends (hf.lit_start j) x
  rw [hx, one_pow, mul_one, h.mean, inner_rankOne] at ends
  refine ends.concentrated box hl (s.stagePair O j).le hu (hf.pressure _ _ _)
    (by positivity) hδ.le hv rfl ?_
  intro t ht u hu
  change π.F (.of Bool) _ _ _ _ _ ≤ π.F (.of Bool) _ _ _ _ _ + _
  rw [hf.F_start j x (s.bot s.pair), hf.F_start j x (s.bot s.pair)]
  exact h.sat x hx ht hu

/-- Statistics at any layout (including zero sectors). -/
theorem stats (I : Idx) [Nonempty I] (A : e.L.Obj) (d : Layout s.duo.lim A R P I) :
    d.Stats π (s.stagePair O j) s.tiny s.q e.a ε := by
  have hb := (h.band hε hf g j).layout c.ops g h.toCore.vol_duo d
  apply hb.stats g (hf.pressure I A)
  intro x
  let E : e.External := .ofLim e.ultra A
  rw [← s.start_bot_panel O j I E d, ← s.start_top_panel O j I E d]
  exact ⟨_, (h.caps (s.panel I E d)).ends (hf.lit_start j) x⟩

variable [e.Queryable] [QueryAPI] [Variation]

/-- Dual variation at any seated layout. -/
theorem dual (I : Idx) [Nonempty I] {A : M.Obj} (S : c.Seat I A)
    (d : Layout s.duo.lim S.coeff R P I)
    (hs : S.sub.frame = d.interval c (s.stagePair O j))
    {D W} (ag : S.Agrees π D W) (bx : BoxField e.a D W) :
    DualVariation e.a D W (d.raw s.tiny h.patch e.a S.q) := by
  let E : e.External := .ofLim e.ultra S.coeff
  have st := h.stats hε hf g j I E.lim d
  have hlo := s.start_bot_panel O j I E d
  have hhi := s.start_top_panel O j I E d
  have hm := st.len_eq
  rw [← hlo, ← hhi, Outer.len_start, Outer.len_start] at hm
  change s.mass (s.panel I E d) 0 = d.mass s.tiny at hm
  rw [Layout.raw, ← hm, ← h.generalized_panel I E d]
  exact hf.dual (s := S.sub) ((h.caps (s.panel I E d)).start j) (h.good _)
    (hlo.trans (congrArg Span.lo hs.symm)) (hhi.trans (congrArg Span.hi hs.symm)) ag bx

/-- Uniform patch estimates across all layouts of the given profile. -/
theorem audit : Audit π (s.stagePair O j) s.tiny h.patch e.a ε where
  ha := Nat.cast_pos.mpr e.N.pos
  ready := h.ready hε
  stats {I _ _} _ _ _ _ _ _ _ _ {_} d := h.stats hε hf g j (.of I) _ d
  dual {I _ _} _ _ _ _ _ _ _ _ {_ S} d {_ _} hs _ := h.dual hε hf g j (.of I) S d hs

end PairSeed.OK
end OAI.NumberTheory.BSD.C10
