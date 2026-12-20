module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Stitch
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Variance
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Gateway
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Beta
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Law
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Profile
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Eval
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Mean
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Variation on all words and columns

From a letter pattern matching pair data, we construct a good display.
The dual variation condition for a column is reduced by the gateway
to an amplified word. Grown words (including reindexings and binary
splits) preserve patterns with word weights, so we have variation at
these amplified endpoints, directly producing the `raw` correction.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Gallery
open Sheet OAI.NumberTheory.HeckeWeil.AR
attribute [local instance_reducible] Scale.raw

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)
open C11 Variation
variable {C R Λ : Type} [Fintype C] [Fintype R] [Fintype Λ]
  {a : R × Bool ↪ C} {M : Match R Λ} {y : Φ.Link}

@[expose] public section

abbrev MatchPattern (a : R × Bool ↪ C) (M : Match R Λ)
    (y : Φ.Link) (e : Ends G.Cut) :=
  g.Pattern (fun i => (M.place i).toEmbedding.trans a) y M.wt e

/-- A pattern as a letter. -/
structure Frame (a : R × Bool ↪ C) (M : Match R Λ)
    (y : Φ.Link) (t : G.Slice) (W : G.Ob) : Prop where
  pattern : g.MatchPattern a M y ⟨t.lo, t.hi⟩
  slice : t.Valid
  host : t.host = g.host C y
  obj : t.obj = W
  rk : W.rk = 1

end
variable {g}

section Word
open Slots C11.Word

private def placement (a : R × Bool ↪ C) (M : Match R Λ) {I : Type}
    (l : I → Λ) : (I × R) × Bool ↪ I × C :=
  (M.index l).toEmbedding.trans (tileEmbed I a)

variable [G.PureRects] [G.ProductLength] [Φ.Rect]

omit [Fintype R] in
private theorem wordPattern {E} (h : g.MatchPattern a M y E)
    {I : Type} [Fintype I] [Nonempty I]
    {z e} (hg : Grown C g.S.M y E I z e) :
    ∀ [DecidableEq I], g.Pattern (placement a M (I := I)) z M.weight e := by
  induction hg with
  | unary =>
    intro inst
    let q := unaryLabel Λ
    have hr := Pattern.rename h (unaryCoord C) (unaryCoord R)
      (m := fun i => placement a M (q.symm i)) (fun _ _ _ => rfl)
    refine hr.relabel q (fun i => ?_) (fun i => ?_)
    · rw [Equiv.symm_apply_apply]
    · simp [Match.weight_eq, q, unaryLabel_apply]
  | reindex f _ ih =>
    classical
    intro inst
    let q := renameLabel f Λ
    have hr := ih.rename (renameCoord f C) (renameCoord f R)
      (m := fun i => placement a M (q.symm i)) (by
        rintro l ⟨j,r⟩ b
        change (_, a (M.place (l (f.symm (f j))) (r,b))) = _
        rw [Equiv.symm_apply_apply]; rfl)
    refine hr.relabel q (fun i => ?_) (fun i => ?_)
    · rw [Equiv.symm_apply_apply]
    · rw [Match.weight_eq, Match.weight_eq]; exact (f.prod_comp _).symm
  | split f _ _ ih₁ ih₂ =>
    classical
    intro inst
    let q := splitLabel f Λ
    have hr := ih₁.peel ih₂ (splitCoord f C) (splitCoord f R)
      (m := fun i => placement a M (q.symm i))
      (by
        rintro l l' ⟨j,r⟩ b
        change (_, a (M.place ((splitLabel f Λ).symm (l,l') (f (.inl j))) (r,b))) = _
        rw [splitLabel_symm_inl]; rfl)
      (by
        rintro l l' ⟨k,r⟩ b
        change (_, a (M.place ((splitLabel f Λ).symm (l,l') (f (.inr k))) (r,b))) = _
        rw [splitLabel_symm_inr]; rfl)
    refine hr.relabel q (fun i => ?_) (fun i => ?_)
    · rw [Equiv.symm_apply_apply]
    · rw [Match.weight_eq, Match.weight_eq, Match.weight_eq, ← f.prod_comp,
        Fintype.prod_sum_type]; rfl

end Word

public theorem mac_eq_mean :
    g.d.mac M.place M.wt = g.d.P.mean M := by
  rw [PairData.mean, finsum_eq_sum_of_fintype]; rfl

variable [Nonempty C] [Nonempty R]
variable [s.Law] [G.Complete] [G.PureRects]

section
variable [s.CostLimit] [s.EndpointLaw] [s.Var]

private theorem Paint.dual {D : Type} [Fintype D] [Nonempty D]
    {b : D ↪ C} {p : Λ → R × Bool ≃ D} {w e}
    (h : g.Paint b y p w e) {m : HMat D}
    (hl : 0 ≤ m) (hu : m ≤ (s.a : ℝ) • 1)
    {n : ℝ} (hn : ∑ i, w i = n) (hm : g.d.mac p w = n • m) :
    (g.S.read b y).DualOn s.a e.lo e.hi m
      (g.d.hessian p w - n • QEuler.corr (s.a : ℝ)⁻¹ m) := by
  have hmass := h.mass.trans hn
  obtain ⟨v,hv,rfl⟩ := h
  rw [g.mass_ends b] at hmass
  rw [← hv.hessian g.laws, ← hmass]
  obtain ⟨r, hr, hc⟩ := g.run_eval b y
  intro Y
  exact Kit.Var.out hr hc (hv.profile g.laws)
    (by rw [hmass, g.driver_zero, hm]) hl hu

end

namespace Frame

variable {t W} (h : g.Frame a M y t W)
include h

public theorem paint : g.Paint a y M.place M.wt ⟨t.lo, t.hi⟩ :=
  Pattern.paint h.pattern

public theorem sum : ∑ i, M.wt i = 1 := by
  rw [← h.paint.mass]
  exact h.slice.rk_obj.symm.trans (by rw [h.obj, h.rk])

public theorem valid : M.Valid :=
  ⟨h.paint.nonneg, by rw [finsum_eq_sum_of_fintype, h.sum]⟩

variable [s.CostLimit] [s.EndpointLaw]

private theorem nonneg : 0 ≤ g.d.P.mean M := by
  apply HMat.nonneg_iff.mpr
  intro x
  simpa only [h.paint.moment, mac_eq_mean, mul_zero] using (h.paint.lower x).moment

private theorem le : g.d.P.mean M ≤ (s.a : ℝ) • 1 := by
  apply HMat.le_iff.mpr
  intro x
  rw [HMat.smul_quad, HMat.one_quad]
  simpa only [h.paint.moment, mac_eq_mean, h.paint.slope_mass, h.sum, one_mul]
    using (h.paint.upper x).moment

private theorem entry : g.S.Entry s.beta W a y t (g.d.P.mean M) where
  slice := h.slice
  host := h.host
  obj := h.obj
  rk := h.rk
  lo := h.paint.shows_lo.ok a
  hi := h.paint.shows_hi.ok a
  mean := by rw [h.paint.q_hi, h.paint.q_lo, mac_eq_mean, zero_sub, neg_neg]
  lower x := h.paint.lower x
  upper x := by rw [Kit.inv_beta]; exact h.paint.upper x

variable [s.Var] [G.ProductLength] [Φ.Rect]

open Slots in
private theorem wordDual {I : Type} [Fintype I] [Nonempty I] {z e}
    (hg : Grown C g.S.M y ⟨t.lo,t.hi⟩ I z e) (u : Φ.Link) :
    (g.S.read (tileEmbed I a) (z * u)).DualOn s.a
      (e.amp u.tgt).lo (e.amp u.tgt).hi (g.d.P.wordMean M I)
      (u.tgt.rk • g.d.P.raw M I) := by
  classical
  let w := fun l : I → Λ => M.weight l * u.tgt.rk
  have hp : g.Paint (tileEmbed I a) (z * u) M.index w (e.amp u.tgt) :=
    Pattern.paint ((wordPattern h.pattern hg).amp u)
  have hh : u.tgt.rk • g.d.P.wordHess M I = g.d.hessian M.index w := by
    rw [PairData.wordHess, finsum_eq_sum_of_fintype, Finset.smul_sum, Site.hessian]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]; rfl
  rw [PairData.raw, smul_sub u.tgt.rk (g.d.P.wordHess M I), hh]
  apply hp.dual
  · exact HMat.blockDiag_nonneg_iff.mpr fun _ => h.nonneg
  · rw [PairData.wordMean, ← HMat.blockDiag_one, ← HMat.blockDiag_smul]
    exact HMat.blockDiag_le_iff.mpr fun _ => h.le
  · unfold w
    rw [← Finset.sum_mul, h.valid.weight_sum, one_mul]
  · rw [PairData.wordMean_eq_sum _ _ h.valid, Finset.smul_sum, Site.mac]
    symm
    exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]; rfl

variable [DecidableEq R] [G.Linear KB] {gd : Guard G}

public theorem display (gate : g.S.Gateway s.beta gd) :
    ∃ (w : Quat W (R × Bool)) (d : w.Display),
      g.S.Pass s.beta gd a y t (g.d.P.mean M) d ∧ d.Good s.beta g.d.P M := by
  obtain ⟨w,d,hd⟩ := gate.letter h.entry
  refine ⟨w,d,hd,hd.base,hd.fit,?_⟩
  intro I _ _ _ A
  obtain ⟨z,e,hg,u,hu,H⟩ := hd.dual A
  apply H
  rw [Kit.inv_beta, ← hu]
  exact h.wordDual hg u

end Frame

end OAI.NumberTheory.BSD.RADCOM.C10.Gallery
