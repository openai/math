module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Retention
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Clearance
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.WidthBasic

/-!
# Retaining launch properties

A partial matching of cuts with rescaled rank extends to matching of flags
on its domain. Apply to named cuts represented by terms at the launch stage.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy OAI.NumberTheory.HeckeWeil.AR MeasureTheory

section Transfer

/-- A partial matching of cuts. -/
structure Transfer (L M : Type*) [RankLat L] [RankLat M] (μ : ℝ) where
  rel : L → M → Prop
  pos : 0 < μ
  bot : rel ⊥ ⊥
  top : rel ⊤ ⊤
  inf {a b c d} : rel a c → rel b d → rel (a ⊓ b) (c ⊓ d)
  sup {a b c d} : rel a c → rel b d → rel (a ⊔ b) (c ⊔ d)
  len_eq {a c} : rel a c → len c = μ * len a

namespace Transfer

variable {L M : Type*} [RankLat L] [RankLat M] {μ : ℝ}
  (T : Transfer L M μ)

def domain : Sublattice L where
  carrier := {a | ∃ c, T.rel a c}
  infClosed' := by rintro a ⟨_, h⟩ b ⟨_, k⟩; exact ⟨_, T.inf h k⟩
  supClosed' := by rintro a ⟨_, h⟩ b ⟨_, k⟩; exact ⟨_, T.sup h k⟩

theorem dist_rel {a b c d} (h : T.rel a c) (k : T.rel b d) :
    dist c d = μ * dist a b := by
  rw [dist_eq_d1, dist_eq_d1]
  unfold d1 gap
  rw [T.len_eq h, T.len_eq k, T.len_eq (T.inf h k), T.len_eq (T.inf k h)]
  ring

theorem eq {a b c d} (h : T.rel a c) (k : T.rel b d) (e : a = b) : c = d := by
  rw [← dist_eq_zero, T.dist_rel h k, e, dist_self, mul_zero]

def Match (F : OAI.NumberTheory.ShaFiniteness.F L) (G : OAI.NumberTheory.ShaFiniteness.F M) : Prop :=
  ∀ t, T.rel (cut F t) (cut G t)

theorem exists_match (F : OAI.NumberTheory.ShaFiniteness.F L) (h : ∀ t, cut F t ∈ T.domain) :
    ∃ G, T.Match F G := by
  change ∀ t, ∃ x, T.rel (cut F t) x at h
  choose g hg using h
  have fil : IsFil g := by
    constructor
    · intro s t le
      exact inf_eq_left.mp (T.eq (T.inf (hg t) (hg s)) (hg t)
        (inf_eq_left.mpr ((isFil_cut F).anti le)))
    · intro t
      rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
      simp_rw [T.dist_rel (hg _) (hg _)]
      have := (tendsto_iff_dist_tendsto_zero.mp ((isFil_cut F).left t)).const_mul μ
      rwa [mul_zero] at this
    · refine ((isFil_cut F).tail.const_mul μ).congr (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      unfold tailLen total
      rw [T.len_eq (hg t), T.len_eq T.top]
      split <;> ring
  exact ⟨assemble _ g, fun t => by rw [cut_assemble fil]; exact hg t⟩

variable {T} {F F' : OAI.NumberTheory.ShaFiniteness.F L} {G G' : OAI.NumberTheory.ShaFiniteness.F M}

theorem Match.simple (e : T.Match F G) (h : OAI.NumberTheory.ShaFiniteness.Simple F) : OAI.NumberTheory.ShaFiniteness.Simple G := by
  unfold OAI.NumberTheory.ShaFiniteness.Simple at *
  apply (h.image (cut G ∘ Function.invFun (cut F))).subset
  rintro _ ⟨t, rfl⟩
  exact ⟨cut F t, ⟨_, rfl⟩, T.eq (e _) (e _) (Function.invFun_eq ⟨t, rfl⟩)⟩

theorem Match.layer_pair (e : T.Match F G)
    (h : ∀ {a b}, T.rel a b → pair (ind b) G' = μ * pair (ind a) F') :
    pair G G' = μ * pair F F' := by
  rw [← integral_layer_pair G G', ← integral_layer_pair F F', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [layer]
  rw [h (e t), h T.top]
  split <;> ring

theorem Match.pair_eq (e : T.Match F G) (e' : T.Match F' G') :
    pair G G' = μ * pair F F' := by
  refine e.layer_pair fun h => ?_
  rw [pair_comm, pair_comm _ F']
  refine e'.layer_pair fun k => ?_
  rw [pair_ind, pair_ind, T.len_eq (T.inf k h)]

theorem Match.size_eq (e : T.Match F G) : size G = Real.sqrt μ * size F := by
  apply (sq_eq_sq₀ (size_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt T.pos.le, ← pair_self, ← pair_self]
  exact e.pair_eq e

theorem Match.dist_eq (e : T.Match F G) (e' : T.Match F' G') :
    dist G G' = Real.sqrt μ * dist F F' := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, dist_sq_eq, dist_sq_eq, e.size_eq, e'.size_eq, e.pair_eq e',
    mul_pow, mul_pow, Real.sq_sqrt T.pos.le]
  ring

theorem Match.width {ι : Type*} [Fintype ι] (e : T.Match F G)
    {b : OAI.NumberTheory.ShaFiniteness.Blocks L ι} {c : OAI.NumberTheory.ShaFiniteness.Blocks M ι}
    (hb : ∀ i, T.rel (b.block i) (c.block i)) (f) :
    c.width G f = μ * b.width F f := by
  have mask (s : Set ι) : T.rel (b.mask s) (c.mask s) := by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => simpa [OAI.NumberTheory.ShaFiniteness.Blocks.mask] using T.bot
    | insert _ _ ih =>
      rw [OAI.NumberTheory.ShaFiniteness.Blocks.mask, OAI.NumberTheory.ShaFiniteness.Blocks.mask, iSup_insert, iSup_insert]
      exact T.sup (hb _) ih
  have flag (z) : T.Match (b.flag z) (c.flag z) := by
    intro t
    rw [b.cut_flag, c.cut_flag]
    exact mask _
  unfold OAI.NumberTheory.ShaFiniteness.Blocks.width
  rw [e.pair_eq (flag _), e.pair_eq (flag _)]
  ring

end Transfer
end Transfer

namespace Launch

variable {B : Blocks} {v : Dims B} {O : Orchard v} {P : O.Path} {H : P.Hull}
  {C : Sheet} [C.Length] [C.Complete]
  {X : C.Stack O.Lane} {F : X.total.Flag} {d : ℝ}
  (W : O.Launch X F d) (g : H.Best) (h0 : P.stage 0 = W.stage)
  (hn : ∀ t, P.Named (W.lifts t))

def transfer (g : H.Best) (h0 : P.stage 0 = W.stage) :
    Transfer (Set.Iic X.total.full) H.L W.μ where
  rel a x := ∃ U, P.Named U ∧ O.Fresh (P.stage 0) U ∧ W.ev U = a ∧ H.cut U = x
  pos := W.pos
  bot := ⟨⊥, P.named_bot, g.fresh_bot _, W.bot, H.bot⟩
  top := ⟨⊤, P.named_top, g.fresh_top _, W.top, H.top⟩
  inf := by
    rintro a b c d ⟨U,u,fu,eu,rfl⟩ ⟨V,v,fv,ev,rfl⟩
    refine ⟨_, P.named_inf u v, g.fresh_inf fu fv, ?_, H.inf u v⟩
    rw [W.inf, eu, ev]
    rfl
  sup := by
    rintro a b c d ⟨U,u,fu,eu,rfl⟩ ⟨V,v,fv,ev,rfl⟩
    refine ⟨_, P.named_sup u v, g.fresh_sup fu fv, ?_, H.sup u v⟩
    rw [W.sup, eu, ev]
    rfl
  len_eq := by
    rintro a c ⟨U,u,fu,eu,rfl⟩
    rw [H.len_cut u, ← g.path_r u fu, h0, W.rank, eu]
    rfl

lemma match_regular {A G} (e : (W.transfer g h0).Match A G) (h : OAI.NumberTheory.ShaFiniteness.Simple A) :
    H.data.FinReg G := by
  refine ⟨e.simple h, fun t => ?_⟩
  obtain ⟨U,u,_,_,eu⟩ := e t
  rw [← eu]
  exact H.regular_cut u

include hn

lemma transfer_cut (t) :
    (W.transfer g h0).rel (cut F t) (H.cut (W.lifts t)) :=
  ⟨_, hn t, h0.symm ▸ W.fresh t, W.represents t, rfl⟩

lemma match_lower {G} (e : (W.transfer g h0).Match F G) (h : H.data.FinReg G) :
    d ≤ Form.dot 1 (H.data.fd G) := by
  let L := (Form.dot (1 : Form v)).toContinuousLinearMap
  change d ≤ L (∫ t, H.data.slab G t)
  have hi := (g.ebase.adm h).integrable
  rw [← L.integral_comp_comm hi]
  refine W.lower.trans (integral_mono W.integrable (L.integrable_comp hi) fun t => ?_)
  apply Form.monotone_dot zero_le_one
  change O.d W.stage (W.lifts t) - _ ≤ H.degree (cut G t) -
    (if t ≤ 0 then H.degree ⊤ else 0)
  rw [← h0, g.path_d (hn t) (h0.symm ▸ W.fresh t),
    (W.transfer g h0).eq (e t) (W.transfer_cut g h0 hn t) rfl, g.top, g.d_top]
  exact sub_le_sub (g.named_le (hn t)) le_rfl

end Launch

public theorem retention [Clearance] : Retention where
  strong {B v O C} _ _ _ _ {I} _ _ {K γ n τ Z} hK hw W {P H} h0 hn g := by
    obtain ⟨b, hb, width, clr⟩ := Clearance.gives (C.noTwo_of_linear KB) hK hw
    let T := W.transfer g h0
    have cut_mem t : cut Z.F t ∈ T.domain := ⟨_, W.transfer_cut g h0 hn t⟩
    let c := H.blocks g.toBasic
    have match_block (i) : T.rel (b.block i) (c.block i) :=
      ⟨_, P.named_piece _, g.fresh_piece _ _, (W.piece i).trans (hb i).symm, rfl⟩
    have scale : W.μ * Z.X.total.rk = 1 :=
      (T.len_eq T.top).symm.trans (H.len_top g.toBasic)
    have scale_sqrt (x) : Real.sqrt W.μ * (x * Real.sqrt Z.X.total.rk) = x := by
      rw [mul_left_comm, ← Real.sqrt_mul W.pos.le, scale, Real.sqrt_one, mul_one]
    obtain ⟨G, e⟩ := T.exists_match _ cut_mem
    have reg := W.match_regular g h0 e hw.simple
    refine ⟨G, reg, ?_, W.match_lower g h0 hn e reg, ?_, ?_⟩
    · calc
        _ = _ := e.size_eq
        _ ≤ _ := mul_le_mul_of_nonneg_left hw.bound.size_le_sqrt (Real.sqrt_nonneg W.μ)
        _ = _ := by rw [OAI.NumberTheory.ShaFiniteness.rate_F]; exact scale_sqrt _
    · calc
        _ = W.μ * (γ * n * Z.X.total.rk) := by rw [mul_left_comm, scale, mul_one]
        _ ≤ W.μ * Z.pooledWidth n := mul_le_mul_of_nonneg_left hw.width_ge W.pos.le
        _ = _ := by
          rw [PermObj.pooledWidth, Finset.mul_expect]
          apply Finset.expect_congr rfl
          intro z _
          rw [width]
          exact (e.width match_block _).symm
    · intro z
      obtain ⟨A, simpA, mA, ds, ws⟩ :=
        clr z T.domain (fun i => ⟨_, match_block i⟩) cut_mem
      obtain ⟨Y, e'⟩ := T.exists_match A mA
      refine ⟨Y, W.match_regular g h0 e' simpA, ?_, ?_⟩
      · exact (e.dist_eq e').trans_le ((mul_le_mul_of_nonneg_left ds
          (Real.sqrt_nonneg W.μ)).trans_eq (scale_sqrt _))
      · rw [width] at ws
        exact (e'.width match_block _).trans_le
          (mul_nonpos_of_nonneg_of_nonpos W.pos.le ws)

end OAI.NumberTheory.BSD.RADCOM.Orchard
