module

public import OAI.NumberTheory.BSD.C06.Decor.Width
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C08.Ext.Extend
public import OAI.NumberTheory.BSD.C08.Mixed.API
public import OAI.NumberTheory.BSD.C08.Replace.API
public import OAI.NumberTheory.BSD.C08.Scale.API
public import OAI.NumberTheory.BSD.C12.Diag.Spec
public import OAI.NumberTheory.BSD.C12.Gram.Spec
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C08.Ext.Lane
import OAI.NumberTheory.BSD.C12.Amp.Site
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C12.BLex.XPMap
import OAI.NumberTheory.BSD.C12.BLex.XPTensorTwo

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C08.Ext
open AC AG Deck Screen

variable {E : Geo} {i j : Axis}
variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
variable {pr : Set Nat.Primes} {V : PlaceEnv D.A pr} {V' : PlaceEnv s.B pr}
variable {R : Rot V G} {R' : Rot V' G} {S : Strong D.A s.B}

/-- Effect of padding on mixed scores (standard box-product comparison). -/
theorem box_score_tensRight
    [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI] [BLex.ScoreAPI]
    {A : AC} [A.Tensor] {k : A.KLin Kalg}
    (hij : i ≠ j)
    {F : BLex (widthChart E {i}) A} (hF : F.IsLine k)
    {H : BLex (widthChart E {j}) A} (hH : H.IsLine k)
    {B : A.Bundle} (p : 0 < B.rank) :
    ((F.tensRight B).box ({i} ∪ {j}) H).score = (F.box ({i} ∪ {j}) H).score := by
  have parts : FParts₂ {i} {j} ({i} ∪ {j}) := ⟨by simpa using hij, rfl⟩
  let x := (parts.canBBox k hF.linear hH.linear).isBox
  let y := (parts.canBBox k (hF.linear.tensRight B) hH.linear).isBox
  let e := y.compare (x.tensRight₁ B) (parts.boxDense E)
  have ex := x.exact (parts.boxOK E) hF.exact hH.exact
  exact e.score.trans (ex.score_tensRight p)

variable {P : s.Full (widthChart E {i}) .ver}

/-- A site modeling a vertical `P`. Rotation families agree with the
site on the tags and preserve the mixed scores of `P`. -/
structure Site.Model (L : Site s E i) (P : s.Full (widthChart E {i}) .ver) where
  refView (z : ZSeq I G) : BLex (widthChart E {i}) s.B
  viewIso z (u : Tag i) : (L.rep u).bundle z ≅ᵦ (refView z).eval u.w
  natural z (u v : Tag i) t :
    (viewIso z v).fiber.hom ∘ₒ L.F.act u.w v.w t =
      ((refView z).act u.w v.w t).fiber ∘ₒ (viewIso z u).fiber.hom
  line z : (refView z).IsLine s.k
  self_pair z : (refView z).pair i.row i.row = (z.lim s.u).freq
  mixed {j : Axis} (hne : i ≠ j) {H : BLex (widthChart E {j}) s.B}
    (line : H.IsLine s.k) z :
    ((refView z).box ({i} ∪ {j}) H).pair i.row j.row =
      ((P.eval z).box ({i} ∪ {j}) H).pair i.row j.row

theorem score_tag {A : AC} (F : BLex (widthChart E {i}) A) (u : Tag i) :
    F.score u.w = u.t * F.pair i.row i.row := by
  rw [F.pair_self_axis]
  exact F.score_singleton _

/-! ## Preparing a model -/

section
variable [DiagramAPI]

def turnIso (P : s.Full (widthChart E {i}) .ver) (z : ZSeq I G) (u : Tag i) :
    (P.rep (.ofTag u.w)).bundle z ≅ᵦ (P.eval z).eval u.w :=
  Bundle.transportFormIso _ _ (.refl _) (by
    rw [Form.transport_refl]
    exact (P.eval_obj_form z _).symm)

theorem turnIso_fiber (z : ZSeq I G) (u : Tag i) :
    (turnIso P z u).fiber = Iso.refl _ := rfl

variable [BLex.ScoreAPI]

/-- The site before adjustment. -/
@[implicit_reducible] def original (h : P.IsVertical) : Site s E i where
  F := P.gen
  exact := (h.line 1).exact.gen
  linear := (h.line 1).linear.gen
  c := P.b
  rep u := P.rep (.ofTag u.w)
  valid u := P.rep_valid _
  law u := by
    rw [(turnIso P 1 u).law_eq]
    have f := h.line 1
    rw [(f.slope_eval u.valid (h.semi _ u.valid)).law, f.rank_eval, score_tag, h.pair]
    simp [Law.amp]
  map u v f := P.map_good _ _ f

variable (h : P.IsVertical)

theorem original_agrees : (original h).Agrees (P.turn 1) :=
  ⟨P.turn_exact 1, fun _ => P.turn_obj 1 _⟩

omit [DiagramAPI] [BLex.ScoreAPI] in
theorem pad_line {F : BLex (widthChart E {i}) s.B}
    (f : F.IsLine s.k) {X : s.B.Bundle} (r : X.rank = 1)
    (n : X.Neutral) :
    (F.tensRight X).IsLine s.k where
  linear := f.linear.tensRight _
  exact := f.exact.tensRight _
  rank := by
    change (F.base ⊗ᵦ X).rank = _
    rw [Bundle.rank_tens, f.rank, r, one_mul]
  neutral := f.neutral.tens n

variable [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI]

/-- After padding we have the required model. -/
def padded {m : I → ℝ} (p : s.Pad m) :
    ((original h).addPad p).Model P where
  refView z := (P.eval z).tensRight (p.rep.bundle z)
  viewIso z u := (turnIso P z u).tens (.refl _)
  natural z u v t := by
    simp only [Bundle.Iso.tens_fiber, turnIso_fiber, Bundle.Iso.refl_fiber,
      Iso.refl_tens_refl, Iso.refl_hom]
    rfl
  line z := pad_line (h.line z) p.vol (p.neutral z)
  self_pair z := by
    rw [← h.pair z, BLex.pair_apply, BLex.pair_apply,
      (h.line z).exact.score_tensRight (show 0 < (p.rep.bundle z).rank from
        lt_of_lt_of_eq zero_lt_one p.vol.symm)]
  mixed hn _ line z := by
    rw [BLex.pair_apply, BLex.pair_apply,
      box_score_tensRight hn (h.line z) line
        (show 0 < (p.rep.bundle z).rank from lt_of_lt_of_eq zero_lt_one p.vol.symm)]

include h in
theorem model_exists [DecorGridAPI] [ScaleAPI] [R.Rich] (split : D.Split R) :
    ∃ L : Site s E i, L.Ready R ∧ Nonempty (L.Model P) := by
  obtain ⟨_, p, ready⟩ := (original_agrees h).prepare split
  exact ⟨_, ready, ⟨padded h p⟩⟩

end

/-! ## Comparison tiles -/

section
variable {X : s.B.G.Obj} {r : s.Rep .ver X} {c : I → ℝ}

def twIso (h : r.Valid c) (j) (z : Z G) :
    D.v.tw (c j * z.freq) (r.base j z).bundle ≅ᵦ r.val j z :=
  Bundle.transportFormIso _ _ (.refl _) (by
    rw [Form.transport_refl, D.v.form_tw, h.shift rfl]
    rfl)

theorem twIso_fiber (h : r.Valid c) (j) (z) :
    (twIso h j z).fiber = Iso.refl _ := rfl

end

variable {K : ReSetting R R' S s.tr} {σ : VerticalSlot R}

namespace Site

@[implicit_reducible] def slotEnv (L : Site s E i) (σ : VerticalSlot R) :
    Mixed.SlotEnv I R := ⟨σ.x, σ.B, σ.K, σ.w, L.c⟩

variable {L : Site s E i} (M : L.Model P)

namespace Spectator
variable {J : Spectator L} {f : SlotForm K σ L}

namespace Spans

/-- Tile at a tag. -/
@[implicit_reducible] def tile (h : J.Spans K σ f) (u : Tag i) :
    Mixed.Tile s (L.slotEnv σ) (fun z => (M.refView z).eval u.w) (f.toBLex.eval u.w) where
  C := (L.rep u).amb
  B j z := ((L.rep u).base j z).bundle
  pose := (L.rep u).pose
  sync := (L.rep u).sync
  B' := (h.atTag u).seq
  pose' := (h.atTag u).pose
  lift := (h.atTag u).lift
  link z := (((L.rep u).link z).pre fun j => twIso (L.valid u) j _).relink (M.viewIso z u)
  link' := (h.atTag u).link

theorem links [R.Rich] [InduceAPI] [CoreAPI]
    (h : J.Spans K σ f) (split : D.Split R) (g : L.Ready R)
    (u v : Tag i) (t) :
    (h.tile M u).Links (h.tile M v)
      (fun z => (M.refView z).act _ _ t)
      (f.toBLex.act _ _ t) := by
  let a := h.atTag u
  let b := h.atTag v
  have k := L.act u v t
  obtain ⟨U,wit⟩ := k.witness
  obtain ⟨W,lift⟩ := (a.prod b).exists_lift split wit.sync
  refine ⟨fun j z => .ofCut (U j z), fun j => .ofCut (W j), wit.sync, lift, fun z => ?_,
    (a.recover_graph b g.nonneg (L.valid u) (L.valid v) k wit lift).2⟩
  have r : ((L.rep u).link z).RecGraph ((L.rep v).link z)
      (fun j => .ofCut (U j (z j))) (k.integral_bundle z).lift :=
    wit.recovers z
  refine (r.pre (fun j => twIso (L.valid u) j _) (fun j => twIso (L.valid v) j _) ?_).relink
    (M.viewIso z u) (M.viewIso z v) ?_
  · intro j
    rw [twIso_fiber, twIso_fiber, Iso.symm_refl]
    exact (Corr.diag_trans _).trans (Corr.trans_diag _)
  · exact Bundle.Hom.ext_fiber (M.natural z u v t)

end Spans

/-! ## Slot score calculations -/

theorem slot_linear (f : SlotForm K σ L) : f.toBLex.IsLinear s.k :=
  .of_gen (L.linear.tensLeft _)

private theorem pair_self_aux [BLex.ScoreAPI] {A : AC}
    {F : BLex (widthChart E {i}) A} (e : F.Exact)
    {b r q : ℝ} (rank : (F.eval 0).rank = r)
    (mass : ∀ u : Tag i, (F.eval u.w).mass = b + u.t * q) :
    r * F.pair i.row i.row = q := by
  have rk := (e.rank_eval 0).symm.trans rank
  have c (u : Tag i) :
      F.base.mass + r * (u.t * F.pair i.row i.row) = b + u.t * q := by
    rw [← score_tag, ← rk, ← e.mass_eval u.valid]
    exact mass u
  have a := c (0 : Tag i).step
  rw [Tag.t_step, Tag.t_zero, zero_add] at a
  have d := c 0
  rw [Tag.t_zero] at d
  linear_combination a/2 - d/2

variable [R.Rich] [InduceAPI] [BLex.ScoreAPI]

theorem Spans.pair_self (h : J.Spans K σ f) (g : L.Ready R) :
    σ.bag.rank * f.toBLex.pair i.row i.row = σ.scale :=
  pair_self_aux h.exact (h.rank g 0) h.mass

end Spectator

@[implicit_reducible] def four (i : Axis) : Tag i :=
  ⟨4 • i.sq, by
    have h := (0 : Tag i).step.step.valid
    change GoodWidthIn _ (0 + 2 • i.sq + 2 • i.sq) at h
    rwa [zero_add, ← add_smul] at h⟩

namespace Spectator

section
variable [R.Rich] [InduceAPI] [CoreAPI] [BLex.ScoreAPI] [s.Orbits .hor] [MixedAPI]
variable {J : Spectator L} {f : SlotForm K σ L}

include M in
theorem Spans.mixed
    (h : J.Spans K σ f) (split : D.Split R) (g : L.Ready R)
    (hp : P.IsVertical) (pos : 0 < σ.bag.rank)
    (ne : i ≠ j) (div : j.div = true) (color : j.color = .E)
    (H : s.Full (widthChart E {j}) .hor) (line : (H.eval 1).IsLine s.k)
    (p : Z G → ℝ) (cont : Continuous p)
    (mix : ∀ z, ((P.eval z).box ({i} ∪ {j}) (H.eval 1)).pair i.row j.row = p (z.lim s.u)) :
    σ.bag.rank * (f.toBLex.box ({i} ∪ {j}) (H.eval 1)).pair i.row j.row =
      σ.x.x.rho * ∫ z, p z ∂(LayerLaw.haar G).project (σ.K.profile σ.B) := by
  let t : Mixed.Test s (L.slotEnv σ) E i j M.refView f.toBLex H p :=
    { split := split
      x_div := hp.div
      y_div := div
      ne := ne
      color := hp.color.trans color.symm
      pos := pos
      line := M.line
      horizontal := line
      exact := h.exact
      linear := slot_linear f
      rank := h.rank g 0
      mass := h.mass_eval_zero
      self_ref := M.self_pair
      self_slot := h.pair_self g
      continuous := cont
      mixed_ref z := (M.mixed ne line z).trans (mix z)
      src := h.tile M 0
      dst := h.tile M (four i)
      links t _ := h.links M split g 0 (four i) t }
  exact MixedAPI.mixed t

end

/-! ## Assembling the vertical extension -/

variable [R.Rich] [InduceAPI] [CoreAPI] [BagAPI] [ReplacementAPI] [DecorGridAPI]

theorem families (J : Spectator L) (K : ReSetting R R' S s.tr)
    (split : D.Split R) (g : L.Ready R)
    (x : MObj R) (B : Box) (k : SlotKey G) (w : ℝ) :
    ∃ f : BLex.Form s.B (L.F.tensLeft (S.G.obj (x.bag B k w).fiber)),
      ∀ b, J.Spans K ⟨x,B,k,w,b⟩ f := by
  by_cases h : x.masks.BagGood B k
  · obtain ⟨f,a⟩ := J.exists_spans split g K ⟨x,B,k,w,h⟩
    exact ⟨f, fun _ => a⟩
  · exact ⟨(J.form.toBLex.tensLeft (S.bundle (x.bag B k w))).form,
      fun b => (h b).elim⟩

variable [s.Orbits .hor] [MixedAPI] [BLex.ScoreAPI]
open stage
variable [SetupAPI]

include M in
theorem extend
    (hp : P.IsVertical) (split : D.Split R) (g : L.Ready R)
    (K : ReSetting R R' S s.tr) :
    ∃ v : VerticalExt E i R R' K.env s.k, v.AllMixed P := by
  obtain ⟨J⟩ := g.exists_spectator
  obtain ⟨r,hr⟩ := J.exists_realizing K g
  choose f hf using J.families K split g
  have spans (τ : VerticalSlot R) : J.Spans K τ (f τ.x τ.B τ.K τ.w) :=
    hf _ _ _ _ τ.good
  let v : VerticalExt E i R R' K.env s.k :=
    { J := J.form.toBLex
      exact_J := J.exact
      linear_J := .of_gen L.linear
      rank_J := L.rank 0
      neutral_J h := (J.veil ⟨_,h⟩).neutral
      hasLines := Line.Setup.Good.hasLines (setup_good E Kalg true {i})
      renew := r
      form := f
      lawful x B k w b :=
        let σ : VerticalSlot R := ⟨x,B,k,w,b⟩
        have h := spans σ
        ⟨h.exact, slot_linear (K := K) (σ := σ) _, h.rank g 0, h.mass_eval_zero,
          fun _ => h.pair_self g⟩
      renewal_iso x B k w b := (hf x B k w b).renewal hr
      proj_exists x B k w b W hw :=
        let σ : VerticalSlot R := ⟨x,B,k,w,b⟩
        (spans σ).projection (spans σ.toFull) g ⟨W,hw⟩ }
  refine ⟨v, ?_⟩
  intro j ne div color H line p cont mix x B k w b pos
  exact (hf x B k w b).mixed M split g hp pos ne div color H line p cont mix

end Spectator
end Site

open stage

public theorem fill [InduceAPI] [CoreAPI] [BagAPI] [ReplacementAPI] [DecorGridAPI]
    [DiagramAPI] [SetupAPI] [ScaleAPI] [BLex.ScoreAPI] [MixedAPI]
    [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI] :
    VerticalExtAPI where
  extend split setting P h := by
    obtain ⟨_,g,⟨M⟩⟩ := model_exists h split
    exact Site.Spectator.extend M h split g setting

end OAI.NumberTheory.BSD.C08.Ext
