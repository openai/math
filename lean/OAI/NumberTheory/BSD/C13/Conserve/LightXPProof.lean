module

public import OAI.NumberTheory.BSD.C13.Conserve.LightXP
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Pos.Diag
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.BSD.C03.Slope.Generate
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C06.LexCut.XP.Tensor
import OAI.NumberTheory.BSD.C06.LexCut.XP.Box
import OAI.NumberTheory.BSD.C13.Frame.Positive
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Stability of Light

Lifting the meshes through a neutral tensor comparison on diagonals,
both for spectators and for external products, in the rank proof.
`Stretch` records transport of rational cuts and statistics. The
statistics scale by the rank of the neutral factor, since the grid
cell law gives convolution with a point mass. Mesh widths stay the
same for spectators; in external products we use only the canonical
split iso on widths with a diagonal part for the added variables.
Order is preserved and rationality is available globally, so the
flags are transported to honest cut flags. Tiling endomorphisms
extend by functoriality.

Separately, to propagate goodness on a full tail to an external
product, we can first work on split widths, then dominate by
positive definite difference (`Parts₂.exists_lower`).
-/

noncomputable section

open scoped ComplexOrder
open Filter

namespace OAI.NumberTheory.BSD.Split
open FMat

variable {I J K : Scope}

private lemma tail_lower (S : Split J) {T} (ht : GoodWidthIn J T) {n : ℕ} (hn : 0 < n) :
    S.inTail T (T + (1/(n:ℚ)) • projW S.m - n • projW S.u) := by
  rw [inTail_iff ht, sub_right_comm, add_sub_cancel_left]
  exact (S.pos_proj_m.smul (one_div_pos.mpr (by exact_mod_cast hn))).sub_u
    ((GoodWidthIn.proj S.allDiv_u).nsmul n)

variable {R : Split I} {S : Split J} {T : Split K}

/-- Any tail width dominates a split tail width. -/
private theorem Parts₂.exists_lower (h : Parts₂ R T S)
    {A B W : Width} (ha : GoodWidthIn I A) (hb : GoodWidthIn K B)
    (hw : S.inTail (A + B) W) :
    ∃ U V, R.inTail A U ∧ T.inTail B V ∧ (W - (U + V)).PD J := by
  obtain ⟨n, hn, pd⟩ := ((eventually_gt_atTop 0).and
    (hw.lower_sandwich_tail (h.toFParts₂.addGoodWidthIn ha hb))).exists
  refine ⟨_, _, tail_lower R ha hn, tail_lower T hb hn, ?_⟩
  rw [sub_add_sub_comm, add_add_add_comm A, ← smul_add, ← smul_add,
    h.m.add_proj, h.u.add_proj]
  exact pd

end OAI.NumberTheory.BSD.Split

namespace OAI.NumberTheory.BSD.C13
open RankCircuits.EC (Geo)
open AG ShaFiniteness Stage HeckeWeil.AR

variable {E : Geo} {A : AC} {J J' : Scope} {S : Split J} {S' : Split J'}
  {F : BLex (widthChart E J) A}
  {H : BLex (widthChart E J') A}

private structure StretchAt (send : F.RCut → H.RCut) (r : ℝ) (W W' : Width) : Prop where
  len_eq (X) :
    len ((send X).eval W') = len (X.eval W) * r
  price_eq (X) :
    (H.eval W').price ((send X).eval W') = (F.eval W).price (X.eval W) * r
  call_eq {X Y} (le : X ≤ Y) (t) :
    (H.eval W').D.callBetween ((send X).eval W') ((send Y).eval W') t =
      (F.eval W).D.callBetween (X.eval W) (Y.eval W) t * r

private structure Stretch (S : Split J) (S' : Split J') (send : F.RCut → H.RCut) : Prop where
  u_eq : S'.u = S.u
  mono : Monotone send
  bot : send ⊥ = ⊥
  top : send ⊤ = ⊤
  diag {a} (ha : S'.Positive a) : S.Positive a ∧
    ∃ r, 0 ≤ r ∧ ∀ ⦃U⦄, GoodWidthIn S.u U →
      StretchAt send r (S.diag a + U) (S'.diag a + U)

namespace Stretch

variable {send : F.RCut → H.RCut} (st : Stretch S S' send)
  {r : ℝ} {W W' : Width}

private def mesh (M : Mesh F) : Mesh H where
  n := M.n
  flag i := send (M.flag i)
  mono := st.mono.comp M.mono
  first := by rw [M.first, st.bot]
  last := by rw [M.last, st.top]
  point := M.point

private lemma mesh_len (k : StretchAt send r W W') (M : Mesh F) (i : Fin M.n) :
    (st.mesh M).len i W' = M.len i W * r :=
  (congrArg₂ (· - ·) (k.len_eq (M.flag i.succ)) (k.len_eq (M.flag i.castSucc))).trans
    (sub_mul ..).symm

private lemma mesh_deg (k : StretchAt send r W W') (M : Mesh F) (i : Fin M.n) :
    (st.mesh M).degree i W' = M.degree i W * r :=
  (congrArg₂ (· - ·) (k.price_eq (M.flag i.succ)) (k.price_eq (M.flag i.castSucc))).trans
    (sub_mul ..).symm

private lemma mesh_call (k : StretchAt send r W W') (M : Mesh F) (i : Fin M.n) (t : ℝ) :
    (st.mesh M).call i W' t = M.call i W t * r :=
  k.call_eq (M.mono Fin.castSucc_lt_succ.le) t

set_option backward.isDefEq.respectTransparency false in
private def light (L : Light S F) : Light S' H where
  lamp := L.lamp
  scope_eq := L.scope_eq.trans st.u_eq.symm
  mesh n := st.mesh (L.mesh n)
  diam := L.diam
  diam_nonneg := L.diam_nonneg
  tendsto_diam := L.tendsto_diam
  bounded := L.bounded
  slope n i a ha U T hU hT c hc := by
    obtain ⟨h, r, r0, k⟩ := st.diag ha
    rw [st.u_eq] at hU hT
    have k0 := k .zero
    rw [add_zero, add_zero] at k0
    rw [st.mesh_deg (k (hU.add hT)), st.mesh_deg (k hU), st.mesh_len k0,
      ← sub_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (L.slope n i h hU hT hc) r0
  call_ref n i a ha R hR := by
    obtain ⟨h, r, r0, k⟩ := st.diag ha
    have k0 := k .zero
    rw [add_zero, add_zero] at k0
    have h' : GoodWidthIn S.u R := L.scope_eq ▸ hR.mono L.lamp.refs_sub
    rw [st.mesh_call (k h'), st.mesh_call k0]
    exact mul_le_mul_of_nonneg_right (L.call_ref n i h hR) r0

end Stretch

variable [A.Tensor] [A.Tilted]

open AC.Bundle

private lemma call_tens {B C : A.Bundle} {X Y : B.Cut}
    (le : X ≤ Y) (hx : B.Good X) (hy : B.Good Y) (hc : C.Neutral) (t : ℝ) :
    (B ⊗ᵦ C).D.callBetween (X ⊗ₛ ⊤) (Y ⊗ₛ ⊤) t =
      B.D.callBetween X Y t * C.rank := by
  have law :
      (B ⊗ᵦ C).D.lawBetween (X ⊗ₛ ⊤) (Y ⊗ₛ ⊤) =
        B.D.lawBetween X Y * C.law :=
    (B.cellConv C).left le hx hy
  rw [neutral_iff_law.mp hc, Law.amp, mul_smul_comm, mul_one, ← Law.amp] at law
  rw [← (B ⊗ᵦ C).closed_D.call_lawBetween (hx.tens C.good_top)
        (Obj.Cut.tens_mono le le_rfl) (hy.tens C.good_top),
    law, Law.call_amp _ C.rank_nonneg, B.closed_D.call_lawBetween hx le hy, mul_comm]

private lemma StretchAt.of_tens {send : F.RCut → H.RCut} {W W' : Width}
    {C : A.Bundle} (hc : C.Neutral)
    (e : H.eval W' ≅ᵦ F.eval W ⊗ᵦ C)
    (he : ∀ X, e.fiber.hom.map ((send X).eval W') = X.eval W ⊗ₛ ⊤) :
    StretchAt send C.rank W W' where
  len_eq X := by
    rw [← Obj.Hom.len_map_of_injective e.fiber.injective, he, Obj.Cut.len_tens]
    rfl
  price_eq X := by
    rw [← e.price_map, he, AC.Bundle.price_tens_top _ _ (X.rational_eval W),
      hc.1, zero_mul, mul_zero, add_zero]
  call_eq {X Y} le t := by
    rw [e.crops_map.callBetween ((send X).rational_eval W'), he, he, sub_zero]
    exact call_tens (le _) (X.rational_eval W) (Y.rational_eval W) hc _

private lemma stretch_spec (S : Split J) (C : A.Bundle) (hc : C.Neutral) :
    Stretch S S (fun X : F.RCut => X.tensRight C.good_top) where
  u_eq := rfl
  mono := fun _ _ le => LexMod.Cut.tensRight_mono le le_rfl
  bot := BLex.RCut.toCut_injective (LexMod.Cut.bot_tensRight _)
  top := BLex.RCut.toCut_injective LexMod.Cut.top_tensRight_top
  diag ha := ⟨ha, _, C.rank_nonneg, fun _ _ =>
    StretchAt.of_tens hc (.refl _) fun _ => Obj.Hom.id_map _⟩

variable {K : Scope} {G : BLex (widthChart E K) A}
  (x : BLex.IsBox₂ F G H) (h : S.Extends S' K)
  (neutral : ∀ a, (∀ i ∈ K, 0 < a i) → (G.eval ((Split.allM K h.uniform).diag a)).Neutral)

include neutral in
private lemma stretch_box [stage.GradeAPI] (ok : x.RCutOK) : Stretch S S' ok.cyl where
  u_eq := h.u_eq
  mono := ok.cyl_mono
  bot := ok.cyl_bot
  top := ok.cyl_top
  diag {a} ha := by
    obtain ⟨ha, hb⟩ := h.parts.positive.mp ha
    let T := Split.allM K h.uniform
    refine ⟨ha, _, (G.eval (T.diag a)).rank_nonneg, fun U hu => ?_⟩
    rw [h.parts.diag, add_right_comm]
    have hg := (S.good_diag a).add (hu.mono S.u_sub)
    refine StretchAt.of_tens (neutral a hb)
      (x.via (.ofTag _) (.ofTag _) (.ofTag _)
        (LexMod.XP₂.splitFrame E h.toFParts₂ _ _ _ hg (T.good_diag a) rfl).iso) ?_
    exact fun X => ok.cut_split h.toFParts₂ hg (T.good_diag a) X ⊤

omit [A.Tilted] in
private lemma Stretch.inlay_box (ok : x.RCutOK) (st : Stretch S S' ok.cyl)
    (push : (F.gen.Hom F.gen) →+* (H.gen.Hom H.gen))
    (hp : ∀ f, x.gen.IsMap x.gen f G.gen.id (push f))
    {T : Tiles} {L : Light S F} (I : Inlay T L) :
    ∃ I' : Inlay T (st.light L), ∀ n i,
      x.gen.IsMap x.gen (I.mask n i) G.gen.id (I'.mask n i) := by
  have k (f) (X Y : F.RCut) (le : X.toCut ≤ f.comap Y.toCut) :
      (ok.cyl X).toCut ≤ (push f).comap (ok.cyl Y).toCut :=
    ok.gen.le_comap ok.gen (hp f) le (by simp)
  exact ⟨
    { mask := fun n i => push (I.mask n i)
      diag := fun n => (I.diag n).map push
      preserve := fun n i j => k _ _ _ (I.preserve n i j)
      incidence := fun n i j d => k _ _ _ (I.incidence n i j d) },
    fun _ _ => hp _⟩

public theorem fillLightXP [stage.GradeAPI] [stage.PDDAPI] [LexCogenAPI] [LexSiteAPI]
    [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCutXP] : LightXP where
  spectator L C hc :=
    ⟨(stretch_spec _ C hc).light L, rfl, rfl⟩
  markerExtension L x h hn := by
    have ok := x.rcutOK_of_box h.toFParts₂
    have st := stretch_box x h hn ok
    exact ⟨st.light L, rfl, rfl, fun I =>
      Stretch.inlay_box x ok st (x.gen.mapEndLeft (h.toFParts₂.boxDense _))
        (fun f => x.gen.isMap_map x.gen (h.toFParts₂.boxDense _) f _) I⟩
  xpGood x h hu hv hf hg W hw := by
    obtain ⟨_, _, h1, h2, pd⟩ := h.exists_lower hu hv hw
    exact (x.good h.toFParts₂ (hf _ h1) (hg _ h2)).of_pd hw.good pd

end OAI.NumberTheory.BSD.C13
