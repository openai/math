module

import Mathlib.Analysis.Real.Cardinality
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallHull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.GenericLMS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.TokenExt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain

/-!
# Capturing generic and local points in small hulls
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Set

theorem Map.Strong.form_le_iff {R S : Arith} [Coherent R] [Coherent S] {m : Map R S}
    (h : m.Strong) {P : R.G} (L M : Form P) :
    m.form L ≤ m.form M ↔ L ≤ M := by
  have he : m.CutExact := h.d
  rw [Form.le_iff, Form.le_iff]
  simpa only [AF.map_aid, ← Bundle.integral_form, ← m.form_bundle, Form.form_rep]
    using! he.integral_iff L.rep M.rep m.faithfulC (aid _)

namespace SmallHull

variable {R : Arith} {κ : Cardinal} (h : R.SmallHull κ)

private theorem lift_form {P : h.S.G} (L : Form (h.m.g P))
    (ht : L.rep.token ∈ range h.m.token) : ∃ K, h.m.form K = L := by
  obtain ⟨B, hb⟩ := (h.m.bundle_mem_range_iff L.rep).mpr ht
  have hg : B.gen = P :=
    h.m.obj_inj h.inj .g (congrArg Bundle.gen hb)
  subst P
  refine ⟨B.form, ?_⟩
  rw [h.m.form_bundle]
  apply Eq.trans _ L.form_rep
  have aux {X Y : R.Bundle} (h : X = Y) : X.form ≍ Y.form := by cases h; rfl
  exact eq_of_heq (aux hb)

private theorem lift_lat [Coherent R] {v : h.S.Place} {w} (hw : h.m.place v = w)
    {A : h.S.Bundle} (x : w.Lat (h.m.bundle A))
    (ht : x.form.rep.token ∈ range h.m.token) :
    ∃ y : v.Lat A, h.m.lat hw y = x := by
  obtain ⟨L, he⟩ := h.lift_form x.form ht
  obtain ⟨a, b, l, u⟩ := x.near
  refine ⟨⟨L, a, b, ?_, ?_⟩, Place.Lat.ext he⟩
  · rwa [← h.strong.form_le_iff, he, h.m.form_shift hw, h.m.form_bundle]
  · rwa [← h.strong.form_le_iff, he, h.m.form_shift hw, h.m.form_bundle]

private theorem lift_range {P : h.S.G} {Q : R.G} (f : Mor Q (h.m.g P))
    (ho : Token.obj .g Q ∈ range h.m.token)
    (ha : Token.arr .g f ∈ range h.m.token) : ∃ X, h.m.g.sub X = f.range := by
  obtain ⟨B, rfl⟩ := (h.m.obj_mem_range_iff .g Q).mp ho
  obtain ⟨g, rfl⟩ := (h.m.arr_mem_range_iff h.inj .g f).mp ha
  exact ⟨_, h.m.exactG.sub_range g⟩

def HitsSub {P : R.G} (X : Sb P) : Prop :=
  ∀ Q (e : P = h.m.g Q), ∃ Y, h.m.g.sub Y = e ▸ X

theorem eventually_sub {P : R.G} (X : Sb P) :
    ∀ᶠ h in R.hullFilter κ, h.HitsSub X := by
  filter_upwards [eventually_token κ (.obj .g X.obj), eventually_token κ (.arr .g X.incl)]
    with h ho ha Q e
  subst P
  simpa using h.lift_range X.incl ho ha

theorem eventually_map {T : Arith} (ht : T.SizeLE κ) (f : Map T R) (hf : f.Strong) :
    ∀ᶠ h in R.hullFilter κ, ∃ g : Map T h.S, g.Strong ∧ g.seq h.m = f := by
  filter_upwards [eventually_lift_tokens ht f hf] with h hh
  obtain ⟨g, hg, e⟩ := hh
  exact ⟨g, hg, Map.token_ext fun t ↦ (g.token_seq h.m t).trans (e t)⟩

section

variable [LMS.CompletionTheory.{0}]

def HitsLocal (v : R.Place) {A : Row R.B} (x : v.system A) : Prop :=
  ∀ w (hw : h.m.place w = v) (B : Row h.S.B) (he : A = h.m.bundleR.row B),
    ∃ y : w.system B, h.m.loc hw y = (he ▸ x : v.system (h.m.bundleR.row B))

theorem eventually_local [Coherent R] (v : R.Place) {A : Row R.B} (x : v.system A) :
    ∀ᶠ h in R.hullFilter κ, h.HitsLocal v x := by
  obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp (v.denseRange_pt A x)
  choose z hz using hy
  have he : ∀ᶠ h in R.hullFilter κ, ∀ n, (z n).form.rep.token ∈ range h.m.token :=
    eventually_forall' (Cardinal.mk_nat.trans_le (le_max_right ..)) fun n ↦ eventually_token ..
  filter_upwards [he] with h hh w hw B he
  subst A
  have hc := ((h.m.loc hw).isometry B).isClosedEmbedding.isClosed_range
  refine hc.mem_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨p, hp⟩ := h.lift_lat hw (z n) (hh n)
  refine ⟨p.pt, ?_⟩
  rw [Map.loc_pt, hp]
  exact hz n

end

private theorem lift_score {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M] (f : RankHom L M) (hf : f.scale = 1)
    (x : Score2 M) (hx : ∀ t, x.toScore.ge t ∈ range f) :
    ∃ y : Score2 L, f.mapScore y.toScore = x.toScore := by
  choose y hy using hx
  have hi := f.injective (hf ▸ zero_lt_one)
  let z : Score L :=
    { ge := y
      ge_eq := fun t ↦ hi (by simp only [f.map_iInf, hy]; exact x.toScore.ge_eq t)
      iSup_ge_eq_top := hi (by simp only [f.map_iSup, hy, Score.iSup_ge_eq_top, TopHomClass.map_top])
      iInf_ge_eq_bot := hi (by simp only [f.map_iInf, hy, Score.iInf_ge_eq_bot, BotHomClass.map_bot]) }
  have he : f.mapScore z = x.toScore := by ext t; exact hy t
  have hl : x.toScore.law = z.law := by rw [← he, f.law_mapScore, hf]; simp
  exact ⟨⟨z, by unfold Score.L2; rw [← hl]; exact x.l2⟩, he⟩

open Cardinal

variable [LengthComplete R.G]

def HitsGeneric {A : Row R.B} (x : R.generic A) : Prop :=
  ∀ B (he : A = h.m.bundleR.row B), ∃ y : h.S.generic B,
    h.m.generic y = (he ▸ x : R.generic (h.m.bundleR.row B))

theorem eventually_generic (hk : 𝔠 ≤ κ) {A : Row R.B} (x : R.generic A) :
    ∀ᶠ h in R.hullFilter κ, h.HitsGeneric x := by
  have hv : ∀ᶠ h in R.hullFilter κ, ∀ t, h.HitsSub ((A.toScore x).toScore.ge t) :=
    eventually_forall (mk_real.trans_le hk) fun t ↦ eventually_sub _
  filter_upwards [hv] with h hh B he
  subst A
  obtain ⟨y, hy⟩ := lift_score (h.m.genericScale.rankHom B.bdl.gen) rfl
    ((h.m.bundleR.row B).toScore x) (fun t ↦ hh t B.bdl.gen rfl)
  refine ⟨B.toScore.symm y, ?_⟩
  apply (h.m.bundleR.row B).toScore.injective
  apply Score2.toScore_injective
  rw [Map.generic_toScore, OrderIso.apply_symm_apply]
  exact hy

end SmallHull

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
