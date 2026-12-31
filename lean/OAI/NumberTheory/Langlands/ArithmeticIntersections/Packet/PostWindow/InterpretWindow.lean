module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.WordWindow
public import OAI.NumberTheory.Langlands.PPTerm.TermGen
public import OAI.NumberTheory.Langlands.RawPP.PPOps
import OAI.NumberTheory.Langlands.ArrayCost
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.TermSubst

/-!
# Weakening local window hypotheses (P1 stabilization:windows)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace PostWindow

open scoped Ac
open bip

/-! From elementary incidence requirements to an observation. -/

structure Data {C : Ac} (S : RankPP C ℝ) where
  dst : RankPP C ℝ
  sp : ∀ {X}, S.pred X → dst.pred X
  scale : ℝ
  nonneg : 0 ≤ scale
  len {X} (p : S.pred X) : dst.len (sp p) = scale * S.len p
  mono {X} : Monotone (sp (X := X))
  graph {X Y} (f : Mor X Y) :
    sp (S.graph f) = dst.graph f
  prod {X Y} (p : S.pred X) (q : S.pred Y) :
    sp (S.prod p q) = dst.prod (sp p) (sp q)

section

variable {C : Ac} {S : RankPP C ℝ} (W : Data S)
  {X Y : C}

theorem Data.sp_bot : W.sp (⊥ : S.pred X) = ⊥ :=
  (W.dst.strict.eq_of_le bot_le (by simp [W.len])).symm

theorem Data.sp_top : W.sp (⊤ : S.pred X) = ⊤ := by
  have h : S.graph (aid X) ≤ S.prod ⊤ ⊤ := by
    rw [S.prod_top_top]
    exact le_top
  replace h := W.mono h
  rw [W.graph, W.prod, W.dst.le_prod_iff] at h
  refine top_unique ?_
  simpa only [RawPP.graph, ← W.dst.map_seq, lift_fst, W.dst.map_aid] using h.1
theorem Data.inc (f : Mor X Y) {p : S.pred X} {q : S.pred Y}
    (h : S.map f p ≤ q) :
    W.dst.map f (W.sp p) ≤ W.sp q := by
  let u := lift (aid X) f
  have h₁ : S.map u p ≤ S.graph f := S.map_mono u le_top
  have h₂ : S.map u p ≤ S.prod p q :=
    S.le_prod_iff.mpr (by simpa only [← S.map_seq, u, lift_fst, lift_snd, S.map_aid,
      le_refl, true_and] using h)
  replace h₁ := W.mono h₁
  replace h₂ := W.mono h₂
  rw [W.graph] at h₁
  rw [W.prod, W.dst.le_prod_iff] at h₂
  have e : W.sp (S.map u p) = W.dst.map u (W.sp p) := by
    apply W.dst.strict.eq_of_le
    · have a := le_inf h₁ (W.dst.map_le_iff.mp h₂.1)
      simpa only [RawPP.graph, ← W.dst.map_inf_pre, ← W.dst.pre_seq, lift_fst,
        W.dst.pre_aid, top_inf_eq] using a
    · have e₁ : S.len (S.map u p) = S.len p := by
        refine (S.mono.map_le _ _).antisymm ?_
        simpa only [← S.map_seq, u, lift_fst, S.map_aid] using S.mono.map_le fst (S.map u p)
      rw [W.len, e₁, ← W.len]
      exact W.dst.mono.map_le _ _
  rw [e] at h₂
  simpa only [← W.dst.map_seq, u, lift_snd] using h₂.2
def Data.window : S.Window where
  dst := W.dst
  sp := W.sp
  scale := W.scale
  nonneg := W.nonneg
  len := W.len
  sp_bot := W.sp_bot
  sp_top := W.sp_top
  inc := W.inc

end

/-! Trimming the window system. -/

section

variable {C : Ac} {S T : RankPP C ℝ}
  (U : S.Window) (V : T.Window)

def trim : S.Window where
  dst := (PPTerm.gen U.sp).rankPP
  sp := PPTerm.genVar U.sp
  scale := U.scale
  nonneg := U.nonneg
  len := U.len
  sp_bot := by intro X; apply (PPTerm.gen U.sp).emb.injective; exact U.sp_bot
  sp_top := by intro X; apply (PPTerm.gen U.sp).emb.injective; exact U.sp_top
  inc := U.inc

def trimEmb : (trim U).dst.Emb U.dst := (PPTerm.gen U.sp).emb

/-- Length agreement on window calculations. -/
def Alike (f : S.Hom T) : Prop :=
  ∀ {X} (t : PPTerm S.pred X),
    U.dst.len (t.eval U.sp) = V.dst.len (t.eval fun p => V.sp (f p))

theorem trim_compat (f : S.Hom T) (h : Alike U V f) : (trim U).Compat (trim V) f := by
  have h' : Alike U (trim V) f := by
    intro X t
    rw [← (trimEmb V).len_app, (trimEmb V).toHom.app_eval_term]
    exact h t
  let g := PPTerm.embGen U.sp (fun p => (trim V).sp (f p)) h'
  exact ⟨g.toHom, g.len_app, PPTerm.embGen_genVar _ _ h'⟩

end

/-! Interpreting word windows. -/

variable (K : WordKit)

/-- Window data at one depth (after normalization per word). -/
structure Family where
  w : ∀ X, Data (K.sys X).toRankPP
  scale : ℝ
  scale_eq : ∀ X, (w X).scale = scale
  passive {X Y : Word} (f : X.Ar Y) :
    Alike (w X).window (w Y).window (K.cyl f)
  inter {X Y a b} (p : (K.sys X).pred a) (q : (K.sys Y).pred b) :
    let X' := X.pair Y
    let p' := (K.sys X').cols b (K.cyl (X.inl Y) p)
    let q' := (K.sys X').rows a (K.cyl (X.inr Y) q)
    (w X').sp (p' ⊓ q') = (w X').sp p' ⊓ (w X').sp q'

variable {K} (F : Family K)

def Family.window : K.Window where
  atWord X := trim (F.w X).window
  scale := F.scale
  scale_eq := F.scale_eq
  compat f := trim_compat _ _ _ (F.passive f)

theorem Family.rect : F.window.Rect := by
  intro X Y a b p q p' q' w
  rw [RawPP.rect, RawPP.rect, ← w.sp_cols, ← w.sp_rows]
  apply (trimEmb _).injective
  exact F.inter p q

/-- Translate into a station-ready window, preserving
all needed quantities judgmentally. Thus also preserves Depth, Pays. -/
theorem Family.spec :
    F.window.Rect ∧ F.window.scale = F.scale ∧
      ∀ {X a} (p q : (K.sys X).pred a),
        (F.window X).bonus p q = (F.w X).window.bonus p q ∧
        (F.window X).gap p q = (F.w X).window.gap p q ∧
        ((F.window X).sp p ≤ (F.window X).sp q ↔ (F.w X).sp p ≤ (F.w X).sp q) :=
  ⟨F.rect, rfl, fun _ _ => ⟨rfl, rfl, Iff.rfl⟩⟩

end PostWindow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
