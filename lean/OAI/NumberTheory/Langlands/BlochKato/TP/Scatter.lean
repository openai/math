module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeDeck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Scatter old wires through two axes

On clear wires the two routes agree. Otherwise, one route agrees
with arithmetic map; the other escapes (and is clear).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Tower WireSys Arith
open scoped Ac

namespace Scatter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (e : T.Active true)
  (j : Bool) {X Y : B.R.N}

/-- Expose composite embedding. -/
def emb := e.emb.comp (T.axis j)

/-- Correspondence on old and new wires. -/
def link (X : B.R.N) :
    Link (B.R.ofN X).Cut (e.F.bundle X).Cut where
  rel a b := ∃ p : T.unary.pred X, T.D.sub.incl p = a ∧ emb e j p = b
  pairSup := by
    rintro _ _ _ _ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    exact ⟨p ⊔ q, T.D.sub.incl.app_sup .., (emb e j).app_sup ..⟩
  pairInf := by
    rintro _ _ _ _ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    exact ⟨p ⊓ q, T.D.sub.incl.app_inf .., (emb e j).app_inf ..⟩
  rank_eq := by
    rintro _ _ ⟨p,rfl,rfl⟩
    exact (T.D.sub.incl.rk_app p).trans ((emb e j).rk_app p).symm

/-- On a product. -/
def pair (X Y : B.R.N) : Link
    (Sb ((B.R.ofN X).gen ⊗ₒ (B.R.ofN Y).gen))
    (Sb ((e.F.bundle X).gen ⊗ₒ (e.F.bundle Y).gen)) :=
  (link e j (X ⊗ₒ Y)).into ((e.F.seq e.R.genT).mul X Y)

lemma top : (link e j X).rel ⊤ ⊤ := ⟨⊤, T.D.sub.incl.app_top, (emb e j).app_top⟩

lemma bot : (link e j X).rel ⊥ ⊥ := ⟨⊥, T.D.sub.incl.app_bot, (emb e j).app_bot⟩

lemma enter {a} (h : T.D.sub.mem (X := X) a) :
    (link e j X).rel a (e.cut (T.enter j a)) := by
  rw [T.enter_of_mem _ h]
  exact ⟨⟨_,h⟩,rfl,rfl⟩

lemma tensor {a b c d} (h : (link e j X).rel a b) (k : (link e j Y).rel c d) :
    (pair e j X Y).rel (Sb.tensor a c) (Sb.tensor b d) := by
  rcases h with ⟨p,rfl,rfl⟩
  rcases k with ⟨q,rfl,rfl⟩
  exact ⟨T.unary.ten.rect p q, (T.D.sub.incl.app_rect ..).trans (B.R.wires_rect ..),
    ((emb e j).app_rect ..).trans ((e.F.seq e.R.genT).wireSys_rect ..)⟩

lemma pair_top : (pair e j X Y).rel ⊤ ⊤ := by
  simpa only [Sb.top_tensor_top] using
    tensor e j (top (X := X) ..) (top (X := Y) ..)

lemma box {a b c d} (h : (link e j X).rel a b) (k : (link e j Y).rel c d) :
    (pair e j X Y).rel (Sb.boxPlus a c) (Sb.boxPlus b d) := by
  simpa only [Sb.tensor_top, Sb.top_tensor, Sb.boxPlus] using
    (tensor e j h (top (X := Y) ..)).sup (tensor e j (top ..) k)

lemma stay [e.Valid] {a} (h : T.D.sub.mem (X := X) a) :
    (link e true X).rel a (e.m.g.sub a) :=
  ⟨⟨_,h⟩,rfl,e.axis _⟩

variable [B.Valid] [T.Valid]

lemma clear [ActiveAPI] [e.Valid] {a b} (h : (link e false X).rel a b) :
    (e.F.bundle X).Clear b := by
  rcases h with ⟨p,_,rfl⟩
  exact (e.clear_iff _).mpr (T.axis_const (by decide : true ≠ false) p)

lemma mem_clear [LevelSourceAPI] [SecondCountableTopology T.K]
    {a} (h : (B.R.ofN X).Clear a) : T.D.sub.mem (X := X) a :=
  (Level.mem_iff_core (T := T) .full _).mpr
    ((Level.sample_action .full).core_clear (B.R.neutral_ofN _) h)

variable [ProductLawsAPI]


lemma same (p : T.unary.pred X) (h : (B.R.ofN X).Clear p.val) :
    T.axis true p = T.axis false p := by
  let i : Empty ↪ Bool := ⟨Empty.elim, fun {a} ↦ Empty.elim a⟩
  have hall : ∀ j ∉ Set.range i, (T.const j).mem (T.axis true p) := by
    rintro (_ | _) -
    · exact T.axis_const (by decide) p
    · exact T.d_eq_zero.mp ((T.d_axis _ p).trans h)
  obtain ⟨q,hq⟩ := (T.reindex_iff _ _).mpr hall
  let s := (Equiv.swap true false).toEmbedding
  have hs : s true = false := Equiv.swap_apply_left _ _
  have he : i.trans s = i := by ext x; exact Empty.elim x
  rw [← hs, ← T.reindex_axis, ← hq, ← Emb.comp_app, ← T.reindex_trans, he]

lemma change_axis {a b} (hab : (link e true X).rel a b) (ha : (B.R.ofN X).Clear a) :
    (link e false X).rel a b := by
  rcases hab with ⟨p,rfl,rfl⟩
  exact ⟨p,rfl,congrArg e.cut (same p ha).symm⟩

lemma change_pair {a b} (hab : (pair e true X Y).rel a b)
    (ha : (B.R.ofN (X ⊗ₒ Y)).Clear a) : (pair e false X Y).rel a b :=
  change_axis e hab ha

lemma pass [LevelSourceAPI] [SecondCountableTopology T.K] [e.Valid] {a}
    (h : (B.R.ofN X).Clear a) : (link e false X).rel a (e.m.g.sub a) :=
  change_axis e (stay e (mem_clear h)) h

omit [ProductLawsAPI] in
lemma pair_exists [LevelSourceAPI] [SecondCountableTopology T.K]
    {a} (ha : (B.R.ofN (X ⊗ₒ Y)).Clear a) :
    ∃ b, (pair e j X Y).rel a b := by
  obtain ⟨b,hb⟩ := ((e.F.seq e.R.genT).mul X Y).sub.surjective
    (e.cut (T.enter j (X := X ⊗ₒ Y) a))
  refine ⟨b,?_⟩
  unfold pair Link.into
  dsimp only
  rw [hb]
  exact enter e j (mem_clear ha)

end Scatter

end OAI.NumberTheory.Langlands.BlochKato.TP
