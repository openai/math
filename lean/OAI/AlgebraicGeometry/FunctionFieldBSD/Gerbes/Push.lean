module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.IsPush
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ResFaces
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Operations

/-!
# Push of TB

* Universal characterization: `IsPush` via underlying restriction-of-scalars,
  giving `.hom_iff`, `.lift`, uniqueness, etc.
* `IsPush.pull`, `.reg_iff`, `.charge_iff`.
* `A.push f b` explicit push for f finite with R0 basis b. Satisfies `A.isPush`.

Results about arbitrary models with IsPush do not require a chosen basis.
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Matrix

namespace TB

variable {X Y Z : Scheme.{0}}
  {i j k l D : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [Fintype D]
  {f : X ⟶ Y} {A : X.TB i} {B : Y.TB j} {F : Matrix i j X.R0}
  {b : D → X.R0}

/-- Push using an R0-basis. Unspecified in general. -/
def push (A : X.TB i) (f : X ⟶ Y) [DecidableEq D] (b : D → X.R0) : Y.TB (D × i) :=
  have : Nonempty (Y.TB (D × i)) := ⟨1⟩
  Classical.epsilon fun B ↦ B.IsPush f A (pushMat i b)

lemma isPush_id (A : X.TB i) : A.IsPush (𝟙 X) A 1 :=
  ⟨by rw [pull_id]; exact A.hom_id,
   by rw [r0_id]; exact isEquiv_one⟩

namespace IsPush

lemma res (h : B.IsPush f A F) : F.IsRes f.r0 := h.bijective

lemma surjective (h : B.IsPush f A F) : Function.Surjective F.mulVec := h.res.surjective

lemma card_eq [Nonempty Y] (h : B.IsPush f A F) (hb : f.r0.Based b) :
    Fintype.card j = Fintype.card D * Fintype.card i :=
  h.res.card_eq hb

lemma comp (h : B.IsPush f A F) {C : Z.TB k} {g : Y ⟶ Z} {G}
    (h' : C.IsPush g B G) : C.IsPush (f ≫ g) A (F * G.map f.r0) :=
  ⟨by rw [pull_comp]; exact h.hom.mul (h'.hom.pull f),
   by rw [f.r0_comp]; exact h.res.comp h'.res⟩

lemma pre (h : B.IsPush f A F) {C : Y.TB k} {G} (hg : C.Iso B G) :
    C.IsPush f A (F * G.map f.r0) :=
  ⟨h.hom.mul (hg.hom.pull f),h.res.pre hg.equiv⟩

lemma post (h : B.IsPush f A F) {C : X.TB k} {G} (hg : A.Iso C G) :
    B.IsPush f C (G * F) :=
  ⟨hg.hom.mul h.hom,h.res.post hg.equiv⟩

lemma tw (h : B.IsPush f A F) (L : Y.TL) :
    (B.tw L).IsPush f (A.tw (f.tlMap L)) F :=
  ⟨by rw [pull_tw]; exact h.hom.tw _, h.bijective⟩

lemma twist (h : B.IsPush f A F) (L : Y.Line) :
    (B.twist L).IsPush f (A.twist (f.lineMap L)) F :=
  ⟨by rw [pull_twist]; exact h.hom.twist _, h.bijective⟩

variable [IsFinite f]

lemma pull [EtIntegralBC.{0}] (h : B.IsPush f A F) {X' Y' : Scheme.{0}}
    {p : Y' ⟶ Y} {q : X' ⟶ X} {g : X' ⟶ Y'} (sq : IsPullback q g f p) :
    (B.pull p).IsPush g (A.pull q) (F.map q.r0) :=
  ⟨by rw [← pull_comp,← sq.w,pull_comp]; exact h.hom.pull q, h.res.pull sq⟩

variable [EtIntegralBC.{1}]

lemma unique (h : B.IsPush f A F) {B' : Y.TB j} (h' : B'.IsPush f A F) : B = B' :=
  TB.ext (h.res.v1.cancel (h.hom.eq.trans h'.hom.eq.symm))

lemma reg_iff (h : B.IsPush f A F) {v} :
    B.Reg v ↔ A.Reg (F *ᵥ (f.r0 ∘ v)) := by
  refine ⟨fun hv ↦ h.hom.mulVec (hv.pull f),fun k ↦ h.res.v1.1 ?_⟩
  dsimp only
  rw [rmap_mulVec,mulVec_mulVec,vmap_sq f.r1_v1,vmap_sq f.r1_v0,
    ← rmap_mulVec, k.eq,rmap_mulVec,mulVec_mulVec,← h.hom.eq]
  rfl

lemma charge_iff (h : B.IsPush f A F) {g : Y.Gerb} :
    B.Charge g ↔ A.Charge (f.gerbMap g) := by
  refine ⟨fun hb ↦ h.hom.charge_of_surjective h.surjective (hb.pull f), fun ha ↦ ?_⟩
  apply h.res.e12_v1.cancel
  rw [rmap_smul,Matrix.map_mul,rmap_sq f.r2_e02,rmap_sq f.r2_e12,rmap_sq f.r2_e01,
    ← rmap_sq X.e02_v1, ← mat_pull, ← f.mat_gerbMap,
    h.hom.map_eq, h.hom.paste_eq, ha.eq]

lemma neutral_iff (h : B.IsPush f A F) :
    B.Neutral ↔ A.Neutral := by rw [Neutral,Neutral,h.charge_iff,map_one]

variable {C : Y.TB k}

lemma hom_iff (h : B.IsPush f A F) {G} :
    C.Hom B G ↔ (C.pull f).Hom A (F * G.map f.r0) := by
  refine ⟨fun hg ↦ h.hom.mul (hg.pull f), fun hg ↦ h.res.v1.cancel ?_⟩
  rw [Matrix.map_mul,Matrix.map_mul,rmap_sq f.r1_v1,rmap_sq f.r1_v0,
      ← Matrix.mul_assoc,← Matrix.map_mul,← mat_pull,hg.eq,
      Matrix.map_mul, ← Matrix.mul_assoc, ← h.hom.eq, Matrix.mul_assoc]
  rfl

lemma lift (h : B.IsPush f A F) {G} (hg : (C.pull f).Hom A G) :
    ∃ H, C.Hom B H ∧ F * H.map f.r0 = G :=
  let ⟨H,e⟩ := h.res.factor G
  ⟨H,h.hom_iff.mpr (e.symm ▸ hg),e⟩

lemma iso_iff (h : B.IsPush f A F) {G} :
    C.Iso B G ↔ C.IsPush f A (F * G.map f.r0) :=
  ⟨h.pre,fun e ↦ ⟨h.hom_iff.mpr e.hom,(h.res.pre_iff G).mp e.res⟩⟩

lemma compare (h : B.IsPush f A F) {G} (h' : C.IsPush f A G) :
    ∃ H, B.Iso C H ∧ G * H.map f.r0 = F :=
  let ⟨H,e⟩ := h'.res.factor F
  ⟨H,h'.iso_iff.mpr (e.symm ▸ h),e⟩

lemma isomorphic (h : B.IsPush f A F) {G} (h' : C.IsPush f A G) :
    B.Isomorphic C :=
  let ⟨_,k,_⟩ := h.compare h'; k.isomorphic

lemma isomorphic_of_isomorphic (h : B.IsPush f A F) {A' : X.TB l} {G}
    (h' : C.IsPush f A' G) (k : A.Isomorphic A') :
    B.Isomorphic C :=
  let ⟨_,e⟩ := k
  (h.post e).isomorphic h'

end IsPush

variable [IsFinite f] [EtIntegralBC.{0}] [EtIntegralBC.{1}]

lemma exists_isPush_res (A : X.TB i) (h : F.IsRes f.r0) :
    ∃ B : Y.TB j, B.IsPush f A F :=
  let ⟨H,e⟩ := h.v1.factor (A.mat * F.map X.v0)
  ⟨⟨H,(h.v1.pre_iff H).mp (e.symm ▸ h.v0.post A.equiv)⟩,e,h⟩

variable [DecidableEq D]

lemma isPush (A : X.TB i) (hb : f.r0.Based b) :
    (A.push f b).IsPush f A (pushMat i b) :=
  Classical.epsilon_spec (A.exists_isPush_res (isRes_pushMat i hb))

lemma reg_push (hb : f.r0.Based b) {v} :
    (A.push f b).Reg v ↔ A.Reg (fun a ↦ ∑ d, b d * f.r0 (v (d,a))) := by
  rw [(A.isPush hb).reg_iff,pushMat_mulVec]; rfl

lemma charge_push (hb : f.r0.Based b) {g} :
    (A.push f b).Charge g ↔ A.Charge (f.gerbMap g) :=
  (A.isPush hb).charge_iff

lemma Neutral.push (h : A.Neutral) (hb : f.r0.Based b) : (A.push f b).Neutral :=
  (A.isPush hb).neutral_iff.mpr h

lemma tw_push (A : X.TB i) (hb : f.r0.Based b) (L : Y.TL) :
    (A.push f b).tw L = (A.tw (f.tlMap L)).push f b :=
  ((A.isPush hb).tw L).unique (isPush _ hb)

lemma twist_push (A : X.TB i) (hb : f.r0.Based b) (L : Y.Line) :
    (A.push f b).twist L = (A.twist (f.lineMap L)).push f b :=
  ((A.isPush hb).twist L).unique (isPush _ hb)

lemma pull_push (A : X.TB i) (hb : f.r0.Based b)
    {X' Y' : Scheme.{0}} {p : Y' ⟶ Y} {q : X' ⟶ X} {g : X' ⟶ Y'}
    (sq : IsPullback q g f p) :
    (A.push f b).pull p = (A.pull q).push g (q.r0 ∘ b) := by
  have := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  have h := (A.isPush hb).pull sq
  rw [rmap_pushMat] at h
  exact h.unique (isPush _ (hb.pull sq))

lemma exists_isPush [Flat f] (A : X.TB i) {n : ℕ} (hr : ∀ y, f.finrank y = n) :
    ∃ (B : Y.TB (Fin n × i)), ∃ F, B.IsPush f A F :=
  let ⟨_,hb⟩ := f.exists_based_r0 hr
  ⟨_,_,A.isPush hb⟩

end TB
end AlgebraicGeometry.Scheme
