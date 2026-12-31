module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Defs

/-!
# Deploying cuts

Our wings evaluate as meets of deployed basic challenges; changing room merely takes
cylinders. Here are rules for cylinders along embeddings.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

open Ctx

variable {R : Arith} {T U V Z : Room R}

lemma cyl_refl (X : T.space.Cut) : cyl (.refl _) X = X :=
  Emb.insertA_refl _ _

lemma cyl_cyl (a : T.Emb U) (b : U.Emb V) (X : T.space.Cut) :
    cyl b (cyl a X) = cyl (a.trans b) X :=
  (Emb.insertA_trans _ a b X).symm

section
variable (a : T.Emb U) (X Y : T.space.Cut)

lemma cyl_mono : Monotone (cyl a) :=
  a.insertA_mono _

@[simp] lemma cyl_top : cyl a ⊤ = ⊤ :=
  a.insertA_top _

@[simp] lemma cyl_bot : cyl a ⊥ = ⊥ :=
  a.insertA_bot _

@[simp] lemma cyl_inf : cyl a (X ⊓ Y) = cyl a X ⊓ cyl a Y :=
  a.insertA_inf _ _ _

@[simp] lemma cyl_sup : cyl a (X ⊔ Y) = cyl a X ⊔ cyl a Y :=
  a.insertA_sup _ _ _

@[simp] lemma cyl_finset_inf {ι : Type*} (s : Finset ι) (X : ι → T.space.Cut) :
    cyl a (s.inf X) = s.inf (fun i => cyl a (X i)) :=
  a.insertA_finset_inf _ s _

end

lemma cyl_inl (X : T.space.Cut) :
    cyl (.inl T U) X = (tRight U.space.gen).sub X :=
  Emb.insertA_inl _ _

lemma cyl_inr (Y : U.space.Cut) :
    cyl (.inr T U) Y = (tLeft T.space.gen).sub Y :=
  Emb.insertA_inr _ _

lemma tensor_cyl (X : T.space.Cut) (Y : U.space.Cut) :
    X.tensor Y = cyl (.inl T U) X ⊓ cyl (.inr T U) Y := by
  rw [cyl_inl, cyl_inr, Sb.tensor_eq_inf]

lemma box_cyl (X : T.space.Cut) (Y : U.space.Cut) :
    X.boxPlus Y = cyl (.inl T U) X ⊔ cyl (.inr T U) Y := by
  rw [cyl_inl, cyl_inr, Sb.boxPlus]

lemma cyl_iso (e : T.Iso U) (X : T.space.Cut) :
    cyl e.emb X = (e.cohGen (fun A => A)).hom.push X :=
  Emb.insertA_iso _ _ _

@[simp] lemma rk_cyl_iso (e : T.Iso U) (X : T.space.Cut) :
    rk (cyl e.emb X) = rk X := by
  rw [cyl_iso, Sb.rk_eq, Sb.rk_eq, Length.sb_push_monic _ (IsoA.hom_monic _)]

@[simp] lemma cyl_symm_cyl (e : T.Iso U) (X : T.space.Cut) :
    cyl e.symm.emb (cyl e.emb X) = X := by
  rw [cyl_cyl]
  change cyl (e.trans e.symm).emb X = X
  rw [Iso.trans_symm]
  exact cyl_refl X

@[simp] lemma cyl_cyl_symm (e : T.Iso U) (Y : U.space.Cut) :
    cyl e.emb (cyl e.symm.emb Y) = Y :=
  cyl_symm_cyl e.symm Y

lemma rational_cyl (a : T.Emb U) {X : T.space.Cut}
    (h : T.space.Rational X) : U.space.Rational (cyl a X) := by
  induction a using Emb.inrInduction with
  | iso e =>
    obtain ⟨f,hf⟩ := e.cohGen_integral (fun A => A)
    rw [cyl_iso, ← hf]; exact h.push _ f
  | inr T U =>
    rw [cyl_inr, ← Sb.top_tensor]
    exact T.space.rational_top.tensor h
  | trans a b ha hb =>
    rw [← cyl_cyl]; exact hb (ha h)

open scoped RankMetric in
lemma tendsto_cyl (a : T.Emb U) {ι : Type*} {l : Filter ι}
    {X : T.space.Cut} {f : ι → T.space.Cut} (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun i => cyl a (f i)) l (𝓝 (cyl a X)) := by
  induction a using Emb.inrInduction with
  | iso e =>
    rw [tendsto_iff_dist_tendsto_zero] at h ⊢
    simpa only [dist_eq_rdist, rdist_eq, ← cyl_sup, ← cyl_inf, rk_cyl_iso] using h
  | inr T U => simpa only [cyl_inr] using Sb.tendsto_tLeft h
  | trans a b ha hb => simpa only [← cyl_cyl] using hb (ha h)

/-! Join reductions. -/

lemma inl_join (a : T.Emb V) (b : U.Emb V) (d : a.Disjoint b) :
    (Emb.inl T U).trans (a.join b d) = a := rfl

lemma inr_join (a : T.Emb V) (b : U.Emb V) (d : a.Disjoint b) :
    (Emb.inr T U).trans (a.join b d) = b := rfl

lemma join_trans (a : T.Emb V) (b : U.Emb V) (d : a.Disjoint b) (c : V.Emb Z) :
    (a.join b d).trans c = (a.trans c).join (b.trans c) (d.trans c) := by
  apply Emb.ext
  rintro (i|i) <;> rfl

lemma join_refl :
    (Emb.inl T U).join (.inr ..) (Emb.disjoint_inl_inr _ _) = .refl _ := by
  apply Emb.ext
  rintro (i|i) <;> rfl

/-- Pull out any deployed factors as the last block. -/
lemma last_iso (a : T.Emb U) :
    ∃ W : Room R, ∃ e : U.Iso (W.pair T), a.trans e.emb = .inr .. := by
  let s := a.split
  refine ⟨_, s.iso.symm.trans (.braid ..), ?_⟩
  apply Emb.ext
  intro i
  rw [Emb.trans_apply, Iso.emb_apply, Iso.trans_apply, ← s.spec i, Iso.symm_apply_apply]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
