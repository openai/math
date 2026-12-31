module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Load
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Pipe.Action

/-!
# Matrix action

Allow any internal additive map of ambient polynomial groups that
computes the matrix on the layout. In particular multiplication on
polynomials may represent a matrix without truncation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Slate

variable (R S : Slate g μ) (F : GField) (V W : (frame g).Width)

abbrev Film (μ : Type) := Pipe (Poly μ) (Poly μ)

variable {F}

def Plays (A : Mat F S.m R.m) (p : Film μ) : Prop :=
  ∀ᶠ n in U.f, ∀ v, p.hom n (R.pack n v) =
    S.pack n (((A n).map (hue F)).mulVec v)

structure Runs (A : Mat F S.m R.m) (p : Film μ) : Prop where
  bd : Bound A (W.w - V.w)
  play : R.Plays S A p

def playMat (A : Mat F S.m R.m) : Film μ where
  hom n := (S.pack n).comp
    ((AddMonoidHom.mk' ((A n).map (hue F)).mulVec (Matrix.mulVec_add _)).comp
      (R.sample n))

lemma plays (A : Mat F S.m R.m) : R.Plays S A (R.playMat S A) :=
  .of_forall fun _ _ => congrArg (fun v => S.pack _ (((A _).map _).mulVec v))
    (R.sample_pack ..)

variable {R S V W} {A : Mat F S.m R.m} {p : Film μ}

lemma Plays.sheet (h : R.Plays S A p) :
    ∀ᶠ n in U.f, ∀ x, p.hom n (R.loadSheet F n x) =
      S.loadSheet F n (matrix A n x) := by
  filter_upwards [h] with n hn x
  exact (hn _).trans (congrArg (S.pack n)
    (funext fun _ => ((hue F).map_mulVec ..).symm))

lemma Plays.field (h : R.Plays S A p) :
    ∀ᶠ n in U.f, ∀ x, p.hom n (R.pack n (F.emb ∘ x)) =
      S.pack n (F.emb ∘ (((A n).map (algebraMap (𝓞 F) F)).mulVec x)) := by
  filter_upwards [h] with n hn x
  exact (hn _).trans (congrArg (S.pack n)
    (funext fun _ => (F.emb.map_mulVec ..).symm))

lemma Plays.lands (h : R.Plays S A p) :
    ∀ᶠ n in U.f, ∀ f, overAt F f → R.FitsHere n f →
      overAt F (p.hom n f) ∧ S.FitsHere n (p.hom n f) := by
  filter_upwards [h.field] with n hn f ho hf
  obtain ⟨x,rfl⟩ := R.over_lift ho hf
  rw [hn]
  exact ⟨S.over_pack (fun _ => LField.emb_mem_subfield _), S.fits_pack ..⟩

lemma sky_diff (w v : ℝ) : sky (w - v) + sky v = sky w := by
  rw [sky, sky, ← add_smul, sub_add_cancel]
  rfl

lemma Runs.cap (h : R.Runs S V W A p) {δ ε : ℝ} (hε : 0 < ε) (hd : ε+ε < δ) :
    ∀ᶠ n in U.f, ∀ f, R.FitsHere n f → boundAt n (sky V.w) ε f →
      boundAt n (sky W.w) δ (p.hom n f) := by
  obtain ⟨b,hb⟩ := h.bd
  obtain ⟨c,hc⟩ := Gauge.axes R.m
  filter_upwards [h.play, hb, hc, gauge_high b (lt_add_of_pos_right _ hε),
      gauge_high c (sub_pos.mpr hd)] with n hn he ha hb' hc' f hf hcap
  rw [← R.pack_sample hf, hn]
  refine S.bound_pack fun x j => cap_sum_le _ _ (fun k _ => ?_) hd.le ?_
  · rw [map_mul, ← sky_diff W.w V.w, ← cap_mul]
    exact mul_le_mul (cap_hue hε.le ((he j k).trans hb') _) (hcap x _) (x.abv.nonneg _)
      (cap_pos ..).le
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact ha.trans hc'

lemma Runs.sends (h : R.Runs S V W A p) :
    p.im (R.pad F V) ≤ S.pad F W := by
  refine p.sends_iff.mpr ?_
  intro x
  induction x using Germ.inductionOn with
  | _ x =>
    rw [mem_book,p.act_coe,mem_book,mem_over,mem_over,mem_bound omega_free,
      mem_bound omega_free,R.mem_rect_iff,S.mem_rect_iff]
    rintro ⟨ho,hb,hf⟩
    have e : ∀ᶠ n in U.f, overAt F (p.hom n (x n)) ∧ S.FitsHere n (p.hom n (x n)) := by
      filter_upwards [h.play.lands, ho, hf] with n hn h₁ h₂ using hn _ h₁ h₂
    refine ⟨(eventually_and.mp e).1, fun δ hδ => ?_,(eventually_and.mp e).2⟩
    have hε : 0 < δ/3 := by positivity
    filter_upwards [h.cap hε (show _ < δ by linarith), hf, hb _ hε]
      with n hn h₁ h₂ using hn _ h₁ h₂

end Slate

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
