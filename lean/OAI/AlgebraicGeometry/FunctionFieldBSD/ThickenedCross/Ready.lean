module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Parameters
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GraphPP
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.ScalarAdequate
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Detect

/-!
# Preparing uniform estimates

Once thickness, graph twist and regularity bound are chosen, fix sufficiently
wide margins and corner width. Here we record the suite of estimates that
hold for all ensuing slots.
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry BFlag Surf Panel

variable {k : Type} [Field k] [IsAlgClosed k] {d q : ℕ}

namespace Panel.HasSplit

open Jet

variable [ExpansionLaw] {ι : Type} [Fintype ι] [DecidableEq ι]
  {P : Panel k d} {n r : ℕ} {E : (P.D n).TB ι} {C : ℤ}

lemma thin (h : P.HasSplit C E) (hr : r ≤ n) :
    P.HasSplit C (P.thin hr E) := by
  obtain ⟨s⟩ := h
  refine ⟨s.cutSplit hr (fun _ hz => P.mer_cut hr hz) (fun z hz => ?_)⟩
  rw [Panel.thin, ← Scheme.TB.pull_dual]
  exact P.mer_cut hr hz

lemma detect (h : P.HasSplit C E)
    {K : ℤ} (s : ScalarBounds (P.merLine n 1) K)
    {m : ι → ℤ} {b w : ℕ} (hm : Margins b m)
    (hw : 2 * (b + 1 + (K + C)) ≤ w) :
    P.WDetect m w E := by
  obtain ⟨t⟩ := h
  refine P.detect_of_separated ?_ (fun _ => t.separated (P.dualPair _) s) (fun i => (hm i).2) hw
  intro r z hz
  let p : Jet k (Mark d) n := axis .Y ^ (2*r)
  have h : IsUnit (prodAxis ^ r : Jet k (Mark d) n) := prodAxis_isUnit.pow r
  obtain ⟨a,ha⟩ := h.exists_right_inv
  refine ⟨a • (p • z), ?_, by rw [smul_smul, ha, one_smul]⟩
  rw [← P.prodAxis_pow_smul_mer_iff r, smul_smul, ha, one_smul]
  exact (P.axis_pow_smul_mer_iff .Y _).mpr hz

end Panel.HasSplit

namespace Board

structure Ready (B : Board k d q) (n T : ℕ) (c : ℤ) (b w : ℕ) where
  adequate : B.Adequate
  K : ℤ
  C : ℤ
  enough : Enough n B.Q.pos K C b w
  scalar (r : ℕ) (hr : r ≤ n) : ScalarBounds (B.merLine r 1) K
  split {ι : Type} [Fintype ι] [DecidableEq ι] {E : (B.D n).TB ι} :
    B.Bounded c E → B.HasSplit C E ∧ B.HasSplit C (B.more T E)

namespace Ready

variable [ExpansionLaw] {B : Board k d q}

lemma exists_ready [PrincipalLaw] (a : B.Adequate) (n T : ℕ) (c : ℤ) :
    ∃ b w : ℕ, 0 < b ∧ 0 < w ∧ Nonempty (B.Ready n T c b w) := by
  obtain ⟨K,hK⟩ := a.scalarSystem.bounds_le n
  obtain ⟨C,_,hC⟩ := a.split n T c
  obtain ⟨b,w,hb,hw,en⟩ := Enough.exists_pos n B.Q.pos K C
  exact ⟨b,w,hb,hw, ⟨a,K,C,en,hK,hC⟩⟩

variable {n T b w : ℕ} {c : ℤ} (R : B.Ready n T c b w)
  {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {E : (B.D n).TB ι} {m : ι → ℤ}

include R

lemma detect (hm : Margins b m) (e : B.Bounded c E) :
    B.WDetect m w E ∧ B.WDetect m w (B.more T E) :=
  ⟨(R.split e).1.detect (R.scalar _ le_rfl) hm R.enough.detect,
   (R.split e).2.detect (R.scalar _ le_rfl) hm R.enough.detect⟩

lemma thin_detect (hm : Margins b m) (e : B.Bounded c E) (hr : r ≤ n) :
    B.WDetect m w (B.thin hr E) :=
  ((R.split e).1.thin hr).detect (R.scalar _ hr) hm R.enough.detect

variable [PrincipalLaw]

lemma thin_injective (hm : Margins b m) (e : B.Bounded c E) (hr : r ≤ n) :
    Function.Injective (B.secTip m w (B.thin hr E)) :=
  B.injective_secTip (B.neutral_thin hr e.neutral)
    ((R.enough.fits hm).thin hr) (R.thin_detect hm e hr)

lemma thin_defect (hm : Margins b m) (e : B.Bounded c E) (hr : r ≤ n) :
    Module.finrank k
      ((ι → Band k (Mark d) r w) ⧸ (B.horSide m w (B.thin hr E) ⊔ vertSide m w)) =
      (B.thin hr E).sheaf.h (B.baseD r) 1 := by
  apply B.slot_defect (B.neutral_thin hr e.neutral) ((R.enough.fits hm).thin hr)
  obtain ⟨s⟩ := (R.split e).1.thin hr
  exact (s.interpolates (B.dualPair _) (R.scalar _ hr)).at_margins
    (fun i => R.enough.interp.trans (hm i).1)

lemma map_hor (hm : Margins b m) (e : B.Bounded c E) (hr : r ≤ n) :
    (B.horSide m w E).map (cutVec hr) = B.horSide m w (B.thin hr E) := by
  obtain ⟨s⟩ := (R.split e).1
  exact B.map_horSide_cutVec e.neutral
    (s.interpolates (B.dualPair _) (R.scalar _ le_rfl))
    (fun i => R.enough.interp.trans (hm i).1) hr

lemma range_thin (hm : Margins b m) (e : B.Bounded c E) (hr : r ≤ n) :
    (B.secTip m w (B.thin hr E)).range =
      (B.horSide m w E).map (cutVec hr) ⊓ (vertSide m w).map (cutVec hr) := by
  rw [R.map_hor hm e, map_vertSide_cutVec]
  exact B.range_secTip (B.neutral_thin hr e.neutral) ((R.enough.fits hm).thin hr)

lemma defect {J : Type} [Fintype J] [DecidableEq J] (G : Warp J q)
    {F : J → (B.D n).TB ι}
    (hm : Margins b m) (e : ∀ j, B.Bounded c (F j))
    (hb : G.threshold R.K R.C ≤ b) (hw : G.weight ≤ 2*q) :
    G.defect (fun j => B.slot T m w (F j)) =
      B.nh (B.graphBundle G (fun j => B.more T (F j))) 1 :=
  B.graph_defect G (fun j => (e j).neutral) (fun j => (R.split (e j)).2)
    (R.scalar _ le_rfl) hm hb (R.enough.fits_merge hm G hw)

end Ready
end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
