module

public import OAI.ArithmeticGeometry.Langlands.LAND.Batch
public import OAI.ArithmeticGeometry.Langlands.LAND.Double
public import OAI.ArithmeticGeometry.Langlands.LAND.Quiz
public import OAI.ArithmeticGeometry.Langlands.LAND.Dyad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Eligible

/-! # Redeeming a coupon -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor
open scoped RealInnerProductSpace
namespace Drum

open NumberTheory.Langlands

variable {E I S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [DecidableEq I]
    {r : Ruler E} {y : I → E} {H δ ε : ℝ}


private lemma issue_via
    {F D : Type} [Field F] [NumberField F] [Fintype D] [Nonempty D]
    {u : RawX F S} {pool : Set S} {p : Parcel} {s : ℝ} {d : Format S D}
    (hd : ↑d.support ⊆ pool)
    (h : ∀ {B : Type} (a : Assay F B) {m} (l : Layout S m) (b : B),
      (∃ e, FitTape d (l.book b) e) → Bankable u p s a l b) :
    CanIssue u pool p s := by
  let n : ℕ+ := ⟨_,Fintype.card_pos (α := D)⟩
  let e : D ≃ Fin n.val := Fintype.equivFin _
  let x := d.pull e.symm.toEmbedding
  refine ⟨n,x,fun v hv ↦ hd ?_, fun {_} a {_} l b _ eq ↦ h a l b ?_⟩
  · obtain ⟨i,j,ne⟩ := Format.mem_support.mp hv
    exact Format.mem_support.mpr ⟨_,_,ne⟩
  · let Fit (d' : Σ k : ℕ+, Format S (Fin k.val)) := ∃ f, FitTape d d'.2 f
    change Fit ⟨_,l.book b⟩
    rw [eq]
    refine ⟨e,fun v i j ↦ ?_⟩
    change d.eqAt v (e.symm (e i)) (e.symm (e j)) ↔ _
    simp

variable [Coupon.VoucherAPI] [RepDescent.{0}] [BT.AptAPI.{0}]
    [Fork.Kit] [Charts.Volume.SharpAPI.{0}] (conv : LMS.ConvolutionAPI.{0})
include conv

lemma batch_issue (Gsize : ℕ) (t : Tight H δ ε) (small : δ ≤ 1) :
    ∀ᶠ M in atTop,
    ∀ {F D C : Type} [Field F] [NumberField F] [Fintype D] [Fintype C] [Nonempty D]
      {n : ℕ} (G : Finset (MatIso (Word n I) (Word n I))), G.card ≤ Gsize →
    ∀ {u : RawX F S} {d : Format S D} {A : Tri F (Word n (I ⊕ I)) D C} {p s},
    Batch r (Double.color y) p H δ M s u d A →
    ∀ {k pool}, u.Law .trivial → u.Reserve pool k → u.HasPG →
      ↑d.support ⊆ pool → k ≤ s/√M →
      ∀ {big}, pool ⊆ big → CanIssue u big (parcel r y ε G M) s := by
  have pos : 0 < toll δ := by unfold toll; have := t.dpos; positivity
  filter_upwards [Coupon.VoucherAPI.supply (Gsize + Fintype.card (Equiv.Perm (I ⊕ I)))
    pos (by unfold toll; linarith) pos] with M v F D C _ _ _ _ _ n G hG u d A p s batch k pool
      law res pg hd hk big sub
  apply issue_via (hd.trans sub)
  intro B a m l b fit
  let Gates := G.image Double.lift ∪ Finset.univ.image (move n)
  have card : Gates.card ≤ Gsize + Fintype.card (Equiv.Perm (I ⊕ I)) :=
    (Finset.card_union_le ..).trans (add_le_add (Finset.card_image_le.trans hG)
      Finset.card_image_le)

  obtain ⟨Z,x,hz,hx,rwrd⟩ := v batch.fits card law res pg hd hk a a.fabric m l b () fit
  refine ⟨Z,x,hz,hx,fun sheet sym bulk touch R T e pure lift ↦ ?_⟩
  have hs := batch.fits.scale
  obtain ⟨w,pad,hits⟩ := rwrd sheet sym bulk touch R T e lift _ _ gentle
    (dyad conv R T e pure lift hs)
  obtain ⟨point,cert,hl,hu⟩ := Double.certify (G := G)
    (batch.proto hits (fun σ ↦ Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))) Finset.subset_union_left)
    batch.nn hs t
  exact ⟨_,a.dim_bath b,cert.won hs hl hu⟩

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
