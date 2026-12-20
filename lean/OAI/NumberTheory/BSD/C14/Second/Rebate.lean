module

public import OAI.NumberTheory.BSD.C14.Second.Grid
public import OAI.NumberTheory.BSD.C14.Second.Window
import OAI.NumberTheory.BSD.Central.Point.Basic
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
namespace OAI.NumberTheory.BSD.C14.Second

variable {A : AC} [A.Tensor] (P : A.Point) {S T : A.Bundle}

@[expose] public section

/-- Local preimage of the specialized test. -/
def preimage (f : T ⟶ᵦ S) (Z : T.DCut) : (P.obj S).DCut :=
  (P.map f).dcomap (P.dspec T Z)

lemma le_preimage (f : T ⟶ᵦ S) (Z : T.DCut) :
    P.dspec S (f.fiber.dcomap Z) ≤ preimage P f Z :=
  Hom.dmap_le_iff_le_dcomap.mp (P.drespect _ (Hom.dmap_le_iff_le_dcomap.mpr le_rfl))

/-- Pointwise consequence of the rebate theorem used here. -/
structure Rebate (duration : ℝ) : Prop where
  pos : 0 < duration
  rule {S T : A.Bundle} (f : T ⟶ᵦ S) {X : S.DCut} (hx : S.DGood X)
      {Z : T.DCut} (hz : T.DGood Z) :
    S.DGood (X ⊓ f.fiber.dcomap Z) ∧ T.DGood (Z ⊔ f.fiber.dmap X) ∧
    S.fee (X ⊓ f.fiber.dcomap Z) + T.fee (Z ⊔ f.fiber.dmap X) +
      duration * (len (P.dspec S X ⊓ preimage P f Z) - len (X ⊓ f.fiber.dcomap Z)) ≤
    S.fee X + T.fee Z

/-- Price floor for rational cuts. -/
def Floor (S : A.Bundle) (b : ℝ) : Prop :=
  ∀ X : S.DCut, S.DGood X → b * len X ≤ S.fee X

end

variable {P} {d b : ℝ}

/-- Two rebates control the triple intersection. -/
public theorem Rebate.triple (r : Rebate P d) (f : T ⟶ᵦ S)
    {X Y : S.DCut} {Z : T.DCut} (hx : S.DGood X) (hy : S.DGood Y) (hz : T.DClear Z)
    (hb : 0 ≤ b) (h : Floor S b) :
    (d - b) * (len (P.dspec S X ⊓ P.dspec S Y) - len (X ⊓ Y ⊓ f.fiber.dcomap Z)) ≤
      (S.fee X - b * len X) + (S.fee Y - b * len Y) +
      d * gap (P.dspec S X ⊓ P.dspec S Y) (preimage P f Z) := by
  obtain ⟨hi, hs, step⟩ := r.rule S.id hx hy
  simp only [preimage, AC.Bundle.id_fiber, P.map_id, Hom.id_dcomap,
    Hom.id_dmap, sup_comm Y X] at hi hs step
  obtain ⟨hk, hz', step'⟩ := r.rule f hi hz.dgood
  have e : P.dspec S (X ⊓ Y) ≤ P.dspec S X ⊓ P.dspec S Y :=
    P.sup_spec_le S _ _
  have cost := gap_mono_left e (preimage P f Z)
  rw [gap_eq] at cost
  cash only [step, step', hz.fee_eq_zero, hz.neutral.fee_nonneg hz',
    h _ hs, h _ hk, len_val X Y, cost, len_mono e, P.len_dspec S (X ⊓ Y), r.pos, hb]

/-- Uniform bound on the length of the preimage of a fixed test. -/
public theorem preimage_small (f : T ⟶ᵦ S) (hs : S.DGood ⊤)
    {Z : T.DCut} (hz : T.DGood Z) {target : ℝ}
    (above : len (f.fiber.dcomap Z) < target) :
    ∃ bound, ∀ (d : ℝ), bound ≤ d → ∀ P : A.Point, Rebate P d →
      len (preimage P f Z) ≤ target := by
  refine ⟨(S.fee ⊤ + T.fee Z - S.fee (f.fiber.dcomap Z) -
    T.fee (Z ⊔ f.fiber.dmap ⊤)) / (target - len (f.fiber.dcomap Z)), ?_⟩
  intro d hd P h
  rw [div_le_iff₀ (sub_pos.mpr above)] at hd
  have step := (h.rule f hs hz).2.2
  have top : P.dspec S ⊤ = ⊤ := congrArg OrderDual.toDual (P.spec_bot S)
  rw [top_inf_eq, top, top_inf_eq] at step
  cash only [hd, step, h.pos]

end OAI.NumberTheory.BSD.C14.Second

namespace OAI.NumberTheory.BSD.C14.Second

variable {A : AC} [A.Tensor]

@[expose] public section

structure Desk (P : A.Point) (d : ℝ) extends Layout P where
  rebate : Rebate P d
  cylClear {N X : A.Bundle} {B : N.DCut} :
    N.DClear B → X.Neutral → (N ⊗ᵦ X).DClear (B ⊗ᵈ ⊤)
  cylFee (Y : A.Bundle) {X : A.Bundle} {T : X.DCut} (h : X.DGood T) :
    (Y ⊗ᵦ X).DGood (⊤ ⊗ᵈ T) ∧
    (Y ⊗ᵦ X).fee (⊤ ⊗ᵈ T) = Y.mass * len T + Y.rank * X.fee T
  /-- Extend test by tensoring f with identity. -/
  extend {N Y : A.Bundle} (X : A.Bundle) (f : N ⟶ᵦ Y) (B : N.DCut) :
    ∃ g : (N ⊗ᵦ X) ⟶ᵦ (Y ⊗ᵦ X),
      g.fiber.dcomap (B ⊗ᵈ ⊤) = f.fiber.dcomap B ⊗ᵈ ⊤ ∧
      left Y X (preimage P f B) ≤ preimage P g (B ⊗ᵈ ⊤)
  /-- Extend local crossing by tensoring with identity. -/
  cross {Y Y' : A.Bundle} (X : A.Bundle) (f : P.obj Y ⟶ₒ P.obj Y')
      (hf : Function.Surjective f) :
    ∃ g : P.obj (Y ⊗ᵦ X) ⟶ₒ P.obj (Y' ⊗ᵦ X),
      Function.Surjective g ∧
      ∀ a t, g.dmap (P.dbox Y' X a t) ≤ P.dbox Y X (f.dmap a) t

def Share (Y X : A.Bundle) (Δ : (Y ⊗ᵦ X).DCut) (J : Y.DCut) (T : X.DCut) : Prop :=
  0.000999 * Y.rank * len T ≤ len (Δ ⊓ (⊤ ⊗ᵈ T) ⊓ (J ⊗ᵈ ⊤))

/-- Conditions on the comparison cut. -/
structure Qualified (P : A.Point) (d : ℝ) (X : A.Bundle) (H : Space P X) (T : X.DCut) : Prop where
  size : 1e-41 * X.rank ≤ len T
  good : X.DGood T
  fee : X.fee T ≤ 1e-27 * d * len T
  gap_small : gap (P.dspec X T) H ≤ 1e-27 * len T

/-- Inputs for a share. Here N is the tape, B the common test, Y the slot, f the
slot-to-tape map (in dual orientation), X horizontal, Δ the matched cone, H
the horizontal packet in the admissibility test at p. -/
structure Ready (P : A.Point) (d : ℝ) {N Y : A.Bundle}
    (f : N ⟶ᵦ Y) (B : N.DCut) (X : A.Bundle)
    (Δ : (Y ⊗ᵦ X).DCut) (H : Space P X) : Prop where
  clear : N.DClear B
  horizontal : X.Neutral
  good : (Y ⊗ᵦ X).DGood Δ
  fee : (Y ⊗ᵦ X).fee Δ ≤ floorRate * d * len Δ + d * 1e-90 * (Y ⊗ᵦ X).rank
  mass : Y.mass ≤ floorRate * d * Y.rank + d * 1e-90 * Y.rank
  floor : Floor (Y ⊗ᵦ X) (floorRate * d)
  corner : ∃ y : Space P Y, 0.0009999 * Y.rank ≤ len y ∧
    P.dbox Y X y H ≤ P.dspec (Y ⊗ᵦ X) Δ
  receive :
    P.dspec (Y ⊗ᵦ X) Δ ⊓ P.dbox Y X ⊤ H ≤ P.dbox Y X (preimage P f B) ⊤

end

variable {P : A.Point} {d : ℝ} {N Y X : A.Bundle}
  {f : N ⟶ᵦ Y} {B : N.DCut} {Δ : (Y ⊗ᵦ X).DCut} {H : Space P X} {T : X.DCut}

lemma leakage {L : Type*} [RankLat L] {m u h k : L}
    (recv : m ⊓ h ≤ k) : gap (m ⊓ u) k ≤ gap u h :=
  (gap_anti_right _ recv).trans (gap_inf_left_le ..)

lemma corner_rank {L : Type*} [RankLat L] {m u h y : L}
    (corner : y ⊓ h ≤ m) : len (y ⊓ u) ≤ len (m ⊓ u) + gap u h := by
  have smaller : y ⊓ u ⊓ h ≤ m ⊓ u := by
    rw [inf_right_comm]
    exact inf_le_inf corner le_rfl
  have := gap_mono_left (inf_le_right : y ⊓ u ≤ u) h
  rw [gap_eq] at this
  cash only [this, len_mono smaller]

namespace Desk
variable (R : Desk P d)

include R

lemma cost (h : Ready P d f B X Δ H)
    (t : Qualified P d X H T) :
    (Y ⊗ᵦ X).fee Δ - floorRate * d * len Δ +
      ((Y ⊗ᵦ X).fee (⊤ ⊗ᵈ T) - floorRate * d * len ((⊤ : Y.DCut) ⊗ᵈ T)) ≤
      d * 1e-25 * Y.rank * len T := by
  rw [(R.cylFee Y t.good).2, R.len_tens, DCut.len_top, ← AC.Bundle.rank]
  have e := h.fee
  rw [AC.Bundle.rank_tens] at e
  cash only [e, t.fee, h.mass, t.size, Y.rank_nonneg, DCut.len_nonneg T, R.rebate.pos]

public theorem share (h : Ready P d f B X Δ H) (t : Qualified P d X H T) :
    Share Y X Δ (f.fiber.dcomap B) T := by
  obtain ⟨g, gen, recv⟩ := R.extend X f B
  have base := R.rebate.triple g h.good (R.cylFee Y t.good).1
    (R.cylClear h.clear h.horizontal) (mul_nonneg floorRate_pos.le R.rebate.pos.le) h.floor
  rw [gen, R.spec, Layout.dspec_top, ← R.right_eq] at base

  let u := R.right Y X (P.dspec X T)
  have gap_small : gap u (R.right Y X H) ≤ Y.rank * (1e-27 * len T) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left t.gap_small Y.rank_nonneg)
    rw [gap_eq, gap_eq, ← map_inf, R.len_right, R.len_right, mul_sub]
  have l : gap (P.dspec (Y ⊗ᵦ X) Δ ⊓ u) (preimage P g (B ⊗ᵈ ⊤)) ≤
      Y.rank * (1e-27 * len T) := by
    refine le_trans (leakage <| le_trans ?_ recv) gap_small
    rw [R.right_eq, R.left_eq]
    exact h.receive
  obtain ⟨y, big, corner⟩ := h.corner
  rw [R.box] at corner
  have rank := corner_rank (u := R.right Y X (P.dspec X T)) corner
  rw [← R.box, R.len_right_spec] at rank

  unfold Share
  cash only [base, R.cost h t, big, rank, l, gap_small, DCut.len_nonneg T, Y.rank_nonneg,
    R.rebate.pos] unfold [floorRate]

end Desk

/-! ### Turning shares into hits -/

namespace Share

variable {J : Y.DCut}

lemma local_lb (h : Share Y X Δ J T) (R : Layout P) :
    0.000999 * Y.rank * len T ≤
      len (P.dspec (Y ⊗ᵦ X) Δ ⊓ P.dbox Y X (P.dspec Y J) (P.dspec X T)) := by
  unfold Share at h
  rw [← P.len_dspec (Y ⊗ᵦ X)] at h
  rw [R.box]
  refine h.trans (len_mono (le_inf (Layout.dspec_mono P _
    (inf_le_left.trans inf_le_left)) (le_inf ?_ ?_)))
  · rw [R.left_eq, ← Layout.dspec_top P X, ← R.spec]
    exact Layout.dspec_mono P _ inf_le_right
  · rw [R.right_eq, ← Layout.dspec_top P Y, ← R.spec]
    exact Layout.dspec_mono P _ (inf_le_left.trans inf_le_right)

public lemma low (h : Share Y X Δ J T) (R : Layout P)
    {E : Space P (Y ⊗ᵦ X)} (hE : P.dspec (Y ⊗ᵦ X) Δ ≤ E) :
    Hits E (P.dspec Y J) T := by
  unfold Hits
  refine le_trans ?_ ((h.local_lb R).trans (len_mono (inf_le_inf hE le_rfl)))
  cash only [Y.rank_nonneg, DCut.len_nonneg T]

public lemma high (h : Share Y X Δ (f.fiber.dcomap B) T) (R : Desk P d)
    {Y₀ : A.Bundle} (c : P.obj Y₀ ⟶ₒ P.obj Y)
    (surj : Function.Surjective c) (size : 0.9999 * Y₀.rank ≤ Y.rank) (f₀ : N ⟶ᵦ Y₀)
    (comm : c.comp (P.map f₀) = P.map f)
    {E : Space P (Y₀ ⊗ᵦ X)}
    {ι : Type*} (a : ι → Space P Y) (b : ι → Space P X)
    (cover : P.dspec (Y ⊗ᵦ X) Δ ≤ ⨆ i, P.dbox Y X (a i) (b i))
    (crossed : ∀ i, P.dbox Y₀ X (c.dmap (a i)) (b i) ≤ E) :
    Hits E (preimage P f₀ B) T := by
  obtain ⟨g, sg, hg⟩ := R.cross X c surj
  have inj := Hom.injective_dapply.mpr sg
  have lb := h.local_lb R.toLayout
  rw [← Hom.len_dmap_of_injective inj] at lb
  apply le_trans (le_trans ?_ lb)
  · refine len_mono (le_inf ?_ ?_)
    · refine (g.dmap_mono (inf_le_left.trans cover)).trans ?_
      rw [g.dgc.l_iSup]
      exact iSup_le fun i => (hg ..).trans (crossed i)
    · refine ((g.dmap_mono inf_le_right).trans (hg ..)).trans (R.box_mono ?_ le_rfl)
      rw [Hom.dmap_le_iff_le_dcomap, preimage, ← Hom.comp_dcomap, comm]
      exact le_preimage ..
  · cash only [size, Y₀.rank_nonneg, DCut.len_nonneg T]

end Share

end OAI.NumberTheory.BSD.C14.Second
