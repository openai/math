module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Request
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Reindex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyMotion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SyntheticRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SplitLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.LiftImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.TransportImpl


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Box P3 SharedCat P4 Masks Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound TopologicalSpace

variable {R : Realization} [R.World]

section
variable {x : ℝ} {v : Place ℚ} {S U : Pane v}

omit [R.World] in
private lemma descended_proj {D E F : R.Rect} (h : Box.Split x D E F) :
    R.Descended (h.proj R.rectW) := by
  apply descended_of_duo (Binary.split (V := R.rectW) h).duo (R.descended_inc _) (R.descended_inc _)
  · rw [h.left_proj R.rectW]; exact R.descended_id
  · rw [h.right_proj R.rectW]; exact R.descended_zero

private def Low {s t : Pole} (f : (R.sWire x).obj s ⟶ (R.sWire x).obj t) : Prop :=
  R.Descended (D := single x s) (E := single x t) f.raw

namespace Low

private lemma composite {s t u : Pole} {f : (R.sWire x).obj s ⟶ (R.sWire x).obj t}
    {g : (R.sWire x).obj t ⟶ (R.sWire x).obj u} (hf : Low f) (hg : Low g) :
    Low (f ≫ g) := by
  unfold Low Proj.Hom.raw at *
  rw [Functor.map_comp]
  exact hf.comp hg

private lemma plus {s t : Pole} {f g : (R.sWire x).obj s ⟶ (R.sWire x).obj t}
    (hf : Low f) (hg : Low g) : Low (f+g) := by
  unfold Low Proj.Hom.raw at *
  rw [Functor.map_add]
  exact hf.add hg

private lemma lens {L : Lens Pole} {t} (h : L.Fits t) :
    Low (L.read (R.sWire x) t) := by
  rw [Low, R.sWire_read x h]
  exact (R.descended_inc _).comp (descended_proj _)

private lemma go {s t : Pole} (h : s ≤ t) :
    Low ((R.sWire x).go h) := R.descended_inc (R.single_mono x h)

private lemma inc {L M : Lens Pole} {t} (h : L.Cover M t) :
    Low (h.inc (R.sWire x)) :=
  composite (lens (L := h.piece) h.matches_piece.reverse)
    (go (show h.piece.top ≤ t from sub_le_self _ M.nonneg))

private lemma incl {u : Clopens (PlaceOver v)} :
    Low (U.incl (R.sWire x) u) := inc (U.trim_cover u)

private lemma mask {u : Clopens (PlaceOver v)} :
    Low (U.mask (R.sWire x) u) :=
  composite (lens (U.trim_match u).fits.lens) (incl (U := U) (u := u))

end Low

variable {p : Pole} {a : LocallyConstant (PlaceOver v) (R.Operator x)}

private lemma fingerprint {B : ℝ} (h : R.MaskRequest x S U a p B) :
    Low (S.transport U a) := by
  have hw := R.binary_sWire x
  refine Pane.via_masks (T := U) hw Low R.descended_zero
    Low.plus (fun hf u => hf.composite (Low.mask (U := U) (u := u))) ?_
  intro y hy
  obtain ⟨u,hyu,k,f,hm,e⟩ := h.allows.locate hy
  refine ⟨u, hyu, ?_⟩
  rw [Pane.mask, Pane.proj, ← Category.assoc, Pane.transport_move hw h.allows (U.canMove_trim u)]
  have hm' : S.CanMove (k ⊔ p) (U.trim u) :=
    hm.sup (by simpa using h.move.trans (U.canMove_trim u))
  let g := f.relax (show k ≤ k ⊔ p from le_sup_left)
  have eqn (z) (hz : z ∈ u) : a z = g.motion := by simpa [g] using e z hz
  rw [Pane.transport_eq hw (a := a) g hm' (fun z hz => eqn z hz.2)]
  refine Low.composite (Low.composite (f := g.app _ _ le_rfl) ?_ (Low.lens hm'.lens.fits))
    (Low.incl (U := U) (u := u))
  obtain ⟨s,I,t,T,A,hs,vld,eq,_⟩ := h.choices y hy
  have z := R.mask_factors x s hs vld A
  rw [← eq,eqn y hyu] at z
  exact z.descended (h.nonneg.trans le_sup_right) le_rfl

end

variable {ι : Type} {b : Budget ι} {x : ι → ℝ}
variable {v : ι → Place ℚ} {S U : ∀ i, Pane (v i)}
variable {a : ∀ i, LocallyConstant (PlaceOver (v i)) (Motion (R.sWire (x i)) (R.sWire (x i)))}
variable {B : ι → ℝ}

/-- Mask transport tameness over the full `MaskRequest` API. -/
public theorem good_maskRequest (hB : ScaledModerate b.v b.T B)
    (h : ∀ i, ∃ p, R.MaskRequest (x i) (S i) (U i) (a i) p (B i)) :
    (∀ i, (S i).Allows (U i) (a i)) ∧
    R.plot.GoodOver b (fun i => (S i).transport (U i) (a i)) := by
  choose p h using h
  refine ⟨fun i => (h i).allows, ?_⟩
  have fast (X : ∀ i, Pane (v i)) (q : ∀ i, (X i).depth.width ≤ B i) :
      Fast b (fun i => single (x i) (X i).τ : ι → R.Rect) := by
    apply Fast.single
    exact WidthOK.of_bound (p := fun i => (X i).τ) hB
      (fun i => by simpa using q i)
  have hb : ScaledModerate b.v b.T (fun i => 8000 * (B i / R.b)) :=
    .mul (.const ..) (.div_const hB _)
  refine R.good_of_boxEstimate (f := fun i => ((S i).transport (U i) (a i)).raw)
    (fast S (fun i => (h i).input)) (fast U (fun i => (h i).output))
    (.const _ _ 1) hb 4 ?_ (fun i => fingerprint (h i))
  intro i t r ht hr m m1
  let : NeZero m := ⟨by omega⟩
  rw [one_mul]
  refine (R.digitCost_mono _ _ le_rfl ?_).trans ((h i).cost m m1 hr (by linarith : 1 ≤ t))
  exact mul_le_mul_of_nonneg_left (Bootstrap.factor_le (by linarith)) hr.le

variable (R x)

public lemma tame_transport_aux
    (hB : ScaledModerate b.v b.T B)
    (hS : WidthOK b (fun i => (S i).depth)) (hU : WidthOK b (fun i => (U i).depth))
    (h : ∀ i, ∃ (s : PencilSlot) (I : Type) (_ : Fintype I) (p : Pole),
      s.P.Fit ∧ 0 ≤ p ∧ (S i).CanMove p (U i) ∧
      ∀ y ∈ (U i).region, (S i).depth y.lab + p y.lab ≤ B i ∧
        ∃ (T : Table s.P s.a I), ∃ A,
        T.FitsAt y.val (p y.lab) ∧ a i y = R.mask (x i) s T A) :
    (∀ i, (S i).Allows (U i) (a i)) ∧
    R.plot.GoodOver b (fun i => (S i).transport (U i) (a i)) := by
  refine good_maskRequest ((hB.max (.const _ _ 1)).max (hS.sm.max hU.sm)) ?_
  intro i
  obtain ⟨s,I,t,p,hs,hp,move,hh⟩ := h i
  refine ⟨p, {
    move := move
    nonneg := hp
    paid y hy := (hh y hy).1.trans (le_sup_left.trans le_sup_left)
    budget := zero_lt_one.trans_le (le_sup_right.trans le_sup_left)
    input := le_sup_left.trans (le_sup_left.trans le_sup_right)
    output := le_sup_left.trans (le_sup_right.trans le_sup_right)
    feeOK := ?_
    choices := ?_
  }⟩
  · intro y hy
    obtain ⟨_,T,A,f,e⟩ := hh y hy
    rw [e]
    exact R.mask_atFee_aux _ s hs f A
  · intro y hy
    obtain ⟨le,T,A,f,e⟩ := hh y hy
    exact ⟨s,I,t,T,A,hs,f.1,e,fun C => (R.mask_atFee_aux _ s hs f C).mono
      (le_sub_iff_add_le'.mpr (le.trans (le_sup_left.trans le_sup_left)))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
