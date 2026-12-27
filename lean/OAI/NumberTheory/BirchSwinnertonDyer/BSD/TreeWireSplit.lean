module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Away
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact

/-!
# Local exact sequences and splittings

Local high/low and band sequences in a wire window, at the level
of represented sections. Transfer short exact sequences to actual
splittings in the supported projective category of the window.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log

/-- Short exact sequences of represented objects give split sequences
in the projective category. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.Rel.wide_splits
    {P : Type*} [Category* P] [Preadditive P]
    {X Y Z : Obj P} {x y z : P}
    {r : RepBy X x} {s : RepBy Y y} {t : RepBy Z z}
    {f g a b}
    (ha : r.Rel s f a) (hb : s.Rel t g b) (h : IsSES f g) :
    Wide.Splits a b := by
  obtain ⟨⟨re⟩⟩ := ha.mono.mp h.mono
  obtain ⟨⟨se⟩⟩ := hb.epi.mp h.epi
  refine ⟨Wide.Splitting.adjust _ _ re.id se.id ?_ ?_⟩
  · exact (ha.comp hb).unique (by rw [h.zero]; exact .zero ..)
  · intro k p hp
    let u := RepBy.refl k
    let l := u.back s p
    have hl := u.rel_back s p
    have zero : l ≫ g = 0 :=
      (hl.comp hb).inject (by rw [hp]; exact .zero ..)
    exact ⟨_, ((u.rel_send r (h.lift l zero)).comp ha).unique
      (by rw [h.lift_f]; exact hl)⟩


namespace WX

variable {C : Context} {W : WX C}

/-- Transfer to the captured representatives. -/
theorem Box.CapturesG.Lifts.splits
    {g : Glass C.R} {x y z : W.Box} {X Y Z}
    {cx : x.CapturesG g X} {cy : y.CapturesG g Y} {cz : z.CapturesG g Z}
    {f f' a b}
    (ha : cx.Lifts cy f a) (hb : cy.Lifts cz f' b) (h : IsSES f f') :
    Wide.Splits ha.hom hb.hom :=
  ha.rel.wide_splits hb.rel h


end WX

namespace Places

variable {I : Type} {u : I → ℝ}

/-- Pointwise bumps. -/
def Bump (v : Places u) (a b : Caps u) : Prop :=
  ∀ i, Wide.Bump (v i) (a i) (b i)

namespace Bump

variable {v : Places u} {a b : Caps u}

lemma le (h : v.Bump a b) : a ≤ b := fun i => (h i).le

lemma get (h : v.Bump a b) : v.get a ≤ v.get b := v.get_mono h.le

lemma back (h : v.Bump a b) : v.set b (v.get a) = a := by
  ext i w
  by_cases hw : w = v i
  · simp [hw, Wide.update_self_apply]
  · simp [Wide.update_of_ne,hw,(h i).away hw]

lemma sets (v : Places u) (a : Caps u) {k l : Ctrl u ℝ} (e : k ≤ l) :
    v.Bump (v.set a k) (v.set a l) :=
  fun i => .updates _ _ (e i)

lemma refl (v : Places u) (a : Caps u) : v.Bump a a := fun _ => .refl _ _


lemma const {v : Place ℚ} {a b : Wide.Pole (Place ℚ)}
    (h : Wide.Bump v a b) (u : I → ℝ) :
    (Places.const u v).Bump (Ctrl.const u a) (Ctrl.const u b) :=
  fun _ => h

end Bump
end Places


namespace WX.WireBox

variable {C : Context} {W : WX C}
variable {x : W.WireBox} {v : W.Plc} {a b : W.Cap} {k l m : W.Depth}

lemma segment_bump (x : W.WireBox) (h : v.Bump a b) :
    (x.boxE a).Segment (x.boxE b) (x.boxR v b (-v.get a - -v.get b)) := by
  have r := x.segmentE v (neg_neg (v.get b)).symm (neg_le_neg h.get)
  rwa [neg_neg,h.back] at r

namespace Valid

variable (hx : x.Valid)
include hx

lemma ses_band (v : W.Plc) (hk : k ≤ l) (hl : l ≤ m) :
    IsSES (x.refinesB v hk le_rfl).hom (x.refinesB v le_rfl hl).hom :=
  (x.segmentB v hk hl).ses (hx.band ..) (hx.blankB ..) (hx.blankB ..)

lemma empty (v : W.Plc) (h : l ≤ k) : Limits.IsZero (x.secB v k l) := by
  have g : x.boxB v k l = x.boxB v k k := by
    rw [boxB,boxB,boxR,boxR,mark,sub_self]
    rw [← pin_max_zero W _ v (l-k), sup_eq_right.mpr (sub_nonpos.mpr h)]
  rw [secB,g]
  have z := (hx.ses_band v (le_refl k) le_rfl).zero
  rw [Box.Refines.hom_id,Category.comp_id] at z
  exact (Limits.IsZero.iff_id_eq_zero _).mpr z


lemma exact_bump (h : v.Bump a b) :
    ExactPair (x.refinesE h.le).hom (hx.read v (-v.get a) le_rfl) ∧
      Mono (x.refinesE h.le).hom := by
  obtain ⟨e,d⟩ := (x.segment_bump h).exact (hx.blankE ..) (hx.blankE ..) (hx.blankR ..)
  exact ⟨e.of_iso (Iso.refl _) (Iso.refl _) (hx.toBand _ b _ _ (neg_neg _).symm)
    (by simp) (by rw [Iso.refl_hom,Category.id_comp]; exact hx.read_eq _ _ _ le_rfl _),d⟩

lemma ses_bump (ha : x.High a) (h : v.Bump a b) :
    IsSES (x.refinesE h.le).hom (hx.read v (-v.get a) le_rfl) :=
  ((x.segment_bump h).ses (hx.soundE ha) (hx.blankE ..) (hx.blankR ..)).of_iso
    (Iso.refl _) (Iso.refl _) (hx.toBand _ b _ _ (neg_neg _).symm)
    (by simp) (by rw [Iso.refl_hom,Category.id_comp]; exact hx.read_eq _ _ _ le_rfl _)

lemma mono_detect (ha : x.Low a) (h : v.Bump a b) :
    Mono (hx.read v (a := b) (-v.get a) le_rfl) :=
  (hx.exact_bump h).1.mono_iff.mpr ((hx.low a ha).eq_of_src ..)

end Valid
end WX.WireBox
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
