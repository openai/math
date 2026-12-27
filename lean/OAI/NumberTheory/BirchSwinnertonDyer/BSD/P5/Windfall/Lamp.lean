module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X

/-! # A unary matrix sheaf with one margin -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open _root_.CategoryTheory CategoryTheory P2 P3 P4 BSD.Bound Log SharedCat
open QSlot Limits
open scoped Cut

variable {α : Type} {D : Type 1} [Category.{0} D] [Preadditive D]

structure Lamp (b : Budget α) (X : Sh Unit (OTb b Unit) (Obj D)) (r : Ctrl b.u ℝ) : Prop where
  pmat : IsPMat (Dial.ord b Unit).rays X
  frame : IsFrame (fun _ => r) (fun _ => r) FrameRule (RΓ X)

namespace Lamp

variable {b : Budget α} {X : Sh Unit (OTb b Unit) (Obj D)} {r : Ctrl b.u ℝ} (l : Lamp b X r)
  {d : OTb b Unit}

lemma wide {m} : d.WideWith m ↔ m () ≤ d.width () := by
  have : d.Null := by simp [Twist.Null,show d.seam = 0 by ext; simp]
  exact this.wideWith_iff.trans ⟨fun h => h (),fun h _ => h⟩

lemma unary (p : Cut (OTb b Unit)) :
    ∃ g, p = unaryCut () g :=
  ⟨⟨_,p.prop.1 ()⟩,Subtype.ext (by ext <;> simp [unaryCut])⟩

include l

lemma conc (h : r ≤ d.width ()) : Concentrated X d :=
  l.frame.toInertia.concentrated (wide.mpr h)

lemma reg (p : Cut (OTb b Unit)) : Reg X p := by
  obtain ⟨g,rfl⟩ := unary p
  exact l.pmat.toIsSheaf.reg (l.frame.single (.unary () g)).ge

lemma regular (p : Cut (OTb b Unit)) : Regular X [p] :=
  regular_singleton.mpr (l.reg p)

variable (p q : Cut (Ctrl b.u Pole))
local notation "⊹" x:max => unaryCut () x

lemma map_disjoint (h : apart p.val q.val)
    {d e : OTb b Unit} (he : d + (⊹q).val = e) :
    IsIso ((QSlot X [⊹p]).map (homOfLE ((le_add_of_nonneg_right (⊹q).2).trans he.le))) := by
  obtain rfl : d = e - (⊹q).val := eq_sub_iff_add_eq.mpr he
  exact (l.pmat.toIsSheaf.iso_qslot_iff (l.regular (⊹p))).mpr (l.frame.cr () (apart_comm.mp h)) e

lemma rise_disjoint (h : apart p.val q.val)
    {d e : OTb b Unit} (he : d + (⊹q).val = e) :
    IsIso ((Γ (QSlot X [⊹p])).map (homOfLE ((le_add_of_nonneg_right (⊹q).2).trans he.le))) :=
  have := l.map_disjoint p q h he
  inferInstanceAs (IsIso ((sections Unit _).map _))

attribute [local instance] Abelian.hasFiniteBiproducts in
lemma pin (p : Cut (OTb b Unit)) (d : OTb b Unit) :
    Concentrated (QSlot X [p]) d := by
  obtain ⟨g,rfl⟩ := unary p
  obtain ⟨v,hv,a,m⟩ := PoleSite.fresh g.2
    (posPart_nonneg (r + mass g.val - d.width ()))
  let q : Cut (Ctrl b.u Pole) := ⟨v,hv⟩
  let e := d + (⊹q).val
  have h : r + (⊹g : Cut (OTb b Unit)).val.width () ≤ e.width () := by
    simp [e,unaryCut,q,m]
    exact (sub_le_iff_le_add'.mp (le_posPart _))
  have k := (l.reg (⊹g)).concentrated (d := e)
    (l.conc ((le_add_of_nonneg_right (Twist.width_nonneg (⊹g : Cut (OTb b Unit)).2 ())).trans h))
    (l.conc (by simpa using le_sub_iff_add_le.mpr h))
  have i := l.map_disjoint g q a (d := d) rfl
  rw [concentrated_iff] at k ⊢
  let j : (RΓ _).obj d ≅ (RΓ (QSlot X [⊹g])).obj e :=
    (cech Unit).cochainFunctor.mapIso (@asIso _ _ _ _ _ i)
  exact CochainComplex.isLE_of_iso j.symm 0

variable {p : Cut (OTb b Unit)}

lemma focuses (hc : Concentrated X d) (h : Epi ((Γmap (π X [p])).app d)) :
    Concentrated X (d - p) :=
  (l.reg p).ses.conc_left hc (l.pin p d) h

variable [HasFiniteBiproducts D] [IsIdempotentComplete D]

lemma pin_repr (p : Cut (OTb b Unit)) (d : OTb b Unit) :
    (reps D).essImage ((Γ (QSlot X [p])).obj d) :=
  (l.pmat.qslot (l.regular p)).repr (l.pin p d)

lemma wire_epi (h : Concentrated X (d-p)) :
    IsSplitEpi ((Γmap (π X [p])).app d) :=
  have := ((l.reg p).ses_sections h).epi
  Obj.splitEpi (l.pin_repr p d) _

lemma wire_mono (hc : Concentrated X d) (h : (d-p).width () ≤ -r) :
    IsSplitMono ((Γmap (π X [p])).app d) := by
  have h1 := l.frame.toInertia.ge_one_of_width h
  have := (l.reg p).mono_sections (d := d) (.of_iso ?_ ((ΓzeroIso X).app _).symm)
  · exact Obj.splitMono (l.pmat.repr hc) (l.pin_repr p d) _
  · exact ((CochainComplex.isGE_iff _ _).mp h1 0 (by decide)).isZero_homology

lemma rise_split {e : OTb b Unit} (hc : Concentrated X d) (g : d ⟶ e) :
    IsSplitMono ((Γ X).map g) := by
  have : Mono ((Γ X).map g) := by
    obtain ⟨q,rfl⟩ : ∃ q : Cut (OTb b Unit), d = e - q :=
      ⟨⟨_,sub_nonneg.mpr g.le⟩, (sub_sub_cancel ..).symm⟩
    exact ((l.reg q).ses_sections hc).mono
  exact l.pmat.splitMono (l.pmat.repr hc) _

variable {q w : Cut (OTb b Unit)}

lemma tail {e} (h : d + q = e) (k : p + q = w)
    (s : Step X d [p] e [w]) : IsSplitMono s.arrow :=
  have : Mono s.arrow := (Stripe.tail h k).arrow_mono (l.regular q)
  @Obj.splitMono _ _ _ _ _ (l.pin_repr _ _) (l.pin_repr _ _) _ this

lemma snip (h : p ≤ q) (d) (k : Restr X [q] [p]) :
    IsSplitEpi ((Γmap (res X [q] [p] k)).app d) := by
  obtain ⟨w,rfl⟩ : ∃ w, q = w+p :=
    ⟨⟨_,sub_nonneg.mpr h⟩,Subtype.ext (sub_add_cancel q.val p.val).symm⟩
  have s : Stripe (d-p) d [w] [w+p] [p] := .tail (sub_add_cancel ..) rfl
  have t := (s.arrow_ses (l.regular p) (l.pin w _)).epi
  rw [Step.arrow, Step.hom_eq_res] at t
  have : Epi ((Γmap (res X [w+p] [p] k)).app d) := t
  exact Obj.splitEpi (l.pin_repr p d) _

end Lamp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
