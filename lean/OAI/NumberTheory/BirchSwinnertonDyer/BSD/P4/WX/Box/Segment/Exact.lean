module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Sends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES
import OAI.NumberTheory.BirchSwinnertonDyer.Sections

/-!
# Exact segments on slot sections

The elementary insertion and shrinking configurations give exact
sequences in the charts; applying sections and concentration
gives exact sequences between cells.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Limits Log

namespace WX.Box.Segment
variable {C : Context} {g : Glass C.R} {W : WX C}
variable {x y z : W.Box}

private abbrev const {I D : Type*} [Category* D] :=
  Functor.const Unit (C := Chart I ⥤ D)


lemma snd_d (h : x.Segment y z) : y.d = z.d := by
  cases h with
  | insert a p hx hy hz => exact hy.d.trans hz.d.symm
  | shrink a p q hx hy hz => exact hy.d.trans hz.d.symm

private lemma stripe (h : x.Segment y z) :
    QSlot.Stripe x.d y.d x.ps y.ps z.ps := by
  cases h with
  | insert a p hx hy hz =>
    exact .perm (.cut (by rw [hx.d,hy.d]; exact neg_add_cancel_right ..))
      hx.ps.symm hy.ps.symm hz.ps.symm
  | shrink a p q hx hy hz =>
    exact .perm (.tail (by rw [hx.d,hy.d]; exact neg_add_cancel_right ..) (add_comm ..))
      hx.ps.symm hy.ps.symm hz.ps.symm


/-- SES of slot chart families. -/
lemma chart (h : x.Segment y z) (hz : z.BlankG g) :
    IsSES (h.fst.sendsG g).chart (h.snd.sendsG g).chart := by
  obtain ⟨⟨v,ps⟩,a⟩ := y
  obtain ⟨⟨w,qs⟩,b⟩ := z
  have e : x.w = v := h.fst.w
  have e' : v = w := h.snd.w
  have d : a = b := h.snd_d
  subst w v b
  exact h.stripe.ses hz.regular


private lemma sequence (h : x.Segment y z) (hz : z.BlankG g) :
    IsSES (const.map (h.fst.sendsG g).chart) (const.map (h.snd.sendsG g).chart) :=
  .of_app (fun _ => h.chart hz)


/-- Left exactness on sections. -/
lemma exactG (h : x.Segment y z)
    (_hx : x.BlankG g) (_hy : y.BlankG g) (hz : z.BlankG g) :
    ExactPair (h.fst.sendsG g).hom (h.snd.sendsG g).hom ∧
      Mono (h.fst.sendsG g).hom := by
  refine ⟨(h.sequence hz).exact_Γ (),?_⟩
  have := (h.chart hz).mono
  exact (show Mono ((sections W.I _).map (h.fst.sendsG g).chart) from inferInstance)

/-- Short exactness on sections when the kernel has no higher cohomology. -/
lemma sesG (h : x.Segment y z)
    (hx : x.SoundG g) (_hy : y.BlankG g) (hz : z.BlankG g) :
    IsSES (h.fst.sendsG g).hom (h.snd.sendsG g).hom := by
  exact (h.sequence hz).ses_Γ (d := ()) hx.conc


lemma exact (h : x.Segment y z)
    (hx : x.Blank) (hy : y.Blank) (hz : z.Blank) :
    ExactPair h.fst.hom h.snd.hom ∧ Mono h.fst.hom :=
  h.exactG hx hy hz

lemma ses (h : x.Segment y z)
    (hx : x.Sound) (hy : y.Blank) (hz : z.Blank) :
    IsSES h.fst.hom h.snd.hom :=
  h.sesG hx hy hz

end WX.Box.Segment
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
