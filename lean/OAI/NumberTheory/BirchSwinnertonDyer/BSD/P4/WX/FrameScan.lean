module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.FrameCap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ReadDress
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlainSee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact

/-!
# Computing the pane comparison for scalar coefficients

At the tuned cap the marker box just projects sections of width
marker length to that band; after subtracting the marker we are at
width zero, so this restriction is bijective.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open Log P2 _root_.CategoryTheory CategoryTheory Limits

lemma Box.CapturesG.sec_zero {C : Context} {g : Glass C.R} {W : WX C}
    {x : W.Box} {X} (h : x.CapturesG g X) (z : ∀ i, IsZero ((X i).rawG g)) :
    IsZero (x.secG g) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  refine h.lifts_id.inject ?_
  intro i
  rw [(h.sees i).send_zero]
  exact (z i).eq_of_src ..

variable {C : Context} {W : WX C}

lemma captures_plain [Nonempty W.α] {D : W.α → C.R.Rect} {x : W.Box}
    (p : ∀ i, C.Plain (D i)) (e : ∀ i, x.addr i = C.plainCell (D i)) :
    x.Captures (fun i => C.plain (D i)) := by
  obtain ⟨d,h,rfl⟩ := rectBox_of_addr p e
  exact h.captures

namespace WireBox

lemma segment_cap (x : W.WireBox) (v : W.Plc) (t : W.Depth) (a : W.Cap) :
    (x.boxE (a - v.single (max t 0))).Segment (x.boxE a) (x.boxR v a t) := by
  have eq : x.boxE (a - v.single (max t 0)) =
      (x.boxE a).shift (-(x.mark v t).val) := by
    refine Box.ext rfl rfl ?_
    rw [Box.shift_d, boxE_d,boxE_d,map_sub,← sub_eq_add_neg,add_sub_assoc]
    rfl
  rw [eq]
  exact .insert _ _ (.refl _) (.refl _) (.refl _)

/-- Reading a scalar pane at the tuned cap. -/
structure FrameScan (x : W.WireBox) (X : W.α → Ribbon)
    (v : W.Plc) (k l : W.Depth) (a : W.Cap) : Prop where
  valid : x.Valid
  shows : x.Shows (fun i => (X i).wireData C)
  ribbon : ∀ i, (X i).Valid C
  leaves : ∀ i, (X i).leaves = ∅
  scalar : ∀ i, (X i).coeff = 1
  cap : ∀ i, a i = (X i).frameCap (v i) (k i) (l i)

namespace FrameScan
variable {X : W.α → Ribbon} {x : W.WireBox} {v : W.Plc} {k l : W.Depth} {a : W.Cap}
  (h : x.FrameScan X v k l a)
include h

lemma low :
    x.FrameScan X v (max l k) l (a - v.single (max (l-k) 0)) :=
  ⟨h.valid,h.shows,h.ribbon,h.leaves,h.scalar,fun i => by
    simp only [Ctrl.sub_apply,h.cap]
    exact (X i).frameCap_low ..⟩

lemma plain (i) : C.Plain ((X i).frameRect C (v i) (k i) (l i)) :=
  (h.ribbon i).frameRect (h.leaves i) ..

lemma get : v.get a = -k :=
  Ctrl.ext (funext fun i => by
    change a i _ = -k i
    rw [h.cap,Ribbon.frameCap_apply])

lemma hk : k ≤ -v.get a := by rw [h.get,neg_neg]

lemma iso_readB : IsIso (x.refines_readB v k l a).hom :=
  h.valid.iso_readB _ _ h.hk

variable [Nonempty W.α]

lemma captures :
    (x.boxE a).Captures (fun i => C.plain ((X i).frameRect C (v i) (k i) (l i))) := by
  refine captures_plain h.plain (fun i => ?_)
  rw [h.shows.addrE,h.cap]
  exact (h.ribbon i).frameCap (h.leaves i) (h.scalar i) ..

lemma strict : h.captures.Strict :=
  h.captures.strict_plain h.plain

lemma zero (e : l ≤ k) : IsZero (x.boxE a).sec := by
  refine h.captures.sec_zero (fun i => C.specs_isZero (i := (X i).star.root) ?_)
  rw [Ribbon.frameRect_root,Ribbon.width_frameRoot]
  exact max_le (sub_nonpos.mpr (e i)) le_rfl

lemma iso_readE : IsIso (x.refines_readE v k l a).hom := by
  have first : IsIso (x.refinesER v (l-k) (le_refl a)).hom := by
    have t := (x.segment_cap v (l-k) a).ses h.low.captures.sound
      (h.valid.blankE _) (h.valid.blankR ..)
    have := t.epi
    have := t.mono_iff.mpr ((h.low.zero le_sup_left).eq_of_src ..)
    exact isIso_of_mono_of_epi _
  let r := x.refinesR v (l-k) (le_sup_left (a := a) (b := v.single (-k)))
  have next : IsIso r.hom :=
    h.valid.isoR _ _ le_sup_left (h.get.trans (read_get v _ _ h.hk).symm)
  have t : IsIso ((x.refinesER v (l-k) (le_refl a)).hom ≫ r.hom) := by infer_instance
  rw [Box.Refines.hom_comp] at t
  exact t

end FrameScan
end WireBox
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
