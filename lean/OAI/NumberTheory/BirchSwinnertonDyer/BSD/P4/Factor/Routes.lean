module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraftFerry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Detector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireBatch

/-!
# Hops among marked spots

Here we collect basic facts on

* P-markers (via wash)
* old wires and markers
* factoring object W (via ferry)

In particular concentrations and liftable (split) hops.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory ShelfSpot
open scoped NNReal

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery R} (C : Catalog R M n) (j : Job R M n b I S)
    {D E : OTb b I}

variable {s t : Span b.u}

namespace Job

abbrev before (D) (s : Span b.u) := D - (iarch j.x s).val

abbrev half (D : OTb b I) := D + j.Δ.val

abbrev panel (s : Span b.u) : Panel b I :=
  .beacon j.x s

lemma safe (s) : (j.panel s).Safe :=
  Panel.safe_beacon j.x s

abbrev original : Urn R b j.A j.O :=
  C.urn j.okA

abbrev pale : Urn R b j.B j.P₀ :=
  C.urn j.ok₀

lemma old_frame : (j.original C).Frame j.ok.margin :=
  C.frame j.okA

lemma pale_frame : (j.pale C).Frame j.ok.margin :=
  j.margin₀ ▸ C.frame j.ok₀

abbrev slot₀ (s : Span b.u) :
    (C.station b j.B).Slot (j.panel s).cuts j.P₀ :=
  (j.safe s).slot C j.ok₀

lemma reads (s : Span b.u) :
    OpenOn R j.B (j.panel s) {j.x} :=
  mark_openOn R j.B j.x 0 s

lemma wire_hop (l : D ≤ E) :
    Scan.up (.ord b I) (fun a : Sonde R b j.B => a.sense.X (j.P a.i)) l =
      j.p.hop (wi l) :=
  rise_eq R j.B j.P .nil l

lemma ow_ap (l : D ≤ E) :
    (j.ow C D).ap (j.ow C E)
      ((Γ (j.original C).X).map (homOfLE (show j.half D ≤ j.half E from add_le_add_left l _))) =
      j.o.hop (wi l) :=
  ((j.original C).wire_ap _).trans (rise_eq ..)

lemma pm_ap (l : D ≤ E) (s) :
    (j.pm C D s).ap (j.pm C E s)
      ((Γ (QSlot (j.pale C).X (j.panel s).cuts)).map (homOfLE l)) =
      j.p.hop (mi j.x l s) :=
  Rig.ap_trans_sq _ _
    (((j.pale C).panel (j.safe s)).ap_up l |>.trans (rise_eq ..))
    ((j.reads s).step_hom (j.reads s) j.pop (.inc l))

lemma pm_lift (z : mark j.x D s ≤ mark j.x E t) :
    (j.pm C D s).Lift (j.pm C E t) (j.p.hop z) :=
  (ShelfSpot.step R j.B z).wash_lift (j.reads s) (j.reads t) j.pop
    (j.slot₀ C s) (j.slot₀ C t)

lemma om_lift (z : mark j.x D s ≤ mark j.x E t) :
    (j.om C D s).Lift (j.om C E t) (j.o.hop z) :=
  (j.original C).step (j.safe s) (j.safe t)
    (ShelfSpot.step R j.A ((shift j.Δ.val).monotone z))

lemma om_read (s) :
    (j.ow C D).Lift (j.om C D s) (j.o.hop (rd ..)) :=
  (j.original C).step Panel.safe_nil (j.safe s)
    (ShelfSpot.step R j.A ((shift j.Δ.val).monotone (rd ..)))



/-- The early range on which W works. -/
def Early (D : OTb b I) : Prop := j.Wide (j.up D)

variable {j}

omit [Finite I] [LinearOrder I] in
lemma Early.ok (e : j.Early D) : j.Wide (j.up D) := e

private lemma toast {m : Profile b.u I}
    (h : Short.Room b.u {j.x} D m) (s) : (j.panel s).Toast D m := by
  refine ⟨_,Panel.armed_beacon _ _,?_⟩
  rw [panel,Panel.beacon,iarch_eq]
  exact (Hot.nil.mpr h).mark rfl (.refl _)

abbrev Roomy (j : Job R M n b I S) (D : OTb b I) :=
  Short.Room b.u {j.x} D j.margin

omit [LinearOrder I] in section

lemma Roomy.before (d : j.Roomy D) (s) : j.Roomy (j.before D s) := by
  rw [Job.before, iarch_eq]; exact d.mark rfl (.refl _)

lemma Roomy.forward (d : j.Roomy D) (s) : j.Roomy (D + (iarch j.x s).val) := by
  rw [iarch_eq,val_archMark]; exact d.heft rfl (.refl _)

lemma Roomy.up (d : j.Roomy D) : j.Roomy (j.up D) := d.forward j.H

lemma Wide.roomy (d : j.Wide D) : j.Roomy D :=
  (Short.Air.of_wide d.wideWith).room _

lemma Early.roomy (d : j.Early D) : j.Roomy D := by
  simpa [up,before,π] using d.ok.roomy.before j.H

end

lemma Roomy.pale (d : j.Roomy D) (s) : (j.pale C).Warm (j.panel s) D :=
  (j.pale_frame C).warm (j.safe s) (toast (d.mono (fun i _ => j.le_margin i)) s)

lemma Roomy.old (d : j.Roomy D) (s) :
    (j.original C).Warm (j.panel s) (j.half D) :=
  (j.old_frame C).warm (j.safe s) (toast ((d.forward j.delta).mono (fun i _ => j.le_margin i)) s)

lemma Roomy.pm (d : j.Roomy D) (s) : (j.pm C D s).Represented :=
  (d.pale C s).repr (j.safe s)

lemma Roomy.om (d : j.Roomy D) (s) : (j.om C D s).Represented :=
  (d.old C s).repr (j.safe s)

namespace Wide
variable (h : j.Wide D)
include h

lemma pale_mark (s) : (j.pale C).Warm (j.panel s) D :=
  h.roomy.pale C s

omit [Finite I] [LinearOrder I] in
lemma early : j.Early D := h.shift

lemma pm_repr (s) : (j.pm C D s).Represented :=
  h.roomy.pm C s

variable {u : Span b.u} (eq : D + (iarch j.x t).val = E) (add : s+t=u)

lemma pm_tail :
    (j.pm C D s).LSM (j.pm C E u) (j.p.hop (bar_tail eq add).first) ∧
    (j.pm C E u).LSE (j.pm C E t) (j.p.hop (bar_tail eq add).last) :=
  (bar_tail eq add).stripe.wash_split (j.reads s) (j.reads u) (j.reads t) j.pop
    (S := C.station b j.B)
    ⟨j.slot₀ C s,h.pale_mark C s⟩ (j.slot₀ C u) (j.slot₀ C t)

lemma pm_short (eq : D + (iarch j.x t).val = E) (le : t ≤ u) :
    (j.pm C E u).LSE (j.pm C E t) (j.p.hop (short j.x E le)) :=
  (h.pm_tail C eq (s := ⟨_,sub_nonneg.mpr le⟩) (Subtype.ext (sub_add_cancel u.val t.val))).2

end Wide

namespace Early
variable (h : j.Early D)
include h

lemma background : (j.half D).WideWith j.ok.margin := by
  apply h.ok.wideWith.change
  · intro i _ k _
    simp [half,up,Δ,π,iarch_eq]
  · intro i _
    rw [margin_apply,half,up,π_eq]
    change (D + (j.Δ.val + j.Δ.val)).width i - _ ≤ _
    rw [← add_assoc,Twist.width_add,Pi.add_apply, Δ, iarch_eq,
      val_archMark,width_heft]
    simp [eq_comm, ← sub_sub]

lemma old_mark (s) : (j.original C).Warm (j.panel s) (j.half D) :=
  h.roomy.old C s

lemma old_wire : Concentrated (j.original C).X (j.half D) :=
  (j.old_frame C).conc h.background

lemma om_repr (s) : (j.om C D s).Represented :=
  h.roomy.om C s

lemma ow_repr : (j.ow C D).Represented :=
  (j.original C).wire_repr (h.old_wire C)

lemma ow_lsm (l : D ≤ E) :
    (j.ow C D).LSM (j.ow C E) (j.o.hop (wi l)) := by
  have a := (j.original C).wire_lsm (h.old_wire C) (add_le_add_left l _)
  rw [rise_eq] at a
  exact a

lemma om_cut (eq : D + (iarch j.x s).val = E) :
    (j.ow C E).LSE (j.om C E s) (j.o.hop (rd ..)) :=
  let a : (j.original C).Warm .nil (j.half D) := h.old_wire C
  (a.stripe Panel.safe_nil Panel.safe_nil (j.safe s)
    ((bar_cut eq).shift j.Δ.val).stripe).2

include C in
lemma o_ses (eq : D + (iarch j.x s).val = E) :
    IsSES (j.o.hop (bar_cut eq).first) (j.o.hop (bar_cut eq).last) :=
  ((bar_cut eq).shift j.Δ.val).ses R j.A j.O
    ((j.safe s).regular R j.A) ((j.original C).wire_lit (h.old_wire C))

variable {u : Span b.u}

lemma om_short (eq : D + (iarch j.x t).val = E) (le : t ≤ u) :
    (j.om C E u).LSE (j.om C E t) (j.o.hop (short j.x E le)) :=
  let s : Span b.u := ⟨_,sub_nonneg.mpr le⟩
  let a : s+t=u := Subtype.ext (sub_add_cancel ..)
  ((h.old_mark C s).stripe (j.safe s) (j.safe u) (j.safe t)
    ((bar_tail eq a).shift j.Δ.val).stripe).2

end Early
end Job

variable {j}

private lemma of_split {X Y : Type*} [Category* X] [Category* Y] [Abelian X] [Abelian Y]
    (F : X ⥤ Y) [F.Additive] {a b c : X} {f : a ⟶ b} {g : b ⟶ c}
    (h : IsSES f g) (k : IsSplitEpi g) :
    IsSES (F.map f) (F.map g) := by
  obtain ⟨⟨s⟩⟩ := k
  exact ((ShortComplex.Splitting.ofExactOfSection h.sc h.shortExact.exact s.section_ s.id
    h.mono).map F).shortExact.ses

namespace Job.Early
variable (h : j.Early D)
include h

include C in
lemma wq_ses (v : Sail j) (eq : D + (iarch j.x s).val = E) :
    IsSES (v.wq.hop (bar_cut eq).first) (v.wq.hop (bar_cut eq).last) :=
  of_split v.ferry (h.o_ses C eq) (h.om_cut C eq).split

end Job.Early


namespace Job

def Clear (j : Job R M n b I S) (D E : OTb b I) : Prop :=
  ∃ p : Cut (OTb b I), E = D + p.val ∧ ∀ s, (j.panel s).Clears p

namespace Clear

lemma le (h : j.Clear D E) : D ≤ E := by
  obtain ⟨p,rfl,_⟩ := h
  exact le_add_of_nonneg_right p.2

lemma add (h : j.Clear D E) (z) : j.Clear (D+z) (E+z) := by
  obtain ⟨p,rfl,k⟩ := h
  exact ⟨p,add_right_comm ..,k⟩

lemma up (h : j.Clear D E) : j.Clear (j.up D) (j.up E) :=
  h.add _

lemma pm (h : j.Clear D E) (s) :
    ∃ i, (j.pm C D s).LIso (j.pm C E s) i ∧ i.hom = j.p.hop (mi j.x h.le s) := by
  have l := h.le
  obtain ⟨_,eq,k⟩ := h
  exact ⟨_,(k s).wash_lIso C (.inc l) eq (j.reads s) j.pop (j.slot₀ C s),rfl⟩

lemma om (h : j.Clear D E) (s) :
    ∃ i, (j.om C D s).LIso (j.om C E s) i ∧ i.hom = j.o.hop (mi j.x h.le s) := by
  obtain ⟨_,eq,k⟩ := h.add j.Δ.val
  exact ⟨_,(j.original C).lIso_clears (j.safe s) (k s)
    (.inc (add_le_add_left h.le _)) eq,rfl⟩

end Clear
end Job
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
