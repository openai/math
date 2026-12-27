module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ShortQuick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Guide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Rotation for small twist increases

Travel up by a fee p, invertible upon unary probing at either endpoint.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Short
open P2 Log SharedCat Filter

variable {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {o : Ends I} {E : Edge b.u} {P : Panel b I}
    {p q : Cut (OTb b I)} {j : I}



lemma Panel.Clears.rotate (h : (P.cons p).Clears q)
    (hp : (P.cons p).Safe) (hq : (P.cons q).Safe) : (P.cons q).Clears p := by
  intro A
  exact (A.sheaf.iso_qslot_iff (hq A)).mpr
    (((A.sheaf.iso_qslot_iff (hp A)).mp (h A)).subperm (List.Perm.swap ..).subperm)


section
variable {R : Realization} [R.World] {B : α → AxBlock ℝ I} {a c : Wrd I}

lemma Panel.Clears.fast (h : P.Clears p) (s : Sonde R b B)
    (v : Allowed s.sense (P.on s) ((plate s).lin p.val) (.id a)) :
    v.sat.IsInvertible := by
  cases P
  refine Sat.IsInvertible.of_app₀ (fun x => ?_)
  rw [Allowed.sat,WOp.eval_id,Sat.relax_app,Sat.relax_app,Sat.id_app]
  exact h.isIso (s.arena a) _ rfl

lemma Allowed.fast_sonde {s : Sonde R b B} {d} {f : WOp a c}
    {h : Allowed s.sense (P.on s) d f}
    (rise : ∀ t : Span b.u, ∃ r : Cut (Ctrl b.u Pole), mass r.val = t.val ∧
      (h.cons ((plate s).cut (unaryCut j r))).sat.IsInvertible) :
    h.Fast j := by
  rw [Fast,large,frequently_comap,frequently_atTop]
  intro x
  obtain ⟨r,hr,hp⟩ := rise ⟨Ctrl.const _ (max x 0),fun _ => le_max_right ..⟩
  refine ⟨_,le_max_left ..,⟨r.val s.i,r.2 s.i⟩,congrArg (fun z => z.val s.i) hr,?_⟩

  have e : (plate s).cut (unaryCut j r) =
      (singleRail s.p).cut (unaryCut j ⟨r.val s.i,r.2 s.i⟩) :=
    Subtype.ext (congrArg (singleRail s.p).toFun (Twist.eval_unary ..))
  exact (congrArg (fun q => (h.cons q).sat.IsInvertible) e).mp hp

end

def Ends.panel (o : Ends I) (E : Edge b.u) : Panel b I :=
  .ofList [o.cut E]

omit [Finite I] [LinearOrder I] in
lemma Ends.eq_panel [Finite I] [LinearOrder I] {o : Ends I} {E : Edge b.u} {P : Panel b I}
    (h : P.cuts = [o.cut E]) : P = o.panel E :=
  Panel.ext h

omit [Finite I] [LinearOrder I] in
@[simp] lemma Ends.panel_flip [Finite I] [LinearOrder I] (o : Ends I) (E : Edge b.u) :
    o.flip.panel E.flip = o.panel E := by simp [panel]

structure Slick (b : Budget α) (o : Ends I) (E : Edge b.u)
    (p : Cut (OTb b I)) : Prop where
  fee (i : α) : Fee (E.w i) (E.ε i) o.x o.y (p.val.eval i)
  clears (j : I) : j ∈ o.set → ∀ t : Span b.u,
    ∃ r : Cut (Ctrl b.u Pole), mass r.val = t.val ∧
      ((o.panel E).cons (unaryCut j r)).Clears p


lemma Ends.safe_x (o : Ends I) (E : Edge b.u) (r) :
    ((o.panel E).cons (unaryCut o.x r)).Safe :=
  (Panel.safe_contact (p:=o.cut E) (.seam o.ne _ r)).subperm (List.Perm.swap ..).subperm

lemma Ends.safe_pin (hj : j ∈ o.set) (E : Edge b.u) (r) :
    ((o.panel E).cons (unaryCut j r)).Safe := by
  obtain h|h := hj
  · rw [h]; exact o.safe_x E r
  · rw [← o.panel_flip E, Set.mem_singleton_iff.mp h]
    exact o.flip.safe_x E.flip _

namespace Ends

lemma guard_of_rule
    {g} (h : FrameRule (o.cut E) p g) :
    ((o.panel E).cons p).Guard g :=
  (Panel.guard_rule h).subset (List.Perm.swap ..).subset

lemma safe_of_rule {g} (h : FrameRule (o.cut E) p g) :
    ((o.panel E).cons p).Safe :=
  (Panel.safe_rule h).subperm (List.Perm.swap ..).subperm

lemma guard_of_guides {a c : Span b.u} (h : Guides E.s a.val c.val) :
    ((o.panel E).cons (archMark o.x a)).Guard (archMark o.y c) :=
  guard_of_rule (h.rule ..)

omit [Finite I] [LinearOrder I] in
lemma forall_ends [Finite I] [LinearOrder I] {o : Ends I} (K : I → Prop) :
    (∀ i ∈ o.set, K i) ↔ K o.x ∧ K o.y := by simp [set]

lemma armed_x (o : Ends I) (E : Edge b.u) (a) :
    ((o.panel E).cons (archMark o.x a)).Armed o.set := by
  rw [Panel.Armed,forall_ends]
  have hn : 0 ≤ 2*a.val+1 :=
    add_nonneg (mul_nonneg (by norm_num) a.2) zero_le_one
  exact ⟨⟨a, Panel.guard_mem (by simp)⟩,⟨⟨_,hn⟩,guard_of_guides (E.guides_simple a.2)⟩⟩

lemma armed (hj : j ∈ o.set) (E : Edge b.u) (a) :
    ((o.panel E).cons (archMark j a)).Armed o.set := by
  revert j
  rw [forall_ends]
  constructor
  · exact o.armed_x E _
  · rw [← o.panel_flip E,← o.set_flip]
    exact o.flip.armed_x E.flip _

end Ends

lemma Ends.safe_arch (hj : j ∈ o.set) (E : Edge b.u) (a) :
    ((o.panel E).cons (archMark j a)).Safe := by
  rw [archMark_eq]
  exact o.safe_pin hj E _

lemma Slick.of_guards
    (hs : ((o.panel E).cons p).Safe)
    (hg : ∀ j ∈ o.set, ∃ g, ((o.panel E).cons p).Guard (unaryCut j g))
    (hf : ∀ i, Fee (E.w i) (E.ε i) o.x o.y (p.val.eval i)) :
    Slick b o E p := by
  refine ⟨hf,fun j hj t => ?_⟩
  obtain ⟨g,hg⟩ := hg j hj
  obtain ⟨r,hr,h,hm⟩ := PoleSite.fresh g.2 t.2
  exact ⟨⟨r,hr⟩,hm,(hg.apart hs h).rotate hs (o.safe_pin hj E _)⟩

omit [Finite I] [LinearOrder I] in
lemma small_fee [Finite I] [LinearOrder I] {o : Ends I} {E : Edge b.u} {j : I}
    (hj : j ∈ o.set) (f : Cut (Ctrl b.u Pole))
    (hm : mass f.val ≤ 10*E.ε) (i : α) :
    Fee (E.w i) (E.ε i) o.x o.y ((unaryCut j f : Cut (Tw b.u I)).val.eval i) := by
  change Fee _ _ _ _ ((Twist.unary _ _).eval i)
  rw [Twist.eval_unary]
  exact Fee.unary (E.ε_nonneg i) (E.w_nonneg i) hj (f.2 i) (hm i)

lemma Slick.arch (hj : j ∈ o.set) (a) (h : a.val ≤ 10*E.ε) :
    Slick b o E (archMark j a) := by
  refine of_guards (o.safe_arch hj E a) (fun i hi => ?_) ?_
  · obtain ⟨c,hc⟩ := o.armed hj E a i hi
    rw [archMark_eq i] at hc
    exact ⟨_,hc⟩
  · rw [archMark_eq]
    apply small_fee hj
    simpa

lemma Panel.Armed.clears_finite {V} (ha : P.Armed V) (hp : P.Safe) (hj : j ∈ V)
    (f : Cut (Ctrl b.u Pole)) (hf : ∀ i, apart (f.val i) Pole.H) :
    P.Clears (unaryCut j f) := by
  obtain ⟨c,hc⟩ := ha j hj
  rw [archMark_eq] at hc
  apply hc.apart hp
  intro i
  change apart (heftPole _ _ _ i) _
  rw [heftPole_apply]
  intro x
  rcases hf i x with h|h
  · exact .inr h
  · exact .inl (mul_eq_zero_of_right _ h)

lemma Slick.finite (hj : j ∈ o.set)
    (f : Cut (Ctrl b.u Pole)) (hf : ∀ i, apart (f.val i) Pole.H)
    (hm : mass f.val ≤ 10*E.ε) :
    Slick b o E (unaryCut j f) := by
  refine ⟨small_fee hj _ hm,fun i hi c => ?_⟩
  have h := (o.armed hi E c).clears_finite (o.safe_arch hi E c) hj f hf
  rw [archMark_eq] at h
  exact ⟨_,by simp,h⟩


variable {δ : Ctrl b.u ℝ}

omit [Finite I] [LinearOrder I] in
lemma Ends.rule_cross [Finite I] [LinearOrder I] {E : Edge b.u}
    (o : Ends I) {z : Cut (Ctrl b.u Seam)}
    (hz : Seam.Short b.u z.val) (ha : apart E.s z.val) :
    ∃ g, FrameRule (o.cut E) (o.seam z) (unaryCut o.y g) := by
  obtain ⟨g,hg⟩ := RefinesPole.exists_costEdges_ctrl Pole
    (s:=⟨E.s,E.nonneg⟩) (t:=z) E.short hz ha
  exact ⟨g, .costEdges o.ne E.short hz ha hg⟩

lemma Ends.rule_pad (hj : j ∈ o.set) (Z : E.Pad δ) :
    ∃ g, FrameRule (o.cut E) (o.pad Z) (unaryCut j g) := by
  revert j
  rw [forall_ends]
  constructor
  · rw [← o.cut_flip E,pad,seam,← seamCut_rev]
    exact o.flip.rule_cross Z.short.rev (SeamSite.apart_rev Z.apart)
  · exact o.rule_cross Z.short Z.apart

lemma Ends.safe_pad (o : Ends I) (Z : E.Pad δ) :
    ((o.panel E).cons (o.pad Z)).Safe :=
  safe_of_rule (o.rule_pad o.x_mem Z).choose_spec

lemma Slick.pad (o : Ends I) (Z : E.Pad δ) :
    Slick b o E (o.pad Z) := by
  refine of_guards (o.safe_pad Z)
    (fun _ hj => (o.rule_pad hj Z).imp fun _ => Ends.guard_of_rule) (fun i => ?_)
  change Fee _ _ _ _ ((Twist.pair _ _ _).eval i)
  rw [Twist.eval_pair]
  exact Z.fee i o.ne

end BSD.P4.Short

namespace BSD.P4.Short
open P2 Log SharedCat
open scoped List

variable {α I K : Type} [Finite I] [LinearOrder I]
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {b : Budget α} {o : Ends I}
    {A : Net.Walls α K} {B : Net.Walls α I} {n : α × ℕ → ℕ}
    {E : Edge b.bump.u} {p : Cut (OTb b.bump I)} {P : Panel b.bump I}
    {w : α × ℕ → Wrd I}
    {x y : OTb b.bump I} {m : Cost b I}

lemma Slick.propel (h : Slick b.bump o E p) :
    Propel o E R B (o.panel E) (fun i => .id (w i)) p.val := by
  refine ⟨h.fee,fun _ _ => Transfer.refl ..,
    fun s => ⟨allowed_id (map_nonneg _ p.2),fun j hj => Allowed.fast_sonde (fun t => ?_)⟩⟩
  obtain ⟨r,hr,hc⟩ := h.clears j hj t
  exact ⟨r,hr,hc.fast s _⟩

namespace Echo
variable (e : Echo Φ b A B n) (gust : Gust b n E) (hw : Meter b w m)
include gust hw

lemma rise (cut : P.cuts = [o.cut E]) (slick : Slick b.bump o E p)
    (c : Coast (rate₀ b) o E x m)
    (top : x+p.val = y) (f : Step R B x P y P) :
    IsIso (e.F.map (f.arrow w)) := by
  obtain rfl := Ends.eq_panel cut
  have h := e.spin gust hw hw.ctrl c rfl slick.propel top
  rwa [Vote.arrow_id _ f.le] at h

lemma hush_speed (slick : Slick b.bump o E p)
    (safe : ((o.panel E).cons p).Safe)
    (hot : Hot (rate₀ b) ∅ x m [p,o.cut E]) :
    e.Hush w x ((o.panel E).cons p) := by
  have add : x-p.val + p.val = x := sub_add_cancel ..
  have f : Stripe (x-p.val) x (o.panel E) (o.panel E) ((o.panel E).cons p) :=
    QSlot.Stripe.cut add
  have ses := f.ses (safe.regular R B) (hw.lit (.empty safe.tail) hot.sub)
  exact (ses.map e.F).isIso_f_iff.mp
    (e.rise gust hw rfl slick ⟨hot.sub.enlarge (Set.empty_subset _)⟩ add _)

lemma spent_speed (slick : Slick b.bump o E p)
    (hp : [p,o.cut E] <+~ P.cuts)
    (h : Body m x P) :
    e.Spent w m x P := by
  refine ⟨h,?_⟩
  obtain ⟨V,c,hot⟩ := h
  apply e.hush_above (P:= (o.panel E).cons p) hw c hp hot
  intro d hd
  exact e.hush_speed gust hw slick
    (c.safe.subperm hp) hd

end Echo
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
