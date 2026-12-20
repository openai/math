module
public import OAI.NumberTheory.BSD.C13.Joint.API
public import OAI.NumberTheory.BSD.C13.Joint.Geometry
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Slot
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisInduction
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C06.Split.LabelAction
import OAI.NumberTheory.BSD.C07.Profile.Transfer
public import OAI.NumberTheory.BSD.C04.Slot.API

/-!
# Action on the spine

On slots for positive marker tuples. Define the actions by conjugating
those of the vertical module. They respect masks and renewal,
first on single-axis steps (by construction of the vertical module)
then by induction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C13.Joint
open C07 AG

variable {X : Case} {d : ℕ}

namespace Tooth

theorem fit (a : Tooth X d) : (vView X d).Fit a.val :=
  View.fit_all _ a.pos

/-- Induction on arrows between teeth. -/
theorem mark_induction [MarkAPI] [MarkRR] (hd : 0 < d)
    (P : Tooth X d → Tooth X d → MarkVal → Prop)
    (zero : ∀ a b, P a b 0)
    (add : ∀ {a b s t}, P a b s → P a b t → P a b (s+t))
    (mul : ∀ (a b c : Tooth X d) {t s}, t ∈ marks X.E (c.wt - b.wt) →
      s ∈ marks X.E (b.wt - a.wt) → P b c t → P a b s → P a c (t*s))
    (axis : ∀ (a b : Tooth X d) (y : yScope X d),
      let i := yEquiv X d y
      AxisStep i a.val b.val → ∀ {s}, s ∈ marks X.E (y.val.w (b.val i - a.val i)) → P a b s)
    (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    P a b s := by
  have hc : AxisClosed X.E {x | ∀ i, 0 < x i}
      (fun x y s => ∀ (a b : Tooth X d), a.val ∘ yEquiv X d = x →
        b.val ∘ yEquiv X d = y → P a b s) := by
    constructor
    · intro he
      have h := y_mem X (⟨0,hd⟩ : Fin d)
      rw [he] at h
      exact (Finset.notMem_empty _ h).elim
    · rintro x z _ _ _ y step s h a b rfl rfl
      refine axis a b y ?_ h
      intro j hj
      obtain ⟨k,rfl⟩ := (yEquiv X d).surjective j
      exact step k (ne_of_apply_ne _ hj)
    · rintro x y _ _ _ s t _ _ ps pt a b rfl rfl
      exact add (ps a b rfl rfl) (pt a b rfl rfl)
    · rintro x y z _ hy _ _ _ t s ht hs pt ps a c rfl rfl
      obtain ⟨b,hb⟩ : ∃ b : Tooth X d, b.val ∘ yEquiv X d = y :=
        ⟨⟨y ∘ (yEquiv X d).symm, fun i => hy _⟩, by ext; simp⟩
      subst y
      exact mul a b c ht hs (pt b c rfl rfl) (ps a b rfl rfl)
  exact hc.step (y_uniform X d).2 (fun _ _ le hx i => (hx i).trans_le (le i))
    (fun _ => a.pos _) (fun _ _ _ _ => zero _ _) hs a b rfl rfl

end Tooth


abbrev Tooth.degree (a : Tooth X d) : Herm (Fin d) ℚ := .diag a.val

variable [RFClosed] {S T : ArithSys} {G : PhaseGroup}
variable {R : Rot (S.goodEnv X.E) G} {R' : Rot (T.goodEnv X.E) G}
variable (D : Kit S X.E G (Fin d)) {K K' : ℝ} (h : D.Good K R)

namespace Spine

section

open Obj

variable (B : Box) (w : ℝ)

abbrev vertical := D.act.vertical (vView X d)
abbrev modl := D.act.slot B w (vView X d)
abbrev slot (a : Tooth X d) := D.pkt.slot a.degree B w
abbrev projection (s : Set (Z G)) (a : Tooth X d) := ((D.mask a.degree).label B w).proj s

abbrev res {B C : Box} (le : C ≤ B) (w : ℝ) (a : Tooth X d) :
    slot D B w a ⟶ᵦ slot D C w a := (D.pkt.R a.degree).res le w

abbrev srad (p : goodPrimes X.E) {w w' : ℝ} (le : w ≤ w') (a : Tooth X d) :
    slot D B w a ⟶ᵦ slot D B w' a := (D.pkt.R a.degree).srad B p le

abbrev cross (p : goodPrimes X.E) (t : ℝ) (B C : Box) (w : ℝ) (a : Tooth X d) :=
  (D.pkt.R a.degree).cross ((S.goodEnv X.E).place p) t B C w

variable [VerticalAPI]

include h

theorem scored : D.act.Scored (vView X d) :=
  h.act.scored h.pkt.toBase (vView_valid X d)

theorem good (a : Tooth X d) : (modl D B w).Good a.wt :=
  (scored D h).slot_good B w (vView_valid X d) a.fit

theorem linear : (modl D B w).IsLinear S.k :=
  (scored D h).slot_linear B w

def iso (a : Tooth X d) :
    (vertical D).eval a.wt ≅ₒ D.pkt.W a.degree :=
  (scored D h).iso a.fit

def knot (a : Tooth X d) :
    (modl D B w).eval a.wt ≅ᵦ slot D B w a :=
  (scored D h).slotIso B w a.fit

theorem knot_hom (a : Tooth X d) :
    (knot D h B w a).hom = (D.act.vertMap (vView X d) a.val).rf.slot B w := rfl

variable (a b c : Tooth X d)

def op (s : MarkVal) :
    D.pkt.W a.degree ⟶ₒ D.pkt.W b.degree :=
  (iso D h b).hom ∘ₒ (vertical D).act _ _ s ∘ₒ (iso D h a).symm.hom

def act (s : MarkVal) : slot D B w a ⟶ᵦ slot D B w b :=
  (op D h a b s).rf.slot B w

theorem iso_op (s : MarkVal) :
    (iso D h b).hom ∘ₒ (vertical D).act _ _ s =
      op D h a b s ∘ₒ (iso D h a).hom := by
  rw [op, Hom.assoc, Hom.assoc]; simp

theorem knot_act (s : MarkVal) :
    (knot D h B w b).hom ∘ᵦ (modl D B w).act _ _ s =
      act D h B w a b s ∘ᵦ (knot D h B w a).hom := by
  have e := congrArg Hom.rf (iso_op D h a b s)
  rw [Hom.rf_comp, Hom.rf_comp] at e
  exact congrArg (fun f => f.slot B w) e

theorem op_zero :
    op D h a b 0 = 0 := by simp [op]

theorem op_add (s t : MarkVal) :
    op D h a b (s+t) = op D h a b s + op D h a b t := by
  simp only [op, LexMod.act_add, Hom.add_comp, Hom.comp_add]

theorem op_mul [EncodeAPI] [stage.GradeAPI]
    {t s} (ht : t ∈ marks X.E (c.wt - b.wt)) (hs : s ∈ marks X.E (b.wt - a.wt)) :
    op D h a c (t*s) = op D h b c t ∘ₒ op D h a b s := by
  rw [op, LexMod.act_mul _ a.valid b.valid c.valid ht hs, Hom.assoc,
    ← Hom.assoc, iso_op D h b c, Hom.assoc]
  rfl

theorem op_axis (y : yScope X d)
    (step : AxisStep (yEquiv X d y) a.val b.val)
    {s} (hs : s ∈ marks X.E (y.val.w (b.val (yEquiv X d y) - a.val (yEquiv X d y)))) :
    op D h a b s = D.act.arrow y (yEquiv X d y) a.val b.val s := by
  have e : (iso D h b).hom ∘ₒ (vertical D).act _ _ s =
      D.act.arrow y (yEquiv X d y) a.val b.val s ∘ₒ (iso D h a).hom :=
    (scored D h).act a.fit b.fit (y := y) step hs
  rw [op, ← Hom.assoc, e, Hom.assoc]
  simp

theorem act_zero : act D h B w a b 0 = 0 := by
  rw [act, op_zero, Hom.rf_zero]; rfl

theorem act_add (s t : MarkVal) :
    act D h B w a b (s+t) = act D h B w a b s + act D h B w a b t := by
  rw [act, op_add, Hom.rf_add]; rfl

theorem act_res {B C : Box} (le : C ≤ B) (s : MarkVal) :
    res D le w b ∘ᵦ act D h B w a b s =
      act D h C w a b s ∘ᵦ res D le w a :=
  ((op D h a b s).rf.natural_res le w).symm

theorem act_srad (p : goodPrimes X.E) {w w' : ℝ} (le : w ≤ w') (s : MarkVal) :
    srad D B p le b ∘ᵦ act D h B w a b s =
      act D h B w' a b s ∘ᵦ srad D B p le a :=
  ((op D h a b s).rf.natural_srad B p le).symm

theorem act_cross [SlotAPI] [AC.BarePlace.EvalGap]
    (p : goodPrimes X.E) {t : ℝ} (ht : 0 < t) {B C : Box}
    (hc : CrossSpec p t B C) (s : MarkVal) :
    let z := (S.goodEnv X.E).place p
    let P := z.point t ht
    Sq (z.wrapRKHom t _ _ (cross D p t B C w a)) (z.wrapRKHom t _ _ (cross D p t B C w b))
      (P.map (act D h B w a b s)) (P.map (act D h C w a b s)) := by
  intro z P
  have ha := (h.mask a.degree).pre
  have hb := (h.mask b.degree).pre
  exact ⟨congrArg (z.wrapRKHom t _ _)
    (ha.natural_cross hb (op D h a b s).rf (ha.hasCross p hc) (hb.hasCross p hc) w).symm⟩

variable [EncodeAPI] [stage.GradeAPI]

theorem act_mul
    {t s} (ht : t ∈ marks X.E (c.wt - b.wt)) (hs : s ∈ marks X.E (b.wt - a.wt)) :
    act D h B w a c (t*s) = act D h B w b c t ∘ᵦ act D h B w a b s := by
  rw [act, op_mul _ _ _ _ _ ht hs, Hom.rf_comp]; rfl

variable [MarkAPI] [MarkRR]

theorem act_projection (hd : 0 < d) (u : Set (Z G))
    {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    Sq (projection D B w u a) (projection D B w u b)
      (act D h B w a b s).fiber (act D h B w a b s).fiber := by
  refine Tooth.mark_induction hd (fun a b s => Sq (projection D B w u a)
    (projection D B w u b) (act D h B w a b s).fiber (act D h B w a b s).fiber)
    ?_ ?_ ?_ ?_ a b hs
  · intro a b
    rw [act_zero]
    constructor; simp
  · intro _ _ _ _ ps pt
    rw [act_add]
    exact ps.hadd pt
  · intro _ _ _ _ _ ht hs pt ps
    rw [act_mul _ _ _ _ _ _ _ ht hs]
    exact ps.horiz pt
  · intro a b y i step s hs
    rw [act, op_axis D h a b y step hs]
    exact ⟨((h.mask_act _ _ _ _ B w).square u).symm⟩

end

/-! ### Compatibility with renewal -/

variable {M : (S.goodEnv X.E).Map (T.goodEnv X.E)}
variable (r : Renewal R R' M)

abbrev link (B : Box) (w : ℝ) (a : Tooth X d) :
    M.WeakLink (slot D B w a) (slot (D.reborn h r) B w a) :=
  ((D.rebornLink h r).r a.degree).slot B w

theorem rel_projection [M.F.G.Scaling] (B : Box) (w : ℝ) (u : Set (Z G)) (a : Tooth X d) :
    (link D h r B w a).fiber.relHom (link D h r B w a).fiber
      (projection D B w u a) (projection (D.reborn h r) B w u a) := by
  unfold projection
  rw [← D.rebornMask]
  exact (AddFun.Link.relLabel.of_push ((D.mask _).transfer_label _ B w)).proj u

theorem rel_act [VerticalAPI] [EncodeAPI] [stage.GradeAPI] [MarkAPI] [MarkRR]
    (h' : (D.reborn h r).Good K' R') (hd : 0 < d)
    (B : Box) (w : ℝ) (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    (link D h r B w a).fiber.relHom (link D h r B w b).fiber
      (act D h B w a b s).fiber (act (D.reborn h r) h' B w a b s).fiber := by
  refine Tooth.mark_induction hd (fun a b s =>
    (link D h r B w a).fiber.relHom (link D h r B w b).fiber
      (act D h B w a b s).fiber (act (D.reborn h r) h' B w a b s).fiber)
    ?_ ?_ ?_ ?_ a b hs
  · intro a b
    rw [act_zero, act_zero]
    exact AddFun.Link.rel_zero _ _
  · intro _ _ _ _ ps pt
    rw [act_add, act_add]
    exact ps.add pt
  · intro _ _ _ _ _ ht hs pt ps
    rw [act_mul _ _ _ _ _ _ _ ht hs, act_mul _ _ _ _ _ _ _ ht hs]
    exact pt.comp ps
  · intro a b y i step s hs
    rw [act, act, op_axis _ _ _ _ y step hs, op_axis _ _ _ _ y step hs]
    exact D.rebornMark h r _ _ _ _ B w

end Spine
end OAI.NumberTheory.BSD.C13.Joint

/-! ## Tooth modules -/

namespace OAI.NumberTheory.BSD.C13.Joint
open C07 AG

variable [RFClosed] [BagAPI]
variable {X : Case} {S T : ArithSys} {G : PhaseGroup} {e : S.Ext T}
variable {R : Rot (S.goodEnv X.E) G} {R' : Rot (T.goodEnv X.E) G}
variable (v : VerticalExt X.E (lam X) R R' (e.plus.map X.E) T.k)
variable {d : ℕ} (D : Kit S X.E G (Fin d)) {K K' : ℝ} (h : D.Good K R)

variable (h' : (D.reborn h v.renew).Good K' R')

variable (B : Box) (w : ℝ)

abbrev H (a : Tooth X d) : BLex (toothChart X) T.A :=
  v.slot (toothSlot D h B w a.val)

theorem H_exact (a : Tooth X d) : (H v D h B w a).Exact :=
  v.exact_slot _

abbrev pin (a : Tooth X d) :
    (H v D h B w a).eval 0 ≅ᵦ Spine.slot (D.reborn h v.renew) B w a :=
  v.slotIso _

theorem toothLink (a : Tooth X d) :
    v.bagLink (toothSlot D h B w a.val) = Spine.link D h v.renew B w a :=
  v.renew.bagLink_full _ _ _ _

theorem pin_fiber (a : Tooth X d) :
    (pin v D h B w a).fiber = (Spine.link D h v.renew B w a).fiber.iso :=
  (v.slotIso_fiber _).trans (congrArg (fun l => l.fiber.iso) (toothLink v D h B w a))

section
variable {B C : Box} {w w' : ℝ} {a b : Tooth X d}

abbrev genArrow (f : (Spine.slot D B w a).fiber ⟶ₒ (Spine.slot D C w' b).fiber) :
    (H v D h B w a).gen.Hom (H v D h C w' b).gen :=
  v.genHom _ _ f

theorem genArrow_sq {f g}
    (hf : (Spine.link D h v.renew B w a).fiber.relHom
      (Spine.link D h v.renew C w' b).fiber f g) :
    Sq (pin v D h B w a).fiber.hom (pin v D h C w' b).fiber.hom
      ((genArrow v D h f).eval 0) g := by
  apply v.genHom_sq
  rwa [toothLink, toothLink]

end

variable [VerticalAPI]

def bar (a b : Tooth X d) (s : MarkVal) :
    (H v D h B w a).gen.Hom (H v D h B w b).gen :=
  genArrow v D h (Spine.act D h B w a b s).fiber

theorem bar_pin [EncodeAPI] [stage.GradeAPI] [MarkAPI] [MarkRR]
    (hd : 0 < d) (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    Sq (pin v D h B w a).fiber.hom (pin v D h B w b).fiber.hom
      ((bar v D h B w a b s).eval 0)
      (Spine.act (D.reborn h v.renew) h' B w a b s).fiber :=
  genArrow_sq v D h (Spine.rel_act D h v.renew h' hd B w a b hs)

end OAI.NumberTheory.BSD.C13.Joint
