module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JetsPerform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.JetsTransmitter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Descended

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SplitLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SupportSplit

/-!
# Unary and rectangular lift of jet splittings

Match jet intersections in stage tests with privacy groups on label objects;
lift by two-way dispatch. This gives support from observability of jets,
and tidiness from good dispatch.

The same lift works to extend over all spectators. We include an integral
form of the jet conditions at this generality.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat Log Box P3 Jets Probe Probe.Stone
open FM hiding R

variable (R : Realization)

namespace LiftImpl

theorem admits_iff [R.World] {x : ℝ} (f : R.Operator x) (d : Pole) :
    f.Admits d ↔ ∀ (m : ℕ) [NeZero m], (R.stage x m).Allows (R.perform x m f) d := by
  constructor
  · rintro ⟨g,rfl⟩ m _ p z hz
    obtain ⟨y,rfl⟩ := ((R.stage x m).W.mem_span ..).mp hz
    rw [perform_emb _ _ _ g le_rfl]
    exact (R.stage x m).W.emb_mem_span _
  obtain ⟨e, le, g, rfl⟩ : ∃ e, d ≤ e ∧ f.Admits e := by
    induction f using Motion.inductionOn with | motion e f =>
    exact ⟨d ⊔ e, le_sup_left, _, f.relax_motion le_sup_right⟩
  intro h
  have := (R.binary_sWire x).monic
  apply g.admits_of_factor le
  intro p
  let l := add_le_add_right le p
  obtain ⟨⟨r⟩⟩ := Lens.go_splitMono (R.binary_sWire x) l
  use g.app p _ le_rfl ≫ r.retraction
  apply Proj.Hom.raw_ext
  apply R.bitTest_ext
  intro m hm
  apply ap_ext
  intro z
  let W := (R.stage x m).W
  obtain ⟨y,hy⟩ := (W.mem_span ..).mp (h m p _ (W.emb_mem_span z))
  change El ((R.bitTest m).obj ((R.sWire x).obj (p+d)).raw) at y
  have hl : ap ((R.bitTest m).map ((R.sWire x).go l).raw) y =
      ap ((R.bitTest m).map (g.app p _ le_rfl).raw) z :=
    W.emb_injective _ ((W.emb_incl l y).trans (hy.trans (R.perform_emb ..)))
  rw [Proj.Hom.raw_comp, Proj.Hom.raw_comp, Functor.map_comp, Functor.map_comp, ap_comp,
    ap_comp, ← hl, ← ap_comp _ _ y, ← Functor.map_comp, ← Proj.Hom.raw_comp, r.id,
    Proj.Hom.raw_id, (R.bitTest m).map_id, ap_id]
  rfl

variable {D E F : R.Rect} {x : ℝ} {A B : Job}
open Classical

theorem job_insert (z : JetIndex × ℝ) :
    R.jobField E x (insert z A) = R.jetAt E x z.1 z.2 ⊓ R.jobField E x A := by
  rw [jobField, Finset.inf_insert, inf_left_comm]; rfl

theorem rect_inf_job [R.World] (l : D ≤ E) (x A) :
    R.rect D ⊓ R.jobField E x A = R.jobField D x A := by
  induction A using Finset.induction_on with
  | empty => simp [jobField, inf_eq_left.mpr (R.rect_mono l)]
  | @insert z A _ ih =>
      rw [job_insert, job_insert, ← ih, ← R.rect_inf_jetAt l]
      ac_rfl

theorem observable [R.World] (m : ℕ) [NeZero m] {s : Set ℝ}
    (hx : x ∈ s) (hE : On s E) (A : Job) :
    R.Observable m s ((R.jobField E x A).up.group R.q.up (CoeffMod.cyc m)) := by
  induction A using Finset.induction_on with
  | empty =>
      rw [jobField, Finset.inf_empty, inf_top_eq]
      exact R.observable_rect m E hE
  | @insert z A _ ih =>
      rw [job_insert, Privacy.up_inf, Privacy.group_inf (Privacy.up_mono (R.q_le_jobField ..))]
      exact Observable.inf (R.observable_jet m E hE hx _ _ _ _ _) ih

open Subobject

section
variable (m : ℕ) [NeZero m] (f g : R.rectW.obj D ⟶ R.rectW.obj E)

theorem bitOut :
    ((R.bitTest m).map f).hom ≫ R.bitEmbed m E =
      (R.evalRect (CoeffMod.cyc m) D).hom ≫ R.readOut f m := by
  rw [bitTest_map, bitEmbed, evalRect_read_assoc]; rfl

theorem image_bitOut :
    imageSubobject (R.readOut f m) =
    R.bitPut m (imageSubobject ((R.bitTest m).map f)) := by
  symm
  rw [bitPut, ambient_image, ← push_top, ← push_comp, bitOut, push_top, image_comp_epi]

theorem sub_bitOut : R.readOut (g-f) m = R.readOut g m - R.readOut f m := by
  rw [← cancel_epi (R.evalRect (CoeffMod.cyc m) D).hom, Preadditive.comp_sub,
    ← bitOut, ← bitOut, ← bitOut]
  rw [bitTest_map, bitTest_map, bitTest_map, Functor.map_sub, Preadditive.sub_comp]

abbrev field (E x A) :=
  R.bitField m E (R.jobField E x A)

theorem image_field_iff (A : Job) :
    imageSubobject (R.readOut f m) ≤ (R.jobField E x A).up.group R.q.up (ZMod m) ↔
      ∀ z, ap ((R.bitTest m).map f) z ∈ field R m E x A := by
  change _ ≤ Privacy.group _ _ (CoeffMod.cyc m) ↔ _
  rw [image_bitOut, ← R.bitPut_field _ (R.jobField_le_rect ..), bitPut_le_iff, FM.le_iff]
  simp

end

variable {R}
  {f g f' : R.rectW.obj D ⟶ R.rectW.obj E}

variable (R x)

def Agrees (A B : Job) (g f : R.rectW.obj D ⟶ R.rectW.obj E) : Prop :=
  ∀ (m : ℕ) [NeZero m] z,
    ap ((R.bitTest m).map f) z ∈ field R m E x A ∧
    ap ((R.bitTest m).map g) z - ap ((R.bitTest m).map f) z ∈ field R m E x B

structure Ask (A B : Job) (g : R.rectW.obj D ⟶ R.rectW.obj E) : Prop where
  apart (m : ℕ) [NeZero m] : Disjoint (field R m E x A) (field R m E x B)
  cover (m : ℕ) [NeZero m] :
    imageSubobject ((R.bitTest m).map g) ≤ field R m E x A ⊔ field R m E x B

variable {R x}

theorem Agrees.ask (h : Agrees R x A B g f)
    (d : ∀ (m : ℕ) [NeZero m], Disjoint (field R m E x A) (field R m E x B)) :
    Ask R x A B g := by
  refine ⟨d, fun m _ => ?_⟩
  simp only [FM.le_iff, mem_imageSubobject, FM.mem_sup]
  rintro _ ⟨z,rfl⟩
  exact ⟨_, (h m z).1, _, (h m z).2, add_sub_cancel ..⟩

theorem Agrees.pre (k : R.rectW.obj F ⟶ R.rectW.obj D)
    (h : Agrees R x A B g f) : Agrees R x A B (k ≫ g) (k ≫ f) := by
  intro m _ z
  rw [Functor.map_comp, Functor.map_comp, ap_comp, ap_comp]
  exact h m _

theorem pull_field [R.World] (l : E ≤ F) (m : ℕ) [NeZero m] :
    (field R m F x A).pull ((R.bitTest m).map (inc R.rectW l)) = field R m E x A := by
  rw [field, pull_bitField, ← bitField_crop, rect_inf_job R l]

theorem Agrees.post [R.World] (l : E ≤ F) (h : Agrees R x A B g f) :
    Agrees R x A B (g ≫ inc R.rectW l) (f ≫ inc R.rectW l) := by
  intro m _ z
  rw [Functor.map_comp, Functor.map_comp, ap_comp, ap_comp, ← map_sub]
  simpa only [← mem_pull ((R.bitTest m).map (inc R.rectW l)), pull_field] using (h m z)

theorem Agrees.dispatch (h : Agrees R x A B g f) :
    R.Dispatch D E g f (R.jobField E x A) (R.jobField E x B) where
  first m _ := (image_field_iff ..).mpr fun z => (h m z).1
  second m _ := by
    rw [← sub_bitOut, image_field_iff, Functor.map_sub]
    intro z
    rw [ap_sub]
    exact (h m z).2

theorem Ask.separated (h : Ask R x A B g) (m : ℕ) [NeZero m] :
    (R.jobField E x A).up.group R.q.up (ZMod m) ⊓
    (R.jobField E x B).up.group R.q.up (ZMod m) = ⊥ := by
  have le := congrArg (R.bitPut m) (h.apart m).eq_bot
  rwa [bitPut_inf, bitPut_bot, bitPut_field _ _ (R.jobField_le_rect ..),
    bitPut_field _ _ (R.jobField_le_rect ..)] at le

theorem Ask.witness (h : Ask R x A B g) :
    R.SplitWitness D E g (R.jobField E x A) (R.jobField E x B) where
  left := R.jobField_le_rect ..
  right := R.jobField_le_rect ..
  apart := by
    have q := Privacy.up_mono (R.q_le_jobField E x B)
    apply le_antisymm _ (le_inf (Privacy.up_mono (R.q_le_jobField ..)) q)
    rw [← Privacy.group_le_group (M := ZMod 2) le_rfl, Privacy.group_self,
      Privacy.group_inf q, h.separated]
  range m _ := by
    rw [image_bitOut]
    have le := (R.bitPut_le_iff m).mpr (h.cover m)
    rwa [bitPut_sup, bitPut_field _ _ (R.jobField_le_rect ..),
      bitPut_field _ _ (R.jobField_le_rect ..)] at le

namespace Ask

variable {l : D ≤ E} (h : Ask R x A B (inc R.rectW l))

def ans := h.witness.solution

theorem agrees : Agrees R x A B (inc R.rectW l) h.ans := by
  intro m _ z
  have t := h.witness.solves
  refine ⟨(image_field_iff ..).mp (t.first m) z, ?_⟩
  rw [← ap_sub, ← Functor.map_sub]
  apply (image_field_iff ..).mp
  rw [sub_bitOut]
  exact t.second m

theorem unique (ok : Agrees R x A B (inc R.rectW l) f) : f = h.ans :=
  Dispatch.unique h.witness ok.dispatch h.witness.solves

theorem over [R.World] {s : Set ℝ} (hx : x ∈ s) (hE : On s E)
    (hg : (inc R.rectW l).over (R.palette s)) : h.ans.over (R.palette s) := by
  apply R.split_over hE hE _ (inc R.rectW l) hg
  intro m _
  refine ⟨_, _, observable R m hx hE A, observable R m hx hE B, h.separated m,
    h.witness.solves.first m, ?_⟩
  change imageSubobject (R.readOut h.ans m - R.readOut (inc R.rectW l) m) ≤ _
  rw [← sub_bitOut, image_field_iff]
  intro z
  rw [Functor.map_sub, ap_sub, ← neg_sub]
  exact (submodule _).neg_mem (h.agrees m z).2

end Ask

/-- Split along an inclusion of rectangles. -/
structure Step (R : Realization) (x : ℝ) (A B : Job) (D E : R.Rect) : Prop where
  le : D ≤ E
  ask : Ask R x A B (inc R.rectW le)

theorem trans (l : D ≤ E) (k : E ≤ F) :
    inc R.rectW l ≫ inc R.rectW k = inc R.rectW (l.trans k) := by
  rw [inc, inc, ← Functor.map_comp]; rfl

namespace Step
variable (a : Step R x A B D E)

theorem pre (l : F ≤ D) (b : Step R x A B F E) :
    inc R.rectW l ≫ a.ask.ans = b.ask.ans :=
  b.ask.unique (by simpa only [trans] using a.ask.agrees.pre (inc R.rectW l))

variable [R.World]

theorem post (l : E ≤ F) (b : Step R x A B D F) :
    a.ask.ans ≫ inc R.rectW l = b.ask.ans :=
  b.ask.unique (by simpa only [trans] using a.ask.agrees.post l)

include a in
theorem pad (l : E ≤ F)
    (h : ∀ (m : ℕ) [NeZero m], Disjoint (field R m F x A) (field R m F x B)) :
    Step R x A B D F :=
  ⟨a.le.trans l, by simpa only [trans] using (a.ask.agrees.post l).ask h⟩

theorem over {s : Set ℝ} (hx : x ∈ s) (u : On s D) (v : On s E) :
    a.ask.ans.over (R.palette s) :=
  a.ask.over hx v (R.supported.move u v a.le).raw_over
end Step

variable [R.World] {d p q : Pole}

abbrev SplitHere (R : Realization) [R.World] (D : R.Rect) (x : ℝ) (A B : Job) (d : Pole) : Prop :=
  ∀ (m : ℕ) [NeZero m], (R.theatreWith D x m).Split A B d

namespace SplitHere
variable (h : SplitHere R D x A B d)
include h

theorem apart (p : Pole) (m : ℕ) [NeZero m] :
    Disjoint (field R m (D.update x p) x A) (field R m (D.update x p) x B) := by
  have := (Stage.disjoint_kernel_iff ..).mp (h m).disjoint p
  rw [theatreWith_cut, theatreWith_cut] at this
  exact this

theorem first (p : Pole) : Step R x A B (D.update x p) (D.update x (p+d)) where
  le := update_le_update_iff.mpr (le_add_of_nonneg_right (h 1).nonneg)
  ask := by
    refine ⟨h.apart _, fun m _ => ?_⟩
    have := (h m).cover p
    rw [theatreWith_cut, theatreWith_cut] at this
    exact this

theorem step (l : p+d ≤ q) :
    Step R x A B (D.update x p) (D.update x q) :=
  (h.first p).pad (update_le_update_iff.mpr l) (h.apart _)

end SplitHere

/-- Criterion for lifting from unary steps. -/
theorem sat_factors (g : Sat (R.sWire x) (R.sWire x) d)
    (s : SplitHere R .base x A B d)
    (h : ∀ p, (g.app p _ le_rfl).raw = (s.first p).ask.ans) :
    R.JetFactors x g.motion A B := by
  let h0 : R.JetSplit x A B d := s
  intro m _
  refine ⟨(h0 m).disjoint, fun z => ?_, fun z => ?_⟩
  · obtain ⟨p,y,rfl⟩ := (R.stage x m).W.exists_emb z
    rw [perform_emb _ _ _ g le_rfl, h, Stage.emb_mem_kernel, stage_cut]
    exact ((s.first p).ask.agrees m y).1
  · obtain ⟨p,y,rfl⟩ := (R.stage x m).W.exists_emb z
    have le : p ≤ p+d := le_add_of_nonneg_right (h0 m).nonneg
    rw [perform_emb _ _ _ g le_rfl, h, ← (R.stage x m).W.emb_incl le y, ← map_sub,
      Stage.emb_mem_kernel, stage_cut]
    exact ((s.first p).ask.agrees m y).2

theorem factors (h : R.JetSplit x A B d) : ∃ f, R.JetFactors x f A B := by
  let s : SplitHere R .base x A B d := h
  let g : Sat (R.sWire x) (R.sWire x) d := {
    app p q l := RawOver.liftHom _
      ((s.step l).over (Set.mem_singleton x)
        ((R.singleSlice x).onBox p) ((R.singleSlice x).onBox q))
    pre f l := Proj.Hom.raw_ext ((s.step l).pre (R.single_mono x f.le)
      (s.step ((add_le_add_left f.le _).trans l)))
    post l f := Proj.Hom.raw_ext ((s.step l).post (R.single_mono x f.le) (s.step (l.trans f.le))) }
  exact ⟨_, sat_factors g s (fun _ => rfl)⟩

/-! ## Tidiness -/

theorem app_agrees {f : R.Operator x} (hf : R.JetFactors x f A B)
    {g k : Sat (R.sWire x) (R.sWire x) d}
    (hk : k.motion = f * g.motion)
    (l : p+d ≤ q) :
    Agrees (D := single x p) (E := single x q)
      R x A B (g.app p q l).raw (k.app p q l).raw := by
  intro m _ z
  have eq := R.perform_emb x m k l z
  rw [hk, map_mul, Module.End.mul_apply, R.perform_emb x m g l] at eq
  obtain ⟨ha,hb⟩ := ((hf m).eq_iff ..).mp eq
  rw [Stage.emb_mem_kernel, stage_cut] at ha
  rw [← map_sub, Stage.emb_mem_kernel, stage_cut] at hb
  exact ⟨ha,hb⟩

theorem factors_apart {f : R.Operator x} (hf : R.JetFactors x f A B)
    (m : ℕ) [NeZero m] :
    Disjoint (field R m (single x p) x A) (field R m (single x p) x B) := by
  have := (Stage.disjoint_kernel_iff ..).mp (hf m).disjoint p
  rw [stage_cut, stage_cut] at this
  exact this

theorem tidy_agrees {ι : Type} {b : Budget ι} {x : ι → ℝ} {d : ι → Pole}
    {f : ∀ i, R.Operator (x i)} {A B : ι → Job}
    {g k : ∀ i, Sat (R.sWire (x i)) (R.sWire (x i)) (d i)}
    (hf : ∀ i, R.JetFactors (x i) (f i) (A i) (B i))
    (hg : TidySat R.plot b g)
    (hk : ∀ i, (k i).motion = f i * (g i).motion) :
    TidySat R.plot b k := by
  refine ⟨hg.width, ?_⟩
  intro J r c le p q hp hq l
  have h (j : J) := app_agrees (hf (r j)) (hk (r j)) (l j)
  exact R.good_dispatch (Fast.single _ hp) (Fast.single _ hq)
    (hg.app' r le hp hq l)
    (fun j => ((h j).ask (factors_apart (hf (r j)))).witness)
    (fun j => (h j).dispatch)

variable (R)

public theorem lift : R.JetLift where
  admits_iff := admits_iff R
  factors := factors
  tidy {ι b x A B f g d} hf hg hd ha := by
    obtain ⟨e,he,g',heq,hg⟩ := hg
    let t (i) := e i + (d i)⁺
    have ha' (i) : (f i * g i).Admits (t i) :=
      (ha i).mono ((le_posPart _).trans (le_add_of_nonneg_left (he i)))
    refine ⟨t, fun i => add_nonneg (he i) (posPart_nonneg _), _,
      fun i => Motion.repr_motion _ (ha' i), ?_⟩
    apply tidy_agrees hf (hg.relax (hg.width.add hd) fun i => le_add_of_nonneg_right (posPart_nonneg _))
    intro i
    rw [Motion.repr_motion, Sat.relax_motion, heq]

/-! ## Rectangular extension -/

variable {R}

section Integral
open CoeffMod
variable {V : R.sat.C}
variable (a : Step R x A B D E)
  (z : ((R.label D).obj (cyc 0)) V)

section
omit [R.World]

abbrev part (R : Realization) (D x A) :=
  ((R.jobField D x A).up.group R.q.up (ZMod 0)).part

theorem Step.hit : part R E x A (R.readOut a.ask.ans 0 z) :=
  (factors_part _ _).mp (image_le_iff.mp (a.ask.witness.solves.first_int a.ask.witness)) z

theorem Step.residual :
    part R E x B (R.embed D (cyc 0) z - R.readOut a.ask.ans 0 z) := by
  rw [← readOut_inc a.le, ← RAb.sub_apply]
  exact (factors_part _ _).mp (image_le_iff.mp (a.ask.witness.solves.second_int a.ask.witness)) z

end

theorem Step.kernel :
    R.readMod a.ask.ans 0 z = 0 ↔ part R D x B (R.embed D (cyc 0) z) := by
  have hz : ((R.rect D).up.group R.q.up (ZMod 0)).part (R.embed D (cyc 0) z) :=
    arrow_part (R.labels D (cyc 0)) z
  have h := a.ask.witness
  rw [part, ← rect_inf_job R a.le, Privacy.up_inf, Privacy.group_inf h.quiet_second,
    part_inf, RAb.Part.inf_apply, and_iff_right hz]
  constructor
  · intro eq
    have := a.residual z
    rw [readOut, RAb.comp_apply, eq, PreAb.Hom.app_zero, sub_zero] at this
    exact this
  · intro ht
    apply (RAb.mono_iff (R.embed E (cyc 0))).mp (by infer_instance) V
    dsimp only
    rw [PreAb.Hom.app_zero]
    change R.readOut a.ask.ans 0 z = 0
    have y : part R E x B (R.readOut a.ask.ans 0 z) := by
      simpa using (isGroup_part _).sub ht (a.residual z)
    rw [← RAb.Part.bot_apply, ← part_bot, ← Privacy.group_of_le h.apart.le,
      Privacy.group_inf h.quiet_second, part_inf, RAb.Part.inf_apply]
    exact ⟨a.hit z, y⟩

end Integral

public structure Signal (R : Realization) [R.World] {x d} (A B : Job)
    (T : R.Transmitter x d) : Prop where
  unary : R.JetFactors x T.unary.motion A B
  kernel {D E : R.Rect} (h : Owes x d D E) {V : R.sat.C} (z : (R.labels D ℤ : R.sat.RAb) V) :
    (R.readLabel (T.app D E h)).app EW.Z z = 0 ↔
      ((R.jobField D x B).up.group R.q.up ℤ).part ((R.labels D ℤ).arrow z)
  residual {D E : R.Rect} (h : Owes x d D E) {V : R.sat.C} (z : (R.labels D ℤ : R.sat.RAb) V) :
    ((R.jobField E x B).up.group R.q.up ℤ).part
      ((R.labels D ℤ).arrow z -
        (R.labels E ℤ).arrow ((R.readLabel (T.app D E h)).app EW.Z z))
  hit {D E : R.Rect} (h : Owes x d D E) {V : R.sat.C} (z : (R.labels D ℤ : R.sat.RAb) V) :
    ((R.jobField E x A).up.group R.q.up ℤ).part
      ((R.labels E ℤ).arrow ((R.readLabel (T.app D E h)).app EW.Z z))

public theorem signal (h : ∀ D (m : ℕ) [NeZero m], (R.theatreWith D x m).Split A B d) :
    ∃ T : R.Transmitter x d, Signal R A B T := by
  change ∀ D, SplitHere R D x A B d at h
  have step {D E : R.Rect} (a : Owes x d D E) : Step R x A B D E := by
    have s := (h D).first (D x)
    rw [update_eq_self] at s
    refine s.pad (owes_iff.mp a) ?_
    have t := (h E).apart (E x)
    rw [update_eq_self] at t
    exact t
  let T : R.Transmitter x d := {
    app _ _ a := (step a).ask.ans
    support a := (step a).over
    pre l a := (step a).pre l (step (a.pre l))
    post a l := (step a).post l (step (a.post l)) }
  exact ⟨T, sat_factors _ (h _) (fun _ => rfl),
    fun a => (step a).kernel, fun a => (step a).residual, fun a => (step a).hit⟩

end LiftImpl

open LiftImpl

public theorem JetFactors.descended {R : Realization} [R.World]
    {x : ℝ} {A B : Job} {d p q : Pole}
    {k : Sat (R.sWire x) (R.sWire x) d}
    (hf : R.JetFactors x k.motion A B) (hd : 0 ≤ d) (l : p+d ≤ q) :
    R.Descended (D := single x p) (E := single x q) (k.app p q l).raw := by
  have le := (le_add_of_nonneg_right hd).trans l
  have h : Agrees R x A B (inc R.rectW (R.single_mono x le)) (k.app p q l).raw :=
    app_agrees (g := (Sat.id _).relax hd) (k := k) hf
      (by rw [Sat.relax_motion]; exact (mul_one _).symm) l
  have a := h.ask (factors_apart hf)
  rw [a.unique h]
  exact a.witness.descended

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
