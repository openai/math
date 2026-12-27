module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtGate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Mute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Touch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SensorFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap

/-! Marker links and the two-topping pushout. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 BSD.Bound Log Real

variable {α : Type} {R : Realization} [R.World] {N : Model R} {b : Budget α}
variable {P : Stage N} {B : α → AxBlock ℝ Ax}

lemma descend_square {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
    {x y : Wrd I} {ps qs : List (Cut (STw p I))} {d : STw p I}
    (f : Sat (S.slot x ps) (S.slot y ps) d) (r : S.Restr ps qs) (a c h) :
    (Γmap (S.res x r)).app a ≫ (f.descend (r x) (r y)).Γ.app a c h =
      f.Γ.app a c h ≫ (Γmap (S.res y r)).app c :=
  (sections I _).map_comp _ _ |>.symm.trans <|
    (congrArg (sections I _).map (Sat.res_descend ..)).trans ((sections I _).map_comp _ _)

namespace Stage.Pilot
variable (L : P.Pilot b B) (g : Recipe)

lemma link {p q : Cut (OTb b Ax)}
    (k : ∃ s : Short.Span b.u, Lin b.u s.val ∧ FrameRule q p (iarch z s)) :
    (∀ a, QSlot.Regular (L.sheaf g a) [q,p]) ∧ IsIso (QSlot.map [q,p] (L.up g)) := by
  obtain ⟨s,l,k⟩ := k
  have reg (a) := (N.frame (L.valid g a)).regular_pair
    (N.isPMat (L.valid ..)).toIsSheaf k
  have restr (a) : QSlot.Restr (L.sheaf g a) [iarch z s] [q,p] := by
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact (N.frame (L.valid g a)).killed_pair (N.isPMat (L.valid ..)).toIsSheaf k
  exact ⟨reg, map_iso (restr _) (restr _) (L.up_arch g l)⟩

variable (m : Glide)

lemma go_works (a) : (N.station b B).Works .glob 0 (L.go m a) :=
  (m.works _ (N.station b B) _ _ L.valid_slice).left (L.valid_ins a)

abbrev swap (a) : L.sheaf m.lo a ⟶ L.sheaf m.hi a :=
  (N.station b B).evalX0 (L.go m a)

lemma up_swap : L.up m.lo ≫ L.swap m true = L.swap m false ≫ L.up m.hi :=
  ((L.rise_works _).has.eval0_comp (L.go_works m _).has).symm.trans
    ((((L.rise_works _).comp0 (L.go_works m _)).eval0_eq
      ((L.go_works m _).comp0 (L.rise_works _)) (by simp [rise, go, word, Xword, insert, endpt])).trans
      ((L.go_works m _).has.eval0_comp (L.rise_works _).has))

lemma iso_swap (r a) : IsIso (QSlot.map (L.cuts (some r)) (L.swap m a)) := by
  rw [cuts_some, marker, ← arch_cuts]
  refine m.iso _ (N.station b B) _ _ L.valid_slice _ ?_ (L.valid_ins a)
  intro v
  convert Poly.const b.u (r.val / v.size P.seed) using 1
  funext i
  rw [span_val, Response.Scale.times_apply, Slice.exp_offset]
  field_simp

def Adds (p t q : Topping) : Prop :=
  (L.seam p).val + (L.seam t).val = (L.seam q).val

lemma start (p) : L.Adds .dry p p := by simp [Adds, L.dry]
lemma finishI : L.Adds .j .i .ij := by simp [Adds, L.ij, add_comm]
lemma finishJ : L.Adds .i .j .ij := by simp [Adds, L.ij]

end Stage.Pilot

namespace Tray
open Stage.Pilot
variable {L : P.Pilot b B} (T : Tray L)

section
variable (m : Glide) (t : Topping)

abbrev adjust (r a) := gridMap (L.swap m a) (L.cuts r) (T.wire t)

lemma adjust_pushout (r) : IsPushout
    (T.step m.lo t (some r)) (T.adjust m t (some r) false)
    (T.adjust m t (some r) true) (T.step m.hi t (some r)) := by
  have i (a) : IsIso (T.adjust m t (some r) a) := grid_iso (L.iso_swap ..) _
  refine .of_vert_isIso ⟨?_⟩
  unfold step adjust gridMap
  rw [← NatTrans.comp_app,← NatTrans.comp_app,← Γmap_comp,← Γmap_comp,
    ← QSlot.map_comp,← QSlot.map_comp,L.up_swap]

lemma ap_adjust (s : Sonde R b B) (r a) :
    (T.bunRig m.lo t a r).ap (T.bunRig m.hi t a r) (T.adjust m t r a) s =
      ((L.go_sharp s m a).fair.sat s.sense (L.marks s r)).Γ.app (T.tone s t) _
        (add_zero _).le :=
  congrFun ((L.go_works m a).has.ap_actSlot (L.slot m.lo a r)
    (L.slot m.hi a r) (T.wire t)) s

lemma strip_glide (r) :
    T.strip m.lo t r ≫ T.glide m t r =
    (T.bunRig m.lo t true r).ap (T.bunRig m.hi t true r)
      (T.adjust m t r true) ≫ T.strip m.hi t r := by
  funext s
  rw [Pi.comp_apply, Pi.comp_apply, T.ap_adjust, glide, glideSat,
    ← (L.go_sharp s m true).fair.descend .glob (L.impose s r)]
  exact descend_square ..

lemma link_glide (r : Cut ℝ) :
    (T.tagRig m.lo t (some r)).Link (T.tagRig m.hi t (some r))
      (T.glide m t (some r)) :=
  (T.badge ..).link (T.badge ..) (T.adjust_pushout m t r) (T.strip_glide ..)

end

section
variable {p t q : Topping} (g : Recipe) (h : L.Adds p t q)

include h in
lemma wire_diff : T.wire q - (L.seam t).val = T.wire p := by
  rw [wire_eq, wire_eq, ← h]
  abel

include h in
lemma wire_le : T.wire p ≤ T.wire q :=
  (T.wire_diff h) ▸ sub_le_self _ (L.seam t).2

include h in
lemma tone_le (s) : T.tone s p ≤ T.tone s q :=
  (s.tw _).monotone (T.wire_le h)

/-- Adding one topping on tags. -/
def glaze (h : L.Adds p t q) (r) : T.Tag g p r ⟶ T.Tag g q r :=
  fun s => (Γ (L.tagged s g r)).map (homOfLE (T.tone_le h s))

abbrev pour (h : L.Adds p t q) (a r) :=
  (Γ (QSlot (L.sheaf g a) (L.cuts r))).map (homOfLE (T.wire_le h))

lemma strip_glaze (r) :
    T.strip g p r ≫ T.glaze g h r =
      (T.bunRig g p true r).ap (T.bunRig g q true r) (T.pour g h true r) ≫ T.strip g q r := by
  have e : (T.bunRig g p true r).ap (T.bunRig g q true r) (T.pour g h true r) =
      fun s => (Γ (L.plain s g true r)).map (homOfLE (T.tone_le h s)) :=
    (L.slot g true r).scan.ap_up (T.wire_le h)
  rw [e]
  funext s
  exact ((Γmap (s.sense.res (L.payload s g true) (L.impose s r))).naturality
    (homOfLE (T.tone_le h s))).symm

lemma pour_pushout (r : Cut ℝ) :
    IsPushout (T.step g p (some r)) (T.pour g h false (some r))
      (T.pour g h true (some r)) (T.step g q (some r)) := by
  obtain ⟨reg,iso⟩ := L.link g (L.rule t r)
  exact seam_pushout (ps := L.cuts (some r)) (L.up g)
    (N.isPMat (L.valid ..)) (T.wire_le h) (T.wire_diff h) (reg _) (reg _)
    (T.concentrated ..) (T.concentrated ..) (T.concentrated ..) iso

lemma link_glaze (r : Cut ℝ) :
    (T.tagRig g p (some r)).Link (T.tagRig g q (some r)) (T.glaze g h (some r)) :=
  (T.badge ..).link (T.badge ..) (T.pour_pushout g h r) (T.strip_glaze g h _)

lemma lsm_glaze :
    (T.tagRig g p none).LSM (T.tagRig g q none) (T.glaze g h none) := by
  refine Rig.link_lsm ?_ (T.link_glaze g h P.long)
    (T.lsm_read g p (L.long _ _)) (T.lsm_read g q (L.long _ _))
  funext s
  exact (Γmap (s.sense.res _ (L.more s (some P.long)))).naturality _

lemma ap_port (r) :
    (T.tagRig g p r).ap (T.tagRig g q r)
      (port (L.up g) (L.cuts r) (T.wire_le h)) = T.glaze g h r :=
  (T.badge ..).ap_map (T.badge ..) _ (T.strip_glaze g h _)

lemma port_split : IsSplitMono (port (L.up g) [] (T.wire_le h)) :=
  let d : (T.tagRig g p none).Represented := (T.badge ..).represented
  (T.lsm_glaze g h).split_lift (d.ap_injective d) (T.ap_port g h none)

end

variable (g : Recipe)

private lemma fork_mv : SplitMV
    (port (L.up g) [] (T.wire_le (L.start .j)))
    (port (L.up g) [] (T.wire_le (L.start .i)))
    (port (L.up g) [] (T.wire_le L.finishI))
    (port (L.up g) [] (T.wire_le L.finishJ)) := by
  obtain ⟨reg,iso⟩ := L.link g L.fork
  have c (t a) := T.concentrated g t a none
  have := T.port_split g L.finishJ
  exact dish _ (N.isPMat (L.valid ..)) _ _ _ _
    (T.wire_diff (L.start .j)) (T.wire_diff L.finishJ) (T.wire_diff L.finishI)
    (reg _) (reg _) (c ..) (c ..) (c ..) (c ..) (c ..) (c ..) (c ..) iso
    (T.port_split g (L.start .j)) (by infer_instance)

lemma fork_lift {V} {v : Rig (saw R b B) V} {p : T.Tag g .ij none ⟶ V}
    (hj : (T.tagRig g .j none).Lift v (T.glaze g L.finishI none ≫ p))
    (hi : (T.tagRig g .i none).Lift v (T.glaze g L.finishJ none ≫ p)) :
    (T.tagRig g .ij none).Lift v p :=
  lift_of_corner (T.fork_mv g) (T.ap_port ..) (T.ap_port ..) hj hi

end Tray
end BSD.P4.Double.CoverM

/-! Cheap glide arrows. Thin contact and marker passage. -/

namespace BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Real

variable {α : Type} {R : Realization} [R.World] {N : Model R} {b : Budget α}
variable {P : Stage N} {B : α → AxBlock ℝ Ax}

open LegTwist

namespace Stage.Pilot
variable (L : P.Pilot b B) (s : Sonde R b B)

abbrev rate (t : Topping) : Cut (STw s.p Ax) :=
  edgeCut z x ((L.layer t).atIndex s.i)

abbrev bite (w : Filling) : Cut (STw s.p Ax) :=
  edgeCut z x (L.chip w s.i)

lemma pair_rate : L.rate s .pair = L.bite s .b + L.bite s .d := by
  have e : (L.layer .pair).val s.i = (L.chip .b s.i).val + (L.chip .d s.i).val := map_add ..
  apply Subtype.ext
  simp [rate, bite, Cut.atIndex, e]

lemma reg (g : Recipe) (w : Filling) : QSlot.Reg (L.tagged s g none) (L.bite s w) := by
  refine (s.sense.regular_forest (leg := true) (ps := [L.bite s w,L.band s])
    (L.payload s g true) ?_).head
  unfold bite
  rw [← edgeCut_rev]
  refine P2.Forest.perm ?_ (.swap ..)
  refine ⟨[z,x], P2.Rooted.cons_mark (.edge ne_xz (.seam _ ?_)) (.leg _ rfl) (by simp)⟩
  apply Seam.Capped.of_edge
  have h : ((w.band P.seed).spread (L.τ s.i)).Compact := Seam.plateau_compact ..
  exact ((h.right _).smul _).transpose

open Sat

lemma cheaper (g : Recipe) (w : Filling) :
    Slides (L.tagged s g none)
      ((w.leg P.seed x (L.c s.i)).val - (L.bite s w).val) (L.bite s w) := by
  have v := Sense.killed_thin (S := s.sense) (E := L.chip w s.i)
    (ps := [L.bite s w,L.band s]) (m := 1) ne_zx (hab := (L.tip.lo_lt _).le) (w.le _ _)
    (L.thin w s.i)
  rw [one_smul,one_smul] at v
  exact Slides.of_killed (L.reg _ _ _) (v
    (s.sense.killed (List.mem_cons_of_mem _ List.mem_cons_self))
    (s.sense.killed List.mem_cons_self) (L.payload s g true))

variable (m : Glide)

lemma gains (r) : (L.glideSat s m r).Gains (L.leg s m) :=
  (L.go_sharp s m true).gains .glob

lemma lower :
    ∃ f : Sat (L.tagged s m.lo none) (L.tagged s m.hi none) (-(L.rate s m.fee).val),
      f.relax (neg_nonpos.mpr (L.rate s m.fee).2) = L.glideSat s m none := by
  apply (L.gains ..).cheaper
  cases m
  · simp only [Glide.fee, leg, Glide.leg, Topping.bake, pair_rate, Nonneg.coe_add]
    rw [add_sub_add_comm]
    exact (L.cheaper ..).add (L.cheaper ..)
  · exact L.cheaper _ _ .i
  · exact L.cheaper _ _ .j

def simple := (L.lower s m).choose

def slip : (r : Option (Cut ℝ)) →
    Sat (L.tagged s m.lo r) (L.tagged s m.hi r) (-(L.rate s m.fee).val)
  | none => L.simple s m
  | some r => (L.simple s m).descend (L.more s (some r) _) (L.more s (some r) _)

lemma relax (r) :
    (L.slip s m r).relax (neg_nonpos.mpr (L.rate s m.fee).2) = L.glideSat s m r := by
  have e : (L.simple s m).relax _ = L.glideSat s m none := (L.lower s m).choose_spec
  cases r with
  | none => exact e
  | some r =>
    rw [slip, ← descend_relax, e]
    exact (L.go_sharp s m true).fair.descend .glob (L.more s (some r))

lemma seam_tw (t) :
    s.tw (.ord b Ax) (L.seam t).val = (L.rate s t).val := by
  have e := s.cuts_gate (.edge z x (L.layer t)) (.ord b Ax)
  rw [Gate.key_edge, WKey.scuts_edge, Gate.cuts_edge, Sonde.cuts,
    List.map_cons,List.map_nil,List.cons.injEq] at e
  exact congrArg Subtype.val e.1

end Stage.Pilot

namespace Tray
variable {L : P.Pilot b B} (T : Tray L)

lemma quiet_glide (m : Glide) (t r) (s) :
    Tune.Quiet (Γ (L.tagged s m.hi r)) (L.leg s m) (T.glide m t r s) :=
  (Tune.via_gain (L.gains s m r) _).mpr ⟨𝟙 _, Category.id_comp _⟩

section
variable (m : Glide) {p q : Topping} (h : L.Adds p m.fee q)

include h in
lemma paid (s) : T.tone s q + -(L.rate s m.fee).val ≤ T.tone s p := by
  rw [← sub_eq_add_neg, ← L.seam_tw, tone, tone, ← T.wire_diff h]
  let f := (STw.ofTT s.p).comp ((Dial.ord b Ax).eval s.i)
  exact (map_sub f ..).ge

def cheap (r) : T.Tag m.lo q r ⟶ T.Tag m.hi p r :=
  fun s => (L.slip s m r).Γ.app _ _ (T.paid m h s)

lemma glaze_cheap (r) :
    T.glaze m.lo h r ≫ T.cheap m h r = T.glide m p r := by
  funext s
  rw [glide, ← L.relax]
  exact (L.slip s m r).Γ.pre (homOfLE (T.tone_le h s)) (T.paid m h s)

lemma read_cheap (r) :
    T.cheap m h none ≫ T.read m.hi p r =
      T.read m.lo q r ≫ T.cheap m h (some r) :=
  funext fun s =>
    (descend_square (L.simple s m) (L.more s (some r)) _ _ (T.paid m h s)).symm

lemma link_cheap (r) :
    (T.tagRig m.lo q (some r)).Link (T.tagRig m.hi p (some r)) (T.cheap m h (some r)) :=
  (T.link_glaze m.lo h _).cancel (T.link_glide ..) (T.glaze_cheap ..)

lemma lsm_cheap :
    (T.tagRig m.lo q none).LSM (T.tagRig m.hi p none) (T.cheap m h none) :=
  Rig.link_lsm (T.read_cheap m h P.long) (T.link_cheap ..)
    (T.lsm_read _ _ (L.long _ _)) (T.lsm_read _ _ (L.long _ _))

lemma cheap_sq {p' q' t : Topping} (k : L.Adds p' m.fee q')
    (hp : L.Adds p t p') (hq : L.Adds q t q') (r) :
    T.glaze m.lo hq r ≫ T.cheap m k r = T.cheap m h r ≫ T.glaze m.hi hp r :=
  funext fun s =>
    ((L.slip s m r).Γ.pre (homOfLE (T.tone_le hq s)) (T.paid m k s)).trans
      ((L.slip s m r).Γ.post (T.paid m h s) (homOfLE (T.tone_le hp s))).symm

end

def β : T.Tag .a .ij none ⟶ T.Tag .e .dry none :=
  T.cheap .i L.finishI none ≫ T.cheap .j (L.start .j) none

lemma lsm_β : (T.tagRig .a .ij none).LSM (T.tagRig .e .dry none) T.β :=
  (T.lsm_cheap .i L.finishI).comp (T.lsm_cheap .j (L.start .j))

lemma corner_j_eq :
    T.glaze .a L.finishI none ≫ T.β =
      T.glide .i .j none ≫ T.cheap .j (L.start .j) none :=
  (Category.assoc ..).symm.trans
    (congrArg (· ≫ T.cheap .j (L.start .j) none) (T.glaze_cheap .i L.finishI none))

lemma corner_j (s) :
    Tune.Quiet (Γ (L.tagged s .e none)) (L.leg s .i)
      ((T.glaze .a L.finishI none ≫ T.β) s) := by
  rw [corner_j_eq]
  exact (T.quiet_glide .i .j none s).post (L.slip s .j none).Γ (T.paid .j (L.start .j) s)

lemma corner_i :
    T.glaze .a L.finishJ none ≫ T.β =
      T.cheap .i (L.start .i) none ≫ T.ce :=
  calc
    _ = (T.cheap .i (L.start .i) none ≫ T.glaze .c (L.start .j) none) ≫
          T.cheap .j (L.start .j) none :=
      (Category.assoc ..).symm.trans (congrArg (· ≫ T.cheap .j (L.start .j) none)
        (T.cheap_sq .i (L.start .i) L.finishI (L.start .j) L.finishJ none))
    _ = _ := (Category.assoc ..).trans
      (congrArg (T.cheap .i (L.start .i) none ≫ ·) (T.glaze_cheap .j (L.start .j) none))

lemma β_lift {V} {v : Rig (saw R b B) V} (p : T.Tag .e .dry none ⟶ V)
    (h : (T.tagRig .c .dry none).Lift v (T.ce ≫ p))
    (k : ∀ s, QSlot.inc (Γ (L.tagged s .e none)) (L.leg s .i) (T.tone s .dry) ≫ p s = 0) :
    (T.tagRig .a .ij none).Lift v (T.β ≫ p) := by
  apply T.fork_lift .a
  · rw [← Category.assoc]
    suffices (T.glaze .a L.finishI none ≫ T.β) ≫ p = 0 by
      rw [this]
      exact Rig.lift_zero ..
    funext s
    obtain ⟨f,e⟩ := T.corner_j s
    rw [Pi.comp_apply, ← e, Category.assoc, k, comp_zero]
    rfl
  · rw [← Category.assoc, corner_i]
    exact ((T.lsm_cheap .i (L.start .i)).lift.comp h).congr (Category.assoc ..).symm

end Tray
end BSD.P4.Double.CoverM

end OAI.NumberTheory.BirchSwinnertonDyer
