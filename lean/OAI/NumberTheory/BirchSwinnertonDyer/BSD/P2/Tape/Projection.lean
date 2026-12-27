module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Oculus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Upper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core.Grades
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GapTensor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat H

variable {A : Arith}

namespace Tape

variable {F : Level} {p q : Profile} {w : ℝ}
    {X Y Z : A.C} {s : Cut X} {t : Cut Y}

variable (T : Tape A)

/-- Leakage of the induced cut on grade `p` to `q`, after applying a probe. -/
def projection (d : Depth A) (w : ℝ) (p q : Profile) (s : Cut X) (f : X ⟶ Y) : ℝ :=
  d.gap ((sat (T.induced w p q s)).push (_ ◁ f)) (sat (T.wall w q Y))

section Gap
variable (d : Depth A)

/-- Monotone in the interval. -/
lemma gap_mono_spaces {S S' U U' : Subobject X} (a : S ≤ S') (b : U' ≤ U) :
    d.gap S U ≤ d.gap S' U' :=
  dirDist_mono (Subobject.push_mono _ a) (Subobject.push_mono _ b)

lemma gap_shift (S U V : Subobject X) (h : V ≤ U) :
    d.gap (S ⊔ V) U = d.gap S U := by
  rw [Depth.gap_eq', Depth.gap_eq', sup_assoc, sup_of_le_right h]

lemma gap_cut_le [Bundle X] {s t : Cut X} (rs : Rational s) (rt : Rational t) :
    d.gap (sat s) (sat t) ≤ dirDist s t * d.cost :=
  d.dirDist_spec_le rs rt

end Gap

variable [Shifts A] [H.Good A] {T} [T.Good]

private lemma ok [Neutral X] (hs : T.Core F s) (rs : Rational s) (g : Inc F w p q) :
    T.InducedOK F w p q s :=
  hs.inducedOK rs g.reg g.hi.reg g.le g.hi.lt

omit [Shifts A] [H.Good A] in
private lemma gap_transport_aux (f : X ⟶ Y) (g : Y ⟶ Z) (d : Depth A)
    (U : Subobject X) (V R : Subobject Y) (W : Subobject Z)
    (maps : U.push f ≤ V) (res : R.push g ≤ W) :
    d.gap (U.push (f ≫ g)) W ≤ d.gap (V.push g) W ∧
    d.gap (V.push g) W ≤ d.gap (U.push (f ≫ g)) W + d.gap V (U.push f ⊔ R) := by
  rw [Subobject.push_comp]
  refine ⟨gap_mono_spaces d (Subobject.push_mono _ maps) le_rfl, ?_⟩
  refine (d.gap_triangle _ ((U.push f ⊔ R).push g) _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ (d.gap_push_le ..)
  rw [Subobject.push_sup, gap_shift d _ _ _ res]

/-- Along a coefficient isogeny, projection loss increases by at most
frequency-mass times degree increase. -/
lemma Core.projection_compare [Neutral X] [Neutral Y]
    (hs : T.Core F s) (rs : Rational s) (ht : T.Core F t) (rt : Rational t)
    (f : X ⟶ Y) (inj : s ⊓ pullCut f ⊥ = ⊥) (hf : s ≤ pullCut f t) (same : size s = size t)
    (g : Inc F w p q) (d : Depth A) (j : Y ⟶ Z) :
    T.projection d w p q s (f ≫ j) ≤ T.projection d w p q t j ∧
    T.projection d w p q t j ≤
      T.projection d w p q s (f ≫ j) + (q.nu-p.nu) * (cutDeg t - cutDeg s) := by
  have u := ok hs rs g
  have v := ok ht rt g
  have r := T.rational_wall g.hi Y
  have l := T.rational_wall g.hi Z
  have gen := hs.maps_induced ht f hf w p q
  have maps : (sat (T.induced w p q s)).push (_ ◁ f) ≤ sat (T.induced w p q t) := by
    rwa [v.rational.saturated.le_iff, liftCut_push, u.rational.liftCut_sat, v.rational.liftCut_sat,
      pushCut_le_iff]
  have res : (sat (T.wall w q Y)).push (_ ◁ j) ≤ sat (T.wall w q Z) := by
    rw [l.saturated.le_iff, liftCut_push, r.liftCut_sat, l.liftCut_sat, pushCut_le_iff]
    exact T.maps_wall ..
  obtain ⟨a,b⟩ := gap_transport_aux _ _ d _ _ _ _ maps res
  unfold projection
  rw [whiskerLeft_comp]
  refine ⟨a,b.trans (add_le_add le_rfl ?_)⟩
  have i := hs.induced_inter rs g f inj
  have eq : pushCut (_ ◁ f) (T.induced w p q s) ⊔ T.wall w q Y = T.induced w p q t := by
    rw [hs.induced_image rs g, eq_of_le_of_size_eq (pushCut_le_iff.mpr hf)
      (by rw [size_pushCut, inj, size_bot, sub_zero, same])]
  refine (d.gap_le _ _ (by rw [liftCut_sup, liftCut_push, r.liftCut_sat,
    u.rational.liftCut_sat, v.rational.liftCut_sat, eq])).trans ?_
  have e := subdeg_exchange (_ ◁ f) (sat (T.induced w p q s)) (sat (T.wall w q Y))
  rw [← r.sat_pull, ← u.rational.sat_inf (r.pull _), i, subdeg_sat, subdeg_sat, subdeg_sat,
    u.degree, same] at e
  rw [sup_of_le_left (sup_le maps (r.sat_mono v.rational v.lo)), subdeg_sat, v.degree]
  unfold wall at *
  linarith only [e]

omit [Shifts A] [H.Good A] in
private lemma gap_interval [Bundle X] [Bundle Y]
    (d : Depth A) {L U : Subobject X} (hl : Saturated L) (h : L ≤ U) (S : Subobject Y) :
    d.gap (U.tensor S) (L.tensor ⊤) ≤
      (mass (U : A.C) - mass (L : A.C)) * d.gap S ⊥ := by
  have k := (d.gapLE_sup_down S ⊥ _).mpr le_rfl
  rw [bot_sup_eq] at k
  rw [← d.gapLE_sup_down]
  refine (k.interval_left hl h).mono le_rfl (sup_le_sup le_rfl ?_)
  rw [← d.kernel_whiskerLeft_π, ← Subobject.pull_bot, ← Subobject.push_le_iff_le_pull,
    Subobject.push_tensor_whiskerLeft, ← d.kernel_π Y]
  rw [← Subobject.pull_bot, Subobject.push_pull, inf_bot_eq, Subobject.tensor_bot]

lemma Core.projection_le [Neutral X] [Bundle Y] (hs : T.Core F s) (rs : Rational s)
    (g : Inc F w p q) {u : Cut X} (ru : Rational u) (f : X ⟶ Y) (d : Depth A) :
    T.projection d w p q s f ≤
      dirDist (T.induced w p q s) (T.shield w q u) * d.cost +
      (q.mu-p.mu) * d.gap ((sat u).push f) ⊥ := by
  let z := T.induced w p q s
  let B := z ⊓ T.shield w q u
  have o := ok hs rs g
  have rq := T.rational_safe g.hi
  have rp := T.rational_safe g.lo
  have rb : Rational (T.shield w q u) :=
    (T.rational_wall g.hi X).sup ((rational_top _).tensor ru)
  refine (d.gap_triangle _ ((sat B).push (T.obj w ◁ f)) _).trans (add_le_add ?_ ?_)
  · refine (d.gap_push_le ..).trans ?_
    simpa only [B, z, dirDist, ← inf_assoc, inf_idem] using
      gap_cut_le d o.rational (o.rational.inf rb)
  have lp := (T.rational_wall g.hi X).sat_mono (T.rational_wall g.lo X)
    (T.wall_anti g _)
  have sub : sat B ≤ sat (T.wall w q X) ⊔ (sat (T.kernel w p)).tensor (sat u) := by
    rw [rp.saturated.tensor_eq_inf, ← rp.sat_tensor_top, inf_comm,
      show T.kernel w p ⊗ₖ (⊤ : Cut X) = T.wall w p X from rfl,
      ← sup_inf_assoc_of_le _ lp]
    refine le_inf ?_ ((o.rational.inf rb).sat_mono (T.rational_wall g.lo X)
      (inf_le_of_left_le o.hi))
    refine le_trans ((o.rational.inf rb).sat_mono rb inf_le_right) ?_
    unfold shield wall H.cylL
    rw [rq.sat_sup_tensor ru, rq.sat_tensor_top]
  refine (gap_mono_spaces d (Subobject.push_mono _ sub) le_rfl).trans ?_
  have map : (sat (T.wall w q X)).push (_ ◁ f) ≤ sat (T.wall w q Y) := by
    rw [(T.rational_wall g.hi Y).saturated.le_iff, liftCut_push,
      (T.rational_wall g.hi X).liftCut_sat, (T.rational_wall g.hi Y).liftCut_sat, pushCut_le_iff]
    exact T.maps_wall ..
  rw [Subobject.push_sup, sup_comm, gap_shift _ _ _ _ map, Subobject.push_tensor_whiskerLeft,
    wall, H.cylL, rq.sat_tensor_top]
  refine (gap_interval d rq.saturated
    (rq.sat_mono rp (T.kernel_antitone w g.reg.nonneg g.le)) _).trans ?_
  rw [rp.mass_sat, rq.mass_sat, T.size_kernel_safe g.lo, T.size_kernel_safe g.hi,
    show (w-p.mu) - (w-q.mu) = q.mu-p.mu by ring]

/-- Actual sections carried through a probe, with prior profile imposed at
the output. Their leakage is at most the projection loss. -/
lemma Shuttle.gap_sections_le [Neutral X] (P : T.Shuttle F X) (g : Inc F w p q) (d : Depth A) :
    d.gap (sat (P.strand w ⊓ T.wall w p X)) (sat (T.wall w q X)) ≤
      T.projection d w p q P.s P.f := by
  have c := P.core.clear_Γ w
  have r := T.rational_wall g.lo X
  rw [strand, (c.rational.push _).sat_inf r, c.sat_push, ← Subobject.push_inf_pull]
  apply gap_mono_spaces d (Subobject.push_mono _ ?_) le_rfl
  have h := ok P.core P.rat g
  rw [h.rational.saturated.le_iff, liftCut_inf, liftCut_pull,
    c.rational.liftCut_sat, r.liftCut_sat, h.rational.liftCut_sat, P.over_wall g.lo]
  exact h.sections

/-- Comparing projection costs on a grade. The directed change is
controlled by frequency-mass times degree gap of the presented lattices. -/
lemma change_cell {X : A.C} [Neutral X] (P Q : T.Shuttle F X)
    (e : liftCut P.web = liftCut Q.web) (d : Depth A) (g : Inc F w p q) :
    T.projection d w p q Q.s Q.f ≤ T.projection d w p q P.s P.f +
      (q-p).nu * dgap Q.web P.web := by
  let R := P.meet Q
  have same : liftCut R.web = liftCut Q.web := by
    rw [show R = P.meet Q from rfl, Shuttle.web_meet, liftCut_inf, e, inf_idem]
  obtain ⟨⟨i, hi, ai⟩, j, hj, aj⟩ := P.links Q
  have u := (R.core.projection_compare R.rat P.core P.rat i (R.link_inj i hi) ai
    (by rw [← R.size_lift_web, same, ← e, P.size_lift_web]) g d P.f).1
  have v := (R.core.projection_compare R.rat Q.core Q.rat j (R.link_inj j hj) aj
    (by rw [← R.size_lift_web, same, Q.size_lift_web]) g d Q.f).2
  rw [hi] at u
  rw [hj] at v
  rw [Profile.nu_sub, dgap_eq, inf_comm, ← Shuttle.web_meet, Shuttle.subdeg_web, Shuttle.subdeg_web]
  exact v.trans (add_le_add u le_rfl)

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
