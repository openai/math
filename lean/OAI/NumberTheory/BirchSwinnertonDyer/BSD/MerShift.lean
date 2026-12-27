module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PhaseShift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pins


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound


set_option maxHeartbeats 30000

/-! ## The pins localization -/

namespace P4.WX

variable {C : Context} (W : WX C)

abbrev punct := W.pins Set.univ

lemma fee_pole (i a) : Mer.Fee W.punct (W.pole i a) := by
  have f (c) : Mer.Fee W.punct (W.pole i (c ⊔ 0)) :=
    Mer.Fee.of_mem (p := W.poleCut i c) (Pins.poleCut (Set.mem_univ _) _)
  rw [← W.pole_pos_sub_neg]
  exact (f _).sub (f _)

lemma step_fee {W V : WX C} (s : W.Step V) {d} (h : Mer.Fee W.punct d) :
    Mer.Fee V.punct (s.tm.lin d) := by
  have f {e} (a : Mer.Bound W.punct e) : Mer.Bound V.punct (s.tm.lin e) :=
    let ⟨p,h,l⟩ := a
    ⟨_,(Pins.step h s).mono (Set.subset_univ _), map_rel s.tm.lin l⟩
  exact ⟨f h.1, by rw [← map_neg]; exact f h.2⟩

namespace Paint
variable {W}
variable {P : Type*} [Category.{0} P] [Preadditive P] (p : W.Paint P)

abbrev Tent (w ps y qs) :=
  Mer W.punct (p.slot w ps) (p.slot y qs)

abbrev Tent0 (W : WX C) (w ps y qs) :=
  Mer W.punct (origin W w ps) (origin W y qs)

variable {x y z : W.α → Wrd W.I} {ps qs rs : List (Cut W.T)} {d : W.T}

def tent : Tent0 W x ps y qs → p.Tent x ps y qs :=
  Mer.lift p.push (fun _ _ => p.push_relax ..)

lemma tent_ofSat (f : Sat (origin W x ps) (origin W y qs) d) :
    p.tent (.ofSat _ f) = .ofSat _ (p.push f) := Mer.lift_ofSat ..

lemma tent_id : p.tent (.id _ (origin W x ps)) = .id _ _ := by
  rw [Mer.id, tent_ofSat, p.push_id, Mer.id]

lemma tent_comp (f : Tent0 W x ps y qs) (g : Tent0 W y qs z rs) :
    p.tent (f.comp g) = (p.tent f).comp (p.tent g) := by
  induction f using Mer.induction; induction g using Mer.induction
  rw [← Mer.ofSat_comp,tent_ofSat,tent_ofSat,tent_ofSat,p.push_comp,Mer.ofSat_comp]

lemma tent_res (h : QSlot.Restr (W.XG (.clear _) x) ps qs) :
    p.tent (.res _ h) = .res _ (p.restrict h) := by
  rw [Mer.res, Mer.ofNat, tent_ofSat, p.push_ofNat, p.pushMap_res]
  rfl

lemma tent_descend (f : Tent0 W x ps y ps)
    (h : QSlot.Restr (W.XG (.clear _) x) ps qs)
    (k : QSlot.Restr (W.XG (.clear _) y) ps qs) :
    p.tent (f.descend h k) = (p.tent f).descend (p.restrict h) (p.restrict k) := by
  induction f using Mer.induction
  rw [Mer.descend_ofSat, tent_ofSat, tent_ofSat, p.push_descend, Mer.descend_ofSat]

end Paint
end P4.WX

namespace P6.Rail
variable {C : Context} {s : Finset ℝ} {I : Type} {u : I → ℝ}
  (P : Rail u) (hs : C.Zone s)
variable {x y z : (hs.wx u).α → Wrd (hs.wx u).I}
  {ps qs rs : List (Cut (hs.wx u).T)} {d : (hs.wx u).T}

def shiftMer : (P.paint hs).Tent x ps y qs → (P.paint hs).Tent x ps y qs :=
  Mer.lift (P.shiftSat hs) (fun _ _ => P.shift_relax ..)

lemma shiftMer_ofSat (f : Sat ((P.paint hs).slot x ps) ((P.paint hs).slot y qs) d) :
    P.shiftMer hs (.ofSat _ f) = .ofSat _ (P.shiftSat hs f) :=
  Mer.lift_ofSat _ (fun _ _ => P.shift_relax ..) _

lemma shiftMer_ofNat (f : (P.paint hs).slot x ps ⟶ (P.paint hs).slot y qs) :
    P.shiftMer hs (.ofNat _ f) = .ofNat _ (P.shiftMap hs f) := by
  rw [Mer.ofNat, shiftMer_ofSat, shift_ofNat, Mer.ofNat]

lemma shiftMer_id : P.shiftMer hs (.id _ ((P.paint hs).slot x ps)) = .id _ _ := by
  rw [Mer.id, shiftMer_ofSat, shift_id]

lemma shiftMer_comp (f : (P.paint hs).Tent x ps y qs) (g : (P.paint hs).Tent y qs z rs) :
    P.shiftMer hs (f.comp g) = (P.shiftMer hs f).comp (P.shiftMer hs g) := by
  induction f using Mer.induction; induction g using Mer.induction
  rw [← Mer.ofSat_comp, shiftMer_ofSat, shiftMer_ofSat, shiftMer_ofSat,
      shift_comp, Mer.ofSat_comp]

lemma shiftMer_res (h : QSlot.Restr ((P.paint hs).pa x) ps qs) :
    P.shiftMer hs (.res _ h) = .res _ h := by
  rw [Mer.res, shiftMer_ofNat]
  apply congrArg
  exact Dab.map_res _ h

lemma shiftMer_descend (f : (P.paint hs).Tent x ps y ps)
    (h : QSlot.Restr ((P.paint hs).pa x) ps qs)
    (k : QSlot.Restr ((P.paint hs).pa y) ps qs) :
    P.shiftMer hs (f.descend h k) = (P.shiftMer hs f).descend h k := by
  induction f using Mer.induction
  rw [Mer.descend_ofSat, shiftMer_ofSat, shiftMer_ofSat, shift_descend, Mer.descend_ofSat]

lemma shiftMer_tent (f : WX.Paint.Tent0 (hs.wx u) x ps y qs) :
    P.shiftMer hs ((P.paint hs).tent f) = (P.paint hs).tent f := by
  induction f using Mer.induction
  rw [WX.Paint.tent_ofSat, shiftMer_ofSat, shift_push]

def softMer : (hs.ink u).Tent x ps y qs → (P.paint hs).Tent x ps y qs :=
  Mer.lift (P.softSat hs) (fun _ _ => Dab.sat_relax ..)

lemma softMer_ofSat (f : Sat ((hs.ink u).slot x ps) ((hs.ink u).slot y qs) d) :
    P.softMer hs (.ofSat _ f) = .ofSat _ (P.softSat hs f) :=
  Mer.lift_ofSat _ (fun _ _ => Dab.sat_relax ..) _

lemma softMer_ofNat (f : (hs.ink u).slot x ps ⟶ (hs.ink u).slot y qs) :
    P.softMer hs (.ofNat _ f) = .ofNat _ (P.softMap hs f) := by
  rw [Mer.ofNat, softMer_ofSat, Mer.ofNat]
  exact congrArg _ (Dab.sat_ofNat ..)

lemma softMer_id : P.softMer hs (.id _ ((hs.ink u).slot x ps)) = .id _ _ := by
  rw [Mer.id, softMer_ofSat, Mer.id]
  exact congrArg _ (Dab.sat_id ..)

lemma softMer_comp (f : (hs.ink u).Tent x ps y qs) (g : (hs.ink u).Tent y qs z rs) :
    P.softMer hs (f.comp g) = (P.softMer hs f).comp (P.softMer hs g) := by
  induction f using Mer.induction; induction g using Mer.induction
  rw [← Mer.ofSat_comp, softMer_ofSat, softMer_ofSat, softMer_ofSat, ← Mer.ofSat_comp]
  exact congrArg _ (Dab.sat_comp ..)

lemma softMer_tent (f : WX.Paint.Tent0 (hs.wx u) x ps y qs) :
    P.softMer hs ((hs.ink u).tent f) = (P.paint hs).tent f := by
  induction f using Mer.induction
  rw [WX.Paint.tent_ofSat, WX.Paint.tent_ofSat, softMer_ofSat]
  exact congrArg _ ((P.soft_further hs).push _)

lemma shiftMer_softMer (f : (hs.ink u).Tent x ps y qs) :
    P.shiftMer hs (P.softMer hs f) = P.softMer hs f := by
  induction f using Mer.induction
  rw [softMer_ofSat,shiftMer_ofSat,shift_soft]

end P6.Rail

/-! ## Law of marked phases -/

namespace P6.Phase
open Time
variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I : Type} {u : I → ℝ} {P : Rail u}

abbrev Quartz (A B : (hs.wx u).Tray) :=
  Mer (hs.wx u).punct ((hs.ink u).tray A) ((hs.ink u).tray B)

abbrev Prism (P : Rail u) (A B : (hs.wx u).Tray) :=
  Mer (hs.wx u).punct ((P.paint hs).tray A) ((P.paint hs).tray B)

abbrev minus (A : (hs.wx u).Tray) (x y : (hs.wx u).I) : Quartz A A :=
  Mer.ofNat _ (counter _ x y)

variable {x y w : (hs.wx u).I} {A B : (hs.wx u).Tray}

lemma minus_same (h : A.Blank) (m : Marked ((hs.ink u).tray A) x) :
    minus A x x = Mer.id _ _ := by
  erw [minus, (lit_tray h).counter_same m, Mer.ofNat_id]

lemma minus_comp (h : A.Blank) (m : Marked ((hs.ink u).tray A) x) :
    (minus A y x).comp (minus A x w) = minus A y w := by
  unfold minus
  erw [← Mer.ofNat_comp,(lit_tray h).counter_comp _ m]

/-- Marked for compensation. "minus A y x" is exp(x-y). -/
structure Window (A : (hs.wx u).Tray) (y x : (hs.wx u).I) : Prop where
  blank : A.Blank
  my : Marked ((hs.ink u).tray A) y
  mx : Marked ((hs.ink u).tray A) x

lemma minus_natural (hA : Window A y x) (hB : Window B y x) (f : Quartz A B) :
    (minus A y x).comp f = f.comp (minus B y x) := by
  induction f using Mer.induction
  unfold minus
  erw [← Mer.ofSat_prepend, ← Mer.ofSat_append]
  apply congrArg
  exact (lit_tray hA.blank).counter_sat (lit_tray hB.blank) hA.my hA.mx hB.my hB.mx _

/-- Marked phase law between slots A,B on an x→w switch.
Shift recovers a real exponential and commutes with soft arrows there. -/
structure Refracts (x w : (hs.wx u).I) (pf : Prism P A A) (pg : Prism P B B) : Prop where
  shift : P.shiftMer hs pg = (P.softMer hs (minus B x w)).comp pg
  natural (f : Quartz A B) : pf.comp (P.softMer hs f) = (P.softMer hs f).comp pg

lemma Refracts.id (h : B.Blank) (m : Marked ((hs.ink u).tray B) x) :
    Refracts x x (Mer.id _ _ : Prism P A A) (Mer.id _ _ : Prism P B B) where
  shift := by rw [P.shiftMer_id, minus_same h m, P.softMer_id, Mer.id_comp]
  natural _ := by rw [Mer.id_comp, Mer.comp_id]

lemma Refracts.square {V H : (hs.wx u).Tray}
    {pf : Prism P A A} {pg : Prism P B B} (r : Refracts x w pf pg)
    (m : Window H y x) (n : Window B y x)
    {a : Quartz V A} {b : Quartz H B} {c : Quartz V H} {d : Quartz A B}
    (k : a.comp d = c.comp b) :
    ((P.softMer hs a).comp pf).comp (P.softMer hs (d.comp (minus B y w))) =
    (P.softMer hs (c.comp (minus H y x))).comp (P.shiftMer hs ((P.softMer hs b).comp pg)) := by
  rw [P.shiftMer_comp, P.shiftMer_softMer, r.shift]
  rw [Mer.assoc,r.natural,← Mer.assoc,← P.softMer_comp]
  symm
  rw [← Mer.assoc,← P.softMer_comp,← Mer.assoc,← P.softMer_comp]
  rw [Mer.assoc c, minus_natural m n, ← Mer.assoc c, ← k,
      Mer.assoc (a.comp d), minus_comp n.blank n.mx, Mer.assoc a]

namespace Ready
variable {e : Crossing (hs.wx u)} {f g : (hs.wx u).Depth}
  (h : Ready P e f (.exp 0)) (k : Ready P e g (.exp 0))

def light (h : Ready P e f (.exp 0))
    (v : (hs.wx u).Valid A.w) (r : Forced e A.w A.ps) : Prism P A A :=
  Mer.ofSat _ (h.on v r)

lemma descend_light (v : (hs.wx u).Valid A.w) (r : Forced e A.w A.ps)
    {qs} (l : Forced e A.w qs)
    (s : QSlot.Restr ((P.paint hs).pa A.w) A.ps qs) :
    (h.light v r).descend s s =
      h.light (A := ⟨A.w,qs⟩) v l := by
  rw [light, Mer.descend_ofSat, h.descend v r l, light]

lemma light_tag (a : Bright e A) :
    h.light a.blank.1 a.forced = Mer.ofNat _ (h.tag a) := by
  rw [light, h.on_tag a, Mer.ofSat_relax, Mer.ofNat]
  rw [sub_zero]
  exact ((hs.wx u).fee_pole ..).1

lemma refracts (a : Bright e A) (b : Bright e B) :
    Refracts e.x e.y (h.light a.blank.1 a.forced) (k.light b.blank.1 b.forced) := by
  rw [h.light_tag a,k.light_tag b]
  constructor
  · rw [P.shiftMer_ofNat,k.shift_tag b,Mer.ofNat_comp,minus,P.softMer_ofNat]
  · intro f
    induction f using Mer.induction
    rw [P.softMer_ofSat,← Mer.ofSat_prepend,← Mer.ofSat_append,h.tag_sat k a b]

end Ready
end P6.Phase
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
