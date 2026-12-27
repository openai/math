module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spend

/-!
# Stellar slot cap geometry

On each square mask in the two-override presentation,
cap is the physical Wide pole at root, scaled from the nominal station pole.
Hat is the slot's positioning twist with that cap.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}

variable {u : I → ℝ}

section
variable (e)

lemma diag_ctrl {x : I → ℝ} (h : ExpLin u x) :
    Wide.PoleCtrl u (fun i => e.station.diag (x i)) := by
  refine ((Wide.PoleCtrl.const u (e.station.diag 1)).smul h).congr fun i => ?_
  classical
  ext; simp [Cable.Station.diag_apply]

@[instance_reducible] def square (d t : Rise u) (m : Finset Bool) : Caps u :=
  ⟨fun i => e.station.pole (d i) (t i) m, by
    have z := e.diag_ctrl d.bound.neg
    have y := ((z.update (v := fun _ => e.station.q) (.const ..) t.bound).ite (fun _ => true ∈ m) z)
    exact (y.update (v := fun _ => e.station.p) (.const ..) t.bound).ite (fun _ => false ∈ m) y⟩


@[simp] lemma square_apply (d t : Rise u) (m i) :
    e.square d t m i = e.station.pole (d i) (t i) m := rfl

lemma square_mono {d t d' t' : Rise u} {m m'} (hd : d' ≤ d) (ht : t ≤ t') (hm : m ⊆ m') :
    e.square d t m ≤ e.square d' t' m' := fun i => e.station.pole_mono (hd i) (ht i) hm

lemma square_arch (d t : Rise u) (m i) : e.square d t m i e.station.z = -(d i : ℝ) := by
  rw [square_apply, e.station.pole_ne _ _ _ (Ne.symm e.station.pz) (Ne.symm e.station.qz)]
  exact e.station.diag_mem _ (by simp [station])

end

namespace Roster
variable (X : e.Roster hs b k)

lemma scale_bound : ExpLin b.u X.scale := X.good.geo.scale

/-- Physical cap at root. -/
@[instance_reducible] def cap (d t : Rise b.u) (m : Finset Bool) : (hs.wx b.u).Cap :=
  ⟨fun i => (X.dil i).pole (e.square d t m i), by
    apply Wide.PoleCtrl.mono _ (hs.wx b.u).b.v_lin
    refine ((e.square d t m).poleCtrl.smul X.scale_bound).congr fun i => ?_
    exact ((X.dil i).pole_eq _).symm⟩


variable {d t d' t' : Rise b.u} {m m' : Finset Bool}

lemma cap_val (d t : Rise b.u) m i :
    X.cap d t m i = (X.dil i).pole (e.square d t m i) := rfl

lemma cap_apply (d t : Rise b.u) (m i v) :
    X.cap d t m i v = X.scale i * e.square d t m i v := by
  rw [cap_val, (X.dil i).pole_eq]
  rfl

lemma cap_mono (hd : d' ≤ d) (ht : t ≤ t') (hm : m ⊆ m') :
    X.cap d t m ≤ X.cap d' t' m' :=
  fun i => (X.dil i).pole_mono (e.square_mono hd ht hm i)

/-- Box baseline adjusted by root cap. -/
@[instance_reducible] def hat (d t : Rise b.u) (m : Finset Bool) : (hs.wx b.u).T :=
  X.baseline + (hs.wx b.u).pole X.rx (X.cap d t m)

lemma hat_eq (d t m) :
    X.hat d t m =
      hs.anchor b.u (fun i => (k i).dock) + (hs.wx b.u).pole X.rx (X.cap d t m) := by
  rw [hat,X.baseline_eq]

lemma hat_mono (hd : d' ≤ d) (ht : t ≤ t') (hm : m ⊆ m') :
    X.hat d t m ≤ X.hat d' t' m' :=
  add_le_add le_rfl (((hs.wx b.u).pole X.rx).monotone' (X.cap_mono hd ht hm))

lemma hat_empty (d t t') : X.hat d t ∅ = X.hat d t' ∅ := rfl


/-- Threshold: cable head, positive. -/
@[instance_reducible] def head : Rise b.u :=
  .ofLevel X.ready.head (by
    obtain ⟨c,_,p⟩ := X.good.head_bound
    refine ((ExpLin.const _ c).mul b.rate_bound).of_le' fun i => ?_
    rw [abs_of_nonneg (by positivity)]
    exact p i)

lemma head_pos (i) : 0 < X.head i := (X.spool i).pos_head

lemma head_bound : ∃ c, 0 < c ∧ ∀ i, (X.head i : ℝ) ≤ c * b.rate i :=
  X.good.head_bound

/-- Minimum convenient override to obtain gates. -/
@[instance_reducible] def override (d : Rise b.u) : Rise b.u :=
  .ofLevel (X.ready.override d) (by
    change ExpLin _ (fun i => ((X.head i + _ * d i : ℕ) : ℝ))
    push_cast
    exact X.head.bound.add ((ExpLin.const ..).mul d.bound))

lemma override_val (d i) :
    X.override d i = X.head i + (opens e.S).card * d i := rfl

abbrev Gate (d t : Rise b.u) : Prop := e.signal.Gates (e.base s b) X.spool d t

lemma gate (hd : X.head ≤ d) (ht : X.override d ≤ t) : X.Gate d t :=
  X.ready.gates hd ht

lemma Gate.deep {X : e.Roster hs b k} (g : X.Gate d t) : X.head ≤ d := g.head X.ready.toGood

lemma Gate.rise {X : e.Roster hs b k} (g : X.Gate d t) (ht : t ≤ t') : X.Gate d t' :=
  g.mono g.deep le_rfl ht


abbrev wire : (hs.wx b.u).WireBox := X.lay.wireBox

lemma high (g : X.Gate d t) (hm : m.Nonempty) : X.wire.High (X.cap d t m) :=
  fun i => (Wide.rescale_high (a := e.square d t m i)
    (X.dil i) ((X.band i).wide _)).mp ((g.valid i).high hm)

lemma low (g : X.Gate d t) : X.wire.Low (X.cap d t ∅) :=
  fun i => (Wide.rescale_low (a := e.square d t ∅ i)
    (X.dil i) ((X.band i).wide _)).mp (g.valid i).low

lemma matchWire (h : b.Change c r) :
    (hs.step r h.param).MatchWire X.wire (X.pull h).wire where
  base := ⟨X.matchTray h, X.baseline_pull h⟩
  root := rfl
  ceil := rfl
  floor := rfl

lemma hat_pull (h : b.Change c r) (d t m) :
    (hs.step r h.param).tm (X.hat d t m) =
      (X.pull h).hat (d.pull r h.param) (t.pull r h.param) m :=
  ((X.matchWire h).boxE (X.cap d t m)).d

lemma Gate.pull {X : e.Roster hs b k} (g : X.Gate d t) (h : b.Change c r) :
    (X.pull h).Gate (d.pull r h.param) (t.pull r h.param) :=
  g.reindex (h.can e s)


lemma cap_same {Y : e.Roster hs b k} (h : X.root = Y.root) (d t m) :
    X.cap d t m = Y.cap d t m := by
  refine Ctrl.ext (funext fun i => ?_)
  ext v
  rw [cap_apply, cap_apply, scale_eq, scale_eq, h]

lemma hat_same {Y : e.Roster hs b k} (h : X.root = Y.root) (d t m) :
    X.hat d t m = Y.hat d t m := by
  rw [hat_eq,hat_eq, X.cap_same h, show X.rx = Y.rx from Subtype.ext h]

/-- A square consists of independent bumps at the 2 and 3 places. -/
abbrev bumpSite (e : Epoch) (v : Bool) := if v then e.station.q else e.station.p


def surge (d t : Rise b.u) : (hs.wx b.u).Depth :=
  ⟨fun i => X.scale i * ((t i : ℝ) + d i),
    (X.scale_bound.mul (t.bound.add d.bound)).mono (hs.wx b.u).b.v_lin⟩

lemma surge_nonneg (d t) : 0 ≤ X.surge d t :=
  fun i => mul_nonneg (X.scale_pos i).le (add_nonneg (by positivity) (by positivity))

abbrev bump (d t : Rise b.u) (v : Bool) : Cut (hs.wx b.u).T :=
  (hs.wx b.u).pin X.rx (Places.const _ (bumpSite e v)) (X.surge d t)

lemma cap_insert (d t : Rise b.u) (v) (hv : v ∉ m) :
    X.cap d t (insert v m) =
      X.cap d t m + (Places.const _ (bumpSite e v)).single (X.surge d t) := by
  refine Ctrl.ext (funext fun i => ?_)
  ext w
  classical
  change X.cap _ _ _ i w = X.cap _ _ _ i w +
    Finsupp.single _ (X.scale i * ((t i : ℝ) + d i)) w
  rw [cap_apply,cap_apply,square_apply,square_apply,Finsupp.single_apply]
  by_cases h : w = e.station.p
  · subst w; cases v <;> simp [hv,bumpSite,e.station.ne.symm]
    ring
  by_cases k : w = e.station.q
  · subst w; cases v <;> simp [hv,bumpSite,e.station.ne]
    ring
  rw [e.station.pole_ne _ _ _ h k, e.station.pole_ne _ _ _ h k]
  cases v <;> simp [bumpSite,Ne.symm h,Ne.symm k]


lemma hat_insert (d t : Rise b.u) (v) (hv : v ∉ m) :
    X.hat d t (insert v m) = X.hat d t m + (X.bump d t v).val := by
  rw [hat,hat,bump,WX.coe_pin,sup_eq_left.mpr (X.surge_nonneg d t),
    X.cap_insert _ _ v hv,map_add,add_assoc]

/-- Pay a root twist surcharge at the Archimedean place by
the low depth gap. -/
lemma cap_arch {w : (hs.wx b.u).Depth} (hd : d' ≤ d) (ht : t ≤ t') (hm : m ⊆ m')
    (p : ∀ i, w i ≤ X.scale i * ((d i : ℝ) - d' i)) :
    X.cap d t m + (Places.const _ e.station.z).single w ≤ X.cap d' t' m' := by
  intro i v
  change X.cap _ _ _ i v + Finsupp.single e.station.z (w i) v ≤ X.cap _ _ _ i v
  classical
  rw [Finsupp.single_apply]
  split
  · subst v
    rw [cap_apply,cap_apply,square_arch,square_arch]
    linarith [p i]
  · rw [add_zero]
    exact X.cap_mono hd ht hm i v

lemma hat_arch {w : (hs.wx b.u).Depth} (hd : d' ≤ d) (ht : t ≤ t') (hm : m ⊆ m')
    (p : ∀ i, w i ≤ X.scale i * ((d i : ℝ) - d' i)) :
    X.hat d t m + (hs.wx b.u).pole X.rx ((Places.const _ e.station.z).single w)
      ≤ X.hat d' t' m' := by
  rw [hat,hat,add_assoc,← map_add]
  exact add_le_add le_rfl (((hs.wx b.u).pole X.rx).monotone' (X.cap_arch hd ht hm p))

end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
