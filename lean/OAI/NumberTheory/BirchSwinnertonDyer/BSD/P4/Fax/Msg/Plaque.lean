module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pigment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PtZone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Delivery

/-!
# A test certificate for the finite-column insertion

After integral clearing, exhibit the insertion by a sensor certificate.
This means that its sensor comparison matches *all powers* over
every away prime, with the allowed key at the pin only. We show
that these certificates

* transfer under further restriction,
* allow changing the denominator,
* cohere under growth of the window by a Step, when the axis is reindexed.

In particular an arbitrary received letter gives such a certificate on
the spoke slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg

open _root_.CategoryTheory CategoryTheory SharedCat P2

attribute [local irreducible] Γ Γmap
attribute [local instance_reducible] QSlot

variable (m : Msg) {C : Context} (W : WX C) (i : W.I) (s : Cut ℝ) (c : ℝ) (d : ℕ)
variable (ps : List (Cut W.T))

abbrev flakeSrc : W.Tray := ⟨1,ps⟩
abbrev flakeTgt : W.Tray := ⟨fun _ => m.word i c, ps⟩

abbrev Flake := Sat (flakeSrc W ps).slot (m.flakeTgt W i c ps).slot 0

abbrev lattice (t : W.Probe) := (m.op i s c d).testMat t.p t.n

structure Plaque (f : m.Flake W i c ps) : Prop where
  paid : m.Paid d
  src : (flakeSrc W ps).Solid
  tgt : (m.flakeTgt W i c ps).Solid
  pin : W.station.Restr [m.q W i s] ps
  shows_eq (t : W.Probe) (e : t.p ≠ m.p) :
    W.station.Shows t (· = m.key i s) f (m.lattice W i s c d t)

variable {m W i s c d ps} {f : m.Flake W i c ps}
namespace Plaque
variable (hf : m.Plaque W i s c d ps f) (t : W.Probe) (e : t.p ≠ m.p)
include hf e

lemma shows (K : WKey W.I → Prop) (hk : K (m.key i s)) :
    W.station.Shows t K f (m.lattice W i s c d t) :=
  (hf.shows_eq t e).mono fun _ he => he.symm ▸ hk

omit e in
lemma descend {qs : List (Cut W.T)} (x : (flakeSrc W qs).Solid)
    (y : (m.flakeTgt W i c qs).Solid) (r : W.station.Restr ps qs) :
    m.Plaque W i s c d qs (f.descend (x.restr r) (y.restr r)) :=
  ⟨hf.paid,x,y,hf.pin.trans r, fun t e => (hf.shows_eq t e).descend x y r⟩

omit e in
private lemma zone_spec :
    (∀ t : W.Probe, t.p ≠ m.p → (m.key i s).zone.WFAt t.p) ∧
    (∀ t : W.Probe, t.sense.Restr ((m.key i s).zone.scuts t.p) (t.cuts W.dial ps)) ∧
    (∀ k ∈ (m.op i s c d).keys, (m.key i s).zone.Fits k) := by
  refine ⟨fun t e => ?_, fun t => ?_, (m.op_single i s c d).fits (WZone.fits_zone _)⟩
  · exact (WKey.wfAt_zone ..).mpr ((WKey.wfAt_pin ..).mpr (by simpa using e.symm))
  · rw [WKey.scuts_zone, ← m.scuts_pin W i s t]
    exact hf.pin t

lemma zone_wf : (m.key i s).zone.WFAt t.p :=
  hf.zone_spec.1 t e

omit e in
lemma zone_restr :
    t.sense.Restr ((m.key i s).zone.scuts t.p) (t.cuts W.dial ps) :=
  hf.zone_spec.2.1 t

omit e in
lemma zone_fits :
    ∀ k ∈ (m.op i s c d).keys, (m.key i s).zone.Fits k :=
  hf.zone_spec.2.2

lemma ready : (m.op i s c d).Ready t.sense :=
  m.op_ready _ _ _ _ _ hf.paid e

lemma rel :
    (hf.src.test t).Rel (hf.tgt.test t) f
      ((m.op i s c d).eval t.sense (t.cuts W.dial ps)) :=
  (hf.shows t e _ (WZone.fits_zone _)).rel_eval
    (t.sense.accurate_zone (hf.zone_wf t e) (hf.zone_restr t))
    (by rw [op_cost, map_zero])
    (((hf.ready t e).heard_zone hf.zone_fits).res (hf.zone_restr t)) hf.zone_fits (fun _ _ => rfl)

lemma lattice_mul (n : ℕ) :
    m.lattice W i s c (n*d) t = n • m.lattice W i s c d t := by
  ext g a b
  change PadicInt.toZModPow t.n (m.column t.p (n*d) (g i) a b) =
    n • PadicInt.toZModPow t.n (m.column t.p d (g i) a b)
  rw [hf.paid.column_mul e, Matrix.smul_apply, map_nsmul]

omit e in
lemma nsmul (n : ℕ) :
    m.Plaque W i s c (n*d) ps (n • f) :=
  ⟨hf.paid.mul n, hf.src, hf.tgt, hf.pin, fun t e => by
    rw [hf.lattice_mul t e]
    simpa only [natCast_zsmul] using! (hf.shows_eq t e).zsmul (n : ℤ)⟩

end Plaque

lemma receives_plaque [Subsingleton W.α] {f : m.Letter W i s c}
    (h : m.Paid d) (r : Receives d f) :
    m.Plaque W i s c d [m.q W i s] f := by
  let x : (flakeSrc W [m.q W i s]).Solid := m.source_solid ..
  let y : (m.flakeTgt W i c [m.q W i s]).Solid := m.target_solid ..
  refine ⟨h,x,y,W.station.restr_self,fun t e => ⟨x,y,_,_,r t e,?_⟩⟩
  have hm : (m.op i s c d).Admits t.sense (t.cuts W.dial [m.q W i s]) := by
    rw [m.scuts_pin]
    exact (m.op_single i s c d).admits (m.op_ready _ _ _ _ _ h e)
  exact hm.shows (by rw [op_keys]; simp)

variable {p : W.Pose} {X : Ribbon} {k l : ℝ}
variable (h : p.Lays (fun _ => X.tag 1)) (h' : p.Lays (fun _ => X.prim m.A c))

lemma Drop.plaque [Subsingleton W.α] (D : m.Drop W p.root k l c d) :
    m.Plaque W p.root (dur k l) c d (m.ps k l h) (D.slot h h') :=
  (receives_plaque D.paid D.receipt).descend (h.frost_slot ..) (h'.frost_slot ..)
    (W.station.restr (m.pin_sub k l h))

lemma drops (m : Msg) (W : WX C) [Subsingleton W.α] [Nonempty W.α]
    (i : W.I) (k l c : ℝ) :
    ∀ᶠ d in clears, Nonempty (m.Drop W i k l c d) := by
  filter_upwards [m.deliver_away C (dur k l) c] with d hd
  obtain ⟨f, r⟩ := hd.2 W inferInstance i
  exact ⟨⟨f,hd.1,r⟩⟩

lemma hits (m : Msg) (W : WX C) : Sonde.Hits (fun t : W.Probe => t.p ≠ m.p) := by
  obtain ⟨ℓ,h⟩ := exists_ne m.p
  exact fun _ => ⟨ℓ,fun _ => h⟩

namespace Plaque
variable (hf : m.Plaque W i s c d ps f)

lemma test_pt (t : W.Probe) (e : t.p ≠ m.p) (v) :
    (hf.tgt.test t).pt (f.pt v) =
      (((m.op i s c d).eval t.sense (t.cuts W.dial ps)).relax
        (show _ ≤ 0 by rw [op_cost,map_zero])).pt ((hf.src.test t).pt v) :=
  Pt.eq_of_common ((hf.rel t e).pt v) (Sat.pt_relax ..)
    (show t.tw W.dial (v.deg + 0) = t.tw W.dial v.deg + 0 by simp)

variable {V : WX C} (a : W.Step V) {j : V.I} {qs : List (Cut V.T)}
    {g : m.Flake V j c qs} (hg : m.Plaque V j s c d qs g)
    (x : a.MatchTray (flakeSrc W ps) (flakeSrc V qs))
    (y : a.MatchTray (m.flakeTgt W i c ps) (m.flakeTgt V j c qs))

lemma step (e : a.e i = j) :
    (a.slotTxnG hf.src.blank hg.src.blank x).Rel
      (a.slotTxnG hf.tgt.blank hg.tgt.blank y) f g := by
  subst j
  apply Txn.rel_pt a.rays hg.tgt.blank.pm.toIsWeak
    hf.src.blank.pm.spannedHigh hf.tgt.blank.pm.spannedHigh
  intro v
  have deg : a.tm (v.deg + 0) = a.tm v.deg + 0 := by simp
  refine (Pt.eq_of_le (hg.tgt.scan.le_pt_hits (m.hits V) deg.le ?_) deg).ge
  intro t et
  refine ((a.push_slotTxn hf.tgt hg.tgt y t).pt (f.pt v)).le.trans ?_
  refine LE.le.trans ?_ (hg.test_pt t et _).ge
  refine (congrArg ((a.probeSlotTxn hf.tgt hg.tgt y t).pt)
    (hf.test_pt (a.probe t) et v)).le.trans ?_
  refine LE.le.trans ?_ (congrArg _ ((a.push_slotTxn hf.src hg.src x t).pt v)).ge
  exact (a.probe t).sense.pt_eval_grow_le a.e (a.probe_sub t)
    (hf.src.regSense _)
    (a.descends_probe hf.src hg.src x t)
    (a.descends_probe hf.tgt hg.tgt y t)
    (hf.zone_wf (a.probe t) et) (hf.zone_restr (a.probe t)) (hg.zone_restr t)
    (hf.ready (a.probe t) et) (hg.ready t et)
    hf.zone_fits hg.zone_fits (fun _ _ => rfl) _ _ (map_zero _).le _

lemma cross (e : a.e i = j) {d' : ℕ} (hg' : m.Plaque V j s c d' qs g) :
    (a.slotTxnG hf.src.blank hg'.src.blank x).Rel
      (a.slotTxnG hf.tgt.blank hg'.tgt.blank y) (d' • f) (d • g) := by
  have h : m.Plaque V j s c (d'*d) qs (d • g) := mul_comm d d' ▸ hg'.nsmul d
  exact (hf.nsmul d').step a h x y e

end Plaque
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
