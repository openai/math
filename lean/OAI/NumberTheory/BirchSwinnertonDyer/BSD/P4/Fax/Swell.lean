module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Draw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Receive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Wide antenna for a unary seed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory SharedCat Log P2 Columns LegTwist
open Bead (Scroll)

variable {C : Context} (S : Scroll C) (m : Msg)

/-- Increasing cutoff, arch radius comparable thereto; slack. -/
structure Swell where
  r : Ctrl S.b.u ℝ
  c : S.α → ℝ
  pos (i) : 0 ≤ c i
  lin : Bound.Lin S.b.u c
  range (i) : C.R.b ≤ r i
  slack (i) : C.model.cost (.plus m.A) * Real.exp (c i) + 1 ≤ r i
  rate : Bound.Poly S.b.u (fun i => (r i + r i) / Real.exp (c i))

abbrev bench : S.W.T := LegTwist.base S.W.ref

namespace Swell

variable {S m} (a : Swell S m)

lemma rpos (i) : 0 ≤ a.r i := C.R.b_pos.le.trans (a.range i)

def D : S.W.P := a.r • Ctrl.const _ Pole.H

abbrev z := wide S a.D

def dt : Cut (Ctrl S.b.u ℝ) :=
  ⟨a.r + a.r, fun i => add_nonneg (a.rpos i) (a.rpos i)⟩

def radius : Cut S.W.P :=
  ⟨a.dt.val • Ctrl.const _ Pole.H, fun i => smul_nonneg (a.dt.prop i) Pole.H_nonneg⟩

abbrev arc : Cut S.W.T := pinCut () a.radius


lemma D_val (i) : a.D i = a.r i • Pole.H := rfl

lemma mass_eq : mass a.D = a.r := by
  ext i
  change (a.D i).width = _
  simp [D_val]

lemma D_nonneg : 0 ≤ mass a.D := a.mass_eq.ge.trans' a.rpos

lemma D_ge : S.W.ref ≤ a.D :=
  fun i => smul_le_smul_of_nonneg_right (a.range i) Pole.H_nonneg

private lemma bench_eq : bench S = wide S S.W.ref := by
  change base _ = unary () _
  ext <;> simp

lemma z_eq : a.z = unary () a.D := rfl

lemma up : bench S ≤ a.z := bench_eq.le.trans ((wide S).monotone' a.D_ge)

lemma files : S.W.dial.FilesArch (-a.r) a.r a.D a.arc where
  aligned i x := by simp [D_val,Pole.H]
  eq := by
    rw [sub_neg_eq_add, posPart_eq_self.mpr (show 0 ≤ a.r+a.r from a.dt.2)]
    rfl

variable (l : Cut ℝ)

lemma filed (k : S.W.Probe) :
    (pin m.p l.val).Filed (BSD.P4.Seed.τ k.p) (a.D k.i)
      ((k.tw S.W.dial).cut (m.q S.W () l)) := by
  constructor
  · intro x _
    simp [D_val,Pole.H,Pole.atBase,pin,Label.baseSet,PlaceOver.lab,x.property]
  · rw [Msg.q, S.W.tw_pinCut]
    apply Subtype.ext
    simp [pin,P3.Pane.band_depth,STw.path]


abbrev w (i) := m.word () (a.c i)

lemma valid : S.W.Valid a.w :=
  C.model.valid S.light S.W.allows (.ins _ _ a.lin)

variable {x : S.α → Wrd Unit}

lemma arch (hx : S.W.Valid x) : S.W.station.Slot [a.arc] x :=
  (S.W.loose_ord _).slot hx (S.pin_forest a.radius)

private lemma margin : WX.Loose.Slack (S.W.margins a.valid 0 ()) a.r :=
  ⟨1, one_pos, fun i => by simpa [WX.margins,w,Msg.word] using a.slack i⟩

lemma tall : Concentrated (S.W.station.X a.w) a.z := by
  apply (S.W.loose_ord (.clear _)).upper_slack a.valid
    (ps := []) (vs := []) ⟨0,.nil⟩ _ (i := ()) Away.nil (by simp)
  simpa [a.z_eq,a.mass_eq] using a.margin

private lemma low :
    Limits.IsZero ((Γ (S.W.station.X a.w)).obj (a.z - a.arc.val)) := by
  apply Γ_zero_iff.mpr
  apply (S.W.loose_ord (.clear _)).lower_slack a.valid
    (ps := []) (vs := []) ⟨0,.nil⟩ _ (i := ()) Away.nil (by simp)
  have e : a.z - a.arc.val = -a.z := by
    rw [a.z_eq]
    simp [arc,radius,dt,add_smul,D]
  rw [e]; simpa [a.z_eq,a.mass_eq] using a.margin


lemma detect :
    (S.W.station.wireRig a.valid a.z).LSM ((a.arch a.valid).rig a.z)
      (Bare.into _ _ _ _ _ _) := by
  have : Mono ((Γmap (QSlot.π (S.W.station.X a.w) [a.arc])).app a.z) :=
    ((a.arch a.valid).reg.head.exact_sections a.z).mono_iff.mpr (a.low.eq_of_src _ _)
  have := (a.arch a.valid).scan.pm.splitMono ((S.W.station.scan a.valid).pm.repr a.tall)
    ((Γmap (QSlot.π (S.W.station.X a.w) [a.arc])).app a.z)
  rw [← (a.arch a.valid).ap_into]
  exact Rig.lsm_ap ..

private def cap : Cut S.W.P := ⟨a.D - S.W.ref, sub_nonneg.mpr a.D_ge⟩

private abbrev pc : Cut S.W.T := pinCut () a.cap

private lemma less : bench S = a.z - a.pc.val := by
  rw [bench_eq]
  change unary _ _ = unary _ _ - unary _ (_ - _)
  simp


variable (s : S.W.station.Slot [m.q S.W () l] x)
include s

private lemma clear :
    SlotAcyclic (RΓ (S.W.station.X x)) [m.q S.W () l, a.pc] := by
  refine (S.W.frameG (.clear _) s.valid).sliced.cr () (fun i => Pole.apart_def.mpr fun z => ?_)
  simp [cap,D_val,WKey.duration,Pole.atBase,Pole.H,WX.ref,Realization.ref,Label.baseSet]

  by_cases h : ∃ x : AbsPlace, x.base = Place.finite m.p ∧ Sum.inl x = z
  · obtain ⟨x,h,rfl⟩ := h
    right; simp [h]
  · exact .inl (.inr (fun x e f => h ⟨x,e,f⟩))

private lemma wide_iso (u) (h : u = bench S) (le : u ≤ a.z) :
    IsIso ((S.W.station.slot x [m.q S.W () l]).map (homOfLE le)) := by
  have e := s.reg.iso_of_mem (S.W.station.scan s.valid).pm.toIsSheaf
    (List.mem_singleton_self _) (a.clear l s) a.z
  rw [a.less] at h
  subst u
  exact e

lemma extend :
    (s.rig (bench S)).LSM (s.rig a.z) (Scan.up _ _ a.up) := by
  have := a.wide_iso l s _ rfl a.up
  have : IsIso ((Γ (S.W.station.slot x [m.q S.W () l])).map (homOfLE a.up)) :=
    inferInstanceAs <| IsIso ((sections _ _).map ((S.W.station.slot x [m.q S.W () l]).map (homOfLE a.up)))
  rw [← s.scan.ap_up]
  exact Rig.lsm_ap ..


end Swell

abbrev deck (x : S.α → Wrd Unit) (t) :=
  Bare C.R S.W.B S.W.dial x t

abbrev screen (z : Cut S.W.T) (x : S.α → Wrd Unit) (t) :=
  cabin C.R S.W.B S.W.dial [z] x t

abbrev panel (z : Cut S.W.T) (k : S.W.Probe) : Page k.sense :=
  ⟨[(k.tw S.W.dial).cut z]⟩

abbrev feed (t : S.W.T) (k : S.W.Probe) := k.tw S.W.dial t

abbrev screenInto (z : Cut S.W.T) (x : S.α → Wrd Unit) (t) :
    deck S x t ⟶ screen S z x t :=
  Bare.into _ _ _ x [z] t

lemma screenInto_eq (z : Cut S.W.T) (x : S.α → Wrd Unit) (t) (k : S.W.Probe) :
    screenInto S z x t k = (panel S z k).proj (feed S t k) (x k.i) :=
  (Page.proj_def (panel S z k) (feed S t k) (x k.i)).symm

variable (l : Cut ℝ)
abbrev fq := m.q S.W () l
abbrev pslot {x} (hx : S.W.Valid x) : S.W.station.Slot [fq S m l] x :=
  (S.W.loose_ord _).slot hx (m.forest S.W () l)

abbrev w0 : S.α → Wrd Unit := fun _ => m.word () 0
abbrev valid0 : S.W.Valid (w0 S m) := S.valid _

abbrev sender := S.W.station.wireRig (S.valid 1) (bench S)

abbrev addressee := (pslot S m l (valid0 S m)).rig (bench S)


abbrev linePanel := panel S (fq S m l)

lemma panel_dials (k : S.W.Probe) :
    m.Dials k.sense (linePanel S m l k).ps () l := by
  have e : (linePanel S m l k).ps = _ := m.scuts_pin S.W () l k
  rw [e]
  exact k.sense.restr_self _

abbrev voice (d : ℕ) :
    deck S 1 (bench S) ⟶ screen S (fq S m l) (w0 S m) (bench S) :=
  fun k => m.want (linePanel S m l k) (feed S (bench S) k) 0 d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
