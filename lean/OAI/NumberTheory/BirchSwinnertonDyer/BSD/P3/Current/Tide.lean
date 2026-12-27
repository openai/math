module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Dive

/-!
# Lower and upper incidence rules

Calm layer: includes the upper vanishing law and also a rectangular
lower vanishing law. By the buffer lemma in Dive, these give exact
divisibilities of graded maps against the incidence (after projection
to the phase event in question). In particular late products give
the corresponding containments if their profile is uniformly strictly
on one side of the incidence profile on that event.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open Cyc
lemma crop_mul {s t} (m : MeasurableSet s) (m' : MeasurableSet t) (u v) :
    L.crop s u * L.crop t v = L.crop (s∩t) (u*v) := by
  rw [crop_eq,crop_eq,crop_eq,map_mul,Events.inter _ m m',mul_assoc,
    (L.proj_bi s v).left_comm,mul_assoc]

lemma crop_one (s) : L.crop s 1 = L.proj s := by rw [crop_eq,map_one,one_mul]

/-- Exponent box. -/
abbrev expo (p : Nat.Primes) (x y : I) (a b : ℕ) : List (Cut (Twist I (RefinedPole p) Seam)) :=
  [expPin p x a, expPin p y b]

include L in
lemma expo_regular (a b) : QSlot.Regular X (expo p x y a b) := by
  have h := L.measured.regular [x,y] (by simp [L.ne])
    (fun i => if i = x then Duration.exp p a else Duration.exp p b)
  simp [Ne.symm L.ne] at h
  exact h

omit [Finite I] [LinearOrder I] in
lemma expo_live (a b) : QSlot.Live X (pins p x y) (expo p x y a b) :=
  live_windows
    ((QSlot.killed _ List.mem_cons_self).mono (expPin_le_window ..))
    ((QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)).mono (expPin_le_window ..))


abbrev clock (p : Nat.Primes) (b : ℕ) : Bi p := (amb p).y (AInf.z p ^ b)

/-- Profile below actual density on event. -/
def Below (h : EdgeProfile p) (E : Cut Seam) (s : Set (Pair p)) : Prop :=
  ∀ᵐ z, z ∈ s → ∀ g, h g ≤ E.val.density z g

/-- Annihilator modulo (p^n,X^a,α). -/
abbrev annih (n a : ℕ) (α w : Bi p) :=
  (Cyc.box n a α).colon {w}

def Floor : Prop :=
  ∀ {E : Cut Seam} (_ : E.val.Compact) (a b : ℕ)
    {s} (_ : MeasurableSet s) {h w}, Below h E s →
    Falls (annih n a (clock p b) w) h →
      Dark (expo_live a b) (seamCut x y E) (L.crop s w)

structure Calm : Prop where
  falls : L.FallsLaw
  floor : L.Floor

lemma mem_annih {α w z : Bi p} {a : ℕ} :
    z ∈ annih n a α w ↔ w*z ∈ Cyc.box n a α := by
  rw [annih, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

lemma box_annih (a) (α w : Bi p) : Cyc.box n a α ≤ annih n a α w :=
  fun _ h => mem_annih.mpr (Ideal.mul_mem_left _ _ h)

lemma cuts_annih (n a) (α w : Bi p) : Cuts (annih n a α w) n a :=
  (box_cuts ..).mono (box_annih ..)

lemma expo_box (a b s) :
    Cyc.box n a (clock p b) ≤ L.relations (expo_live a b) s := by
  rw [box_le, clock, map_pow]
  exact ⟨L.z_mem _ .snd _ (QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)) _,
    L.p_mem .., L.z_mem _ .fst _ (QSlot.killed _ List.mem_cons_self) _⟩

lemma calm (xy : Twins x y) (f : L.FallsLaw) : L.Calm where
  falls := f
  floor := by
    intro E hE a b s ms h w lo fw
    apply L.dark_of_test xy _ f (L.expo_regular a b) hE
    intro t mt g k cov st A hk
    by_cases fr : ∃ᶠ z in MeasureTheory.ae volume, z ∈ s ∩ t
    · obtain ⟨z, mz, hz, kz⟩ := (fr.and_eventually (lo.and cov)).exists
      have le : h ≤ g := fun i => (hz mz.1 i).trans (kz mz.2 i)
      filter_upwards [fw.strict (cuts_annih ..) (st.left le) A hk] with u hu
      rw [L.crop_mul ms mt, ← mem_relations]
      exact L.expo_box a b _ (mem_annih.mp (hu false))
    · refine .of_forall fun _ => ?_
      dsimp only
      have eq : (s ∩ t : Set _) =ᵐ[volume] (∅ : Set _) :=
        (not_frequently.mp fr).mono fun _ h => propext ⟨h, fun r => False.elim r⟩
      rw [L.crop_mul ms mt, crop_eq, L.proj_ae (ms.inter mt) MeasurableSet.empty eq,
        Events.empty, mul_zero, _root_.map_zero]

variable {qs : List (Cut (Twist I (RefinedPole p) Seam))}
variable (l : QSlot.Live X (pins p x y) qs)
variable {E : Cut Seam} (hE : E.val.Compact)

omit [Finite I] [LinearOrder I] in
lemma dark_iff {d : Cut T} {w : Ops X x y} :
    Dark l d w ↔ beam l d w = 0 := by
  constructor
  · intro h; apply Sat.ext_back; intro t; rw [beam_post]; exact h t
  · intro h t
    have eq := beam_post l d w (t-d) t (sub_add_cancel ..).le
    rw [h, Sat.zero_app] at eq
    exact eq.symm

open QSlot (Killed Live Restr)

include l in
omit [Finite I] [LinearOrder I] in
lemma killed_exponent (i : Side) :
    ∃ a : ℕ, Killed (QSlot X qs) (expPin p (i.axis x y) a) := by
  obtain ⟨a, ka⟩ := l _ (i.sub List.mem_cons_self)
  rw [← map_nsmul, nsmul_one] at ka
  exact ⟨_, ka⟩

omit [Finite I] [LinearOrder I] in
private lemma rest {u v} (ku : Killed (QSlot X qs) u) (kv : Killed (QSlot X qs) v) :
    Restr X [u,v] qs := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h
  · exact ku
  · exact List.mem_singleton.mp h ▸ kv

lemma upper_enter {a : NNReal} (kx : Killed (QSlot X qs) (window p x a))
    {s w} (hw : w ∈ L.contact hE a s) :
    Enters (beam l 0 (L.crop s w)) (beam l (seamCut x y E) 1) := by
  obtain ⟨m, km⟩ := killed_exponent l .snd
  obtain ⟨b, kb⟩ := L.killed_y hE a
  let v : Cut T := window p y m
  have ky := km.mono (expPin_le_window ..)
  have l' : Live X (pins p x y) [v + seamCut x y E, window p x a] := by
    apply live_windows (QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (v := b+m)
    rw [map_add]
    exact Dive.ear_killed kb
  exact beam_enters_descend _ (Dive.upper (L.regular E a) l' _ hw) (rest ky kx)

private lemma resid {a} {α y : Bi p} (h : y ∈ Cyc.box n a α) :
    ∃ c, y - α*c ∈ Cyc.box n a 0 := by
  rw [← mem_plus]
  have le : Cyc.box n a α ≤ plus (Cyc.box n a 0) α := by
    rw [box_le]
    exact ⟨mem_plus.mpr ⟨1, by simp⟩, (box_cuts ..).mono le_sup_left⟩
  exact le h

private lemma resid_annih {a} {α y c : Bi p} (h : y - α*c ∈ Cyc.box n a 0) (β) :
    annih n a α β ≤ annih n a y (c * β) := by
  have le : Cyc.box n a α ≤ annih n a y c := by
    rw [box_le, mem_annih, mul_comm c]
    have k : Cyc.box n a 0 ≤ Cyc.box n a y :=
      box_le.mpr ⟨Ideal.zero_mem _, box_cuts ..⟩
    exact ⟨(Submodule.sub_mem_iff_right _ (box_mem n a y)).mp (k h), cuts_annih ..⟩
  intro z hz
  rw [mem_annih, mul_assoc]
  exact mem_annih.mp (le (mem_annih.mp hz))

def Tempo (n a : ℕ) (α : Bi p) : Prop := ∃ b, clock p b ∈ Cyc.box n a α

include hE in
lemma lower_enter (calm : L.Calm) {a : ℕ} (kx : Killed (QSlot X qs) (expPin p x a))
    {s} (ms : MeasurableSet s) {h α β} (lo : Below h E s)
    (buff : Tempo n a α) (f : Falls (annih n a α β) h) :
    Enters (beam l (seamCut x y E) (L.crop s β)) (beam l 0 (L.bi α)) := by
  obtain ⟨b, hb⟩ := buff
  obtain ⟨d, hd⟩ := resid hb
  have van := (dark_iff _).mp (calm.floor hE a b ms lo (f.mono (resid_annih hd β)))
  obtain ⟨m, km⟩ := killed_exponent l .snd
  let u : Cut T := expPin p x a
  let v : Cut T := expPin p y m
  let b' : Cut T := expPin p y b
  let ws := [v + b', u]
  have ku : Killed (QSlot X ws) u :=
    QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have l' : Live X (pins p x y) ws := by
    apply live_windows (ku.mono (expPin_le_window ..))
    have kv : Killed (QSlot X ws) (expPin p y (m+b)) := by
      rw [map_add]
      exact QSlot.killed _ List.mem_cons_self
    exact kv.mono (expPin_le_window ..)
  have perm : [b', u].Perm (expo p x y a b) := List.Perm.swap ..
  refine beam_enters_descend _ (Dive.lower ((L.expo_regular a b).subperm perm.subperm)
    l' _ _ _ (L.crop s (d * β)) (TowerEnd.slot ws l' (L.bi (clock p b))) ?_ ?_ ?_) (rest km kx)
  · rw [clock, bi_y]
    exact L.reads_z ..
  · rw [← beam_descend (expo_live a b) _ _ (QSlot.killed_of_subset _ perm.symm.subset),
      van, Sat.descend_zero]
  · have le : Cyc.box n a 0 ≤ L.relations l' s := box_le.mpr
      ⟨Ideal.zero_mem _, L.p_mem .., L.z_mem _ .fst a ku s⟩
    have mem := (L.mem_relations ..).mp (le ((Cyc.box ..).mul_mem_right β hd))
    rw [sub_mul, map_sub, map_sub, sub_eq_zero, mul_assoc, crop_eq, crop_eq] at mem
    rw [mul_comm (clock p b), map_mul L.bi, map_mul L.bi, mul_assoc, ←(L.proj_bi ..).eq,
      ←mul_assoc, mul_assoc (L.bi α), map_mul (TowerEnd.slot ..), map_mul (TowerEnd.slot ..)
        (L.bi α)] at mem
    exact mem.symm

lemma tempo_of (n a : ℕ) (α : Bi p)
    (h : ∀ I : Ideal (Bi p), (p : Bi p ⧸ I) = 0 →
      IsNilpotent (Ideal.Quotient.mk I (amb p).X) → Ideal.Quotient.mk I α = 0 →
      IsNilpotent (Ideal.Quotient.mk I ((amb p).y (AInf.z p)))) :
    Tempo n a α := by
  simp only [Tempo, clock, map_pow]
  change (amb p).y (AInf.z p) ∈ (Cyc.box n a α).radical
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  intro I hi
  have := hi.2
  obtain ⟨m, c⟩ := box_le.mp hi.1
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (h I (IsNilpotent.eq_zero ⟨_, c.zeroP⟩) ⟨_, c.zeroX⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr m)).eq_zero

lemma tempo_product (n a : ℕ) (A : Cyc.Chart p) (sh u) : Tempo n a (A.P sh u) := by
  apply tempo_of
  intro I hp hx mem
  rw [Chart.P, Chart.map_product] at mem
  exact A.nil_of_product _ sh hp hx mem

variable {L}
include hE

lemma Calm.swell (calm : L.Calm) {s} (ms : MeasurableSet s) {h k : EdgeProfile p}
    (cov : h.Covers E.val s) (st : Strict h k) {A : Cyc.Chart p} (hk : A.Stable k) :
    ∀ᶠ u in A.sampling k, ∀ sh,
      Enters (beam l 0 (L.crop s (A.P sh u))) (beam l (seamCut x y E) 1) := by
  obtain ⟨a, ka⟩ := killed_exponent l .fst
  filter_upwards [calm.falls hE a ms cov st A hk] with u hu sh
  exact L.upper_enter l hE (ka.mono (expPin_le_window ..)) (hu sh)

lemma Calm.ebb (calm : L.Calm) {s} (ms : MeasurableSet s) {h k : EdgeProfile p}
    (lo : Below h E s) (st : Strict k h) {A : Cyc.Chart p} (hk : A.Stable k) :
    ∀ᶠ u in A.sampling k, ∀ sh,
      Enters (beam l (seamCut x y E) (L.proj s)) (beam l 0 (L.bi (A.P sh u))) := by
  obtain ⟨a, ka⟩ := killed_exponent l .fst
  filter_upwards [box_open st hk n a] with u hu sh
  rw [←L.crop_one]
  exact L.lower_enter l hE calm ka ms lo (tempo_product ..)
    ((hu sh).falls_self.mono (box_annih ..))

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
