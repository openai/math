module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Box

/-!
# Tightening uniform estimates after phase calibration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits MeasureTheory Filter
open SharedCat QSlot P2
open scoped NNReal ENNReal
variable {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]
variable {M A : Type*} [Category* M] [Preadditive M] [Category* A] [Abelian A] [LengthInf A]
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}
variable [Q.Additive]
local notation "T" => Twist I (RefinedPole p) Seam

structure Scope (X : Sh I T (Obj M)) (Q : Obj M ⥤ A) where
  i : I
  t : T

namespace Scope

variable (P : Scope X Q) {a b d k : Cut (Duration p)}
local notation "Tower" => TowerEnd X [expPin p P.i 1]

abbrev view (a : Cut (Duration p)) : A :=
  Q.obj ((Γ (QSlot X [durationPin P.i a])).obj P.t)

def cut (h : a ≤ b) : P.view b ⟶ P.view a :=
  Q.map ((Γmap (shrink X (show durationPin P.i a ≤ durationPin P.i b from (durationPin P.i).monotone' h))).app P.t)

def read (a : Cut (Duration p)) : Tower →+* End (P.view a) :=
  TowerEnd.probe Q _ (live_duration a) P.t

@[reassoc (attr := simp)]
lemma cut_cut {I : Type} [Finite I] [LinearOrder I] {M A : Type*}
    [Category* M] [Preadditive M] [Category* A] [Abelian A] [LengthInf A]
    {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}
    [Q.Additive]
    (P : Scope X Q) {a b d : Cut (Duration p)} (ha : a ≤ b) (hb : b ≤ d) :
    P.cut hb ≫ P.cut ha = P.cut (ha.trans hb) := by
  unfold cut view shrink
  rw [← Q.map_comp, ← NatTrans.comp_app, ← Γmap_comp]
  simp

omit [LengthInf A] in
@[reassoc]
lemma cut_read [LengthInf A]
    {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}
    [Q.Additive] (P : Scope X Q) {a b : Cut (Duration p)}
    (h : a ≤ b) (x : TowerEnd X [expPin p P.i 1]) :
    P.cut h ≫ (P.read a x).coeHom = (P.read b x).coeHom ≫ P.cut h := by
  simp only [view,cut,read,shrink,TowerEnd.probe_coeHom,TowerEnd.gamma_coeHom,
    ← Q.map_comp, ← NatTrans.comp_app, ← Γmap_comp]
  unfold End.coeHom
  rw [TowerEnd.res_slot x _ _ (live_duration b)]

structure Clear (r : ℝ) : Prop where
  finite (a : _) : elen (P.view a) ≠ ⊤
  length (a : _) : (elen (P.view a)).toReal = r * mass a.val
  epi {a b : _} (h : a ≤ b) : Epi (P.cut h)

variable (E : PhaseEvents p X)

omit [LengthInf A] in
lemma slit [LengthInf A]
    {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}
    [Q.Additive] (P : Scope X Q) (E : PhaseEvents p X) (d) {s} (hs : MeasurableSet s) :
    ∃ g, P.cut (Duration.piece_le s d) ≫ g = (P.read d (E.event P.i s)).coeHom := by
  have k := killed X (List.mem_cons_self (a := durationPin P.i (Duration.piece s d)) (l := []))
  have r : Restr X [durationPin P.i d] [durationPin P.i (Duration.piece s d)] := by
    simpa [Restr] using k.mono ((durationPin P.i).monotone' (Duration.piece_le ..))
  obtain ⟨g,e,-⟩ := split_slot (E.event P.i s) (live_duration d) r (by
      rintro t _ hp; obtain rfl := List.mem_singleton.mp hp
      exact (E.shaded P.i).kill hs d _ _ (killed _ List.mem_cons_self) t)
    ((E.shaded P.i).slot_one hs _ k)
  refine ⟨Q.map ((Γmap g).app P.t),?_⟩
  unfold cut shrink read
  rw [TowerEnd.probe_coeHom,TowerEnd.gamma_coeHom,← Q.map_comp,← NatTrans.comp_app,← Γmap_comp,e]
  rfl

variable {P} {W : Cut (Duration p)} {N : A}
set_option quotPrecheck false in
local notation:max "project " d:max s:max => (P.read d (E.event P.i s)).coeHom

lemma across (ha : a ≤ W) (hb : b ≤ W) {s} (hs : MeasurableSet s)
    (le : ∀ᵐ x, x ∈ s → a.val x ≤ b.val x) (y : N ⟶ P.view W)
    (hy : y ≫ P.cut hb = 0) :
    y ≫ P.cut ha ≫ project a s = 0 := by
  obtain ⟨g,hg⟩ := P.slit E a hs
  have h := Duration.piece_le_of hs le
  rw [← hg, cut_cut_assoc, ← P.cut_cut_assoc h hb, ← Category.assoc, hy, zero_comp]

lemma across' (ha : a ≤ W) (hb : b ≤ W) {s} (hs : MeasurableSet s)
    (le : ∀ᵐ x, x ∈ s → a.val x ≤ b.val x) (y : N ⟶ P.view W)
    (hy : y ≫ P.cut hb ≫ project b s = 0) :
    y ≫ P.cut ha ≫ project a s = 0 := by
  rw [cut_read,← Category.assoc] at hy
  have h := across E ha hb hs le _ hy
  rw [Category.assoc,← cut_read_assoc] at h
  have idem : project a s ≫ project a s = project a s := by
    change (P.read a (E.event P.i s)) * P.read a (E.event P.i s) = P.read a (E.event P.i s)
    rw [← map_mul]
    simp
  rwa [idem] at h

private lemma real_zero {x : ℝ≥0∞} (h : x ≠ ⊤) : x.toReal = 0 ↔ x = 0 := by
  simp [ENNReal.toReal_eq_zero_iff,h]

namespace Clear
lemma void {I : Type} [Finite I] [LinearOrder I] {M A : Type*}
    [Category* M] [Preadditive M] [Category* A] [Abelian A] [LengthInf A]
    {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}
    [Q.Additive] {P : Scope X Q} {r : ℝ} (H : P.Clear r) : IsZero (P.view 0) := by
  rw [← elen_eq_zero, ← real_zero (H.finite _), H.length]
  simp

open scoped Topology

lemma zero_of_shavings {I : Type} [Finite I] [LinearOrder I] {M A : Type*}
    [Category* M] [Preadditive M] [Category* A] [Abelian A] [LengthInf A]
    {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}
    [Q.Additive] {P : Scope X Q} {k : Cut (Duration p)} {N : A}
    {r : ℝ} (H : P.Clear r) (x : N ⟶ P.view k)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (a : _) (ha : a ≤ k),
      mass k.val - mass a.val ≤ ε ∧ x ≫ P.cut ha = 0) : x = 0 := by
  have f := ne_top_of_le_ne_top (H.finite _) (erk_le_elen_target x)
  rw [← erk_eq_zero,← real_zero f]
  apply le_antisymm _ ENNReal.toReal_nonneg
  have lim : Tendsto (fun ε : ℝ => |r| * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from tendsto_id'.mpr nhdsWithin_le_nhds).const_mul |r|
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨a,ha,e,h⟩ := h ε he
  have := H.epi ha
  have t := erk_add_erk_le_erk_comp_add_elen x (P.cut ha)
  rw [h,erk_zero,zero_add,erk_of_epi (P.cut ha)] at t
  have t := ENNReal.toReal_mono (H.finite _) t
  rw [ENNReal.toReal_add f (H.finite _), H.length,H.length] at t
  calc
    _ ≤ r * (mass k.val - mass a.val) := by linarith
    _ ≤ _ := mul_le_mul (le_abs_self _) e
      (sub_nonneg.mpr (mass.monotone' ha)) (abs_nonneg _)

variable {r : ℝ} (H : P.Clear r)
include H

local notation "D" => Duration.window p

lemma tighten {w} (hk : k ≤ d) (hd : d ≤ D w)
    (y : N ⟶ P.view (D w)) {s} (hs : MeasurableSet s)
    (test : ∀ᶠ c in cells p, c.s ⊆ s → ∀ {v u} (hu : u ≤ w) (hv : v ≤ u),
      Duration.Scale k d c v u →
        y ≫ P.cut (Duration.window_mono p (hv.trans hu)) ≫ project (D v) c.s = 0) :
    y ≫ P.cut (hk.trans hd) ≫ project k s = 0 := by
  apply H.zero_of_shavings
  intro ε he
  obtain ⟨a,ha,me,scale⟩ := Duration.cell_scale hk hd he
  refine ⟨a,ha,me,?_⟩
  rw [Category.assoc, Category.assoc, ← cut_read, cut_cut_assoc]
  have h := ha.trans (hk.trans hd)
  refine cell_glue _ (E.event_ae P.i)
    (P := fun x => y ≫ P.cut h ≫ (P.read a x).coeHom = 0) ?_ ?_ hs ?_
  · simp
  · simp +contextual
  filter_upwards [test,scale] with c test scale sub
  rcases scale with z | ⟨u,hu,v,hv,sc,le⟩
  · exact across E h (show 0 ≤ D w from (D w).prop) c.meas
      (Eventually.of_forall (by intro x hx; rw [z x hx]; change 0 ≤ (0 : Duration p) x; simp)) y (H.void.eq_of_tgt _ _)
  · refine across' E h _ c.meas (Eventually.of_forall ?_) y (test sub hu hv sc)
    simp only [Duration.window_apply]
    exact le

/-- Tightening a vanishing identity on an event. -/
lemma vanish (d) (a : Tower) {s} (hs : MeasurableSet s)
    (test : ∀ᶠ c in cells p, c.s ⊆ s → ∀ v : ℝ≥0,
      (∀ x ∈ c.s, v * Phase.period p ≤ d.val x) →
        P.read (D v) (E.event P.i c.s * a) = 0) :
    P.read d (E.event P.i s * a) = 0 := by
  obtain ⟨w,hd⟩ := Duration.exists_window d
  have := H.epi hd
  rw [map_mul]
  change (P.read d a).coeHom ≫ project d s = 0
  rw [← cancel_epi (P.cut hd), cut_read_assoc, comp_zero]
  apply H.tighten E le_rfl hd _ hs
  filter_upwards [test] with c t sub v u hu hv sc
  have z := t sub v (fun x h =>
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hv)
      (Phase.period_pos p).le).trans (sc x h).1)
  rw [map_mul] at z
  change (P.read _ _).coeHom ≫ project (D v) c.s = 0 at z
  rw [← cut_read_assoc,z,comp_zero]

/-- Tightening kernel detection. -/
lemma rebound (hk : k ≤ d) (a : Tower)
    (test : ∀ᶠ c in cells p, ∀ {v u} (hv : v ≤ u), Duration.Scale k d c v u →
      ∀ {N : A} (y : N ⟶ P.view (D u)),
        y ≫ (P.read (D u) (E.event P.i c.s * a)).coeHom = 0 →
        y ≫ project (D u) c.s ≫ P.cut (Duration.window_mono p hv) = 0)
    (x : N ⟶ P.view d) (hx : x ≫ (P.read d a).coeHom = 0) :
    x ≫ P.cut hk = 0 := by
  obtain ⟨w,hd⟩ := Duration.exists_window d
  have := H.epi hd
  rw [← cancel_epi (pullback.fst x (P.cut hd)), pullback.condition_assoc, cut_cut, comp_zero]
  suffices pullback.snd x (P.cut hd) ≫ P.cut (hk.trans hd) ≫ project k Set.univ = 0 by
    simpa [End.coeHom] using this
  apply H.tighten E hk hd _ MeasurableSet.univ
  filter_upwards [test] with c t _ v u hu hv sc
  rw [← P.cut_cut_assoc (Duration.window_mono p hv) (Duration.window_mono p hu), cut_read,
    ← Category.assoc]
  apply t hv sc
  rw [map_mul]
  change _ ≫ (P.read (D u) a).coeHom ≫ project (D u) c.s = 0
  rw [Category.assoc, cut_read_assoc, ← Category.assoc]
  refine across E _ hd c.meas (Eventually.of_forall ?_) _ ?_
  · intro x h; rw [Duration.window_apply]; exact (sc x h).1
  rw [Category.assoc,← cut_read, ← pullback.condition_assoc, hx, comp_zero]

end Clear

omit [Q.Additive] in
lemma clear [Q.Additive] (P : Scope X Q) [Subsingleton I] [PreservesFiniteColimits Q]
    {r : ℝ} {S : Sounder X Q r} (B : S.Beacon) : P.Clear r := by
  have g a : Gates Twist.rectangleHom [P.i] [(durationPin P.i a : Cut T)] :=
    .cons (gate_duration _ _) .nil
  have n : [P.i].Nodup := by simp
  have f i : i ∈ [P.i] := List.mem_singleton.mpr (Subsingleton.elim ..)
  constructor
  · intro a; exact S.gauge _ (S.regular_gates (g a) n) P.t
  · intro a
    have t := B.flat (g a) n f P.t
    unfold Sounder.read at t
    rw [Gauge.len_read] at t
    simpa [ticket_duration] using t
  · intro a b h
    let c : Cut (Duration p) := ⟨b.val-a.val,sub_nonneg.mpr h⟩
    have eq : c + a = b := Subtype.ext (sub_add_cancel ..)
    let x := P.t - (durationPin P.i a : Cut T).val
    have st : Stripe x P.t [durationPin P.i c] [durationPin P.i b] [durationPin P.i a] :=
      .tail (sub_add_cancel ..) (by rw [← map_add,eq])
    have m := (st.sections_ses (S.regular_gates (g _) n)
      (S.frame.gates_full S.sheaf (g c) n f x)).epi
    rw [Step.sections_res] at m
    exact Q.map_epi _

end Scope
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
