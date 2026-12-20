module
public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.Cat.Zero

/-!
# Axialization

Cut a full packet system to its diagonal widths; retain axial packets,
walls and axis marker actions. At diagonal widths this changes none of
these, under `axializeIso`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj RankCircuits.EC
open scoped GOp

namespace Axialize

variable {ι : Type} {C : Stage}

/-- Either retain or switch off an object. -/
structure Setting (X : C.Obj) where
  obj : C.Obj
  incl : obj ⟶ₒ X
  proj : X ⟶ₒ obj

def Setting.keep (X : C.Obj) : Setting X := ⟨X, X.id, X.id⟩

def Setting.off (X : C.Obj) : Setting X := ⟨0, 0, 0⟩

variable (X : Herm ι ℚ → C.Obj)

open Classical in
def switch (A : Herm ι ℚ) : Setting (X A) :=
  if A.IsDiag then .keep _ else .off _

variable {A B : Herm ι ℚ}

theorem on_diag (h : A.IsDiag) : switch X A = .keep _ := ite_eq_left h

theorem sub (h : ¬A.IsDiag) : Subsingleton (switch X A).obj := by
  rw [switch, ite_eq_right h]
  exact subsingleton_zero

def iso (h : A.IsDiag) : (switch X A).obj ≅ₒ X A :=
  ⟨(switch X A).incl, by rw [on_diag _ h]; exact Function.bijective_id⟩

variable {X}

abbrev cut (X : Herm ι ℚ → C.Obj) (A) := (switch X A).obj

open Classical in
/-- Compress an operator, optionally setting it to zero. -/
def opIf (P : Prop) (f : GOp X X) : GOp (cut X) (cut X) where
  deg := f.deg
  run A B := if P then (switch X B).proj ∘ₒ f.run A B ∘ₒ (switch X A).incl else 0
  off h := by rw [f.off h]; simp

theorem runIf {P : Prop} (h : P) (f : GOp X X) (A B) :
    (opIf P f).run A B = (switch X B).proj ∘ₒ f.run A B ∘ₒ (switch X A).incl :=
  ite_eq_left h

theorem notIf {P : Prop} (h : ¬P) (f : GOp X X) (A B) : (opIf P f).run A B = 0 :=
  ite_eq_right h

theorem inter {P : Prop} (h : P) (f : GOp X X) (ha : A.IsDiag) (hb : B.IsDiag) :
    (iso X hb).hom ∘ₒ (opIf P f).run A B = f.run A B ∘ₒ (iso X ha).hom := by
  change (switch X B).incl ∘ₒ _ = _ ∘ₒ (switch X A).incl
  rw [runIf h]
  rw [on_diag _ hb]
  simp [Setting.keep]

@[simp] theorem deg (P : Prop) (f : GOp X X) : (opIf P f).deg = f.deg := rfl

theorem opIf_one {P : Prop} (h : P) : opIf P (1 : GOp X X) = 1 := by
  refine GOp.ext_on rfl ?_
  intro A B e
  simp only [deg, GOp.deg_one, add_zero] at e; subst B
  by_cases ha : A.IsDiag
  swap
  · have := sub X ha; exact Subsingleton.elim ..
  rw [runIf h, GOp.run_one, GOp.run_one]
  unfold cut
  rw [on_diag _ ha]
  simp [Setting.keep]

theorem opIf_mul {P Q R : Prop} (h : R ↔ P ∧ Q) (f g : GOp X X)
    (hd : Q → g.deg.IsDiag) :
    opIf R (f*g) = opIf P f * opIf Q g := by
  refine GOp.ext rfl ?_
  funext A B
  rw [GOp.run_mul_right _ _ rfl, deg]
  by_cases ha : A.IsDiag
  swap
  · have := sub X ha; exact Subsingleton.elim ..
  by_cases hp : P
  swap
  · rw [notIf hp, notIf (fun hr => hp (h.mp hr).1)]; simp
  by_cases hq : Q
  swap
  · rw [notIf hq, notIf (fun hr => hq (h.mp hr).2)]; simp
  rw [runIf hp, runIf hq, runIf (h.mpr ⟨hp, hq⟩), GOp.run_mul_right _ _ rfl]
  unfold cut
  rw [on_diag _ (ha.add (hd hq))]
  simp [Setting.keep, Hom.assoc]

theorem opIf_commute {P Q : Prop} {f g : GOp X X} (h : Commute f g)
    (hf : P → f.deg.IsDiag) (hg : Q → g.deg.IsDiag) :
    Commute (opIf P f) (opIf Q g) := by
  rw [Commute, SemiconjBy, ← opIf_mul Iff.rfl f g hg, ← opIf_mul and_comm g f hf, h.eq]

theorem opIf_cover {P Q : Prop} (hp : P) (hq : Q) {f g : GOp X X}
    (hf : f.deg.IsDiag) (hg : g.deg.IsDiag) (h : f.Cover g A) :
    (opIf P f).Cover (opIf Q g) A := by
  unfold GOp.Cover
  by_cases ha : A.IsDiag
  swap
  · have := sub X ha; exact Subsingleton.elim ..
  rw [GOp.range, GOp.range, deg, deg, runIf hp, runIf hq]
  unfold cut
  rw [on_diag _ ha, on_diag _ (ha.sub hf), on_diag _ (ha.sub hg)]
  simp [Setting.keep]
  exact h

open PktMode

def wall (D : WallAct WallPos.weight X) : WallAct WallPos.weight (cut X) where
  op p := opIf (axial.Active p) (D p)
  deg p := D.deg p
  zero := by rw [D.zero]; exact opIf_one axial.active_zero
  add p q := by
    rw [D.add]
    exact opIf_mul (active_add ..) _ _ (fun h => by rw [D.deg]; exact h.weight)

theorem wall_ok [Finite ι] {D : WallAct WallPos.weight X} {c}
    (h : full.WallOK D c) : axial.WallOK (wall D) c where
  vol A := by
    by_cases ha : axial.Width A
    · rw [cut, on_diag _ ha, ha.delta]
      exact h.vol_delta width_full
    · rw [delta_non_width ha, Rat.cast_zero, mul_zero]
      exact vol_eq_zero_of_subsingleton (sub X ha)
  cover {a b} ha hab A s t hp := by
    have hb : axial.Ray b.col := by
      rcases hab.1 with e | e <;> simpa [e] using ha
    apply opIf_cover (ha.active s) (hb.active t)
    · rw [D.deg]; exact (ha.active s).weight
    · rw [D.deg]; exact (hb.active t).weight
    · exact h.cover ray_full hab A s t hp

variable {κ : Type} [Finite κ] {M : MarkAlg}
    {inc : Herm κ ℚ →+ Herm ι ℚ}

def mark (m : MarkerAct M inc X) (hi : ∀ T, (inc T).IsDiag) : MarkerAct M inc (cut X) where
  op a := opIf True (m a)
  deg := m.deg
  one := by rw [m.one]; exact opIf_one trivial
  mul a b := by
    rw [m.mul]
    exact opIf_mul (by simp) _ _ (fun _ => by rw [m.deg]; exact hi _)
  add h A B := by ext; simp [runIf trivial, m.add h]

variable {m : MarkerAct M inc X} (hi : ∀ T, (inc T).IsDiag)

theorem mark_linear {K} (h : m.Linear K) : (mark m hi).Linear K := by
  intro r A
  by_cases ha : A.IsDiag
  swap
  · have := sub X ha; exact Subsingleton.elim ..
  change (opIf True _).run _ _ = _
  rw [runIf trivial, h]
  unfold cut
  rw [on_diag _ ha]
  simp [Setting.keep]
  rfl

theorem mark_cover (h : m.Cover) : (mark m hi).Cover := by
  intro a b hab A hp
  exact opIf_cover trivial trivial (by rw [m.deg]; exact hi _)
    (by rw [m.deg]; exact hi _) (h hab A hp)

theorem mark_commutes {D : WallAct WallPos.weight X} (h : m.Commutes D) :
    (mark m hi).Commutes (wall D) := by
  intro a p
  exact opIf_commute (h a p) (fun _ => by rw [m.deg]; exact hi _)
    (fun hp => by rw [D.deg]; exact hp.weight)

end Axialize

namespace PacketSys

open Axialize PktMode OrderDual

variable [RFClosed] {ι : Type} [Finite ι] {S : ArithSys} {E : Geo}
    (X : PacketSys S E ι)

open Classical in
/-- Retain diagonal widths and axial walls and packets. -/
def axialize : PacketSys S E ι where
  W := cut X.W
  D := wall X.D
  Y A B w v g d := if axial.Column v then
    ((switch X.W A).incl.rf.slot B w).fiber.dmap (X.Y A B w v g d) else ⊥

variable {A C : Herm ι ℚ}

/-- Canonical iso at a diagonal width. -/
def axializeIso (ha : A.IsDiag) : X.axialize.W A ≅ₒ X.W A :=
  iso X.W ha

theorem axializeIso_wall (ha : A.IsDiag) (hc : C.IsDiag) {p} (hp : axial.Active p) :
    (X.axializeIso hc).hom ∘ₒ (X.axialize.D p).run A C =
      (X.D p).run A C ∘ₒ (X.axializeIso ha).hom :=
  inter hp _ ha hc

theorem axializeIso_pkt (ha : A.IsDiag) {v : Col ι} (hv : v.IsAxis) (B w g d) :
    ((X.axializeIso ha).hom.rf.slot B w).fiber.dmap (X.Y A B w v g d) =
      X.axialize.Y A B w v g d :=
  (ite_eq_left (show axial.Column v from hv)).symm

private theorem dmap_id {B w} (T : (S.R E).Obj) (U : (T.rf.slot B w).DCut) :
    (T.id.rf.slot B w).fiber.dmap U = U := by
  rw [rf_id]
  exact Hom.id_dmap U

theorem respects_zero (A C) : X.Respects (0 : X.W A ⟶ₒ X.W C) := by
  intro B w v g d
  rw [Hom.rf_zero]
  exact Hom.map_le.mpr (fun _ _ => Cut.zero_mem _)

variable {X} {c K : ℝ}

theorem Respects.axialize (P : Prop) (f : GOp X.W X.W) (h : X.Respects (f.run A C)) :
    X.axialize.Respects ((opIf P f).run A C) := by
  by_cases hp : P
  swap
  · rw [notIf hp]; exact respects_zero _ _ _
  by_cases ha : A.IsDiag
  swap
  · have := sub X.W ha
    rw [Subsingleton.elim ((opIf P f).run A C) 0]; exact respects_zero _ _ _
  by_cases hc : C.IsDiag
  swap
  · have := sub X.W hc
    rw [Subsingleton.elim ((opIf P f).run A C) 0]; exact respects_zero _ _ _
  rw [runIf hp]
  intro B w v g d
  dsimp +instances only [PacketSys.axialize, cut]
  rw [on_diag X.W ha, on_diag X.W hc]
  by_cases hv : axial.Column v
  · simpa only [Setting.keep, ite_eq_left hv, dmap_id, Hom.id_comp, Hom.comp_id] using! h B w v g d
  · simp only [ite_eq_right hv, ofDual_bot, le_top]

theorem Base.axialize (h : X.Base .full c) : X.axialize.Base .axial c where
  wall := wall_ok h.wall
  triangle e := by cases e
  respects p A C := Respects.axialize _ _ (h.respects p A C)
  off hv _ _ _ _ _ := ite_eq_right hv
  neg A B w v g d := by
    dsimp +instances only [PacketSys.axialize]
    rw [h.neg]
    classical
    exact if_congr (axial.column_neg) rfl rfl
  packets {α A v} hv := by
    dsimp +instances only [R, PacketSys.axialize, cut]
    rw [on_diag _ hv.pd.width]
    simpa only [Setting.keep, ite_eq_left (hv.column _), dmap_id] using!
      h.packets (.full hv.pd.pd hv.valid)
  complement {A} ha {v} hv B w s hs j g C e := by
    have hc : axial.Width C := by
      rw [show C = A - s.val • v.sq ℚ from eq_sub_of_add_eq e]
      exact ha.width.sub (hv.ray.sq.smul _)
    have hp := ((axial.ray_wall j).mpr hv.ray).active s
    dsimp +instances only [slot, R, PacketSys.axialize, cut, WallAct.single, Axialize.wall]
    rw [runIf hp, on_diag _ ha.width, on_diag _ hc]
    simpa only [Setting.keep, ite_eq_left hv, dmap_id, Hom.id_comp, Hom.comp_id] using!
      h.complement (pd_full.mpr ha.pd) hv.allowed B w s hs j g C e
  mix e := by cases e

theorem Valid.axialize (h : X.Valid .full c K) : X.axialize.Valid .axial c K where
  toBase := h.toBase.axialize
  nonneg := h.nonneg
  degree A := by
    by_cases ha : axial.Width A
    · dsimp only [R, PacketSys.axialize, cut]
      rw [on_diag _ ha]
      exact h.degree A
    obtain ⟨C, hc⟩ := (X.axialize.pre A).degree_bound
    intro B w
    simpa [h.toBase.axialize.rho, delta_non_width ha] using hc B w
  grid hv B := by
    dsimp +instances only [slot, R, PacketSys.axialize, cut]
    rw [on_diag _ hv.pd.width]
    simpa only [Setting.keep, ite_eq_left (hv.column _), dmap_id] using!
      h.grid (.full hv.pd.pd hv.valid) B
  diagonal {_} ha {_} hv B w C hp := by
    dsimp +instances only [R, PacketSys.axialize, cut]
    rw [on_diag _ ha.width]
    simpa only [Setting.keep, ite_eq_left hv, dmap_id] using!
      h.diagonal (pd_full.mpr ha.pd) hv.allowed B w C hp

variable (X) {κ : Type} [Finite κ] {M : MarkAlg}
    {inc inc' : Herm κ ℚ →+ Herm ι ℚ}

/-- Cut a marker action in diagonal directions. -/
def axializeMark (m : MarkerAct M inc X.W) (hi : ∀ T, (inc T).IsDiag) :
    MarkerAct M inc X.axialize.W := mark m hi

theorem axializeIso_mark (ha : A.IsDiag) (hc : C.IsDiag) (m : MarkerAct M inc X.W)
    (hi : ∀ T, (inc T).IsDiag) (a) :
    (X.axializeIso hc).hom ∘ₒ (X.axializeMark m hi a).run A C =
      (m a).run A C ∘ₒ (X.axializeIso ha).hom :=
  inter trivial _ ha hc

variable {X} {m : MarkerAct M inc X.W} (hi : ∀ T, (inc T).IsDiag)

theorem axializeMark_commute {n : MarkerAct M inc' X.W}
    (hi' : ∀ T, (inc' T).IsDiag) {a b} (h : Commute (m a) (n b)) :
    Commute (X.axializeMark m hi a) (X.axializeMark n hi' b) :=
  opIf_commute h (fun _ => by rw [m.deg]; exact hi _) (fun _ => by rw [n.deg]; exact hi' _)

theorem MarkValid.axialize (h : X.MarkValid m) :
    X.axialize.MarkValid (X.axializeMark m hi) where
  linear := mark_linear hi h.linear
  commutes := mark_commutes hi h.commutes
  cover := mark_cover hi h.cover
  respects a A C := Respects.axialize _ _ (h.respects a A C)

end PacketSys
end OAI.NumberTheory.BSD
