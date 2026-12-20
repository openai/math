module
public import OAI.NumberTheory.BSD.C05.Var.Border.Append
public import OAI.NumberTheory.BSD.C05.Var.Border.Eliminate

/-!
# Free spectator evaluations
A single site on the extended axes works for every annex: resolve
every axis outside the original scope (in the chosen block) at
the one new tip. Here we work over two laws on PP lengths.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Plot

open Term HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage
open scoped Matrix

variable {b : Bool}
variable {M : MarkAlg} {C : Stage} [C.Tensor]

section

/-- A site on the appended axes (old names resolve, other ports unrestricted). -/
structure Hatch (s : Scope) (b : Bool) where
  port (i : Bool) : Ax i → Option (DPlus (idx s) b i)
  left : (Site.mk _ port).Via s DInc.inl

namespace Hatch
variable {s : Scope} (G : Hatch s b)

abbrev ax (_ : Hatch s b) := DPlus (idx s) b

@[implicit_reducible] def site := Site.mk G.ax G.port

theorem via : G.site.Via s DInc.inl := G.left

@[implicit_reducible] def w (A : DWidth G.ax) : World := ⟨G.site, vx ⊥ A⟩

theorem valid (A) : (G.w A).Valid s :=
  ⟨G.via.on, fun _ => by change Disjoint (⊥ : Face _ ℝ).span _; simp⟩

variable {W : Ground M C} {X : Bundle W}

/-- Length as function of width. -/
def length (U : X.Cut) (A : DWidth G.ax) := len (U (G.w A))

end Hatch

/-- One-axis laws for PP lengths at bottom face. -/
structure Axial (W : Ground M C) : Prop where
  turns {s : Scope} {X : Bundle W} {U : X.Cut} (hu : PP s U)
      {b} (G : Hatch s b) :
    Turns (fun A => len (U ⟨.own s, vx ⊥ A⟩)) (G.length U) 1
  reindex {s : Scope} {X : Bundle W} {U : X.Cut} (hu : PP s U)
      (σ : Site) (e : DEquiv σ.ax (idx s)) (via : σ.Via s e.symm.toInc) (A) :
    len (U ⟨.own s, vx ⊥ A⟩) =
      len (U ⟨σ, vx ⊥ (A.res e.toInc)⟩)

end

variable {κ : Bool → Type} [∀ b, Fintype (κ b)] {P : Plot κ} {s t : P.Lot}

open Classical in
/-- Common site for all annexes in a block. -/
def Lot.hatch (s : P.Lot) (b : Bool) : Hatch s.scope b where
  port i x :=
    if h : x ∈ s.scope i then some (.inl ⟨x,h⟩)
    else if h : i = b then some (.inr ⟨h⟩) else none
  left := by intro i x; simp only [x.property, dite_true]; rfl

namespace Lot.Annex

variable (e : s.Annex b)

theorem via : (s.hatch b).site.Via e.t.scope e.equiv.symm.toInc := by
  intro i x
  change _ = some ((e.equiv i).symm x)
  obtain ⟨y,rfl⟩ := (e.equiv i).surjective x
  rw [Equiv.symm_apply_apply]
  cases y with
  | inl y =>
      rw [e.old]
      exact (s.hatch b).via i y
  | inr z =>
      have h : (e.equiv i (.inr z)).val ∉ s.scope i := by
        intro h
        let y : s.ax i := ⟨_,h⟩
        have : Sum.inl y = Sum.inr z := (e.equiv i).injective (by rw [e.old]; exact Subtype.ext rfl)
        cases this
      dsimp only [Hatch.site, hatch]
      rw [dite_eq_right h, dite_eq_left z.down]

theorem valid (A) : ((s.hatch b).w A).Valid e.t.scope :=
  ⟨e.via.on, fun _ => by change Disjoint (⊥ : Face _ ℝ).span _; simp⟩

end Lot.Annex

variable {W : Ground M C} {X : Bundle W}

namespace Lot

/-- World at the shifted visible width. -/
@[implicit_reducible] def whereAt (s : P.Lot) (z : DWidth κ) : World :=
  s.world (s.spot z).A

/-- Shifted mass of a PP term. -/
def ink (s : P.Lot) (z : DWidth κ) (U : X.Cut) :=
  (s.spot z).μ * len (U (s.whereAt z))

theorem ink_eq_mass (s : P.Lot) (z : DWidth κ) (U : X.Cut) :
    s.ink z U = s.B.jac z * s.mass U (s.B.shade z) := by
  rw [mass, ← mul_assoc, mul_comm (s.B.jac z)]
  rfl

theorem ink_zero (s : P.Lot) (U : X.Cut) :
    s.ink 0 U = s.center U := by simp [ink_eq_mass, center]

theorem ink_nonneg {z : DWidth κ} (hz : P.Good z) (U : X.Cut) :
    0 ≤ s.ink z U := by
  rw [ink_eq_mass]
  exact mul_nonneg (s.good hz).jac_pos.le (s.mass_nonneg ..)

end Lot

namespace Axial

variable (a : Axial W)
include a
variable {U : X.Cut}

theorem annex_len (e : s.Annex b) (hu : PP e.t.scope U) (A) :
    len (U (e.t.world A)) = (s.hatch b).length U (A.res e.equiv.toInc) :=
  a.reindex hu (s.hatch b).site e.equiv e.via A

theorem annex_ink (e : s.Annex b) (hu : PP e.t.scope U) (z) :
    e.t.ink z U = (e.draw z).μ * (s.hatch b).length U (e.draw z).A :=
  congrArg (_ * ·) (a.annex_len e hu _)

theorem hatch_ink (G : Hatch s.scope b) (hu : PP s.scope U)
    (p : s.ax b → ℝ) {m : ℝ} (hm : 0 < m) (z) :
    let v := (s.spot z).advance b p m
    v.μ * G.length U v.A = s.ink z U := by
  dsimp only [Spot.advance]
  rw [(a.turns hu G).advance _ _ hm, one_mul, ← mul_assoc, mul_assoc _ m, mul_inv_cancel₀ hm.ne',
    mul_one]
  rfl

theorem wing_ink (G : Hatch s.scope b) (hu : PP s.scope U)
    {r : Spoke κ b} {z} (hr : 0 < s.fee z r) :
    (s.wing z r).μ * G.length U (s.wing z r).A = s.ink z U :=
  a.hatch_ink G hu _ hr z

variable {p : s.ax b → ℝ} {u : κ b → ℝ} {m : ℝ}

theorem step_ink (e : s.Step t b p u m) (hu : PP s.scope U) (hv : PP t.scope U)
    {z} (hz : P.Good z) :
    t.ink z U = s.ink z U := by
  obtain ⟨q,n,hn,h⟩ := e.spot_exists hz
  refine (a.annex_ink e.annex hv z).trans ?_
  rw [h]
  exact a.hatch_ink _ hu _ hn z

end Axial

section
variable {ι ν : Bool → Type}

/-- Change of width parameters, allowing offset `E`. -/
theorem curve_res (e : DInc ν ι) (E : DWidth ν) {f : DWidth ι → ℝ} {g : DWidth ν → ℝ}
    (h : ∀ A, f A = g (A.res e + E)) (A : DWidth ι) (c : ι b → ℝ) (s : ℝ) :
    curve f A b c s = curve g (A.res e + E) b (c ∘ e b) s := by
  rcases le_or_gt s 0 with hs|hs
  · rw [curve_nonpos _ _ _ _ hs, curve_nonpos _ _ _ _ hs]
  rw [curve_lag _ _ _ _ hs, curve_lag _ _ _ _ hs, h, lag_res, lag, lag,
    add_sub_right_comm]

theorem Turns.scale {f : DWidth ι → ℝ} {g : DWidth (DPlus ι b) → ℝ}
    (h : Turns f g 1) {μ ν m : ℝ} (k : ν = μ * m) :
    Turns (fun A => μ * f A) (fun A => ν * g A) m := by
  intro A
  dsimp only
  rw [h, k, one_mul]
  unfold curve
  split
  · dsimp only; ac_rfl
  · rw [mul_zero, mul_zero]

end

namespace Lot.Step

variable {p : s.ax b → ℝ} {u : κ b → ℝ} {m : ℝ} (e : s.Step t b p u m)
variable {U : X.Cut}

/-- Compute extended mass before reindexing. -/
def extended (_ : s.Step t b p u m) (U : X.Cut) (A) := t.μ * (s.hatch b).length U A

theorem extended_turns (a : Axial W) (hu : PP s.scope U) :
    Turns (s.mass U) (e.extended U) m :=
  (a.turns hu (s.hatch b)).scale e.mult

theorem mass_eq_extended (a : Axial W) (hu : PP t.scope U) (A) :
    t.mass U A = e.extended U (A.res e.equiv.toInc) :=
  congrArg (_ * ·) (a.annex_len e.annex hu _)

theorem profile_eq_extended {Y : Bundle W} {V : Y.Cut} (E : DWidth (DPlus s.ax b))
    (h : ∀ A, t.mass V A = e.extended U (A.res e.equiv.toInc + E))
    (i) (q : κ i → ℝ) (r : ℝ) :
    let B' := s.B.advance b p u m
    t.profile V i q r =
      curve (e.extended U) (B'.A + E) i (B'.C i *ᵥ q) (r + (B'.D i).quad q) := by
  dsimp only
  rw [← e.res_B, Lot.profile, curve_res _ E h]
  rfl

include e in
theorem stable_profile (a : Axial W) (hu : PP s.scope U) (hv : PP t.scope U)
    (i) (q : κ i → ℝ) (r : ℝ) :
    t.profile U i q r = s.profile U i q r := by
  rw [e.profile_eq_extended (U := U) 0 (fun A => by rw [add_zero]; exact e.mass_eq_extended a hv A),
    add_zero]
  exact (e.extended_turns a hu).profile e.pos _ _ _ i q r

end Lot.Step

end OAI.NumberTheory.BSD.C05.Plot

namespace OAI.NumberTheory.BSD.C05

namespace DOne

def wall (b : Bool) (k : ℤ) : DWall (DOne b) :=
  ⟨b, (Col.axis (star b)).wall k⟩

theorem wall_alt (b) : (wall b 0).Alt (wall b 1) :=
  .mk ((Wall.wall_alt_wall ..).mpr (by omega))

end DOne

namespace DPlus

variable (ι : Bool → Type) (b : Bool)

def wall (k : ℤ) : DWall (DPlus ι b) :=
  (DOne.wall b k).pad .inr

theorem wall_alt : (wall ι b 0).Alt (wall ι b 1) :=
  (DOne.wall_alt b).pad .inr

theorem wall_tick (a : ℝ) (k) :
    a • (wall ι b k).cost = DWidth.tick ι b a := by
  rw [wall, DOne.wall, DWall.pad_mk, Wall.pad_wall, Col.pad_axis]
  change a • (DWall.mk b ((Col.axis (tip ι b)).wall k)).cost = _
  have h : (Col.axis (tip ι b)).vec ℝ = plusCol 0 := by
    classical
    rw [Col.vec_axis]
    funext x
    cases x with
    | inl y => simp [tip]
    | inr z => rw [plusCol_inr, Subsingleton.elim z (DOne.star b)]; exact Pi.single_eq_same ..
  rw [DWall.cost_mk, Wall.sq_wall, Col.sq, h, ← DWidth.single_smul]
  rfl

end DPlus

namespace Plot.Lot
open Term HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage
open scoped Matrix

variable {κ : Bool → Type} [∀ b, Fintype (κ b)] {P : Plot κ} {s t : P.Lot} {b : Bool}

namespace Annex

variable (e : s.Annex b)

/-- Spectator wall, in the larger axes. -/
def wall (k : ℤ) : DWall e.t.ax :=
  (DPlus.wall s.ax b k).pad e.equiv.toInc

theorem wall_alt : (e.wall 0).Alt (e.wall 1) :=
  (DPlus.wall_alt ..).pad _

theorem wall_tick (A : DWidth e.t.ax) (a : ℝ) (k) :
    (A + a • (e.wall k).cost).res e.equiv.toInc =
      A.res e.equiv.toInc + DWidth.tick s.ax b a := by
  rw [wall, DWall.cost_pad, ← DWidth.pad_smul, DPlus.wall_tick]
  set d := DWidth.tick s.ax b a
  change A.res e.equiv.toInc + (d.pad _).res _ = _
  rw [DWidth.res_pad]

end Annex

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
variable {X Y : Bundle W} {U : X.Cut} {V : Y.Cut}
variable {p : s.ax b → ℝ} {u : κ b → ℝ}

def Step.wall (e : s.Step t b p u 1) : DWall t.ax := e.annex.wall 0

theorem Step.tick_profile (e : s.Step t b p u 1) (axial : Axial W)
    (hu : PP s.scope U) (hu' : PP t.scope U)
    (q : κ b → ℝ) {h : ℝ} (he : u ⬝ᵥ q = h) {a : ℝ} (ha : 0 < 1 + a)
    (offset : ∀ A, t.mass V A = t.mass U (A + a • e.wall.cost)) (T : ℝ) :
    let r := a/(1+a)
    t.profile V b q T =
      (1+a) * curve (s.mass U) (s.B.A + DWidth.single b (r • Herm.outer p)) b
        (s.cross b q + (r*h) • p) (s.tail b q T + r*h^2) := by
  have rewrite (A) : t.mass V A =
      e.extended U (A.res e.equiv.toInc + DWidth.tick s.ax b a) := by
    rw [offset, e.mass_eq_extended axial hu']
    exact congrArg (e.extended U) (e.annex.wall_tick A a 0)
  rw [e.profile_eq_extended _ rewrite]
  simpa only [div_one, he, cross, tail] using (e.extended_turns axial hu).tick e.pos s.B p u ha q T

end Plot.Lot
end OAI.NumberTheory.BSD.C05
