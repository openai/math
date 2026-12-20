module

public import OAI.NumberTheory.BSD.C07.Rays.North
public import OAI.NumberTheory.BSD.C07.Rays.East
public import OAI.NumberTheory.BSD.C07.Rays.Gather
public import OAI.NumberTheory.BSD.C07.Rays.Vanish
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Display
public import OAI.NumberTheory.BSD.C06.Ice.Pick
import OAI.NumberTheory.BSD.C07.Pair.Plus.Cap

/-!
Two cone intersection: diagonal display and estimate at
the mixed widths using shear.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen ComplexOrder
open OAI.NumberTheory.RankCircuits.EC (Geo)
namespace OAI.NumberTheory.BSD.C07.Rays

public section
variable [RFClosed] {S : ArithSys} {G E : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

structure Lab where
  R : Scene C.B Y η
  τ : Bool → Dyad
  l : Bool → ℝ
  e : Bool → ℝ
  slope (i) : C.B.band.upper ≤ l i
  covers (i) : R.D.Covers (e i)

namespace Lab
variable {C} (M : Lab C)

abbrev i := C.view.e ∘ M.R.y.pick
abbrev j := M.R.h.pick

abbrev cut := C.diags M.i M.j M.τ M.l M.e

abbrev aa (_M : Lab C) (d : ℚ) := C.view.fill (fun _ => d)
abbrev cc (_M : Lab C) (d : ℚ) : η → ℚ := fun _ => d

abbrev high (d) :=
  (C.board (M.aa d) (M.cc d)).diags (fun i => .axis (M.i i)) M.j M.τ M.l M.e

variable (h : C.Valid)

lemma inj : Function.Injective M.i := C.view.e.injective.comp M.R.y.pick_injective

lemma wt (d) : C.wt (M.aa d) (M.cc d) = Scene.diag Y Z d := by
  rw [C.wt_eq, aa, View.wt_fill]
  rfl

lemma cap {d} (hd : M.R.small ≤ d) (b) :
    M.e b ≤ C.cap (M.aa d) (M.cc d) (M.i b) (M.j b) := by
  have hh : 4 * (M.R.D.L : ℝ) ≤ d := by exact_mod_cast hd
  have : M.aa d (M.i b) = d := by simp [aa, i]
  rw [Coupled.cap, this]
  exact (M.R.D.fits (M.covers b) hh hh).le

include h

lemma fit {d} (hd : M.R.small ≤ d) : C.Fit (M.aa d) (M.cc d) :=
  ⟨h.view.fit_fill (fun _ => M.R.small_pos.trans_le hd), fun _ => M.R.small_pos.trans_le hd⟩

lemma display [CoupledCutsAPI] {d} (hd : M.R.small ≤ d) :
    C.Display (M.aa d) (M.cc d) M.cut (M.high d) :=
  (CoupledCutsAPI.cuts h (M.fit h hd)).diags M.inj M.R.h.pick_injective
    M.τ M.slope (M.cap hd)

omit h
variable {t : ℚ}

lemma wide (ht : 0 ≤ t) : M.R.small ≤ M.R.wide t :=
  M.R.small_lt.le.trans (M.R.base_le_wide ht)

abbrev north (t) := C.liftNorth (M.R.V t) (M.aa (M.R.wide t))
abbrev east (t) := C.liftEast (M.R.W C.z t) (M.cc (M.R.wide t))
abbrev wave (t) := ((M.north t).tens (M.east t)).send (M.high (M.R.wide t))

include h

lemma wave_upper [BoardAPI] [VerticalAPI]
    {d K : ℝ} (hp : C.pkt.Valid .full d K) (hm : C.marks.IsFull)
    (ht : M.R.D.Large t)
    (g : C.H.gen.eval (M.R.W C.z t) ≅ₒ (horizObj S.coord (M.R.tilted t)).fiber)
    (shear : ∀ p q,
      (M.east t).send (C.eastRect (M.cc (M.R.wide t)) M.R.h.i M.R.h.j p q M.R.D.L)
      ≤ g.hom.dmap (horizPkt S.coord G (M.R.tilted t) M.R.h.j
        (((M.R.s : ℤ) • p + q) : Dyad) (2 * M.R.D.L))) :
    len (M.wave t) ≤
      (C.V.gen.eval (M.R.V t) ⊗ₒ C.H.gen.eval (M.R.W C.z t)).vol * (M.R.D.K / t) := by
  have ht0 := ht.pos.le
  have hw := M.wide ht0
  have hf := M.fit h hw
  have hb := hf.board hp
  have pos : 0 ≤ (M.R.D.L : ℝ) := by exact_mod_cast M.R.D.pos.le
  obtain ⟨f, north⟩ := h.north hp.toBase hm M.R ht0 hf.vert pos
  have col : PktMode.full.Column (M.R.column C.view) := M.R.allowed C.view
  refine hb.gather M.R.D ht (u := fun b => .axis (M.i b)) ?_ M.R.h.pick_injective
    M.τ M.slope ?_ M.covers (M.north t) (M.east t) (M.R.s : ℤ)
    (C.view.full (M.R.V t)) (M.R.tilted t) col M.R.h.j ?_ ?_ ?_ f g north shear
  · exact .axes _ (Herm.isDiag_diag _) hb.pd.pd ⟨_, M.inj⟩
  · intro b
    rw [hf.crit]
    exact M.cap hw b
  · exact ⟨hb.packets, ⟨trivial, M.R.full_pd h.view ht0⟩, M.R.tilted_pos ht0⟩
  · exact Rat.cast_le.mpr (M.R.span_gt h.view ht0).le
  · refine Rat.cast_le.mpr ?_
    change t ≤ M.R.tilted t _
    rw [M.R.tilted_j]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) M.R.base_pos.le)

end Lab
end
end OAI.NumberTheory.BSD.C07.Rays
