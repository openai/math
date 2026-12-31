module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.RigArrow
public import OAI.NumberTheory.Langlands.Wires.Running.RunPP
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Static cuts into slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Cloud Wires
variable [ExtensionKit.{0,0}]

lemma Shot.lcyl_range {B : Cloud} {d : ℝ} {X Y : B.N} (Z : B.N)
    (g : Mor (B.W.eval d X) (B.W.eval d Y)) :
    (B.R.tpp d).lcyl Z g.range = ((B.R.activeAt d).wl Z g).range := by
  change ((B.W.eval d).map (tBraid Y Z).hom).push (B.R.cyl Z g.range) = _
  rw [Running.cyl_range, ← Mor.range_seq]
  rw [Active.wr_braid]
  exact ((B.W.eval d).iso (tBraid X Z)).hom_epic.range_seq _

lemma Shot.rk_wl {B : Cloud} {d : ℝ} {X Y : B.N} (Z : B.N)
    (g : Mor (B.W.eval d X) (B.W.eval d Y)) :
    (len B.C).rk ((B.R.activeAt d).wl Z g) = B.W.rank Z * (len B.C).rk g := by
  unfold Length.rk
  rw [← Shot.lcyl_range, mul_comm]
  change (len B.C).sb (((B.W.eval d).iso (tBraid Y Z)).hom.push (B.R.cyl Z g.range)) = _
  rw [(len B.C).sb_push_monic ((B.W.eval d).iso (tBraid Y Z)).hom_monic, Running.sb_cyl]

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}

local notation "Sea" => V.brew fun _ => B
local notation "Low" => U.brew fun _ => B
local notation "Pool" => U.brew fun _ => Sea
local notation "Tint" => U.tint B V

lemma Rig.Holds.slot_static_sub {K} {R : Rig S a U} {P : Pod B D} (h : R.Holds P)
    (s : Shot S a U K)
    {d : ℝ} {X} (p : Sb ((Low).W.eval d X)) :
    (R.slot s).sp (R.static.sub p) = ((Pool).R.tpp d).lcyl s.wire ((Tint).sub p) := by
  obtain ⟨_, f, rfl⟩ := (Low).W.X_range_surj p
  rw [Emb.sub_range, Emb.sub_range, Shot.lcyl_range]
  have rel := h.slot_static_arr s ((Low).W.coeff f d)
  refine (rel.covers_iff_range.mp ?_).symm
  rw [rel.covers_iff_rk, Emb.rk_arr, h.slot_scale, Shot.rk_wl, Emb.rk_arr, s.rank]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
