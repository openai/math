module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Compiler
public import OAI.NumberTheory.Langlands.Brew
public import OAI.NumberTheory.Langlands.Wires.Restrict
import OAI.NumberTheory.Langlands.Wires.Model.ModelSubsystem
import OAI.CategoryTheory.Langlands.Catalog
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif.AngleRich
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Stage construction

Combine angle model with through restriction to realize a motif from
a rich voice. Activity produced by catalog playback directly (no
assumption that the restriction induces activity in general).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac

lemma iso {K N C D : Ac.{0}}
    [Abel C] [Measured C] [Depths C]
    [Abel D] [Measured D] [Depths D]
    {W : Wires K C} [W.Rich] {V : Wires N D} {F : AF K N}
    (e : W.MatMap V F) (s : e.Scales 1)
    {X} (a : W.Mat X X) (h : (e.app a).IsIso) : a.IsIso := by
  apply W.isIso_of_coeff _ zero_lt_one
  have k := (len D).rk_epic (V.coeff_isIso h 1).epic
  rw [← (len D).rk_aid, ← V.coeff_aid, ← e.app_aid, s, s,
      mul_one, mul_one, W.coeff_aid, Length.rk_aid] at k
  exact (len_faithful C).isIso_iff.mpr ⟨k,k⟩

namespace Library

open CategoryTheory.Langlands
open Motif.Voice

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
variable {P : Library σ S} (hp : P.Proper)
variable {B : Cloud} {F : TFun K B.N} {v : P.motif.Voice B F}

abbrev page (v : P.motif.Voice B F) (hp : P.Proper) : Catalog where
  N := K
  σ := σ
  S := S
  D := P.D
  ob := P.ob
  active := P.active
  stored := P.stored
  handles := hp.handle
  cost d _ _ f := P.cost f d
  cost_move _ m _ _ f := hp.moved m f _
  cost_wr d X Y f Z := by
    change P.motif.cost (P.motif.wr f Z) d = P.motif.cost f d * _
    rw [← v.cost, ← v.cost, v.wr, Wires.crk, Wires.crk, B.W.coeff_seq, B.W.coeff_seq,
        B.W.coeff_wire, B.W.coeff_wire, B.R.coeff_wr]
    have l := ((B.W.eval d).iso (F.mul X Z)).inv_isIso.epic
    have r := ((B.W.eval d).iso (F.mul Y Z)).hom_isIso.monic
    erw [(len B.C).rk_epic_seq l, (len B.C).rk_seq_monic _ r, B.R.rk_wr, v.mass]

variable [Serre.Available.{0}] [Brew]
variable (hv : v.Strong)
variable {I : Type} (U : UFrame I) [U.CI]

local notation "r" => SpoolData.mass (U.spoolMass fun _ => σ)
local notation "K'" => U.spool (fun _ => σ)

variable (p : (model U hv).subsystem.Placement (U.spoolMass fun _ => σ).mass)

theorem hasChart : Nonempty (Catalog.Chart U (fun _ => page v hp) p.wires) := by
  let g := v.angle U
  let A := model U hv
  choose play k using fun X Y (f : P.motif.Line U X Y) =>
    (p.through_iff (g.play f)).mp (A.through ⟨f,rfl⟩)
  refine ⟨⟨play, ?_, ?_, ?_, ?_, ?_, U.tendsto_spoolMass _, ?_⟩⟩
  · intro X Y f g e
    apply p.injective
    rw [k,k]
    exact U.bmat_congr_ae _ _ _ _ _ (e.mono fun i hi => congrArg v.play hi)
  · intro X Y f
    apply p.injective
    rw [k, p.mm.app_wire]
    exact g.map f
  · intro X Y Z f j
    apply p.injective
    rw [k, p.mm.app_seq, k, k]
    exact g.seq (X := X) (Y := Y) (Z := Z) f j
  · intro X Y f j
    apply p.injective
    rw [k, p.mm.app_add, k, k]
    exact g.add (X := X) (Y := Y) f j
  · intro X Y f d
    have q := p.scales d (play X Y f)
    rw [mul_one,k] at q
    rw [Wires.crk, ← q]
    exact v.tendsto_run U X Y f d
  · intro X Y f
    have l := (p.through_iff _).mpr ⟨f,rfl⟩
    obtain ⟨_,⟨a,rfl⟩,ha,b,j⟩ := A.fraction (supply U hv) (saturated U hv)
      (fun d => A.arr_iff.mp (l d))
    exact ⟨a,b,iso p.mm p.scales _ (by rw [k]; exact ha), p.injective (by
      rw [p.mm.app_seq,k,k]; exact j.symm)⟩

include hp hv in
theorem compile [Wires.RestrictionKit.{0}]
    (size : ∀ t : ℝ, 0 ≤ t → ∃ X, σ.mass X = t) :
    ∃ b : Backstage σ S U, Nonempty (P.Plays b.stage) := by
  have he := (model U hv).enough (supply U hv) (by
    intro t ht
    obtain ⟨X,h⟩ := size t ht
    let X' : K' := ⟨Ac.piObj fun _ => X, σ.mass X, .of_forall fun _ => le_rfl⟩
    exact ⟨X', ((v.angle U).mass X').trans (tendsto_nhds_unique
      (U.tendsto_spoolMass _ X') (tendsto_const_nhds.congr fun _ => h.symm))⟩)
  obtain ⟨p⟩ := Wires.RestrictionKit.restrict he r (v.angle U).mass
  obtain ⟨c⟩ := hasChart hp hv U p
  obtain ⟨R,h⟩ := c.build
  let b : Backstage σ S U := {
    C := p.D
    wires := p.wires
    run := R
    handles := h.handles
    weight _ := rfl
  }
  exact ⟨b, ⟨{
    play := c.play
    map := c.play_wire
    seq := c.play_seq
    add := c.play_add
    wr X Y f Z := (h.wh X Y f Z).symm
    move X Y f m := (h.move m X Y f).symm
    crk := c.cost
    fraction := c.fraction
    handle := h.handle
  }⟩⟩

end Library

public theorem compiler [Serre.Available.{0}] [Brew] [Wires.RestrictionKit.{0}] :
    CompilerKit where
  compile hp _ _ _ hv size _ U _ := Library.compile hp hv U size

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
