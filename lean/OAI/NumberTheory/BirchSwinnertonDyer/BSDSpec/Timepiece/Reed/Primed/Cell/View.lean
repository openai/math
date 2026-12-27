module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Primed.Cell.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.PaneBits

/-! Arithmetic views for jump actions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed
namespace Primed.Cell

open _root_.CategoryTheory CategoryTheory Limits BSD Common.Hodge SharedCat P2 P3 Marker Jets
open FM hiding R

variable {p : Nat.Primes} {R : Realization} [R.World] (B : Cell R p)

open TopologicalSpace

abbrev subcell (s : Clopens (PhasePlace p)) (h : B.U ⊓ s ≠ ⊥) : Cell R p :=
  ⟨B.x, B.h, B.U ⊓ s, h⟩

variable (i : Idx) (s : Clopens (PhasePlace p))

abbrev place : End (B.V i) := R.panePlace B.x i.m (B.screenPane i) s

lemma place_zero (h : B.U ⊓ s = ⊥) : B.place i s = 0 := by
  have hd (w) (hw : w ∈ (B.screenPane i).region) (hs : w ∈ s) : False := by
    rw [screenPane, Screen.sheet, Sector.pane, Pane.sector_region] at hw
    exact show w ∈ (⊥ : Clopens (PhasePlace p)) from h ▸ (show w ∈ B.U ⊓ s from ⟨hw,hs⟩)
  rw [place, Realization.panePlace, Pane.mask_zero (R.binary_sWire B.x) hd, End.coeEnd_zero, map_zero]

abbrev proj (h : B.U ⊓ s ≠ ⊥) : B.V i ⟶ (B.subcell s h).V i :=
  (B.screen i.m).project i.D (B.U ⊓ s)

lemma proj_wires (h : B.U ⊓ s ≠ ⊥) (μ b t) :
    wire (B.proj i s h) (B.stack.keys.op i μ b t)
      ((B.subcell s h).stack.keys.op i μ b t) :=
  B.natural i (B' := B.subcell s h) i.m
    ((B.screen i.m).along_project inf_le_left) μ b t

lemma proj_eq (h : B.U ⊓ s ≠ ⊥) :
    B.proj i s h = (B.screen i.m).test.map
      ((B.screenPane i).move ((B.subcell s h).screenPane i) (R.sWire B.x)) :=
  ((B.screen i.m).map_project i.D inf_le_left).symm

lemma through_proj (h : B.U ⊓ s ≠ ⊥) :
    B.place i s ≫ B.proj i s h = B.proj i s h ∧
    ∃ f, B.place i s = (B.proj i s h ≫ f : End (B.V i)) := by
  rw [B.proj_eq]
  let S := B.screenPane i
  let θ (T) := (B.screen i.m).test.map (S.move T (R.sWire B.x))
  suffices ∀ T, S.trim s = T →
      B.place i s ≫ θ T = θ T ∧ ∃ f, B.place i s = θ T ≫ f from
    this _ ((B.screen i.m).trim_eq i.D s)
  rintro _ rfl
  change (B.screen i.m).test.map (S.mask (R.sWire B.x) s) ≫
      (B.screen i.m).test.map (S.proj (R.sWire B.x) s) = _ ∧ _
  constructor
  · rw [← CategoryTheory.Functor.map_comp, Pane.mask_proj (R.binary_sWire B.x)]
    rfl
  · exact ⟨_, (B.screen i.m).test.map_comp (S.proj _ s) (S.incl _ s)⟩

lemma place_mul_eq {a b : End (B.V i)}
    (e : ∀ h, a ≫ B.proj i s h = b ≫ B.proj i s h) :
    B.place i s * a = B.place i s * b := by
  by_cases h : B.U ⊓ s = ⊥
  · rw [B.place_zero i s h, zero_mul, zero_mul]
  · obtain ⟨_,f,hf⟩ := B.through_proj i s h
    change a ≫ B.place i s = b ≫ B.place i s
    rw [hf, ← Category.assoc, e, Category.assoc]

lemma commute_place (μ b t) : Commute (B.place i s) (B.stack.keys.op i μ b t) := by
  let E : End (B.V i) := B.stack.keys.op i μ b t
  have he s : B.place i s * (E * B.place i s) = B.place i s * E := by
    apply place_mul_eq
    intro h
    change (B.place i s ≫ B.stack.keys.op i μ b t) ≫ B.proj i s h =
      B.stack.keys.op i μ b t ≫ B.proj i s h
    have w := B.proj_wires i s h μ b t
    unfold wire at w
    rw [Category.assoc, w, ← Category.assoc, (B.through_proj i s h).1]
  have hc := he sᶜ
  rw [show B.place i sᶜ = 1 - B.place i s from R.panePlace_compl ..,
    mul_sub, mul_one, mul_sub, sub_eq_self, sub_mul, one_mul, he] at hc
  exact (sub_eq_zero.mp hc).symm

abbrev marker : Ops Qbar (End (B.V i)) :=
  R.paneMarker B.x i.m (B.screenPane i)

lemma place_match {u a J} (ha : PRepl p u a J) (c : Cp p) (hc : ∀ w ∈ s, w.read a = c) :
    B.place i s * (B.marker i).repl u a J =
      B.place i s * B.stack.keys.op i u.marker u.rev (.taylor J c) := by
  refine B.place_mul_eq i s fun h => ?_
  obtain ⟨d,hd,hz,f,hf⟩ := R.admits_pRepl B.x ha
  have fee : Pole.PFee p d := ⟨hd,hz⟩
  let B' := B.subcell s h
  have ht : Taylor u.aperture J c := by
    obtain ⟨w,hw⟩ := B'.point
    refine ⟨ha.le_span, ?_⟩
    rw [← hc w hw.2, w.norm_read]
    exact ⟨ha.int w, ha.good.imp_right (fun h => h w)⟩
  have e : (B.marker i).repl u a J =
      (B.screen i.m).test.map (f.onPane (B.screenPane i) (B.screenPane i)) :=
    R.paneMarker_repl _ _ _ ha f fee hf
  have m : (B.screenPane i).CanMove 0 (B'.screenPane i) :=
    (B.screen i.m).canMove i.D inf_le_left
  refine Eq.trans ?_ (B.proj_wires i s h _ _ _ : _ = _).symm
  rw [e, ← B'.compare i ht (fun w hw => hc w hw.2) hd (fun w _ => hz w) f hf,
    B.proj_eq]
  have sq := congrArg (B.screen i.m).test.map
    ((f.onPane_move (R.binary_sWire B.x) (fee.canMove _) m).trans
      (f.move_onPane (R.binary_sWire B.x) (R.binary_sWire B.x) m (fee.canMove _)).symm)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at sq
  exact sq

def view : Jump.View p (R.TestCat 2) where
  n := i.m
  W := B.tuned.window id Function.injective_id (fun _ => rfl) i
  has_companion := B.tuned.companion ..
  marker := B.marker i
  laws := (R.pMarker_laws p B.x).map _
  guard := (R.pMarker_guarded p B.x).map _
  place := B.place i
  place_top := R.panePlace_top ..
  place_compl _ := R.panePlace_compl ..
  place_inf _ _ := R.panePlace_inf ..
  place_ops s u c I := B.commute_place i s u.marker u.rev (.taylor I c)
  repl ha s c := B.place_match i s ha c

end Primed.Cell
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
