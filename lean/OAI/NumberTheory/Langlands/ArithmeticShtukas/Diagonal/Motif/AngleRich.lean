module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif.AngleModel
public import OAI.NumberTheory.Langlands.Wires.Model.ModelRich
import OAI.NumberTheory.Langlands.UFrame.Rich
import OAI.NumberTheory.Langlands.UFrame.Clear
import OAI.NumberTheory.Langlands.ULPlan.Transfers.ULPrefix

/-!
# Supply and saturation for the angle model
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {I : Type} (M : Motif σ S) (U : UFrame I)

local notation "K'" => U.spool (fun _ => σ)
local notation "cell" => U.spoolEval (fun _ => σ)

namespace Voice

variable {M} [Serre.Available.{0}] [Brew]
variable {B : Cloud} {F : TFun K B.N} {v : M.Voice B F}
local notation "P" => (fun _ : I => B)
local notation "E" => Cloud.W (U.brew P)
local notation "lift" => Voice.angleWire U v
local notation "ag" => Voice.angle U v

local notation "J" => U.jar P
variable [U.CI] (s : v.Strong)

private theorem good_cells (X : K') (d : ℝ) (p)
    (h : (model U s).Good (X := X) (d := d) p) :
    ∃ q : ∀ i, Sb (B.W.eval d (F (cell i X))),
      (∀ i, v.Image (q i)) ∧
      (J).sub ((E).eval d (lift X)) q = p := by
  obtain ⟨Y,_,⟨f,rfl⟩,rfl⟩ := h
  refine ⟨_, fun i => ⟨cell i Y, f i, rfl⟩, ?_⟩
  change _ = ((E).coeff (v.run U Y X f) d).range
  rw [run, U.coeff_bmat]
  rw [← ULPlan.sub_range]

theorem supply : (model U s).Supply where
  sub X Y d p h := by
    choose q hq e using fun n => good_cells U s _ _ _ (h n)
    obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
    choose f hf using fun i => s.sub (cell i X) (cell i Y) d
      (fun k => q k i) (n i) (fun k => hq k i)
    refine ⟨v.run U X Y f, ⟨f,rfl⟩, fun k t => ?_⟩
    rw [← e, run, U.coeff_bmat, ← ULPlan.sub_push]
    apply U.jar_profile_min
    · exact (U.jar_transfers P).h_sub (U.jar_preservesDepth P) _ _
    · exact (U.jar_transfers P).h_sub (U.jar_preservesDepth P) _ _
    · exact (hn.eventually (eventually_gt_atTop k)).mono fun i hi => hf i k hi
  quot X Y d p h := by
    choose q hq e using fun n => good_cells U s _ _ _ (h n)
    obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
    choose f hf using fun i => s.quot (cell i X) (cell i Y) d
      (fun k => q k i) (n i) (fun k => hq k i)
    refine ⟨v.run U X Y f, ⟨f,rfl⟩, fun k t => ?_⟩
    rw [← e, run, U.coeff_bmat]
    apply U.jar_profile_min
    · exact (U.jar_transfers P).h_image_quot (U.jar_preservesDepth P) _ _ _ _
    · exact (U.jar_transfers P).h_quot (U.jar_preservesDepth P) _ _
    · exact (hn.eventually (eventually_gt_atTop k)).mono fun i hi => hf i k hi

theorem saturated : (model U s).Saturated := by
  intro X Y f h
  let T (i) := M.Word (cell i X) (cell i X) × M.Word (cell i X) (cell i Y)
  obtain ⟨x,hx,k⟩ := U.clear_cells P (lift X) (lift Y) f
    (fun i (p : T i) => v.play p.1) (fun i p => v.play p.2)
    (fun n =>
      let ⟨_,_,⟨a,ha⟩,⟨b,hb⟩,e⟩ := h n
      ⟨fun i => (a i,b i), by rw [← ha, ← hb] at e; exact e⟩)
  exact ⟨_, ⟨fun i => (x i).1,rfl⟩, hx, ⟨fun i => (x i).2,k.symm⟩⟩

end Voice
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif
