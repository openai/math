module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif.Angle
public import OAI.NumberTheory.Langlands.Wires.Model
import OAI.NumberTheory.Langlands.Wires.ThroughBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.H

/-!
# Angle voice gives a model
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

section
variable {N C : Ac.{0}} [Abel C] [Depths C] [Measured C] {W : Wires N C}

private theorem reaches {X Y} {p : W.Mat X Y} {d : ℝ}
    (hd : 0 ≤ d) (h : W.Delay p d) (r : W.rank Y ≤ W.crk (d+1) p) :
    W.Reaches p d := by
  have k : d < d+1 := lt_add_one d
  apply W.reaches_of (by rwa [max_eq_left hd] : max d 0 < d+1)
  refine (h.range_le (d+1)).eq_or_lt.resolve_right ?_ |>.ge
  intro l
  have a := lt_of_le_of_lt r ((len_faithful C).sb_strictMono _ l)
  rw [Length.sb_D, Wires.len_eval, W.h_eval, min_eq_left k.le,
      max_eq_left hd, max_eq_left (hd.trans k.le), add_mul, one_mul,
      add_sub_cancel_left] at a
  exact lt_irrefl _ a
end

variable {M} [Serre.Available.{0}] [Brew]
variable {B : Cloud} {F : TFun K B.N} {v : M.Voice B F}
local notation "P" => (fun _ : I => B)
local notation "E" => Cloud.W (U.brew P)
local notation "lift" => Voice.angleWire U v
local notation "ag" => Voice.angle U v

private theorem delay (X Y : (U.brew P).N)
    (f : ∀ i, B.W.Mat (U.pass P i X) (U.pass P i Y))
    (d) (h : ∀ i, B.W.Delay (f i) d) :
    (E).Delay (U.bmat P X Y f) d := by
  rw [Wires.Delay, U.coeff_bmat, ← (U.jar P).map_zero]
  exact (U.jar P).map_congr_ae _ _ (.of_forall h)

private theorem plays_period [U.CI] (s : v.Strong) {X Y : K'} (f : M.Line U X Y)
    (d : ℝ) :
    ∃ p : (E).Mat (lift Y) (lift Y), (ag).Plays p ∧ (E).Period p d ∧
    ∃ q, (E).Delay q d ∧ (ag).play f ≫ₐ p = q ≫ₐ (ag).play f := by
  rcases le_total d 0 with hd|hd
  · refine ⟨aid _, ⟨(M.angle U).map (aid Y), ?_⟩,
      ⟨rfl,Wires.delay_nonpos hd,?_⟩,aid _,Wires.delay_nonpos hd,?_⟩
    · rw [(ag).map, AF.map_aid, AF.map_aid]
    · intro x
      rw [Wires.coeff_aid, Mor.range_aid]
      exact le_top
    · rw [Mor.seq_aid, Mor.aid_seq]
  obtain ⟨ε,-,pos,he⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  choose p q hp lo hq k using fun i => s.period (f i) d hd _ (pos (n i))
  have h := delay U (lift Y) (lift Y) (fun i => v.play (p i)) d hp
  refine ⟨_, ⟨p,rfl⟩, ⟨rfl,h,reaches hd h ?_⟩, _, delay U _ _ q d hq, ?_⟩
  · rw [(ag).mass Y, ← sub_zero ((U.spoolMass _).mass Y)]
    exact le_of_tendsto_of_tendsto'
      ((U.tendsto_spoolMass _ Y).sub (he.comp hn)) (U.tendsto_crk_bmat ..) lo
  · change v.run U X Y f ≫ₐ v.run U Y Y p = _ ≫ₐ v.run U X Y f
    rw [run, run, ← U.bmat_seq, ← U.bmat_seq]
    exact U.bmat_congr P _ _ _ _ k

def model [U.CI] (s : v.Strong) : (E).Model (lift).toAF where
  Ok := (ag).Plays
  map f := ⟨_,(ag).map f⟩
  add := by rintro _ _ _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨_,(ag).add f g⟩
  seq := by rintro _ _ _ _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨_,(ag).seq f g⟩
  period := by rintro _ _ _ ⟨f,rfl⟩; exact plays_period U s f
  split := by
    rintro X Y _ ⟨f,rfl⟩
    choose Z b e le k g using fun i => s.split (f i)
    obtain ⟨c,hc⟩ := Y.2
    let T : K' := ⟨Z,c,hc.mono fun i h => (le i).trans h⟩
    refine ⟨T,v.run U X T b,v.run U T X e,?_,⟨b,rfl⟩,⟨e,rfl⟩,?_,?_⟩
    · rw [(ag).mass T,(ag).mass Y]
      exact le_of_tendsto_of_tendsto' (U.tendsto_spoolMass _ T) (U.tendsto_spoolMass _ Y) le
    · rw [run, run, ← U.bmat_seq, ← U.bmat_aid]
      exact U.bmat_congr P _ _ _ _ k
    · change _ ≫ₐ _ ≫ₐ v.run U X Y f = v.run U X Y f
      rw [run, run, run, ← U.bmat_seq, ← U.bmat_seq]
      exact U.bmat_congr P _ _ _ _ g

end Voice
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif
