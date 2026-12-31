module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook.Ringing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Chit

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Season.Totals
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Payback

/-! Lag echo yields Ringing. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun]
variable {B : Base} [B.Valid]
variable {T : Tower B} [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R}
variable {g : Config F} {S : Finset Nat.Primes}
open EN Pulse Compression _root_.Filter Spool
variable {J κ : Type} [Fintype J] [Fintype κ] {M : Lab finiteKit}
variable {D : BandData g.setup.Main κ J g.split}
variable {z : Msg g.setup.Main Unit M} {w : PosReal}
variable (d : Daybook T f g S D z w)

variable [DecidableEq J] [f.lift.Good] [Picard T.K]

theorem fees [GLift.CueAPI] : d.Ringing := by
  have time (a : Dancer T g) : ct (step T g a) = beat T g a := by
    rw [ct, step, map_inv, Picard.time]; exact neg_neg _
  intro j t δ r hδ hr
  have ht := t.property
  let ε := δ / 4
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨a,hc⟩ := has_cushion hr he
  have ha := (hc r rfl).ha
  let η := ε * a / √t.val
  have hη : 0 < η := by unfold η; positivity
  have hη' : √t.val * η ≤ ε * a := by unfold η; field_simp; exact le_rfl
  obtain ⟨C₁,hC₁,ink⟩ := d.season.ink _ _ time j (η := ε * (a/2) / √t.val) (by positivity)
  obtain ⟨c,C₂,pay⟩ := d.season.royalties _ _ time j ha hη
  refine ⟨c,max (|r|⁻¹ * t.val * C₁) (√t.val * η⁻¹ * C₂), ?_⟩
  intro r' e s n b hb
  filter_upwards [ink s,pay s n b hb] with z' p q
  let signal := d.season.glimpse (step T g) j s
  have eq u :
      (T.levelLock S).ambient ((d.still t (Function.update s j u)).ge r') =
        (f.lift.flag t (repeated (signal u))).ge r' := by
    rw [← WireSys.Emb.ge_flag, (show _ = _ from d.stored t _)]
    rfl
  have pz : 0 < amp z' := Real.exp_pos _
  have can : 4 * ε = δ := by unfold ε; ring
  constructor
  · obtain ⟨y,hd,h⟩ := p
    rw [eq]
    have k := near_ink f.lift t (hc r' e) (repeated y)
      (x := repeated (signal z')) hd (c := C₁ * amp z') (by positivity) h
    rw [can, e, ← mul_assoc t.val, ← mul_assoc, ← mul_assoc] at k
    exact k.mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) pz.le)
  · intro w' ok
    let debt (i : Cell g.split) := Season.error i (w'.width i / a) η
      (signal (b (w'.label i))) (signal z')
    have l : ∑ i ∈ w'.entries, debt i ≤ C₂ * amp z' := q w' ok
    apply le_trans _ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) pz.le))
    rw [mul_assoc]
    apply le_trans _ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left l (by positivity)))
    rw [total, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [charged, charged, Function.comp_apply, eq, eq]
    have ht' := chit f.lift t (GLift.CueAPI.cuesAt f.lift) (posts B i) (hc r' e)
      (div_pos (ok i hi).paid ha) (H := w'.width i) (by field_simp) hη hη'
      (repeated (signal (b (w'.label i)))) (repeated (signal z'))
    rw [can] at ht'
    exact ht'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook
