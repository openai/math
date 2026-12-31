module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI
public import OAI.NumberTheory.Langlands.Bose.NuAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers

import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Desk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Market
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene.ScalarTag

/-!
# Increment applied to kits
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open OC Oscillator Literal Bose

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable {c : LocalScene p N} {K : Kit c.s p N L}
variable {T : Stamp c.s p N L}

section

variable [Process] [Helpers]

namespace Increment

open Analysis.Langlands

variable (P : Probe c.D.data L) (hk : K.Good)

include hk

private theorem scalar {α : Type} [Finite α] (ht : T.Legal K.osc)
    (A : Table (Book N) (proper K) α) (g : α → Prop) [DecidablePred g]
    (h : ∀ i, A.val i = if g i then 1 else 0) :
    total c P K (A.stamp.pair T) = (total c P K T).shift
      (wExtend (c.ordinary.score A.fmt (fun i => if g i then 1 else 0) A.score)) := by
  have eq : A.stamp = .fixed A.toSlots.tag (fun _ i => if g i then 1 else 0) := by
    unfold Table.stamp Stamp.fixed Stamp.scalar
    congr 1
    funext l i n
    rw [h]
    split <;> simp <;> assumption
  rw [eq, total_fixed hk ht, c.read_indicator, mul_comm, Probe.shift_eq]

variable [Tensor.ScoreAPI]

private theorem cheap {α : Type} [Finite α] (ht : T.Legal K.osc)
    (F : Tensor.Format (Book N) α) (full : F.IsFull) :
    total c P K ((pad K F).stamp.pair T) ≤ total c P K T := by
  rw [scalar P hk ht _ (fun _ => True) (fun _ => rfl)]
  conv_rhs => rw [← Probe.shift_zero (total ..)]
  apply Probe.shift_mono le_rfl
  rw [← wExtend_zero]
  apply wExtend_mono
  rw [c.ordinary_law.score.sep rfl full (fun _ _ _ _ _ _ _ => rfl) (pad K F).good]
  apply ciSup_le'
  simp

private def market (hk : K.Good) : Market (Book N) (proper K) where
  le := Compares P
  trans h h' _ ht := (h ht).trans (h' ht)
  prod := Compares.prod hk
  pull {α β} _ _ {A B} f full loc sco val _ ht := by
    refine (Increment.pull hk f loc sco val ht).trans ?_
    exact (total_assoc hk (pad K A.fmt).ok B.ok ht).trans_le
      (cheap P hk (B.ok.pair ht) _ full)
  matrix := Compares.matrix hk
  face := Compares.face hk

private def desk (ht : T.Legal K.osc) (z : c.D.data.Fam L) : Desk c (market P hk) where
  legal := int_mem K
  z A := (total c P K (A.stamp.pair T)).eval z
  mono h := Probe.eval_mono (h ht) z
  scalar A B g _ h := by
    change (total _ _ _ ((A.stamp.pair B.stamp).pair T)).eval z = _
    rw [total_assoc hk A.ok B.ok ht, scalar P hk (B.ok.pair ht) A g h, Probe.eval_shift]

variable {P} {a : Apt N} {b : ℝ} {u : Waves c.s p L}

private theorem absorbs {d : AffineEnd Plane} (hu : u ∈ proper K)
    (h : Available c P K (.affine a u b d)) :
    Absorbs (market P hk) ⟨u,hu⟩ (a.site d.1) (bid b d) := by
  intro n α _ A T ht
  let R := req (M := proper K) ⟨u,hu⟩ (a.site d.1) (bid b d) n
  change total _ _ _ ((A.stamp.pair R.stamp).pair T) ≤ _
  rw [total_same hk ((A.ok.pair R.ok).pair ht)
    ((Stamp.Same.comm ..).pair (.refl _)), total_assoc hk R.ok A.ok ht]
  refine le_trans ?_ (h.charge.eq (A.ok.pair ht)).le
  rw [total_add_singleton hk h.proper (A.ok.pair ht)]
  exact le_iSup_of_le n le_rfl

variable [ScalarAPI] [NuAPI]

omit hk in
private theorem step {ι : Type} [Fintype ι] (hb : 0 < b)
    {r : AffineEnd Plane} {v : ι → AffineEnd Plane} {d : AffineEnd Plane}
    (hv : ∀ i, (v i).2 ≤ r.2) (hd : d.2 < r.2)
    (hr : Available c P K (.affine a u b r))
    (h : ∀ i, Available c P K (.affine a u b (v i)))
    (ht : T.Legal K.osc) :
    total c P (K.add {.affine a u b d}) T ≤
      (total c P K T).shift (incrementPrice b r v d) := by
  have hd' : Proper K.osc (Offer.affine a u b d).val := hr.proper
  rw [total_add_singleton hr.good hd' ht]
  conv_rhs => rw [← total_powers_zero hr.good hd' ht]
  refine iSup_le fun n => Probe.le_iff.mpr fun z => ?_
  rw [Probe.eval_shift]
  exact (desk P hr.good ht z).increment ⟨u,hr.proper⟩ a hb r v d
    (absorbs _ _ hr) (fun i => absorbs _ _ (h i)) hv hd n

end Increment

end

open Increment

public theorem incrementAPI [Tensor.ScoreAPI] [Process] [Helpers] [ScalarAPI] [NuAPI] :
    IncrementAPI where
  increment a u _ hb r v d hv hd hr h := by
    refine ⟨hr.good, Kit.legal_singleton.mpr hr.proper, ?_⟩
    intro M _ g H hh sub T ht
    rw [Set.image_singleton]
    exact step (a := a) (u := u ∘ g) hb hv hd (hr.context g hh sub)
      (fun i => (h i).context g hh sub) ht
  penalty {p} _ {N L} _ {c P K ι} _ a u {b} hb r v d hv hd hr h _ ht _ mono B loss := by
    dsimp only
    have hd' : Proper K.osc (Offer.affine a u b d).val := hr.proper
    rw [total_add_singleton hr.good hd' ht]
    refine iSup_le fun n => Probe.le_iff.mpr fun z => ?_
    rw [Probe.eval_shift, Probe.eval_iSup]
    exact (desk P hr.good ht z).penalty ⟨u,hr.proper⟩ a hb r v d
      (absorbs _ _ hr) (fun i => absorbs _ _ (h i)) hv hd mono B loss n

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
