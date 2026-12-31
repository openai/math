module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Net
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Listen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Read
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Credits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Expand
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Choose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.SimpleDisk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Bands

/-!
# Single sensor-group price approximation
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts

open Filter Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {N L : Type} [Finite L] {X : Roster B N} {p : Nat.Primes}

open Mask Wide Engine

variable {I J W : Type} [Fintype I] [Fintype J] [Nonempty J] [Fintype W] [Nonempty W]
variable (S : Station X) (a : Apt N) {K : GField} (σ : K →+* QpBar p)

section
variable {s : Plan I J W L K} (hs : s.Valid) (hp : p ∈ s.o.good)
include hs hp

private lemma net_cap (r : Config I J W) (hr : r.Valid) (k n : ℕ) (d : Layout I J W) :
    Net (X := X) (p := p) (L := L) (fun i =>
      r.cap (s.tape.map σ) a (S.samples.loc p i) k n 0 0 d) := by
  have := creditsLemma
  have credit := CreditsLemma.credits (p := s) hs hp X.f (Band.grow 0) k n d
  let prices := r.price (s.tape.map σ).degree n (0 : L → ℝ) 0
  let P : Placement (d.A X.f) (d.B X.f) (d.fmt L) := {
    inp := d.inp X.f prices
    outp := d.outp X.f prices
    score := d.score (Mask.step k) prices
    ok := d.ok _ _
    tin := -(r.span n)
    tout := r.span n
    coord := r.sites
  }
  have fwd : P.forward := neg_le_self (mul_nonneg (Nat.cast_nonneg _) hr.reach_pos.le)
  have hv := credit.valid p σ a fwd
  simp only [Layout.map_matrix] at hv
  exact net_read S (fun _ => rfl) (fun _ => rfl) hv

variable [Nontrivial N] [VerticalSystem] [Mask.API]

private lemma net_band (b : Band) :
    Net (X := X) (p := p) (L := L) (fun i =>
      (s.mid b).target (s.tape.map σ) a (S.samples.loc p i) 0) := by
  let r := s.mid b
  apply net_of_approx
  intro ε hε
  have g := Mask.API.guarantee (hs.mid_valid b) (hs.tape_mid b σ hp) a
  obtain ⟨k,h⟩ := (g.approx ε hε).exists
  obtain ⟨n,h⟩ := h.exists
  have got : Net (X := X) (p := p) (L := L) (fun i =>
      r.raw (s.tape.map σ) a (S.samples.loc p i) k n 0 0) :=
    net_iSup (net_cap S a σ hs hp _ (hs.mid_valid b) k n)
  let c := r.fee X.f.m n
  refine ⟨_,got.shift (-c),fun i => ?_, fun i => ?_⟩
  · refine (Probe.shift_mono (h (S.samples.loc p i) 0).1 le_rfl).trans ?_
    rw [Probe.shift_shift, ← EReal.coe_add]
    rw [show r.fee (S.samples.loc p i).frame.m n + ε + -c = ε from by change c+_+_=_; ring]
  · rw [Probe.shift_shift, ← EReal.coe_add]
    exact (h (S.samples.loc p i) 0).2

private lemma net_plan [TestAPI] (hz : s.shift = 0) :
    Net (X := X) (p := p) (L := L) (fun i =>
      (sense (S.samples.loc p i) a (fun k l => σ (s.y k l))
        (fun w => s.t • s.m.w w) (s.profile s.t 0)).val) := by
  let recv (i : X.world p) (f) :=
    sense (S.samples.loc p i) a (fun k l => σ (s.y k l)) (fun w => s.t • s.m.w w) f
  apply net_of_approx
  intro ε hε
  have window := ge_mem_nhds (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨z,h,k⟩ :=
    ((hs.mid_loss.eventually window).and ((hs.base_loss hs.t_pos).eventually window)).exists
  let r := s.mid (Band.grow z)
  have hr : r.Valid := hs.mid_valid (Band.grow z)
  have hm i : r.target (s.tape.map σ) a (S.samples.loc p i) 0 =
      (recv i r.trunc).val := by
    have hr₀ : (S.samples.loc p i).D.record 0 id ≤ recv i r.trunc := by
      apply le_sup_of_le_left
      obtain ⟨w,hw⟩ := hs.model.zero_mem
      exact le_iSup_of_le w (by simp [hw])
    exact (State.val_sup _ _).symm.trans (congrArg State.val (sup_eq_left.mpr hr₀))
  have hd : ∀ i, IsDepth (s.profile s.t 0 i) := fun i => s.m.isDepth _ _ i
  refine ⟨_,net_band S a σ hs hp (Band.grow z),fun i => ?_,fun i => ?_⟩
  · rw [hm i]
    rw [← Probe.gap_le_ofReal_iff hε.le]
    refine (sense_gap hs.model _ _ _ hs.t_pos.le hd hr.trunc_lsc).trans ?_
    rw [show r = s.base (Band.grow z) s.t from by unfold r; rw [Plan.mid,hz]; rfl]
    exact k
  · rw [hm i]
    rw [← Probe.gap_le_ofReal_iff hε.le]
    refine (sense_gap hs.model _ _ _ hs.t_pos.le hr.trunc_lsc hd).trans ?_
    rw [Plan.midProfile,hz] at h
    exact h

end

variable [Nontrivial N] [VerticalSystem] [Mask.API] [TestAPI]

public theorem net_test {m : Model I J W} {y : I → L → K}
    (hm : m.Valid) (hy : ∀ i l, IsIntegral ℤ (y i l)) {t : ℝ} (ht : 0 < t) :
    Net (X := X) (p := p) (L := L) (fun i =>
      (sense (S.samples.loc p i) a (fun k l => σ (y k l))
        (fun w => t • m.w w) (fun j q => t * m.f j q + 0)).val) := by
  let o : Quote I L K := {
    toDisk := Disk.simple y (fun _ => (Finset.univ : Finset J)) 0
    A := m.A
    b := 0
    d := 0 }
  have ho E γ : o.Valid m y E γ :=
    ⟨Disk.simple_valid hm (by simp [Model.Live]) _, fun _ => le_rfl, fun _ _ _ => le_rfl⟩
  let j : Job I J W L K := ⟨m,y,o,⟨{p},1, by simp,one_pos⟩, fun _ => t,t⟩
  have hj : j.OK :=
    ⟨hm,hy,ho ..,ht,fun _ _ => ht.le,by simp [j,Account.rate]⟩
  obtain ⟨_,s,hs,_,_,h⟩ := (hj.choose one_pos).exists
  have hp : p ∈ s.o.good := by
    rw [hs]
    exact (ho ∅ 0).disk.gauges.small p (.inr rfl)
  have hz : s.shift = 0 := by
    funext i
    rw [Plan.shift,Plan.θ,hs]
    change -s.δ * Meters.favg (fun _ : K →+* ℂ => 0) = 0
    simp [Meters.favg]
  have z := net_plan S a σ h hp hz
  unfold Plan.profile at z
  rw [hs] at z
  exact z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts
