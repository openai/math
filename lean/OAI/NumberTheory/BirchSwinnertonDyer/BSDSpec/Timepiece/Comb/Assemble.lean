module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Verdict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Band.Close
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Colors.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Primitive

/-!
# Assembling the primitive phase theorem

Also the band spectator bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open scoped RankMetric

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

open BSD.P3.Radial

variable [Length.Complete C] {G : Grid (End X)} {W : Weft G}
  {p : Nat.Primes} {S : Spin len p X}

lemma Signals.commutes_cut (sig : Signals W S) {I : Type} [Fintype I]
    (F : G.Frame I) (s) (z) :
    Commute (diagonal (fun _ ↦ S.proj s)) (F.geo.cut z) := by
  unfold Commute SemiconjBy
  ext i j
  rw [LM.entry_diagonal_mul, LM.entry_mul_diagonal, F.geo.entry_cut]
  split
  · exact F.commutes_proj_of_reg _ (sig.central s F.axes) _ _
  · simp

omit [Length.Complete C] in
lemma Signals.commutes_supported (sig : Signals W S) {I : Type} [Fintype I]
    {F : G.Frame I} (s) {M : LM I (End X)} (h : F.Supported M) :
    Commute (diagonal (fun _ ↦ S.proj s)) M := by
  unfold Commute SemiconjBy
  ext i j
  rw [LM.entry_diagonal_mul, LM.entry_mul_diagonal]
  exact sig.central s F.axes _ (h i j)

private theorem band_criterion (p : Nat.Primes) : Band.Criterion p := by
  intro _ _ _ _ _ _ hk G
  refine ⟨G.hasTotal, ?_⟩
  intro I large F e W tune B K r a R hr hra haR yes
  have ha := hr.trans_le hra
  rw [← K.restrict_mask e hra]
  refine (W.slot _ _).filtered false 0 |>.zero_mul ?_
  refine (K.precise hk large e _ (.inl ⟨⟨tune⟩,yes⟩) ha rfl).mono ?_
  rw [← mul_div_assoc]
  gcongr
  exact K.pos.le

private theorem band_of_signals (hk : ((p:ℕ) : End X) = 0)
    (tune : Tuning p W) (sig : Signals W S) : StrongBand W S := by
  refine Band.close hk tune sig G.hasTotal ?_ (band_criterion p)
  intro P m n t s
  let i (b : Bool) := cond b n m
  have h := (sig.commutes_cut P s (high total t)).symm
  rw [← P.high_eq] at h
  have he := congrArg (fun M ↦ M.entry i i) h.eq
  rw [LM.entry_mul_diagonal, LM.entry_diagonal_mul, Grid.Frame.high] at he
  rw [LM.entry_diagonal_same] at he
  exact he

lemma Signals.band_spectators (sig : Signals W S) {I : Type} [Fintype I]
    (F : G.Frame I) (e : Bool ↪ I) {M : LM Bool (End X)} (hm : (F.along e).Supported M)
    {s d} (h : Loss (F.along e) (M * diagonal (fun _ ↦ S.proj s)) d) :
    F.geo.Raises (onAxes e (M * diagonal (fun _ ↦ S.proj s))) total (-d) := by
  have hl : F.geo.Level (onAxes e (M * diagonal (fun _ ↦ S.proj s)))
      (total - total.comp (restrict e)) :=
    F.level_diff e (by
      intro i hi
      rw [map_mul, LM.onAxes_diagonal]
      exact (F.level_spectator _ hm hi).mul fun _ ↦ sig.commutes_cut F s _) (by simp)
  exact hl.raises_iff.mp ((F.raises_onAxes_iff e).mpr h.raises)

/-- The band result with arbitrary spectators. -/
lemma Tuned.band_spectators (hs : Tuned W S) {I : Type} (large : Fin ((p:ℕ)+1) ↪ I)
    {F : G.Frame I} {B} (K : Colors p W F B) (e : Bool ↪ I)
    {r R : ℝ} (hr : 0 < r) (hle : r ≤ R) {J : Type} [Fintype J]
    (F' : G.Frame J) (e' : Bool ↪ J) (he : F'.along e' = F.along e) :
    F'.geo.Raises (onAxes e' ((K.paint e r).mask *
      diagonal (fun _ ↦ S.proj (phase p '' Set.Icc r R)))) total (-(B*R/(p:ℝ))) := by
  apply hs.toSignals.band_spectators
  · rw [he]
    exact Paint.mask_supported _
  · rw [he]
    exact hs.band large F B K e r R hr hle

theorem assemble (hk : ((p:ℕ) : End X) = 0)
    (split : ∀ W : Weft G, Tuning p W → ∃ S : Spin len p X, Signals W S) :
    Verdict len p G where
  total := G.hasTotal
  phase_exists W tune := by
    obtain ⟨S,sig⟩ := split W tune
    refine ⟨S, sig, ?_, band_of_signals hk tune sig⟩
    intro q hq I large F B K e r hr he
    have ha := (sig.concentration (F.along e) q).mp hq
    exact Paint.primitive_of_loss _ hk hr.le K.pos.le
      (K.precise hk large e q (.inl ⟨⟨tune⟩,ha⟩) hr he)
  pure_transitive W q ht := by
    intro I large F B K e r hr he
    exact Paint.primitive_of_loss _ hk hr.le K.pos.le
      (K.precise hk large e q (.inr ht) hr he)
  turns W T h := W.turns T h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
