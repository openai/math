module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Transfer
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.GoodCost
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.DeltaAPI
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LimitJ
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Arithmetic
import OAI.NumberTheory.HeckeWeil.AR.Angle

/-!
# Height and local transfer: proof
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open Join OAI.NumberTheory.HeckeWeil.AR Filter OAI.NumberTheory.ShaFiniteness
open scoped Topology ENNReal

section
variable {q : Nat.Primes} {D : NF}

/-- If evaluation on spikes reads reduction data, this passes to limits. -/
private theorem reads_lim {ι : Type} {U : Ultrafilter ι} {r : ι → ℝ}
    {L : ι → Type 1} [∀ i, RankLat (L i)] {M : Type 1} [RankLat M]
    (c : RankCone U L M r) (surj : Function.Surjective c.lim)
    {J : ∀ i, L i → F (L i) → ℝ} (charges : ∀ᶠ i in U, IsCharge (J i))
    {δ : ∀ i, SectorData (L i)} (s : Sector D (some q))
    (read : ∀ᶠ i in U, ∀ t > 0, ∀ x y, δ i q D s t x y = J i x (spike t y)) :
    ∀ t > 0, ∀ x y, c.delta δ q D s t x y = c.limJ J x (spike t y) := by
  intro t ht x y
  have k := c.tendsto_limJ charges (RankCone.bright_spike ht.le (Function.invFun c.lim y))
    (Function.invFun c.lim x)
  rw [c.limF_spike, Function.rightInverse_invFun surj x, Function.rightInverse_invFun surj y] at k
  unfold RankCone.delta
  refine Tendsto.limUnder_eq (k.congr' ?_)
  filter_upwards [read] with i hi
  rw [hi t ht]

section Component
variable {K : NF}

private theorem flat (s : Sector D (some q)) (h : D ≤ K) :
    Arith.FlatWeight (Tape.weight K) (s.fiber K) s.weight where
  nonempty := s.fiber_nonempty h
  eq v _ := by
    have hn := Nat.cast_pos (α := ℝ) |>.mpr (Finset.card_pos.mpr (s.fiber_nonempty h))
    rw [← s.card_fiber h, Tape.weight]
    field_simp

private theorem maps {A B : Arith.{1} (Tape.weight K)} {G : A.X → B.X}
    (hn : A.MapsHN B G) (s : Finset _) (f z : F A.L) :
    Find.canonLift G (A.sectorHN s f z) =
      B.sectorHN s (Find.canonLift G f) (Find.canonLift G z) := by
  obtain ⟨f,rfl⟩ := canonical_surjective f
  obtain ⟨z,rfl⟩ := canonical_surjective z
  rw [A.sectorHN_canonical, Find.canonLift_canonical, Find.canonLift_canonical,
    Find.canonLift_canonical, B.sectorHN_canonical, hn]

private theorem cost_le (B : Arith.{1} (Tape.weight K))
    {Λ ε : ℝ} (hΛ : 0 < Λ) {C : B.L} (hc : 0 < len C)
    (h : B.ht C ≤ ↑(ε * Λ * len C : ℝ)) :
    B.restrictedCost Λ C ⊤ ≤ ENNReal.ofReal ε := by
  have he := WithTop.coe_le_coe.mp (show (↑(0:ℝ) : WithTop ℝ) ≤ _ from (B.ht_nonneg C).trans h)
  unfold Arith.restrictedCost
  refine (mul_le_mul_right ((B.eht_le_ofReal C he).mpr h) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg _ ?_)
  field_simp

end Component

variable {ι κ : Type} {U : Ultrafilter ι} [FreeUl U]
variable {k : ι → κ} {K : κ → NF}
variable {A B : ∀ n, Arith.{1} (Tape.weight (K n))}
variable {G : ∀ n, (A n).X → (B n).X}
variable {Λ : ι → ℝ} {C : ∀ i, (B (k i)).L}

variable {L R : Type 1} [RankLat L] [RankLat R]
variable {c : (liftTrial U k A B G Λ C).LeftCone L} {d : (liftTrial U k A B G Λ C).RightCone R}

variable (S : (liftTrial U k A B G Λ C).Sound)
include S

private theorem good_right (hd : Function.Surjective d.lim)
    (ε : ι → ℝ) (hε : Tendsto ε U (𝓝 0))
    (height : ∀ᶠ i in U, (B (k i)).ht (C i) ≤ ↑(ε i * Λ i * len (C i) : ℝ)) :
    GoodCost (d.relax (fun i => (B (k i)).restrictedCost (Λ i) (C i))) := by
  refine d.goodCost hd _ (.of_forall fun i x y => ?_) ?_ ?_
  · unfold Arith.restrictedCost
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_right ((B (k i)).eht_submod x y) _
  · refine tendsto_const_nhds.congr fun i => ?_
    change 0 = _ * (B (k i)).eht ⊥
    rw [Arith.eht_bot, mul_zero]
  · have h := (ENNReal.tendsto_ofReal hε)
    rw [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [S.pos,S.rank,height] with i hi hc ht
    exact cost_le _ hi hc ht

private theorem one_sector
    (hn : ∀ᶠ i in U, (A (k i)).MapsHN (B (k i)) (G (k i)))
    (s : Sector D (some q)) (hK : ∀ᶠ i in U, D ≤ K (k i))
    (hc : Function.Surjective c.lim) (hd : Function.Surjective d.lim)
    (p : Pairing L R) (hp : (liftTrial U k A B G Λ C).Paired c d p)
    (goodR : GoodCost (d.relax fun i => (B (k i)).restrictedCost (Λ i) (C i))) :
    p.TransfersCost (c.relax fun i => (A (k i)).eht)
      (d.relax fun i => (B (k i)).restrictedCost (Λ i) (C i)) ∧
    p.TransfersLocal (c.relax fun i => (A (k i)).eht)
      (c.delta (fun i => (A (k i)).delta) q D s)
      (d.delta (fun i => (B (k i)).restrictedDelta (Λ i) (C i)) q D s) := by
  let T := liftTrial U k A B G Λ C
  let ω := s.weight
  have w : 0 < ω := s.weight_pos
  let jl := fun i => (A (k i)).sectorJ (s.fiber _)
  let raw := fun i => (B (k i)).sectorJ (s.fiber _)
  let jr := fun i => subJ (changeJ (raw i) (Λ i)) (C i)
  have fw := hK.mono fun _ h => flat s h
  have hl : ∀ᶠ i in U, IsCharge (jl i) :=
    fw.mono fun i h => ((A (k i)).sectorJ_wide h.nonempty).toIsCharge
  have hw : ∀ᶠ i in U, IsWide (changeJ (raw i) (Λ i)) :=
    (fw.and S.pos).mono fun i h => ((B (k i)).sectorJ_wide h.1.nonempty).change h.2
  have hr : ∀ᶠ i in U, IsCharge (jr i) := hw.mono fun _ h => h.toIsCharge.sub _
  have goodL := c.goodCost_arith (A := fun i => A (k i)) hc
  suffices m : p.Matches (c.relax fun i => (A (k i)).eht)
      (d.relax fun i => (B (k i)).restrictedCost (Λ i) (C i))
      (c.limJ jl) (d.limJ jr) ω by
    have a := c.charge_limJ hl hc
    have b := d.charge_limJ hr hd
    refine ⟨m.cost w goodL.lsc goodR.lsc a b,
      m.sectors w goodL.lsc goodR.lsc a b (reads_lim c hc hl s ?_) (reads_lim d hd hr s ?_)⟩
    · exact .of_forall fun i _ ht x y => ((A (k i)).sectorJ_spike _ ht.le x y).symm
    · filter_upwards [S.pos] with i hi
      intro t ht x y
      change (B (k i)).delta q D s (Λ i * t) x y / Λ i = subJ _ _ _ _
      rw [subJ, unroll_spike, changeJ_spike _ hi ht.le]
      exact congrArg (· / Λ i) ((B (k i)).sectorJ_spike _ (mul_pos hi ht).le x y).symm
  intro _ _ rel _ _ zrel nn nn'
  obtain ⟨f,a,ha,hf,rfl,rfl⟩ := hp.witness rel
  obtain ⟨z,b,hb,hz,rfl,rfl⟩ := hp.witness_nonneg zrel nn nn'
  let H := a + ω * b
  have hH : 0 ≤ H := add_nonneg ha (mul_nonneg w.le hb)
  let P : T.Test := fun n => (A n).sectorHN (s.fiber _) (f n) (z n)
  have hP : T.bounds P (-H) H := by
    filter_upwards [fw,hf,hz] with i h h1 h2
    exact (A (k i)).sectorHN_cap h w.le hb h1 h2
  refine ⟨T.left c P, T.right d P (-H) H, ?left, ?right,
    (c.inCap_limF hP).capped, ?trace, hp.one hP, fun _ _ => hp.two hP⟩
  case left =>
    refine c.certificate_lim hl hc goodL.top w.le ha hb le_rfl hf hz
      ⟨_,_,hP⟩ tendsto_const_nhds ?_
    exact fw.mono fun i h _ _ => (A (k i)).sectorHN_drop h _ _ _
  case trace =>
    refine tendsto_nhds_unique_of_eventuallyEq (c.tendsto_len_limF' ⟨_,_,hP⟩)
      ((c.tendsto_len_limF' ⟨_,_,hf⟩).add ((c.tendsto_len_limF' ⟨_,_,hz⟩).const_mul ω)) ?_
    exact fw.mono fun i h => (A (k i)).sectorHN_len h _ _
  case right =>
    let e := fun i => (len (C i))⁻¹ * (gap (anchor (-a)) (T.raw f i) +
      ω * gap (anchor 0) (T.raw z i))
    have he : Tendsto e U (𝓝 0) := by
      have k := (S.tail hf).add ((S.tail hz).const_mul ω)
      rw [mul_zero, add_zero] at k
      refine k.congr fun i => ?_
      rw [← mul_div_assoc, ← add_div, div_eq_inv_mul]
    refine d.certificate_lim hr hd goodR.top w.le ha hb (le_refl H)
      (.of_forall fun _ => inCap_clip _ (neg_le_self ha))
      (.of_forall fun _ => inCap_clip _ hb)
      ⟨_,_, .of_forall fun _ => inCap_clip _ (neg_le_self hH)⟩ he ?_
    filter_upwards [hn,fw,hw,S.pos,S.rank] with i map weight wide pos rank
    intro t ht
    have k0 := (B (k i)).sectorHN_drop weight
      (Find.canonLift (G (k i)) (f (k i))) (Find.canonLift (G (k i)) (z (k i))) (Λ i * t)
    rw [← maps map] at k0
    have nr : 0 ≤ (len (C i))⁻¹ := inv_nonneg.mpr rank.le
    have kr := (k0.change pos nr).roll wide (C i) nr w.le a hb ht
    have eq : (len (C i))⁻¹ / Λ i = (Λ i * len (C i))⁻¹ := by rw [div_eq_mul_inv, mul_inv_rev]
    rw [eq] at kr
    exact kr

end

public theorem provide_transfer : Transfer := by
  constructor
  intro _ ι κ U _ k K hK A B G hn Λ C S ε hε height L R _ _ c hc d hd p hp
  have good := good_right S hd ε hε height
  have one (q : Nat.Primes) (D : NF) (s : Sector D (some q)) :=
    one_sector S hn s (hK.eventually (eventually_ge_atTop _)) hc hd p hp good
  refine ⟨good, (one (Classical.ofNonempty) (Classical.ofNonempty) (Classical.ofNonempty)).1,
    fun q D s => (one q D s).2⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
