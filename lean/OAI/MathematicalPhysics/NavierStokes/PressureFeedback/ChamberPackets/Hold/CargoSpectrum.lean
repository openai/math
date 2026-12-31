module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Hold.Relief
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.HighStop
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VRExposure
import OAI.Analysis.AsymptoticField.VectorRepresentatives

/-!
# Horizontal widths, probe spectrum, high-mode purity

We have two kinds of regularity information about our fields
(momentum and projected velocity) on the asymptotic deck:

* They are regular through a collar, with some uniform isotropic
  bounds on derivatives. Already proved (see [Mass.lean](../Cargo/Mass.lean), Relief.lean).
* Slice by slice on the span, they are represented by packets, in
  angle-**offset** coordinates (`ImageAt`, `Hologram`).

Here we put these together (`Hologram.shawl`, `Hologram.hem`) to
meet the collar criterion in [UnpricedRegularity.lean](../Cargo/UnpricedRegularity.lean). This is how the thick
horizontal-angle steps of our relay are paid for: we can trace them
back to (skew) generator steps for packets, ultimately to QC
interpolation on the reals. And in low mode (input ticket zero),
the price of high frequencies in the packets yields the requirement
that only standard probe frequencies occur.

We also have a finer estimate on the high-mode call: a **single**
frequency for momentum (`Player.tuned`), using the representation
by *proxy* packets (these have a purity condition as well).
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open SmoothRepresentative OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Hold

open Cargo
open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastNormed FastVector FastPacket FastCol Matrix Matrix.Norms.Elementwise

/-! ## Quantitative width on a line -/

section

open scoped Topology ContDiff

variable {p : CostBounds} {c : Camera p} {q : Ticket}

lemma radial {n : ℕ} (L : World [×n]→L[ℝ] R3)
    {g : Gen → World} {v r B}
    (j : Reach g v r) (b : 0 ≤ B) (h : ∀ l, ‖L (g ∘ l)‖ ≤ B) :
    ‖L (fun _ => v)‖ ≤ r ^ n * B := by
  obtain ⟨a, rfl, e⟩ := j.repr
  rw [L.map_sum (α := fun _ => Gen)]
  refine (norm_sum_le_of_le _ (n := fun l => (∏ i, |a (l i)|) * B) ?_).trans ?_
  · intro l _
    rw [L.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_left (h l) (by positivity)
  · rw [← Finset.sum_mul, ← Fintype.prod_sum (κ := fun _ => Gen) (fun _ j => |a j|)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr

lemma ray_norm {u : World → R3} (h : ContDiff ℝ ∞ u) (z v : World)
    (n) (a : ℝ) :
    ‖iteratedFDeriv ℝ n (fun t : ℝ => u (z + t • v)) a‖ =
      ‖iteratedFDeriv ℝ n u (z + a • v) (fun _ => v)‖ := by
  let L : ℝ →L[ℝ] World := ContinuousLinearMap.toSpanSingleton ℝ v
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iteratedFDeriv]
  change ‖iteratedFDeriv ℝ n ((fun y => u (z + y)) ∘ L) a _‖ = _
  rw [L.iteratedFDeriv_comp_right (n := ∞), iteratedFDeriv_comp_add_left]
  · simp [L]
  · exact h.comp (contDiff_const.add contDiff_id)
  · exact WithTop.coe_le_coe.mpr le_top

/-- Test step in generator units. -/
abbrev coin (p : CostBounds) := (p.a 700.01)⁻¹
/-- Local generators (frozen depth). -/
abbrev comb (c : Camera p) (z : World) := c.gen (c.lane (z.1 2))

/-- Derivatives controlled on a whole line through any such step. -/
lemma Pass.ray [p.Ready] (o : c.Ok) {k} (h : Pass c q k) (t) (z v : World)
    (r : Reach (comb c z) v (21 * coin p)) {n} (hn : 2 * n ≤ p.T) (a : ℝ) :
    ‖iteratedFDeriv ℝ n (fun s : ℝ => k t (z + s • v)) a‖ ≤ p.a 931 := by
  rw [ray_norm (h.good.smooth t)]
  have qc := h.ultra t (z.1 2)
  have b : 0 ≤ dirCost p.T := (dirCost_pos p.four_T).le

  have pos : 0 ≤ p.a 931 := by spend []
  refine (radial _ r (mul_nonneg (pow_nonneg b n) pos) ?_).trans ?_
  · intro l
    have hx : (z + a • v).1 ∈ ChamberPackets.strip p (z.1 2) := by
      simpa [ChamberPackets.strip, r.flat.1] using (show (0 : ℝ) ≤ 100 * p.V⁻¹ from by spend [])
    have m := qc.interp_value (p.gap_T pos (by spend [])) (c.stable _ _)
      (fun _ _ _ => h.norm o _ _) (List.ofFn l) (by simpa) hx (z + a • v).2
    rwa [Prod.mk.eta, gdirs_ofFn _ qc.smooth, List.length_ofFn] at m
  · rw [← mul_assoc, ← mul_pow]
    exact mul_le_of_le_one_left pos (pow_le_one₀ (mul_nonneg (by spend []) b) (by spend []))

end

/-! ## Widths and the packet comb -/

variable [param : Params] [Scale] {s : Scene} {c : Cameras} {f : RepresentativeSequence Staff}
variable {p : Placement} {d : RepresentativeSequence Draft} {ε : ℝ} {k : PacketField}
variable {T : RepresentativeSequence ℝ} {t : 𝓡} {X : RepresentativeSequence R3}
  {x : AsymptoticVector3} {B : RepresentativeSequence Ang} {β : Relay.Ang}

section

abbrev ready := Ev i, (bills i).Ready

omit [Params] in
lemma Tab.evlower {A D} {U V} (h : Tab U A) (j : Tab V D)
    (g : A < D) (p : Ev i, 0 ≤ V i) : Ev i, ‖U i‖ ≤ V i := by
  filter_upwards [p, h.lt_abs j g] with i a b
  exact b.le.trans_eq (Real.norm_of_nonneg a)

lemma horizontal [Separated param] (o : ready) (r : VRep X x) (h : ‖x‖ ≤ Real.exp (-horiz)) :
    Ev i, ‖X i‖ ≤ coin (bills i) * (bills i).rx := by
  have a := (Tab.a 700.01).inv (Real.exp_pos _)
  have j := (Tab.a_rpow 800 0.994).inv (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have e := (Tab.norm_vec r).evlower (a.mul j)
    (h.trans_lt (by trop [])) (o.mono fun _ _ => by spend [])
  exact e.mono fun _ t => (le_abs_self _).trans t

lemma angular [Separated param] (o : ready) (r : Represents B β) (j : AngIdx)
    (h : ‖β j‖ ≤ Real.exp (-Deck.angleRate j)) :
    Ev i, ‖B i j‖ ≤ coin (bills i) * (bills i).ra j := by
  have t : Tab (fun i => B i j) ‖β j‖ := ⟨_, r j, rfl⟩
  have a := (Tab.a 700.01).inv (Real.exp_pos _)
  unfold coin CostBounds.ra
  split
  · subst j
    rw [Deck.angleRate, ite_eq_right (by decide)] at h
    exact t.evlower (a.mul ((Tab.a 700.1).inv (Real.exp_pos _)))
      (h.trans_lt (by trop [])) (o.mono fun _ _ => by spend [])
  split
  · subst j
    rw [Deck.angleRate, ite_eq_right (by decide)] at h
    exact t.evlower (a.mul ((Tab.a 796).inv (Real.exp_pos _)))
      (h.trans_lt (by trop [])) (o.mono fun _ _ => by spend [])
  · rw [Deck.angleRate, ite_eq_left] at h
    · exact t.evlower (a.mul ((Tab.a_rpow 800 0.994).inv
        (Real.rpow_pos_of_pos (Real.exp_pos _) _)))
        (h.trans_lt (by trop [])) (o.mono fun _ _ => by spend [])
    · rename_i h g
      exact (show ∀ j : AngIdx, j ≠ probe → j ≠ finalPlane → (j : ℕ) < 17 by decide) j h g

/-- Local phase slope evaluated on D. -/
abbrev slope (c : Cameras) (X D : RepresentativeSequence R3) :=
  fun i => (c i).phase ((c i).lane (X i 2)) (D i)

variable {D : RepresentativeSequence R3} {E : RepresentativeSequence Ang} {v : XA}

/-- After compensating for change in phase (angle versus angle-offset),
the steps we need to read can be made from local generators. -/
lemma reaches [Separated param] (o : ready) (r : VRep D v.1) (h : Represents E v.2)
    (j : v ∈ hops) (e : Ev i, D i 2 = 0) :
    Ev i, Reach (comb (c i) (X i, B i)) (D i, E i - slope c X D i)
      (21 * coin (bills i)) := by
  filter_upwards [o, horizontal o r j.2.1, holds_all_fin.mpr
    (fun l => angular o h l (j.2.2 l)), e] with i _ a b z
  refine Reach.of_flat z a (fun l => ?_)
  dsimp only [slope]
  rw [Pi.sub_apply, sub_add_cancel]
  exact b l

namespace Carrier

variable (g : Carrier s c f d p ε)
variable {L : RepresentativeSequence ℝ} {l : 𝓡}
include g

/-- Subtracting the local slope really compensates for phase,
if the *target* of the step is in an angular zone. Use a backwards step. -/
lemma switched (r : VRep X x) (a : VRep D v.1) (e : ∀ i, D i 2 = 0)
    (b : Represents L l) (h : l • v ∈ hops)
    (ang : Ev i, X i + L i • D i ∈ (c i).A 200) :
    Represents (fun i => -(L i • slope c X D i))
      (s.g.phase x - s.g.phase (x + l • v.1)) := by
  have nh : (- (l • v.1), 0) ∈ hops := by
    have n := hops_smul h (show ‖(-1 : 𝓡)‖ ≤ 1 by simp)
    rw [neg_one_smul] at n
    exact hops_fst n
  have n : VRep (fun i => -(L i • D i)) (-(l • v.1)) := (VRep.smul a b).neg
  have j := g.seats.slopes (r.add (a.smul b)) ang n nh
  rw [add_neg_cancel_right] at j
  refine j.congr (holds_of_all fun i => ?_)
  rw [show (X i + L i • D i) 2 = X i 2 from by simp [e], ← (c i).phaseL_apply,
    map_neg, map_smul]
  rfl

variable {U : RepresentativeSequence Cargo.Field}

/-- The line reading. Either we have phase compensation or we
don't need it (packet constant in angle). -/
lemma walk (r : VRep X x) (hx : x ∈ s.g.W) (br : Represents B β)
    (a : VRep D v.1) (e : ∀ i, D i 2 = 0) (er : Represents E v.2)
    (b : Represents L l) (h : l • v ∈ hops)
    (j : ImageAt s c d T t k U) :
    VRep (fun i => U i (T i) ((X i, B i) + L i • (D i, E i - slope c X D i)))
      (k (t, (x, s.g.phase x + β) + l • v)) := by
  let γ := β + l • v.2 + (s.g.phase x - s.g.phase (x + l • v.1))
  have w := g.room.2 _ hx _ (hops_fst h)
  have j' (G) (z : Represents G γ) :
      VRep (fun i => U i (T i) (X i + L i • D i, G i))
        (k (t, (x, s.g.phase x + β) + l • v)) := by
    have y := j.2 (r.add (a.smul b)) w z
    have m : s.g.phase (x + l • v.1) + γ = s.g.phase x + β + l • v.2 := by
      unfold γ; abel
    rw [cutAt, address, m] at y
    exact y
  rcases holds_em (fun i => X i + L i • D i ∈ (c i).A 200) with ang | ang
  · refine (j' _ ((br.add (b.smul er)).add (g.switched r a e b h ang))).congr
      (holds_of_all fun i => ?_)
    rw [add_assoc, ← sub_eq_add_neg, ← smul_sub]; rfl
  · exact (j' _ (represents_reprSeq _)).congr ((j.1.and ang).mono fun _ n => n.1.2 _ n.2 _ _)

end Carrier

omit [Params] in
lemma screen_line (u : RepresentativeSequence (ℝ → R3)) (z : 𝓡 → AsymptoticVector3) (a : ℝ)
    (j : ∀ ⦃L l⦄, Represents L l → ‖l‖ < 1 → VRep (fun i => u i (L i)) (z l))
    (h : ∀ n : ℕ, Ev i, ∀ x, ContDiffAt ℝ n (u i) x ∧
      ‖iteratedFDeriv ℝ n (u i) x‖ ≤ scalePower a i) :
    BDisc z (Real.exp a) := by
  let b := {l : 𝓡 | ‖l‖ < 1}
  let y := fun l => toVc.symm (z l)
  have s : SMRepOn u y b := by
    refine ⟨?_, fun _ _ hl r => (j r hl).rep⟩
    intro L l hl r
    exact ⟨fun n => (h n).mono fun _ f => (f _).1,
      fun n => ⟨_, Growth.of_le_scalePower ((h n).mono fun _ f => (f _).2)⟩⟩
  have o : IsOpen b := isOpen_lt continuous_norm continuous_const
  have v := BDisc.of_cjet_line o s.regOn (P := cdome (Real.exp 0)) (A := Real.exp a)
    (fun x hx => (SMRepOn.cjet_iff_growth s o hx (represents_reprSeq x)).mpr fun n => by
      rw [zero_mul, sub_zero]; exact Growth.of_le_scalePower ((h n).mono fun _ f => (f _).2))
    (v := 1) (by show ‖(1 : 𝓡)‖ ≤ _; simp) (x := 0) (fun t ht => by simpa [b])

  let S : Col R3 →L[𝓡] AsymptoticVector3 := toVc.toLinearIsometry.toContinuousLinearMap
  have cost : ‖S‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  refine ((v.map S).weaken (mul_le_of_le_one_left (Real.exp_pos _).le cost)).congr ?_
  intro t _
  change toVc (toVc.symm _) = z t
  simp

lemma T_big (n : ℕ) : Ev i, 2 * n ≤ (bills i).T := by
  filter_upwards [(scalePower_tendsto (param.B_pos 700)).eventually
    (eventually_ge_atTop (max 1 (↑(2 * n) : ℝ)))] with i h
  obtain ⟨a, b⟩ := max_le_iff.mp h
  rw [CostBounds.T, ← Nat.cast_le (α := ℝ)]
  exact b.trans ((le_self_pow₀ a (by decide : 500 ≠ 0)).trans (Nat.le_ceil _))

abbrev callers (s : Scene) : Set XA := s.g.W ×ˢ univ

open MovingDomain

/-- With derivatives controlled on the real line, descend for disc analyticity. -/
lemma Hologram.hop_disc [Separated param] (j : Hologram s c f d k)
    (g : Carrier s c f d p ε) (ht : t ∈ s.rough.span) :
    DiscMap 𝓡 (callers s) hops (MovingDomain.freeze k t) (fee 931) := by
  obtain ⟨T, w⟩ := g.within ht
  obtain ⟨U, u⟩ := j w
  rintro ⟨x, θ⟩ hx v hv
  -- Horizontal even on representatives, so the depth stays exactly fixed.
  obtain ⟨D, a, e⟩ := VRep.exists_flat hv.1
  let E := reprSeq v.2
  obtain ⟨X, r⟩ := VRep.exists_rep x
  let β := θ - s.g.phase x
  let B := reprSeq β

  refine screen_line
    (fun i l => U i (T i) ((X i, B i) + l • (D i, E i - slope c X D i))) _ _ ?_ ?_
  · intro L l b hl
    have w := g.walk r hx.1 (represents_reprSeq β) a e (represents_reprSeq _) b (hops_smul hv hl.le) u
    rw [show s.g.phase x + β = θ from add_sub_cancel ..] at w
    exact w
  · intro n
    have o : ready := g.raw.mono fun _ h => h.ready
    filter_upwards [T_big n, g.raw, u.1, reaches (c := c) (X := X) (B := B) o a
      (represents_reprSeq _) hv (holds_of_all e)] with i ni b im re l
    have := b.ready
    exact ⟨((im.1.good.smooth _).comp (contDiff_const.add
      (contDiff_id.smul contDiff_const))).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
      im.1.ray b.ok _ _ _ re ni l⟩

/-- With mildness too, can test a thick set of lines; disc estimates give full jets. -/
lemma Hologram.hop_jet [Separated param] (j : Hologram s c f d k)
    (g : Carrier s c f d p ε) (m : Mild k (floorplan s s.rough.span))
    (ht : t ∈ s.rough.span) (z) (hz : z ∈ callers s) :
    JetBound hops (MovingDomain.freeze k t) z (fee 931) := by
  obtain ⟨A, r, r0, v⟩ := m.size
  obtain ⟨q, q0, h⟩ := g.rough.space
  let Q : Set XA := cdome (min q r)
  have o := lt_min q0 r0
  have fat : DiscRegion 𝓡 (callers s) (hops ∪ Q) := by
    refine ⟨mem_of_superset (um_box_mem_nhds o) subset_union_right, ?_⟩
    rintro y v hy (i | i) t n
    · exact ⟨g.room.2 _ hy.1 _ (hops_fst (hops_smul i n.le)), trivial⟩
    · exact h y hy (step_ball_small q0 (le_trans i (min_le_left ..)) n)
  have reg : RegularOn (MovingDomain.freeze k t) _ := m.reg.holdLeft ht
  have jet (y) (hy : y ∈ callers s) : JetBound Q (MovingDomain.freeze k t) y A := by
    exact (v (t, y) ⟨ht, hy⟩).right fun _ a =>
      max_le (norm_zero.trans_le r0.le) (cdome_sub (min_le_right ..) a)

  have wide := j.hop_disc g ht
  have dm : DiscMap 𝓡 (callers s) (hops ∪ Q) (MovingDomain.freeze k t) (max (fee 931) A) := by
    rintro y hy v (i | i)
    · exact (wide hy i).weaken (le_max_left ..)
    · exact (BDisc.of_cjet_line fat.isOpen reg jet i
        (fun _ h => fat.add_smul hy (.inr i) h)).weaken (le_max_right ..)
  refine ((dm.rebind fat ?_).cjet fat reg.ni hz).mono_set subset_union_left
  intro y hy
  simpa using (wide hy hops_zero).norm_le (x := 0) (by simp)

omit [Params] in
lemma unit_shift {U : RepresentativeSequence ℝ} {u : 𝓡} (r : Represents U u) (j : AngIdx) :
    Represents (fun i => Pi.single j (U i)) (Pi.single j u : Relay.Ang) := by
  intro l
  by_cases h : l = j
  · subst l; simpa
  · simpa [h] using (Represents.zero (X := 𝓡))

lemma ImageAt.periodic {U} (j : ImageAt s c d T t k U) (hx : x ∈ s.g.W) (θ l) :
    k (t, x, θ + Pi.single l 1) = k (t, x, θ) := by
  obtain ⟨X, r⟩ := VRep.exists_rep x
  let β := θ - s.g.phase x
  have b := represents_reprSeq β
  have v := j.2 r hx (b.add (unit_shift Represents.one l))
  have w := j.2 r hx b
  simp only [cutAt, address, ← add_assoc, β, add_sub_cancel] at v w
  refine v.eq (w.congr ?_)
  filter_upwards [j.1] with i a
  symm
  exact a.1.cyclic _ _ _ _ (fun m => ⟨if m = l then 1 else 0, by simp [Pi.single_apply]⟩)

lemma Hologram.quiet (j : Hologram s c f d k)
    (g : Carrier s c f d p ε) (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W)
    (n : x ∉ s.active ∩ s.g.lanes) (θ θ') :
    k (t, x, θ) = k (t, x, θ') := by
  obtain ⟨T, w⟩ := g.within ht
  obtain ⟨_, v⟩ := j w
  obtain ⟨X, r⟩ := VRep.exists_rep x
  have quiet : Ev i, X i ∉ (c i).A 200 := holds_not.mpr fun h =>
    let ⟨_, m, a⟩ := g.seats.active X (h.mono fun _ l => .inl l)
    n ⟨a.eq r ▸ m, g.seats.angles r h⟩
  have z := fun β => v.2 r hx (represents_reprSeq (β - s.g.phase x))
  simp only [cutAt, address, add_sub_cancel] at z
  exact (z θ).eq ((z θ').congr ((v.1.and quiet).mono fun _ h => h.1.2 _ h.2 _ _))

/-- Thus meeting the criterion (horizontal-angle rates). -/
lemma Hologram.shawl [Separated param] (j : Hologram s c f d k)
    (g : Carrier s c f d p ε) (m : ∃ b, Mild k (s.showtime.labels b)) :
    Shawl s.showtime k := by
  refine ⟨m, ⟨fee 931, ?_⟩, ?_, fun _ ht _ hx => j.quiet g ht hx.1 (fun a => hx.2 a.2)⟩
  · obtain ⟨b, m⟩ := m
    exact fun _ ht x hx θ => j.hop_jet g (m.mono
      (prod_mono (s.rough.span_subset_sea b) subset_rfl)) ht (x, θ) ⟨hx, trivial⟩

  · intro t ht
    obtain ⟨_, w⟩ := g.within ht
    obtain ⟨_, u⟩ := j w
    exact fun _ hx => u.periodic hx

end

/-! ## Probe spectrum -/

variable {N : RepresentativeSequence ℕ} {m : 𝓡}

section
omit [Params]

lemma kill_imag (hm : m ≠ 0) {z : 𝓒} (h : ∀ l, cre (cchar 1 m l * z) = 0) :
    z = 0 := by
  have hr : cre z = 0 := by simpa using h 0
  specialize h (Modes.quarterWave m)
  rw [Modes.turnQuarter hm] at h
  exact cext (by simp [hr]) (by simpa [cre_mul] using h)

lemma unbounded (mZ : m ∈ cInt) (h : ¬∃ j : ℤ, m = j) :
    ∃ N : RepresentativeSequence ℕ, Represents (fun i => (N i : ℝ)) |m| ∧ ∀ k, Ev i, k < N i := by
  obtain ⟨I, r⟩ := mZ
  change Represents (fun i => (I i : ℝ)) m at r
  have b : Represents (fun i => ((I i).natAbs : ℝ)) |m| := r.abs.congr (holds_of_all fun i => by simp)
  refine ⟨_, b, fun k => ?_⟩
  have v : (k : 𝓡) < |m| := lt_of_not_ge fun e => h (cInt_standard ⟨I, r⟩ e)
  filter_upwards [(Represents.natCast k).lt b v] with i w
  exact_mod_cast w

end

lemma Tab.vanish {W : RepresentativeSequence ℝ} {u} (a : Tab W u)
    (h : ∀ l : ℕ, Ev i, ‖W i‖ * (bills i).G ^ l ≤ (bills i).a 930) (r : ready) :
    u ≤ 0 := by
  by_contra! hu
  have g : 1 < fee 900 := Real.one_lt_exp_iff.mpr (param.B_pos _)
  obtain ⟨l, v⟩ := ((tendsto_pow_atTop_atTop_of_one_lt g).eventually
    (eventually_gt_atTop (fee 930 / u))).exists
  refine ((div_lt_iff₀' hu).mp v).not_ge ((a.mul ((Tab.a 900).pow l)).le (Tab.a 930) ?_)
  filter_upwards [r, h l] with i _ w
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (by spend []) _)]
  exact w

/-- Low ticket (packets can then have many probe frequencies, but
sufficiently expensive at each nonstandard high frequency). -/
abbrev Low (d : RepresentativeSequence Draft) := Ev i, (d i).q.n = 0

variable {U : RepresentativeSequence Cargo.Field}

lemma ImageAt.line (j : ImageAt s c d T t k U)
    (rx : VRep X x) (hx : x ∈ s.g.W) {θ} (b : Represents B (θ - s.g.phase x))
    {L : RepresentativeSequence ℝ} {l : 𝓡} (z : Represents L l) :
    VRep (fun i => U i (T i) (probeShift (L i) (X i, B i))) (Deck.cycle k (t, x, θ) l) := by
  have v := j.2 rx hx (b.add (unit_shift z probe))
  rw [cutAt, address, ← add_assoc, add_sub_cancel] at v
  exact v

/-- In low mode, real part of any nonstandard probe Fourier
coefficient vanishes. -/
lemma ImageAt.real_part (j : ImageAt s c d T t k U)
    (g : Carrier s c f d p ε) (low : Low d) (hx : x ∈ s.g.W) (θ l)
    (n : Represents (fun i => (N i : ℝ)) |m|) (h : ∀ k, Ev i, k < N i) :
    cre (pcf 1 (fun ξ => (Deck.cycle k (t, x, θ) ξ l : 𝓒)) m) = 0 := by
  obtain ⟨X, rx⟩ := VRep.exists_rep x
  let b := represents_reprSeq (θ - s.g.phase x)
  let L : R3 →L[ℝ] ℝ := EuclideanSpace.proj l
  have r := represents_coeff (fun i z => L (U i (T i) z))
    (fun i => (X i, reprSeq (θ - s.g.phase x) i))
    (fun ξ => Deck.cycle k (t, x, θ) ξ l)
    (fun _ _ _ z => j.line rx hx b z l)
    (j.1.mono fun _ a => L.continuous.comp (a.1.good.smooth _).continuous) n (h 0)
  refine (mul_eq_zero.mp (norm_le_zero_iff.mp (Tab.vanish ⟨_, r, rfl⟩ ?_
    (g.raw.mono fun _ a => a.ready)))).resolve_left (by norm_num)
  -- This representative (of twice the real part) gains arbitrarily
  -- many powers via the stretched exponential in frequency.
  intro k
  filter_upwards [j.1, g.raw, low, h ((3 * k) ^ 2)] with i u w n0 k0
  have := w.ready
  have high : (k : ℝ) ≤ 0.45 * √(N i : ℝ) := by
    have : 3 * (k : ℝ) ≤ √(N i : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast k0.le)
    linarith [show 0 ≤ (k : ℝ) by positivity]
  rw [mode_map L _ (u.1.good.smooth _).continuous]

  have lb := (Real.rpow_le_rpow_of_exponent_le (by spend []) high).trans
    (w.toll.lower (d i).q.tier (T i) (X i 2) (N i))
  rw [Real.rpow_natCast] at lb
  have w0 : 0 < (bills i).G ^ k := pow_pos (by spend []) _
  let B := reprSeq (θ - s.g.phase x) i
  refine ((le_div_iff₀ w0).mp ((PiLp.norm_apply_le (mode (N i) (U i (T i)) (X i, B)) l).trans ?_))
  refine ((u.1.priced (T i) (X i 2) (N i) B).norm_le (x := X i) ?_).trans (div_le_div_of_nonneg_left
    (by spend []) w0 (by simpa [Ticket.weight, n0]))
  show |X i 2 - X i 2| ≤ _
  rw [sub_self]; spend []

/-- Low-mode criterion. For both parts of the Fourier coefficient,
translate in angle and test the real part. -/
lemma Hologram.hem [Separated param] (j : Hologram s c f d k)
    (g : Carrier s c f d p ε) (low : Low d)
    (mj : ∃ b, Mild k (s.showtime.labels b)) :
    Hem s.showtime k := by
  refine ⟨j.shawl g mj, ?_⟩
  intro t ht x hx θ l
  obtain ⟨T, w⟩ := g.within ht
  obtain ⟨U, u⟩ := j w
  obtain ⟨_, m⟩ := mj
  have ni := (cycle_ni (z := (t, x, θ)) m.reg
    ⟨s.rough.span_subset_sea _ ht, hx, trivial⟩ univ).apply l
  let v := fun ξ => (Deck.cycle k (t, x, θ) ξ l : 𝓒)
  have per : Function.Periodic v 1 := fun ξ =>
    congrArg (fun y : AsymptoticVector3 => (y l : 𝓒))
      (cycle_periodic (fun _ => u.periodic hx _ _) θ ξ)
  refine ⟨ni.ofReal, per, ?_⟩
  intro m h n
  obtain ⟨N, r, lrg⟩ := unbounded h n
  refine kill_imag (fun e => n ⟨0, by simpa⟩) (m := m) ?_
  intro ξ
  rw [← pcf_translate ni.ofReal per h]
  convert u.real_part g low hx (θ + ping ξ) l r lrg using 2
  simp [Deck.cycle, ping, Pi.single_add, add_assoc]

abbrev buzz (d : RepresentativeSequence Draft) := fun i => (d i).q.n

/-- High-mode ticket; probe frequency m. -/
structure Ringing (d : RepresentativeSequence Draft) (m : 𝓡) : Prop where
  high : Ev i, 2 ≤ buzz d i
  freq : Represents (fun i => (buzz d i : ℝ)) m

omit [Params] in
lemma Ringing.below (n : Ringing d m) : 2 ≤ m :=
  (show Represents (fun _ => 2) (2 : 𝓡) from Represents.natCast 2).le n.freq
    (n.high.mono fun _ a => by exact_mod_cast a)

/-- Momentum actually at this frequency, by quarter-period test and packet purity. -/
lemma Player.tuned (g : Player s c f d p ε k) (n : Ringing d m)
    (ht : t ∈ s.rough.span) : Tuned s m k t := by
  obtain ⟨T, w⟩ := g.within ht
  obtain ⟨U, j⟩ := g.frame w
  intro x hx θ ξ
  obtain ⟨X, r⟩ := VRep.exists_rep x
  have v {L l} (z : Represents L (l : 𝓡)) := (j.image g).line r hx (θ := θ) (represents_reprSeq _) z
  have q : Represents (fun i => ChamberPackets.quarter (buzz d i)) (Modes.quarterWave m) :=
    ((show Represents (fun _ => 4) (4 : 𝓡) from Represents.natCast 4).mul
      n.freq).inv (by have := n.below; positivity)
  obtain ⟨a, b⟩ := represents_pair n.freq (represents_reprSeq ξ)

  refine (v (represents_reprSeq ξ)).eq
    ((((v Represents.zero).smul a).add ((v q).smul b)).congr ?_)
  filter_upwards [j.snapshot, n.high] with i h hi
  have b := (mode_self_iff _ (h.1.good.smooth (T i)).continuous
    (h.1.cyclic _)).mp (h.1.pure (show buzz d i ≠ 0 from by omega) _)
  symm
  rw [b]
  simp

end PressureFeedback.ChamberPackets.Hold

end

end OAI.MathematicalPhysics.NavierStokes
