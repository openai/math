module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Contract
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Reserve
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Batch.Through
import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Batch.Calls
import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Batch.Terminals
import OAI.MathematicalPhysics.NewtonianGravity.NC.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.Three.SlotOps

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

open Two Final Filter Metric Set NC
open scoped Topology

/-! ## Reservation -/

section

private def ringSlot (d n : ℕ) : Set (Rn d) :=
  (fun x => ‖x‖) ⁻¹' Ioo n (n + 1 : ℝ)

private lemma open_ringSlot (d n : ℕ) : IsOpen (ringSlot d n) :=
  isOpen_Ioo.preimage continuous_norm

private lemma has_ringSlot (d n : ℕ) (hd : 0 < d) : (ringSlot d n).Nonempty := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨r, hl, hr⟩ := exists_between (lt_add_one (n : ℝ))
  obtain ⟨x, hx⟩ : (sphere (0 : Rn d) r).Nonempty :=
    NormedSpace.sphere_nonempty.mpr ((Nat.cast_nonneg n).trans hl.le)
  rw [mem_sphere, dist_zero_right] at hx
  subst r
  exact ⟨x, hl, hr⟩

private abbrev Mark (d : ℕ) := Job d × Detect.Node d × Bool

private lemma reserve {d : ℕ} (hd : 0 < d) (bands : ℕ) (hr : Detect.Reservation) :
    ∃ A : CB.Alphabet d, A.bands = bands ∧ ∃ s : Plan A, s.Valid := by
  let e := Fintype.equivFin (Mark d)
  let A : CB.Alphabet d :=
    ⟨bands, _, fun l => (e.symm l).2.2,
      fun l => bif (e.symm l).2.2 then (e.symm l).1.axis else none⟩
  let p (j) (n) : Ports A := fun f => e (j, n, f)
  let region j n := ringSlot d (p j n true) ×ˢ ringSlot d (p j n false)
  have hreg j n : (interior (region j n)).Nonempty := by
    unfold region
    rw [((open_ringSlot ..).prod (open_ringSlot ..)).interior_eq]
    exact (has_ringSlot _ _ hd).prod (has_ringSlot _ _ hd)
  choose u spans slot dyad using fun j => hr (region j) (hreg j)
  let c : A.Label → Rn d := fun l =>
    pick (e.symm l).2.2 (u (e.symm l).1 (e.symm l).2.1)
  have at_port j n f : c (p j n f) = pick f (u j n) := by
    unfold c p
    rw [e.symm_apply_apply]
  have assigned (l : A.Label) : c l ∈ ringSlot d l ∧ ∀ i, IsDyad (c l i) := by
    obtain ⟨⟨j, n, f⟩, rfl⟩ := e.surjective l
    change c (p j n f) ∈ _ ∧ _
    rw [at_port]
    cases f
    · exact ⟨(slot j n).2, fun i => (dyad j n i).2⟩
    · exact ⟨(slot j n).1, fun i => (dyad j n i).1⟩
  have hc (l : A.Label) : (l.val : ℝ) < ‖c l‖ ∧ ‖c l‖ < (l.val : ℝ) + 1 := (assigned l).1
  have split (l) : ⌊‖c l‖⌋₊ = l.val := Nat.floor_eq_on_Ico _ _ ⟨(hc l).1.le, (hc l).2⟩
  refine ⟨A, rfl, ⟨⟨A.count + 1, c⟩, p⟩, ?_⟩
  constructor
  · refine ⟨add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one, ?_, ?_,
      fun l => (assigned l).2, ?_⟩
    · intro l
      exact (hc l).2.trans (add_lt_add_left (Nat.cast_lt.mpr l.isLt) _)
    · exact fun l => norm_pos_iff.mp ((Nat.cast_nonneg _).trans_lt (hc l).1)
    · intro l m _ heq
      change c l = c m at heq
      apply Fin.ext
      rw [← split, ← split, heq]
  · intro j n
    constructor <;> intro f <;>
      simp only [A, p, e.symm_apply_apply]
  · intro j
    have ht : (fun n => spots c (p j n)) = u j := by
      funext n
      unfold spots
      rw [at_port, at_port]
      rfl
    exact ht.symm ▸ spans j

end

private lemma budget (C H : ℕ) : ∀ᶠ k in hierarchy, Budget k C H := by
  have h : ∀ᶠ k in hierarchy, k.b * C < route k ∧ k.b * H < route k ∧
      route k < shortRead k ∧ shortRead k < compact k ∧ longRead k < para k ∧
      k.b * 6 < compact k ∧ compact k < 0.00001 * k.A := by knobs
  exact h.mono fun _ ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩

/-! ## Putting the calls together -/

namespace Batch

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {b : Batch D E}

private lemma slots {l : Lab E} (ht : ∀ t, b.Brief (l.through t))
    (hs : ∀ c ≠ long, b.Brief (l.raw c).link)
    {s} (hl : SlotSpec b.k (para b.k) b.S.idx b.W b.W ((l.raw long).link.move true) s)
    (ha : Slot.Amplified b.k b.M l.longDom s) :
    ∃ r : Bool → Tag E → ℕ → Realization D,
      (∀ f t, SlotSpec b.k (cost b.k t) b.S.idx b.W b.W (l.move f t) (r f t)) ∧
      Slot.Amplified b.k b.M l.longDom (r true (special E)) := by
  have ex (f : Bool) (t : Tag E) :
      ∃ r, SlotSpec b.k (cost b.k t) b.S.idx b.W b.W (l.move f t) r ∧
        (t = special E → Slot.Amplified b.k b.M l.longDom r) := by
    by_cases h : t = special E
    · subst t
      refine ⟨s, ?_, fun _ => ha⟩
      rw [show cost b.k (special E) = para b.k by simp [special, cost, loss]]
      cases f
      · apply hl.empty
        intro n
        change l.domain false n (special E) = _
        simp [domain]
      · exact hl
    have hbrief : cost b.k t = compact b.k ∧ b.Brief (l.link t) := by
      cases t with
      | inl x => exact ⟨rfl, ht x⟩
      | inr c =>
        have hc : c ≠ long := by rintro rfl; exact h rfl
        exact ⟨ite_eq_right hc, hs c hc⟩
    have hm : l.move f t = (l.link t).move f := by
      funext n
      simp only [move, track, domain_eq _ _ _ h, Link.move]
    obtain ⟨r, hr⟩ := hbrief.2 f
    rw [hm, hbrief.1]
    exact ⟨r, hr, fun e => (h e).elim⟩
  choose r hr ha' using ex
  exact ⟨r, hr, ha' _ _ rfl⟩

private def mux {X : Type} (t : Fin 3 → X) (u v : X) (c : Call) : X :=
  if h : c.val < 3 then t ⟨_, h⟩ else if c = slider then u else v

private lemma mux_probe {X : Type} (t : Fin 3 → X) (u v : X) (i : Fin 3) :
    mux t u v (probe i) = t i :=
  dite_eq_left (show (probe i).val < 3 from i.isLt)

private lemma short_all (t : Fin 3 → Ticket A) (u v : Ticket A) {a : Fin D.d}
    (ht : ∀ i, b.Short none (t i)) (hu : b.Short (some a) u) :
    ∀ c ≠ long, b.Short (if c = slider then some a else none) (mux t u v c) := by
  intro c h
  fin_cases c
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact hu
  · exact (h rfl).elim

private lemma assemble (hb : b.Valid) (hth : b.Throughs) (ht : b.Sensors)
    (hl : b.Long) (he : b.Terminals) {K ε} (hrich : Match.Rich b.P K ε) :
    ∃ l : Lab E, ∃ p r, Works b.S b.k b.M K l p (b.site r) := by
  obtain ⟨⟨t, ht, axes, sense⟩, a, u, hu, yaw⟩ := ht
  obtain ⟨v, hv, hv', s, hs, hs'⟩ := hl
  let T := mux t u v
  have short : ∀ c ≠ long, b.Short (if c = slider then some a else none) (T c) :=
    short_all t u v ht hu
  have ports c : Correct (if c = slider then some a else none) (T c).ports := by
    by_cases h : c = long
    · subst c; exact hv
    exact (short c h).ports
  have ok c : b.Permitted (loss b.k c) (T c) := by
    by_cases h : c = long
    · subst c; exact hv'
    rw [loss, ite_eq_right h]
    exact (short c h).ok

  obtain ⟨th, hth⟩ := hth T a
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, ht', ⟨amp, dur⟩, ok⟩ :=
    (pos.and (hth.and (hs'.and (eventually_all.mpr ok)))).exists
  let l := b.lab T a th r

  have slots_short (c) (hc : c ≠ long) : b.Brief (l.raw c).link := (short c hc).slots
  obtain ⟨R, hR, ampR⟩ := slots (l := l) ht'.slots slots_short hs amp
  obtain ⟨rad, site, wing⟩ := he
  refine ⟨l, ⟨fun n => (b.W n).emb, fun n => (b.W n).dom, R⟩, rad,
    ⟨?lab, hb.mass, fun n => hb.crossing.anchor _ (b.anchor n), hR, ampR⟩,
    ⟨site, rfl, rfl, rfl, ?leg, wing⟩,
    ⟨_, _, _, by decide, (by decide : 4 ≤ 10).trans hb.panel, hb.plant⟩,
    hb.fast, _, hrich⟩
  case leg =>
    intro f z
    change (b.res.leg (b.term f)).word.act z =
      (z.1 + (E.score.origin (b.term f) - b.plan.grid.center (b.term f)), z.2)
    rw [hb.res.leg_act]
    exact Prod.ext rfl (add_zero _)
  have term : Correct none b.term := hb.plan.ok (.inl 4) 0
  refine ⟨(hb.plant.params _ (interior_subset hb.plant.center)).1, hb.spin, hr,
    fun c => (ports c).out, ?_, term.out, ?_, fun f => hb.plan.grid.dyadic (b.term f),
    ⟨?_, ht'.scale, ht'.bias, ht'.predict, fun c => (ok c).1⟩, ?_⟩
  · intro c f
    change A.slide ((T c).ports f) = if c = slider ∧ f = true then some a else none
    rw [(ports c).slide]
    cases f <;> simp
  · intro f
    exact (term.slide f).trans (by cases f <;> rfl)
  · intro ι C
    exact (hb.depth.predict (C := C) (n := C.n) (by nc) (by nc)).2.2
  · obtain ⟨C, hC, bounds⟩ := ht'.bounds
    refine ⟨C, axes, hC, ?_⟩
    filter_upwards [bounds, eventually_all.mpr (fun c => (ok c).2), sense, yaw, dur]
      with n hn all hs hy hd
    refine ⟨hn.1, hn.2, all, ?_, hy, hd⟩
    intro z
    change (∀ i, z i ∈ b.test (T (probe i)) n) → ∀ p,
      ‖p‖ ≤ size n (compact b.k) * ‖fun i => measure (T (probe i)) (axes i) n (z i) p‖
    simp only [T, mux_probe]
    exact hs z

end Batch

/-! ## Selecting the installation -/

private lemma high_power (k : Knobs) :
    ∃ N : ℕ, 10 ≤ N ∧ k.thru < k.b * N := by
  obtain ⟨N, h⟩ := exists_nat_gt (max 10 (k.thru / k.b))
  have h10 : (10 : ℝ) ≤ N := (le_max_left _ _).trans h.le
  exact ⟨N, by exact_mod_cast h10, (div_lt_iff₀' (k.lo_pos _)).mp
    ((le_max_right _ _).trans_lt h)⟩

private theorem exists_depth {d : ℕ} (P : Plant d) (h : 0 < P.radix) (k : Knobs) :
    ∃ i, DepthLaw P k i := by
  let r := k.b / P.radix
  have hm : (0 : ℝ) < P.radix := by exact_mod_cast h
  have hr : 0 < r := div_pos (k.lo_pos _) hm
  have hr1 : r ≤ 1 := div_le_one_of_le₀ ((k.lo_le_one _).trans (by exact_mod_cast h)) hm.le
  let i (n : ℕ) := ⌊r * n⌋₊
  have hil (n) : (i n : ℝ) ≤ r * n := Nat.floor_le (mul_nonneg hr.le (Nat.cast_nonneg n))
  have conv := tendsto_natCast_atTop_atTop.const_mul_atTop hr
  refine ⟨i, fun _ => rfl, tendsto_nat_floor_atTop.comp conv, ?_, ?_⟩
  · intro n
    have hmul : (r * n) * P.radix = k.b * n := by
      rw [mul_right_comm, div_mul_cancel₀ _ hm.ne']
    rw [size, ← Real.rpow_natCast_mul zero_le_two, Stage.τ, Stage.M, ← Real.rpow_natCast,
      ← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_add zero_lt_two]
    constructor
    · apply Real.rpow_le_rpow_of_exponent_le one_le_two
      rw [mul_neg, mul_comm _ k.b, ← hmul, mul_comm (r * _)]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hil _) hm.le)
    · apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have hi : r * n ≤ (i n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      linarith only [hmul, mul_le_mul_of_nonneg_right hi hm.le]

  · intro α C n hn pn
    have rb : RunsQ .nc C (fun _ => k.b) := RunsQ.ratCast (k.loq 41000)
    have ii : Runs .nc C (i ∘ n) := by
      unfold i r Function.comp
      nc
    have pp : C.Poly (i ∘ n) := by
      apply pn.mono
      apply Eventually.of_forall
      intro a
      exact_mod_cast (hil (n a)).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hr1)
    refine ⟨ii, pp, RunsQ.runsR ?_⟩
    change RunsQ .nc C (fun a => (((2 : ℝ) ^ P.radix) ^ ((i ∘ n) a))⁻¹)
    nc

public theorem contract (main : Two.Final.Main) (compile : BandGrid.Reserve)
    (cross : CrossingAPI) (slots : Compact.Slots) (long : Parabolic.Spec) :
    Contract := by
  obtain ⟨C, -, radix, grow, install⟩ := main.installNested
  refine ⟨radix, grow, ?_⟩
  obtain ⟨H, -, wings⟩ := main.wings C
  intro D bands
  have hd : 0 < D.d := D.hd.elim (fun h => by rw [h]; decide) (fun h => by rw [h]; decide)
  obtain ⟨A, hA, plan, hplan⟩ := reserve hd bands main.reservation
  refine ⟨A, hA, ?_⟩
  intro E hE
  obtain ⟨r, hr⟩ := compile _ _ hplan.grid hE.score
  filter_upwards [budget C H, slots D, long _ D.hd] with k cost slot par
  obtain ⟨N, hN, high⟩ := high_power k
  filter_upwards [install D.hd le_rfl hN r.req hr.req 0] with j get
  intro S M K hK hK' ε hε
  obtain ⟨P, req, eq, -, err, mass, lt, spin, nested, valid, fast, ⟨η, rich⟩, sense⟩ :=
    get _ S.pos.mu S.w.total_mu S.ordered K hK hK' hε
  have mass_eq : P.p.2 = S.w.1 :=
    Prod.ext (congrArg (fun m : Mass (Fin 3) => m 0) mass) (congrArg (fun m => m 1) mass)
  have fly := wings D.hd (by decide : 2 ≤ 12) ((by decide : 4 ≤ 10).trans hN) valid fast
  obtain ⟨i, depth⟩ := exists_depth P valid.radix k

  let b : Batch D E := ⟨plan, r, k, C, H, N, S, M, P, i⟩
  have hb : b.Valid :=
    ⟨hplan, hr, cost, hN, high, req, mass_eq, spin, valid, fast, sense, fly,
      depth, main.roots, slot, cross,
      par M P (by decide : 1 ≤ 12) valid.center valid.radix
        (mass.symm ▸ S.ordered) rich fly.toEstimates depth⟩
  obtain ⟨l, p, rad, works⟩ :=
    Batch.assemble hb hb.throughs hb.sensors hb.parabolic hb.terminals rich
  exact ⟨l, p, b.site rad, works, eq, lt, err, nested,
    ⟨N, C, hN, high, valid, sense⟩, depth⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
