module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Pod.Alignment

/-! Upper bounds on forward copy prices through alignment. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology Thin Desk Strip
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}

/-! Encode a call (add a single record at a displacement). -/

namespace Quiver

variable {C D L : Type}

lemma Separates.wire {q : Quiver V C L} (h : q.Separates) (f : C → D) :
    (q.send f id 0).Separates :=
  fun a b e ↦ h a b (fun _ m ↦ e _ (Quiver.mem_send _ _ _ _ m))

variable (q : Quiver V C L) (y : Dial C) (X : Code L)

def callBook : Quiver V (C ⊕ Unit) L :=
  q.send Sum.inl id 0 + {Rod.post (Dial.wire Sum.inl y + Dial.tick (.inr ())) X}

lemma Separates.callBook {q : Quiver V C L} (h : q.Separates) :
    (q.callBook y X).Separates := (h.wire _).mono le_self_add

variable [Finite L]

def call (z : ℝ) (x : C → ℝ) := q.board x ⊔ axis X (y x + z)

def fee (z x) := (q.call y X z x).rate - (q.board x).rate

lemma board_callBook (x z) :
    (q.callBook y X).board (pair x z) = q.call y X (z ()) x := by
  simp [callBook, board_send, pad_pull_id, call]
  rfl

variable [Nonempty L] [Kit V]

lemma Separates.nice_call {q : Quiver V C L} (h : q.Separates) (z x) :
    (q.call y X z x).Nice := by
  simpa [board_callBook] using Kit.nice (h.callBook y X) (pair x (fun _ ↦ z))

/-- Even at an arbitrary offset, calling costs no more in the limit
than at offset zero. -/
lemma upper_fee {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {F : Filter Y} [F.NeBot] {i : Y →ₗ[ℝ] (C → ℝ)} {m : Y →ₗ[ℝ] ℝ}
    (sep : q.Separates) (hold : q.Holds y X)
    (flat : Flat (q.sheet none ∘ i) m F)
    (z x) {e b}
    (up : ∀ᶠ u in F, q.fee y X z (i u) < e) (high : e < b) :
    ∀ᶠ u in F, q.fee y X z (i u + x) < b := by
  let sheet := (q.callBook y X).sheet none
  let j : Y →ₗ[ℝ] Notes C Unit := silent.comp i
  have zero (x) : q.call y X 0 x = q.board x := by
    rw [call, add_zero]
    exact sup_eq_left.mpr (hold.axis_le x)
  have f : Flat (sheet ∘ j) m F := by
    suffices sheet ∘ j = q.sheet none ∘ i from this.symm ▸ flat
    funext u
    change temp none ((q.callBook y X).board (pair (i u) 0)) = _
    rw [board_callBook, Pi.zero_apply, zero]
    rfl
  have c : Cold sheet := (sep.callBook y X).cold
  let sh := shave sheet j m
  have d : Cold sh := c.trim f.funded
  let v := fun _ : Unit => z
  have lim (x) : Tendsto (fun u ↦ q.fee y X z (i u + x)) F
      (𝓝 (sh (pair x v) - sh (pair x 0))) := by
    apply ((f.run_cold c (pair x v)).sub (f.run_cold c (pair x 0))).congr
    intro u
    simp [j, sheet, silent_add_pair, Quiver.sheet, temp, fee, board_callBook, zero, v]
  refine (lim x).eventually (gt_mem_nhds (a := b) ?_)
  have a := le_of_tendsto (lim 0) (b := e)
    (up.mono fun u hu ↦ by rw [add_zero]; exact hu.le)
  rw [show pair 0 0 = 0 from map_zero silent, d.zero, sub_zero] at a
  apply lt_of_le_of_lt _ (a.trans_lt high)
  simpa [pair_add] using sub_le_iff_le_add'.mpr (d.add (pair x 0) (pair 0 v))

end Quiver

variable {I : Type} [Finite I] {u : I → Bundle V}

namespace Step

variable (s : Step u) (i : I)

lemma gather_bump (x)
    (f g : ∀ j, Pad V (u j).file.L)
    (same : ∀ j, j ≠ i → f j = g j) (X y) (here : f i = g i ⊔ axis X y) :
    s.gather x f = s.gather x g ⊔ axis (X.pull (s.pr i)) (y + s.offset i x) := by
  simp only [gather, stacked]
  conv_lhs => rw [Strip.iSup_split _ i, here]
  conv_rhs => rw [Strip.iSup_split _ i, sup_assoc]
  congr 1
  · exact iSup_congr fun j ↦ by rw [same _ j.prop]
  · rw [Pad.vert_sup, vert_axis, Pad.pull_sup, axis, pull_record]
    rfl

variable [Kit V]

lemma fee_seed (sm : ∀ i, (u i).file.Smooth)
    (v : Rod V (u i).file.A.C (u i).file.L) (X z x) :
    s.file.q.fee (s.pass i v).y (X.pull (s.pr i)) z (s.seed x) =
      (u i).file.q.fee v.y X z (sap u i x) := by
  unfold Quiver.fee
  refine s.gather_change sm x i _ ?_ _ ?_
  · exact (sm i).sep.nice_call ..
  intro f here same
  rw [Quiver.call, s.board_seed, pass, Rod.y_send, LinearMap.add_apply,
    add_right_comm, Dial.wire_apply, seed_slot]
  exact (s.gather_bump _ _ _ _ same _ _ here).symm

end Step

/-! Runner quiver with a displacement parameter for each runner.
This is a convenient model matching eventually in the alignment:
the rears are irrelevant then, and we can independently adjust the
destinations for the marginal bound. -/

namespace Pod

variable {s : Step u} {A : Frame} {J : Type} {K : J → Type}
  (P : Pod s A K)

def goal (v : Sigma K) : Dial (s.frame.C ⊕ Sigma K) :=
  Dial.wire Sum.inl (P.runners v).y + Dial.tick (.inr v)

def arena : Quiver V (s.frame.C ⊕ Sigma K) s.L :=
  s.file.q.send Sum.inl id 0 +
    troupe (fun v ↦ Rod.post (P.goal v) (P.runners v).code)

lemma goal_pair (v x w) :
    P.goal v (pair x w) = (P.runners v).y x + w v := rfl

lemma arena_sep (sep : s.file.q.Separates) : P.arena.Separates :=
  (sep.wire _).mono le_self_add

variable [Finite J] [∀ j, Finite (K j)]

lemma arena_board (x w) :
    P.arena.board (pair x w) = s.file.q.board x ⊔ choir P.runners x w := by
  simp [arena, board_troupe, Quiver.board_send, pad_pull_id, choir, pitch]
  rfl

lemma arena_zero (h : P.Valid) (x) :
    P.arena.board (pair x 0) = s.file.q.board x := by
  rw [P.arena_board]
  exact (P.seats h).audience.zero x

lemma arena_holds (v) : P.arena.Holds (P.goal v) (P.runners v).code := by
  have m : Rod.post (P.goal v) (P.runners v).code ∈ P.arena :=
    Multiset.mem_add.mpr (.inr (Quiver.mem_finsum.mpr ⟨v, Multiset.mem_singleton_self _⟩))
  exact Quiver.holds_of_mem m rfl

variable (h : P.Valid) {ρ} (hr : A.Realizes ρ)

include h in
lemma manifest_fee (x : Vars A) (p : P.Positions x 0) (j k X z) :
    P.manifest.fee (P.top j) X z x =
      P.arena.fee (P.goal ⟨j, k⟩) X z
        (pair (x ∘ P.f) (P.travels (P.route x 0))) := by
  have eq : (P.runners ⟨j, k⟩).y (x ∘ P.f) +
      P.travels (P.route x 0) ⟨j, k⟩ = P.top j x := by
    rw [travels, route, mul_assoc, Pole.sign_mul_sign, mul_one]
    change P.y j k x + _ = _
    simp [reach, wind]
  unfold Quiver.fee Quiver.call
  rw [P.arena_board, P.manifest_board, P.audience_sail (P.seats h).audience p,
    goal_pair, eq]

variable [Kit V] (sm : ∀ i, (u i).file.Smooth)
include h hr sm

lemma arena_upper (j k) {X e} (hx : X ≤ (P.rod j k).code)
    (sen : (u (P.src j k)).file.Sends (P.rod j k).y X (P.pole j) e)
    {d} (hd : 0 ≤ d) {b} (high : d * e < b)
    (x w) :
    ∀ᶠ y in s.fringe (ρ ∘ P.f),
      P.arena.fee (P.goal ⟨j, k⟩) (X.pull (s.pr (P.src j k)))
        (d * (P.pole j).sign) (pair (s.seed y + x) w) < b := by
  obtain ⟨b', db, bb⟩ := exists_between high
  let i := P.src j k
  have r := h.realizes hr
  obtain ⟨m, g⟩ := s.fringe_flat sm r
  have f : Flat (P.arena.sheet none ∘ silent.comp s.seed) m (s.fringe (ρ ∘ P.f)) := by
    convert g using 1
    funext y
    change temp none (P.arena.board (pair (s.seed y) 0)) = _
    rw [P.arena_zero h]
    rfl

  simp only [← silent_add_pair]
  refine Quiver.upper_fee _ _ _ (P.arena_sep (s.sep_smooth sm))
    ((P.arena_holds ⟨j, k⟩).weaken ?_) f _ (pair x w) ?_ bb
  · exact fun {_ _} h ↦ @hx (s.pr i _) (s.pr i _) h
  · have t : ∀ᶠ y in s.fringe (ρ ∘ P.f),
        (u i).file.q.fee (P.rod j k).y X (d * (P.pole j).sign) (Step.sap u i y) < b' :=
      sen (s.realizes_slot r i) hd db
    filter_upwards [t] with y hy
    change P.arena.fee _ (X.pull (s.pr i)) _ (pair (s.seed y) 0) < _
    rw [Quiver.fee, Quiver.call, P.arena_zero h, goal_pair, Pi.zero_apply, add_zero]
    rw [← s.fee_seed i sm (P.rod j k)] at hy
    exact hy

omit hr

theorem aligned_sends (cap) (j k) {X e} (hx : X ≤ (P.rod j k).code)
    (sen : (u (P.src j k)).file.Sends (P.rod j k).y X (P.pole j) e) :
    (P.file cap).Sends (P.top j) (X.pull (s.pr (P.src j k))) (P.pole j) e := by
  intro (ρ : A.C → ℕ) hr d hd b high
  let f := P.arena.fee (P.goal ⟨j, k⟩) (X.pull (s.pr (P.src j k))) (d * (P.pole j).sign)
  have u : ∀ᶠ σ in through,
      f (pair (project (ρ ∘ P.f) σ) (P.travels (P.route (project ρ σ) 0))) < b := by
    rw [eventually_stitch (P.cut ρ)]
    refine Eventually.of_forall fun τ ↦ ?_
    simp only [P.route_stitch h hr]
    simp only [cut, s.seed_cut (h.realizes hr)]
    exact P.arena_upper h hr sm j k hx sen hd high (s.sprout (project ((ρ ∘ P.f) ∘ Sum.inr) τ))
      (P.travels (P.route (project ρ τ) 0))
  filter_upwards [u, P.positions h hr 0] with σ hσ p
  change P.manifest.fee (P.top j) _ _ (project ρ σ) < _
  erw [P.manifest_fee h _ p j k]
  exact hσ

theorem alignment (cap) : P.Settled cap where
  deficit p := (P.aligned_loss sm h A.realizes_pick p).limUnder_eq
  response j := by
    have slot := P.wing_seats.slot j
    exact ⟨slot.mem, slot.axial, slot.free, fun _ r d ↦ P.aligned_wing sm h r j d⟩
  sends j k := P.aligned_sends h sm cap j k
  retains g sub := by
    have slot := P.rewire_slot g.slot
    exact ⟨slot.mem, slot.axial, slot.free, fun _ r d ↦ P.aligned_other sm h r g sub d⟩

end Pod

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
