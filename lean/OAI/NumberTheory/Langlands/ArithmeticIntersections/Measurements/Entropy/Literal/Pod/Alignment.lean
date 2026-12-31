module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Pass

/-! Pod alignment. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology Thin Desk Strip
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens]

/-! Board formulas for tuple motions (wings). -/

section
variable [VerticalSystem] {V : Venue}

namespace Pod
variable {I : Type} [Finite I] {u : I → Bundle V} {s : Step u}
  {A : Frame} {J : Type} {K : J → Type}
  (P : Pod s A K)

def ballast := s.file.q.send P.f id 0

def manifest : Quiver V A.C s.L := P.ballast + P.extra

def runners (v : Sigma K) := P.carried v.1 v.2

def wind (d : J → ℝ) (j) := d j * (P.pole j).sign

def sail (x : Vars A) (d : J → ℝ) : Pad V s.L :=
  (troupe P.rear).board x ⊔ choir P.wing x (P.wind d)

def reach (x : Vars A) (d : J → ℝ) (j) :=
  P.top j x + P.wind d j

lemma choir_wing (x : Vars A) (d) :
    choir P.wing x (P.wind d) = ⨆ j, axis (P.tupleCode j) (P.reach x d j) := by
  simp [choir, pitch, wing, reach]

variable [Finite J]

lemma rear_board (x : Vars A) :
    (troupe P.rear).board x = ⨆ j, axis (P.tupleCode j) (P.mid j x) := by
  simp [board_troupe, rear]

lemma split_extra : P.extra = troupe P.wing + troupe P.rear := by
  cases nonempty_fintype J
  simp only [extra, troupe, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

lemma sail_zero (x) : P.sail x 0 = P.extra.board x := by
  rw [sail, P.choir_wing, P.split_extra, Quiver.board_add, sup_comm]
  simp [reach, wind, board_troupe, wing]

omit [Finite J] in
lemma ballast_board (x) : P.ballast.board x = s.file.q.board (x ∘ P.f) := by
  simp [ballast, Quiver.board_send, pad_pull_id]

lemma manifest_board (x) :
    P.manifest.board x = s.file.q.board (x ∘ P.f) ⊔ P.sail x 0 := by
  rw [manifest, Quiver.board_add, P.ballast_board, P.sail_zero]

lemma wing_seats : Seats P.manifest P.wing := by
  refine ⟨?_, fun _ ↦ ⟨rfl, rfl⟩⟩
  rw [manifest, P.split_extra]
  exact le_self_add.trans le_add_self

lemma play_sail (x d) :
    play P.manifest P.wing off x (P.wind d) = s.file.q.board (x ∘ P.f) ⊔ P.sail x d := by
  rw [play, manifest, P.split_extra, add_left_comm, add_tsub_cancel_left,
    Quiver.board_add, P.ballast_board, sup_assoc, sail]
  simp [off, part_no, choir]

lemma wing_move (x j d) :
    P.manifest.moved (P.wing j) x (d * (P.pole j).sign) =
      s.file.q.board (x ∘ P.f) ⊔ P.sail x (Pi.single j d) := by
  rw [← play_sail, show P.wind (Pi.single j d) = Pi.single j (d * (P.pole j).sign) from ?_,
    P.wing_seats.single, off, solo_no]
  funext k
  by_cases e : k = j <;> simp [wind, e]

omit [Finite J] in
lemma rewire_slot {r} (h : Slot s.file.q r) :
    Slot P.manifest (r.send P.f id 0) :=
  ⟨⟨by simp [h.axial], by simp [h.free]⟩,
    Multiset.mem_add.mpr (.inl (Quiver.mem_send _ _ _ _ h.mem))⟩

lemma rewire_move {r} (h : Slot s.file.q r) (x z) :
    P.manifest.moved (r.send P.f id 0) x z =
      s.file.q.moved r (x ∘ P.f) z ⊔ P.sail x 0 := by
  rw [manifest, ballast, ← solo_no, solo_add (Quiver.mem_send _ _ _ _ h.mem),
    solo_no, Quiver.moved_send h.mem, P.sail_zero, sup_comm]
  simp [pad_pull_id]

variable [∀ j, Finite (K j)]

lemma troupe_runners : troupe P.runners = P.group := by
  cases nonempty_fintype J
  let := fun j ↦ Fintype.ofFinite (K j)
  simp [troupe, group, finsum_eq_sum_of_fintype, Fintype.sum_sigma, runners]

lemma seats (h : P.Valid) : Seats s.file.q P.runners := by
  refine ⟨?_, fun v ↦ (s.pass_slot (h.response v.1 v.2).slot).toThinRod⟩
  rw [P.troupe_runners]
  exact h.disjoint

end Pod
end

/-! At pod positions, the wing experiment is a play of copies. -/

section
variable [VerticalSystem] {V : Venue}

namespace Pod
variable {I : Type} [Finite I] {u : I → Bundle V} {s : Step u}
  {A : Frame} {J : Type} {K : J → Type}
  (P : Pod s A K)

def route (x : Vars A) (d : J → ℝ) (v : Sigma K) : ℝ :=
  (P.reach x d v.1 - P.y v.1 v.2 x) * (P.pole v.1).sign

lemma route_formula (ρ d σ v) :
    P.route (project ρ σ) d v = P.delta v.1 v.2 ρ σ + d v.1 := by
  rw [route, reach, wind, add_sub_right_comm, add_mul, mul_assoc (d _), Pole.sign_mul_sign, mul_one]
  rfl

def cut (ρ : A.C → ℕ) := seam ((ρ ∘ P.f) ∘ Sum.inl)

lemma route_stitch (h : P.Valid) {ρ} (hr : A.Realizes ρ) (σ τ d) :
    P.route (project ρ (stitch (P.cut ρ) σ τ)) d =
      P.route (project ρ τ) d := by
  funext v
  rw [P.route_formula, P.route_formula]
  congr 1
  apply h.fresh _ _ hr
  intro n hn
  exact ite_eq_right (not_lt_of_ge (seam_le _ (by rintro ⟨i, c⟩; exact hn i c)))

structure Positions (x : Vars A) (d : J → ℝ) : Prop where
  behind (j k) : 0 ≤ (P.mid j x - P.y j k x) * (P.pole j).sign
  ahead (j) : 0 ≤ (P.reach x d j - P.mid j x) * (P.pole j).sign

lemma positions_nonneg {x d} (p : P.Positions x d) : 0 ≤ P.route x d := by
  intro v
  rw [Pi.zero_apply, route]
  linarith [p.behind v.1 v.2, p.ahead v.1]

lemma positions [Finite J] [∀ j, Finite (K j)] (h : P.Valid) {ρ}
    (hr : A.Realizes ρ) (d) :
    ∀ᶠ σ in through, P.Positions (project ρ σ) d := by
  have a := eventually_all.mpr (fun j ↦ eventually_all.mpr fun k ↦ h.front j k hr)
  have b := eventually_all.mpr (fun j ↦ (h.far j hr).eventually (eventually_ge_atTop (-(d j))))
  filter_upwards [a, b] with σ u w
  refine ⟨u, fun j ↦ ?_⟩
  rw [reach, wind, add_sub_right_comm, add_mul, mul_assoc (d _), Pole.sign_mul_sign, mul_one]
  exact neg_le_iff_add_nonneg.mp (w j)

/-- Displacement in the original (unsigned) coordinate. -/
def travels (d : Sigma K → ℝ) (v : Sigma K) :=
  d v * (P.pole v.1).sign

lemma pitch_travels (x d v) :
    pitch (P.runners v) (x ∘ P.f) (P.travels (P.route x d) v) =
      axis (P.runners v).code (P.reach x d v.1) := by
  rw [travels, route, mul_assoc, Pole.sign_mul_sign, mul_one, pitch]
  change axis _ (P.y v.1 v.2 x + _) = _
  rw [add_sub_cancel]

variable [∀ j, Finite (K j)]

lemma choir_travels (x d) :
    choir P.runners (x ∘ P.f) (P.travels (P.route x d)) = choir P.wing x (P.wind d) := by
  rw [choir, P.choir_wing]
  simp only [P.pitch_travels, tupleCode, axis_iSup, iSup_sigma]
  rfl

variable [Finite J] {B : Vars s.frame → Pad V s.L}

lemma audience_sail (a : Audience s.file.q P.runners B) {x d} (p : P.Positions x d) :
    B (x ∘ P.f) ⊔ P.sail x d =
      B (x ∘ P.f) ⊔ choir P.runners (x ∘ P.f) (P.travels (P.route x d)) := by
  rw [sail, ← P.choir_travels, sup_left_comm]
  apply sup_eq_right.mpr
  rw [P.rear_board]
  simp only [tupleCode, axis_iSup]
  refine iSup_le fun j ↦ iSup_le fun k ↦ ?_
  apply Strip.between _ (p.behind j k) (p.ahead j)
  · apply le_sup_of_le_left
    have m := a.home (x ∘ P.f) ⟨j, k⟩
    rw [pitch, add_zero] at m
    exact m
  · apply le_sup_of_le_right
    change axis (P.runners ⟨j, k⟩).code _ ≤ _
    rw [← P.pitch_travels]
    exact le_iSup (fun v ↦ pitch (P.runners v) (x ∘ P.f) (P.travels (P.route x d) v)) ⟨j, k⟩

end Pod
end

/-! Telescoping pod prices through the input scales. -/

section
variable [VerticalSystem] {V : Venue}

namespace Pod
variable {I : Type} [Finite I] {u : I → Bundle V} {s : Step u}
  {A : Frame} {J : Type} {K : J → Type}
  (P : Pod s A K)

def bill (D : Sigma K → ℝ) := ∑ᶠ v, D v * P.e v.1 v.2

def toll (ρ σ) := P.bill (fun v ↦ P.delta v.1 v.2 ρ σ)

def charge (d : J → ℝ) := ∑ᶠ j, d j * ∑ᶠ k, P.e j k

variable [Finite J]

omit [Finite J] in
lemma charge_zero : P.charge 0 = 0 := by simp [charge]

lemma charge_single (j d) :
    P.charge (Pi.single j d) = d * ∑ᶠ k, P.e j k := by
  cases nonempty_fintype J
  simp [charge, finsum_eq_sum_of_fintype, Pi.single_apply]

variable [∀ j, Finite (K j)]

lemma bill_split (ρ σ d) :
    P.bill (P.route (project ρ σ) d) = P.toll ρ σ + P.charge d := by
  cases nonempty_fintype J
  let := fun j ↦ Fintype.ofFinite (K j)
  simp [toll, bill, charge, P.route_formula, add_mul, finsum_eq_sum_of_fintype,
    Fintype.sum_sigma, Finset.sum_add_distrib, Finset.mul_sum]

/-- Price after adding runner copies, less motion bill and original. -/
def net (θ : Temp) (B : Vars s.frame → Pad V s.L)
    (x : Vars s.frame) (D : Sigma K → ℝ) :=
  temp θ (B x ⊔ choir P.runners x (P.travels D)) -
    temp θ (B x) - P.bill D

variable [Kit V] (sm : ∀ i, (u i).file.Smooth) (h : P.Valid)
    {ρ} (hr : A.Realizes ρ)
include sm h hr
variable {B : Vars s.frame → Pad V s.L} (b : Audience s.file.q P.runners B)
include b

lemma net_fringe (θ) (x : Vars s.frame) {D : Sigma K → ℝ} (nn : 0 ≤ D) :
    Tendsto (fun y ↦ P.net θ B (s.seed y + x) D) (s.fringe (ρ ∘ P.f)) (𝓝 0) := by
  have r := h.realizes hr
  obtain ⟨m, a⟩ := s.fringe_flat sm r
  have t := b.copies (s.sep_smooth sm) a (z := P.travels D)
    (p := fun v ↦ D v * P.e v.1 v.2) ?_ θ x
  · simpa [net, bill] using t.sub_const (P.bill D)
  · rintro ⟨j, k⟩
    exact s.pass_note sm (h.response j k).slot (h.free j k) _
      ((h.response j k).copy (h.back j k) (s.realizes_slot r _) _ (nn _))

lemma net_limit (θ d) :
    Tendsto (fun σ ↦ P.net θ B (project (ρ ∘ P.f) σ) (P.route (project ρ σ) d))
      through (𝓝 0) := by
  intro H hH
  change ∀ᶠ σ in through, P.net θ B _ _ ∈ H
  rw [eventually_stitch (P.cut ρ)]
  filter_upwards [P.positions h hr d] with τ p
  simp only [P.route_stitch h hr]
  simp only [cut, s.seed_cut (h.realizes hr)]
  exact P.net_fringe sm h hr b θ (s.sprout (project _ τ)) (P.positions_nonneg p) hH

/-- Price asymptotics, including compensation for diverging copy
displacements and bounded wing tests. -/
theorem gain (θ d) :
    Tendsto (fun σ ↦
      temp θ (B (project ρ σ ∘ P.f) ⊔ P.sail (project ρ σ) d) -
        temp θ (B (project ρ σ ∘ P.f)) - P.toll ρ σ)
      through (𝓝 (P.charge d)) := by
  have t := (P.net_limit sm h hr b θ d).add_const (P.charge d)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [P.positions h hr d] with σ p
  rw [P.audience_sail b p, net, P.bill_split, ← sub_sub, sub_add_cancel]
  rfl

end Pod
end

/-! Alignment: deficits and solo responses. -/

variable [VerticalSystem] {V : Venue}

namespace Pod
variable {I : Type} [Finite I] {u : I → Bundle V} {s : Step u}
  {A : Frame} {J : Type} {K : J → Type}
  (P : Pod s A K)

variable [Finite J] [∀ j, Finite (K j)]
  [Kit V] (sm : ∀ i, (u i).file.Smooth) (h : P.Valid)
  {ρ} (hr : A.Realizes ρ)
include sm h hr

lemma aligned_price (θ : Temp) :
    Tendsto (fun σ ↦
      temp θ (P.manifest.board (project ρ σ)) -
        temp θ (s.file.q.board (project ρ σ ∘ P.f)) - P.toll ρ σ)
      through (𝓝 0) := by
  simp only [P.manifest_board]
  rw [← P.charge_zero]
  exact P.gain sm h hr (P.seats h).audience θ 0

lemma aligned_loss (p : Nat.Primes) :
    Tendsto (fun σ ↦ (P.manifest.board (project ρ σ)).loss p)
      through (𝓝 (s.file.deficit p)) := by
  have l : Tendsto (fun σ ↦ (s.file.q.board (project ρ σ ∘ P.f)).loss p)
      through (𝓝 (s.file.deficit p)) :=
    (s.smooth sm).loss p (h.realizes hr)
  have t := ((P.aligned_price sm h hr none).sub (P.aligned_price sm h hr (some p))).add l
  rw [sub_zero, zero_add] at t
  refine t.congr (fun _ ↦ ?_)
  simp only [temp, Pad.loss]
  abel

lemma aligned_wing (j d) :
    Tendsto (fun σ ↦
      (P.manifest.moved (P.wing j) (project ρ σ) (d * (P.pole j).sign)).rate -
        (P.manifest.board (project ρ σ)).rate)
      through (𝓝 (d * ∑ᶠ k, P.e j k)) := by
  have g := P.gain sm h hr (P.seats h).audience none (Pi.single j d)
  have t := g.sub (P.aligned_price sm h hr none)
  simpa only [sub_sub_sub_cancel_right, sub_zero, P.charge_single, temp, P.wing_move] using t

lemma aligned_other {r o e} (g : s.file.Response r o e)
    (sub : P.group + {r} ≤ s.file.q) (d) :
    Tendsto (fun σ ↦
      (P.manifest.moved (r.send P.f id 0) (project ρ σ) (d * o.sign)).rate -
        (P.manifest.board (project ρ σ)).rate)
      through (𝓝 (d * e)) := by
  rw [← P.troupe_runners] at sub
  have base : Tendsto (fun σ ↦
      (s.file.q.moved r (project ρ σ ∘ P.f) (d * o.sign)).rate -
        (s.file.q.board (project ρ σ ∘ P.f)).rate) through (𝓝 (d * e)) :=
    g.tends _ (h.realizes hr) d
  have b := (P.seats h).audience_move g.slot sub (d * o.sign)
  have t := ((P.gain sm h hr b none 0).sub (P.aligned_price sm h hr none)).add base
  rw [sub_zero, P.charge_zero, zero_add] at t
  refine t.congr (fun _ ↦ ?_)
  rw [P.rewire_move g.slot]
  simp only [temp]
  abel

end Pod

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
