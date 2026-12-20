module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Potential

/-!
# Purity from winner stability

Second induction: all pairs of votes are orthogonal (have zero
error in rectangle rank). To handle a given vote X we can use X
itself as a marker, by linearizing the bonus. Its tint references
are formed from earlier votes by operations that preserve
orthogonality against initial segments of votes, so we can
bootstrap using stability of earlier votes, then of X itself.

Votes are dense, so this gives full rectangle rank purity in the
winning carpet. Also, by stability again, all step ballots now
dominate all winning scores.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {σ : Setup P}
variable (Q : Carpet S) {A B C : S.Obj}

lemma error_supermod (x y : Q.Cut A) (z : Q.Cut B) :
    Q.error x z + Q.error y z ≤ Q.error (x ⊓ y) z + Q.error (x ⊔ y) z := by
  unfold error box
  rw [sub_add_sub_comm, sub_add_sub_comm (len (_ ⊓ _)) (_ * _) (len (_ ⊓ _)),
    ← add_mul, ← add_mul, len_val x y, Q.right_inf, Q.right_sup]
  exact sub_le_sub (Tint.inf_pair ..) le_rfl

lemma error_left (A) (y : Q.Cut B) (z : Q.Cut C) :
    Q.error (Q.left A y) z = Q.rk A * Q.error y z := by
  have h := Q.box_assoc (⊤ : Q.Cut A) y z
  rw [Q.top_box, Q.top_box] at h
  rw [error, error, ← Q.len_map_transport (mul_assoc A B C), h, Q.len_left, Q.len_left]
  ring

lemma error_right (x : Q.Cut A) (B) (z : Q.Cut C) :
    Q.error (Q.right x B) z = Q.rk B * Q.error x z := by
  rw [← Q.error_iso (S.braid_iso A B), Q.braid_right, Q.error_left]

lemma continuous_error (A B) :
    Continuous (fun p : Q.Cut A × Q.Cut B => Q.error p.1 p.2) :=
  ((((Q.scales_right A B).lipschitz.continuous.comp continuous_fst).inf
    ((Q.scales_left A B).lipschitz.continuous.comp continuous_snd)).len).sub
    (continuous_fst.len.mul continuous_snd.len)

lemma Trial.error_comap (T : Trial σ) (f : S.Hom A B) (y) (z : T.Q.Cut C) :
    T.Q.error (T.Q.comap f y) z =
      T.Q.error (T.e.cut (P.map f ⊤) ⊓ y) z := by
  rw [T.Q.error_comm, T.Q.error_comm (_ ⊓ _)]
  have image : T.Q.map (S.whisker C f) (T.Q.right z A) =
      T.Q.box z (T.e.cut (P.map f ⊤)) := by
    rw [← T.map_box, T.e.top, T.Q.box_top]
  have h := T.Q.rank_nullity (S.whisker C f) (T.Q.right z A) (T.Q.left C y)
  rw [← T.Q.left_comap, image, T.Q.box_inf_left, T.orth, T.Q.len_right, ← box] at h
  have k := T.Q.rank_nullity f ⊤ y
  rw [top_inf_eq, ← T.e.top, ← T.e.map, T.e.top] at k
  unfold error
  linear_combination len z * k - h

namespace Ballot

variable {W : Ballot σ}

/-- Orthogonality through a ticket (inclusive). -/
def Silent (W : Ballot σ) (i : Ticket P) (x : W.Q.Cut A) : Prop :=
  ∀ j ≤ i, W.err j x = 0

lemma Silent.mono {i} {x : W.Q.Cut A} (hx : W.Silent i x) {j} (le : j ≤ i) :
    W.Silent j x :=
  fun k hk => hx k (hk.trans le)

lemma silent_cut (W : Ballot σ) (i) (x : P.Cut A) : W.Silent i (W.e.cut x) := by
  intro j _
  rw [err, W.Q.error_comm, W.Q.error_eq_zero]
  exact W.orth ..

namespace Winner

variable (hw : W.Winner)
include hw

lemma silent_inf_sup {i} {x y : W.Q.Cut A}
    (hx : W.Silent i x) (hy : W.Silent i y) :
    W.Silent i (x ⊓ y) ∧ W.Silent i (x ⊔ y) := by
  have both (j) (hj : j ≤ i) :
      W.err j (x ⊓ y) = 0 ∧ W.err j (x ⊔ y) = 0 := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have h₁ := (hw.stable j).sign (x ⊓ y) fun k hk => (ih k hk (hk.le.trans hj)).1
      have h₂ := (hw.stable j).sign (x ⊔ y) fun k hk => (ih k hk (hk.le.trans hj)).2
      have h₃ : W.err j x + W.err j y ≤ W.err j (x ⊓ y) + W.err j (x ⊔ y) :=
        W.Q.error_supermod ..
      constructor <;> linarith only [h₁, h₂, h₃, hx j hj, hy j hj]
  exact ⟨fun j hj => (both j hj).1, fun j hj => (both j hj).2⟩

lemma silent_comap {i} (f : S.Hom A B) {y} (hy : W.Silent i y) :
    W.Silent i (W.Q.comap f y) := by
  intro j hj
  rw [err, W.error_comap]
  exact (hw.silent_inf_sup (W.silent_cut _ _) hy).1 j hj

lemma silent_read (k i : Ticket P) (h : ∀ j < i, W.Silent k (W.vote j.req))
    (u : Ref P A) (hu : u.depth < i.depth) :
    W.Silent k (W.read u) := by
  cases u with
  | old x => exact W.silent_cut k x
  | gen r =>
    rw [Ref.depth] at hu
    exact h r.ticket (Ticket.lt_of_depth_lt hu)
  | cyl r B =>
    rw [Ref.depth] at hu
    intro j hj
    rw [err, read, W.Q.error_right]
    have he : W.err j (W.vote r) = 0 := h r.ticket (Ticket.lt_of_depth_lt hu) j hj
    unfold err at he
    rw [he, mul_zero]
  | pre f r =>
    rw [Ref.depth] at hu
    exact hw.silent_comap f (h r.ticket (Ticket.lt_of_depth_lt hu))

lemma vote_opt (r : Request P A) :
    (W.Q.dyed (W.tint r)).Opt (r.strike - 2 * r.beta * len (W.vote r)) (W.vote r) := by
  refine (W.Q.full_dyed _).opt_iff.mpr ⟨W.reg_vote _, fun x hx => ?_⟩
  have h := hw.toSharp.optimal r hx
  rw [objective_eq, objective_eq, Deg.score, Deg.score] at h
  rw [Deg.score, Deg.score]
  linarith only [h, mul_nonneg r.pos.le (sq_nonneg (len x - len (W.vote r)))]

lemma clean_vote (k i : Ticket P) (h : ∀ j < i, W.Silent k (W.vote j.req)) :
    W.err k (W.vote i.req) = 0 := by
  have hu : W.Silent k (W.tint i.req).u := hw.silent_read k i h _ i.req.u_lt
  have hv : W.Silent k (W.tint i.req).v := hw.silent_read k i h _ i.req.v_lt
  exact ((hw.stable k).protect (s := W.tint i.req)
    (fun j hj => ⟨hu j hj, hv j hj⟩)).1 ⟨_, _, hw.vote_opt i.req⟩

lemma clean (i : Ticket P) : W.Silent i (W.vote i.req) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have cross (j k : Ticket P) (hj : j < i) (hk : k < i) :
        W.err k (W.vote j.req) = 0 := by
      rcases le_total k j with h|h
      · exact ih j hj k h
      · exact (W.Q.error_comm ..).trans (ih k hk j h)
    have early (k) (hk : k < i) : W.err k (W.vote i.req) = 0 :=
      hw.clean_vote k i (fun j hj l hl => cross j l hj (hl.trans_lt hk))
    intro k hk
    rcases hk.lt_or_eq with h|rfl
    · exact early k h
    · apply hw.clean_vote
      intro j hj l hl
      rcases hl.lt_or_eq with h|e
      · exact cross j l hj h
      · subst l
        exact (W.Q.error_comm ..).trans (early j hj)

lemma err_vote (i j : Ticket P) : W.err i (W.vote j.req) = 0 := by
  rcases le_total i j with h|h
  · exact hw.clean j i h
  · exact (W.Q.error_comm ..).trans (hw.clean i j h)

lemma pure : W.Q.Pure where
  len_box {A B} x y := by
    apply (W.Q.error_eq_zero ..).mp
    refine ((hw.dense A).prodMap (hw.dense B)).induction_on
      (p := fun z => W.Q.error z.1 z.2 = 0) (x,y)
      (isClosed_eq (W.Q.continuous_error ..) continuous_const) ?_
    exact fun z => hw.err_vote z.2.ticket z.1.ticket

lemma err_zero (i : Ticket P) (x : W.Q.Cut A) : W.err i x = 0 :=
  (W.Q.error_eq_zero ..).mpr (hw.pure.len_box ..)

lemma step_score {s : Tint (W.Q.Cut A)} (m : W.Step s) (i) :
    W.score i ≤ (m.ballot hw).score i :=
  ((hw.stable i).protect (s := s) (fun _ _ => ⟨hw.err_zero .., hw.err_zero ..⟩)).2 m

/-- Dot transform estimate on small steps. -/
lemma step_uniform (t : Tint (W.Q.Cut B)) {K : Set ℝ} (hc : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ {s : Tint (W.Q.Cut A)} (m : W.Step s), m.mesh ≤ δ →
      ∀ u ∈ K,
        ((m.lens hw).Q.dyed (t.map (m.lens hw).dot)).H u ≤
          (W.Q.dyed t).H u + ε := by
  obtain ⟨δ, hδ, h⟩ := hw.sharp_uniform t hc hε
  refine ⟨δ, hδ, fun m hm => h (m.ballot hw) hm (hw.step_score m)
    (m.lens hw).dot ?_ (fun _ => rfl)⟩
  have sc := (m.lens hw).scales_dot (A := B)
    (fun _ => hw.pure.len_box ..) (fun _ => hw.pure.len_box ..)
  exact Isometry.of_dist_eq fun x y => (sc.dist_eq x y).trans (mul_one _)

end Winner
end Ballot
end OAI.NumberTheory.BSD.RADCOM.Carpet
