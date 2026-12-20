module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Envelope

/-!
# Teleport and append
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter
open scoped Classical

namespace Strip

open Gen Gen.Ctx

variable {K : Type} [Field K] {C : Tariff K} {P : Price Site C}
variable {r : ℝ} {s : Finset Plane} {k : ℕ}

variable {N : Type} [DecidableEq N]

/-- Dust normalize a shared letter. -/
def dust (C : Tariff K) (N : Type) := C.c * Real.log (Nat.card N)

/-- If active (some), send input letter out; else create a correlated pair.
The fee `dust` normalizes the created pair in archimedean norm. -/
def teleport (N F : Type) [DecidableEq N] [Field F] :
    Matrix (N × Option N) (Option N) F :=
  Matrix.of fun p q =>
    if p.2 = none ∧ q = some p.1 ∨ p.2 = some p.1 ∧ q = none then 1 else 0

lemma tele_mv [Finite N] {F : Type} [Field F] (e : F →+* K) (T) (x y) :
    mv ((teleport N F).map e) T (x, y) =
      y.elim (T (some x)) (fun z => if z = x then T none else 0) := by
  let := Fintype.ofFinite N
  cases y <;> simp [mv_apply, teleport, Fintype.sum_option, apply_ite e]

namespace Square
variable [Fintype N] (h : Square K N)

/-- Optional letter in the cloud. -/
def pouch (r : ℝ) (s : Finset Plane) : View Site (Option N) := box r s h.gen

/-- Pouch score on input. -/
def face (i : Option N) := i.elim 0 h.weight

/-- Pouch score on output. -/
def back (C : Tariff K) (i : Option N) := i.elim 0 (fun x => -h.weight x - dust C N)

lemma face_sc (ih : h.gen.In s) : (h.pouch r s).Score h.face :=
  (opt_score ih h.score).map _

lemma back_sc (ih : h.gen.In s) : (h.pouch r s).Score (h.back C) :=
  (opt_score ih (h.score.neg.add (.const _))).map _

lemma tele_toll [Nonempty N] {F : Type} [Field F] (C : Tariff K) (e : F →+* K) :
    C.toll h.face (pairScore h.weight (h.back C)) ((teleport N F).map e) ≤ 0 := by
  refine (C.toll_le_iff ..).mpr fun T => ?_
  rw [add_zero, C.marks_eq, C.marks_eq,
    soft_push _ (fun p => p.2.elim (some p.1) (fun _ => none))]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg ?_
  rintro (_ | x)
  · refine le_trans (b := soft C.c (fun _ : N => C.scalar (T none) + ↑(-dust C N))) ?_ ?_
    · refine soft_inj C.c_nonneg (fun p x => p = (x, some x)) ?_ (fun _ _ _ e f => e.trans f.symm)
      rintro ⟨x, _ | z⟩ hn
      · simp at hn
      · have ex : z = x := by
          by_contra ne
          simp [tele_mv, ne] at hn
        subst z
        exact ⟨_, rfl, by simp [tele_mv, pairScore, back, sub_eq_add_neg]⟩
    · rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, add_assoc, ← WithBot.coe_add]
      simp [dust, Nat.card_eq_fintype_card, face]
  · rw [soft_single _ (x, none)]
    · simp [tele_mv, pairScore, back, face]
    · rintro ⟨y, _ | z⟩ hn
      · simp at hn; simp [hn]
      · simp

/-- Teleport output view. -/
def gate (r : ℝ) (s : Finset Plane) (L : ℝ) :=
  (View.atom (hub L) N).prod (h.pouch r s)

lemma bit_rel (ih : h.gen.In s) (r : ℝ) (a : Site) (b d : Bool) (x y : N) :
    (h.view.map (cloud r)).rel a x y ∧ (a ∈ zone r s → b = d) ↔
      (h.pouch r s).rel a (if b then none else some x) (if d then none else some y) ∧
      (h.pouch r s).rel a (if b then some x else none) (if d then some y else none) := by
  by_cases ha : a ∈ zone r s
  · by_cases e : b = d
    · subst d
      cases b <;> simpa only [ite_true, Bool.false_eq_true, ite_false, implies_true, and_true,
          View.refl, true_and] using! (box_rel ih (x := x) (y := y) (a := a) (r := r)).symm
    refine iff_of_false (fun k => e (k.2 ha)) (fun k => ?_)
    have t := box_tag ha k.2
    cases b <;> cases d <;> first | exact e rfl | contradiction
  · have ht (u v) : (h.pouch r s).rel a u v :=
      by_contra fun k => ha (box_sup (g := h.gen) ⟨u, v, k⟩)
    exact iff_of_true ⟨by_contra fun k => ha (zone_supp ih r ⟨x, y, k⟩), fun e => (ha e).elim⟩
      ⟨ht _ _, ht _ _⟩

lemma tele_choi (ih : h.gen.In s) {F : Type} [Field F] (Q : Price Site (Tariff.cold F))
    (C : Tariff K) (r L : ℝ) (k : ℕ) :
    Q.choi (h.pouch r s) (h.gate r s L) (teleport N F) ≤
      Q.hubPrice r (h.raw F).gen L + ↑(fog C r s k) := by
  have bit : Q.score (ghzView (zone r s) Bool) (fun _ => 0) (fun _ => 1) ≤
      ↑(fog C r s k) := by
    rw [Q.ghz_score ⟨_, zone_base ..⟩, Tariff.c_nonarch _ not_false, add_zero, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const,
      Tariff.scalar_one, WithBot.coe_zero, add_zero, zero_add, ← Nat.card_eq_fintype_card]
    exact WithBot.coe_le_coe.mpr ((mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right C.c_nonneg).trans (zone_price ..))
      (Real.log_natCast_nonneg _)).trans (fog_bool ..))
  refine le_trans ?_ (add_le_add le_rfl bit)
  rw [Price.choi, ← add_zero (Q.book.vval _ _), ← WithBot.coe_zero, ← Q.sc_const,
    Price.hubPrice, ← Q.sc_prod (sc_place ..) (.const _)]
  refine (Q.sc_embed (fun p =>
    ((p.1.1, if p.2 then none else some p.1.2), if p.2 then some p.1.2 else none))
    ?_ ?_ (fun _ _ => zero_add 0) ?_ ?_).ge
  · rintro ⟨⟨x, y⟩, _ | _⟩ ⟨⟨u, v⟩, _ | _⟩ <;>
      simp +contextual <;> exact fun _ e => Option.some.inj e
  · intro a x y
    exact and_assoc.trans ((and_congr Iff.rfl (h.bit_rel ih r a x.2 y.2 x.1.2 y.1.2)).trans
      and_assoc.symm)
  · rintro ⟨⟨x, y⟩, _ | _⟩ <;>
      simp [teleport, tensor, gen, raw, Matrix.one_apply, Function.uncurry, eq_comm]
    all_goals
      split <;> split
      · rfl
      · rename_i e ne
        exact (ne (congrArg some e)).elim
      · rename_i ne e
        exact (ne (Option.some.inj e)).elim
      · rfl
  · rintro ⟨⟨x, y⟩, z⟩ hz
    simp [teleport, Function.uncurry] at hz
    have hn : y = none ∧ z = some x ∨ y = some x ∧ z = none := by tauto
    rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨((x, x), true), rfl⟩
    · exact ⟨((x, x), false), rfl⟩

variable [Nonempty N] {Z : Type} [Finite Z] {V : View Site Z} {u : Z → ℝ}

/-- Output matrix after teleportation; row is new hub letter. -/
def send (T : Z × Option N → K) : Matrix N (Z × Option N) K :=
  Matrix.of fun i p => p.2.elim (T (p.1, some i)) (fun y => if y = i then T (p.1, none) else 0)

lemma tele_deck (B : Backing P) (ih : h.gen.In s) (hv : V.Separates) (hu : V.Score u)
    (r L : ℝ) (T : Z × Option N → K) (k : ℕ) :
    P.deck (V.prod (h.pouch r s)) (pairScore u (h.back C)) (send T) (hub L) h.weight ≤
      P.score (V.prod (h.pouch r s)) (pairScore u h.face) T +
        (B.Q.hubPrice r (h.raw B.F).gen L + ↑(fog C r s k)) := by
  let U (p : Z × N × Option N) := send T p.2.1 (p.1, p.2.2)
  have eq (z y) : U (z, y) = mv ((teleport N B.F).map B.e) (fun x => T (z, x)) y :=
    (tele_mv B.e (fun x => T (z, x)) y.1 y.2).symm
  have psep : (h.pouch r s).Separates := box_sep ih
  have gw : (h.gate r s L).Score (pairScore h.weight (h.back C)) :=
    (View.Score.site (V := View.atom (hub L) N) (hub L)
      (fun _ _ e => congrArg h.weight (e rfl))).prod (h.back_sc ih)
  have gs : (h.gate r s L).Separates := (View.separates_atom ..).prod psep
  refine le_trans ?_ ((B.slot psep gs (h.face_sc ih) gw _ hv hu eq).trans ?_)
  · refine le_of_eq (P.sc_iso ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2),
      fun _ => rfl, fun _ => rfl⟩ (fun _ _ _ => and_left_comm)
      (fun _ => add_left_comm ..) (fun _ => rfl))
  · exact (add_le_of_nonpos_right (h.tele_toll C B.e)).trans
      (add_le_add le_rfl (h.tele_choi ih B.Q C r L k))

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Contracting against the dual.  Upper price with positive shore rent removed.
Operate raw letter teleportator first, then do the matrix change at infinity;
this pays the determinant exactly, avoiding any special orthogonal normalization. -/
lemma tele_contract (B : Backing P) (ih : h.gen.In s) (ht : h.gen.Tiled k)
    (hv : V.Separates) (hu : V.Score u) (r : ℝ) (T : Z × Option N → K) :
    P.balance (V.prod (h.pouch r s)) (pairScore u (h.back C))
        (h.dual.mat * send T) 0 + ↑(h.lot C / Nat.card N + dust C N) ≤
      P.score (V.prod (h.pouch r s)) (pairScore u h.face) T + ↑(2 * fog C r s k) := by
  have sep : (V.prod (h.pouch r s)).Separates := hv.prod (box_sep ih)
  have sc : (V.prod (h.pouch r s)).Score (pairScore u (h.back C)) :=
    hu.prod (h.back_sc ih)
  rw [P.balance_det sep sc h.dual.det, add_assoc, ← WithBot.coe_add, amount_dual,
    show -C.amount h.mat.det / Nat.card N + (h.lot C / Nat.card N + dust C N) =
      (∑ i, h.weight i) / Nat.card N + dust C N by unfold lot; ring,
    WithBot.coe_add, ← add_assoc, ← P.balance_fee sep sc]
  have full := (h.raw B.F).full
  have t := WithBot.continuous_coe.tendsto _ |>.comp
    ((B.Q.net_lim r full).add_const (fog C r s k))
  refine le_trans ?_ (add_le_add le_rfl (WithBot.coe_le_coe.mpr
    (show B.Q.vol r _ + fog C r s k ≤ _ by linarith [h.raw_upper r ih ht B.Q C])))
  refine le_of_tendsto_of_tendsto' ((P.balance_limit sc _ _).add_const _) (t.const_add _)
    (fun L => ?_)
  rw [Price.due, add_assoc]
  refine (add_le_add (h.tele_deck B ih hv hu r L T k) le_rfl).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [← B.Q.hub_coe r full.tensor_ne_zero, ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,
    Function.comp_apply, Price.net, rent, rent, Tariff.c_nonarch (Tariff.cold _) not_false, dust]
  congr 1
  ring

end Square
end Strip

end OAI.NumberTheory.HeckeWeil.T
