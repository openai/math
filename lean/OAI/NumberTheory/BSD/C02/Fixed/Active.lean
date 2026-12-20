module

public import OAI.NumberTheory.BSD.C02.Fixed.Glow

/-!
# Active blocks

Work with a fixed active slot D. Displacements `disp` compare repetitions
against gates on the resulting copies of D. We can form stacks inside, retaining
D as the active slot. We use this to lift the pair construction to a glow
on D repeats of a new point Y★.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Fixed

open HeckeWeil AR BSD.Sep Assign RowWeb RowWeb.Trays
open Transcendence.Schanuel.CAT

variable {I Site : Type} {C : Catalog Site} {R : Rack C} {D : Slot}

section Pointwise

variable (U : RowWeb I C) [U.TrayData] [U.Trays] {A : Row I}
variable (g : Gate D) (K L : Slot)

/-! ## Displacement -/

variable (x y : U R (D.row * A))

theorem dist_reps : dist (reps U K x) (reps U K y) = dist x y := by
  unfold reps reindex
  rw [dist_move, dist_diag]

theorem len_reps : len (reps U K x) = len x := by
  unfold reps reindex
  rw [len_move, len_diag]

theorem reps_shift (s) : reps U K (shift x s) = shift (reps U K x) s := by
  unfold reps reindex
  rw [diag_shift, move_shift]

theorem reps_inf : reps U K (x ⊓ y) = reps U K x ⊓ reps U K y := by
  unfold reps reindex
  rw [diag_inf, move_inf]

theorem reps_sup : reps U K (x ⊔ y) = reps U K x ⊔ reps U K y := by
  unfold reps reindex
  rw [diag_sup, move_sup]

theorem reps_diag (a : U R A) :
    reps U K (U.diag D a) = U.diag (K*D) a :=
  U.fuse_diag K D a

theorem mix_reps_diag (a : U R A) :
    U.mix (g.k*D) g.glq (reps U g.k (U.diag D a)) = reps U g.k (U.diag D a) := by
  rw [reps_diag]
  exact mix_const _ _ a

theorem disp_diag (a : U R A) : disp U g (U.diag D a) = 0 := by
  rw [disp, mix_reps_diag, dist_self]

theorem disp_shift (s) : disp U g (shift x s) = disp U g x := by
  unfold disp
  rw [reps_shift, mix_shift, dist_shift]

theorem disp_le : disp U g x ≤ disp U g y + 2 * dist x y := by
  unfold disp
  refine (dist_triangle4 _ (reps U g.k y)
    (U.mix (g.k*D) g.glq (reps U g.k y)) _).trans ?_
  rw [dist_mix, dist_reps, dist_reps, dist_comm y x, two_mul]
  exact le_of_eq (by ac_rfl)

theorem disp_chord (a : U R A) (t : unitInterval) :
    disp U g (chord (U.diag D a) x t) ≤ (t : ℝ) * disp U g x := by
  have h : Isometry (reps U g.k (D := D) (R := R) (A := A)) :=
    Isometry.of_dist_eq (dist_reps U g.k)
  have m : Isometry (U.mix (g.k*D) g.glq (R := R) (A := A)) :=
    Isometry.of_dist_eq (dist_mix _ _)
  unfold disp
  rw [h.map_chord, m.map_chord, mix_reps_diag]
  exact dist_chord_tip ..

/-! ## Inner stacking -/

def behind (a : K → U R (D.row * A)) : U R (D.row * (K.row * A)) :=
  U.reindex (Row.prodExch K.row D.row A) (U.stack K a)

abbrev extra : U R (D.row * A) → U R (D.row * (K.row * A)) :=
  fun z => behind U K (fun _ => z)

variable (a b : K → U R (D.row * A))

theorem behind_le :
    behind U K a ≤ behind U K b ↔ ∀ k, a k ≤ b k := by
  unfold behind reindex
  rw [move_le_move_iff, stack_le_stack_iff]

theorem behind_shift (s) :
    behind U K (fun k => shift (a k) s) = shift (behind U K a) s := by
  unfold behind reindex
  rw [stack_shift, move_shift]

theorem behind_diag (c : K → U R A) :
    behind U K (fun k => U.diag D (c k)) = U.diag D (U.stack K c) :=
  U.stack_stack K D (fun k _ => c k)

theorem extra_diag (z : U R A) :
    extra U K (U.diag D z) = U.diag D (U.diag K z) :=
  behind_diag U K (fun _ => z)

theorem mix_behind (q : D.GLQ) :
    U.mix D q (behind U K a) = behind U K (fun k => U.mix D q (a k)) :=
  mix_stack D K q a

theorem reps_behind :
    reps U L (behind U K a) = behind U K (fun k => reps U L (a k)) := by
  unfold behind reps reindex
  have e : U.reindex (Row.prodExch K.row L.row (D.row*A)) (U.stack K (fun k => U.diag L (a k))) =
      U.diag L (U.stack K a) :=
    U.stack_stack K L (fun k _ => a k)
  rw [← move_diag, ← move_stack_prod, ← e]
  unfold reindex
  rw [move_move, move_move, move_move]
  rfl

theorem dist_behind :
    dist (behind U K a) (behind U K b) ^ 2 =
      (∑ k, dist (a k) (b k) ^ 2) / Fintype.card K := by
  unfold behind reindex
  rw [dist_move, dist_stack]

theorem disp_behind :
    disp U g (behind U K a) ^ 2 =
      (∑ k, disp U g (a k) ^ 2) / Fintype.card K := by
  unfold disp
  rw [reps_behind, mix_behind, dist_behind]

theorem dist_extra : dist (extra U K x) (extra U K y) = dist x y := by
  unfold extra behind reindex
  rw [dist_move]
  exact U.dist_diag K x y

theorem disp_extra : disp U g (extra U K x) = disp U g x := by
  unfold disp extra
  rw [reps_behind, mix_behind]
  exact dist_extra U K _ _

theorem extra_le : extra U K x ≤ extra U K y ↔ x ≤ y := by
  unfold extra
  rw [behind_le, forall_const]

theorem extra_shift (s) : extra U K (shift x s) = shift (extra U K x) s :=
  behind_shift U K (fun _ => x) s

def duoBack : U R (D.row * A) → U R (D.row * A) → U R (D.row * (duo.row * A)) :=
  fun p q => behind U duo (G.Slots.lr p q)

omit [U.Trays] in
theorem duoBack_eq :
    duoBack U x y = U.reindex (Row.prodExch duo.row D.row A) (U.pairStack x y) :=
  rfl

theorem duoBack_le (z w) :
    duoBack U x y ≤ duoBack U z w ↔ x ≤ z ∧ y ≤ w := by
  rw [duoBack_eq, duoBack_eq]
  unfold reindex
  rw [move_le_move_iff, pairStack_le_pairStack_iff]

theorem duoBack_shift (s) :
    duoBack U (shift x s) (shift y s) = shift (duoBack U x y) s := by
  rw [duoBack_eq, duoBack_eq, pairStack_shift]
  exact U.move_shift _ _ _ _

theorem duoBack_diag (v w : U R A) :
    duoBack U (U.diag D v) (U.diag D w) = U.diag D (U.pairStack v w) := by
  let a := G.Slots.lr v w
  have h := behind_diag (D := D) U duo a
  unfold behind at h
  rw [stack_two, stack_two] at h
  exact h

theorem disp_duoBack :
    disp U g (duoBack U x y) ^ 2 = (disp U g x ^ 2 + disp U g y ^ 2) / 2 := by
  rw [duoBack, disp_behind]
  change (∑ i : Bool, disp U g (G.Slots.lr x y i) ^ 2) / Fintype.card Bool = _
  rw [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, add_comm]
  rfl

end Pointwise

/-! ## Lift a paired glow -/

section Pair

variable {Ω : Type*} {W : Ω → RowWeb I C} [∀ ω, (W ω).TrayData]
variable {common : CommonPred W} (r : LitRules W common) {A : Slot}

include r

theorem LitRules.dup (D : Slot) {x : Profile W R A} (h : common x) :
    common (dup W D x) :=
  r.stack D (fun _ => x) (fun _ => h)

theorem LitRules.pair {x y : Profile W R A} (hx : common x) (hy : common y) :
    common (K := duo*A) (fun ω => (W ω).pairStack (x ω) (y ω)) := by
  have h := r.stack duo (G.Slots.lr x y) (fun i => by cases i; exact hx; exact hy)
  simp only [stack_two] at h
  exact h

theorem LitRules.behind (K : Slot) {x : K → Profile W R (D*A)} (hx : ∀ k, common (x k)) :
    common (K := D*(K*A)) (fun ω => behind (W ω) K (fun k => x k ω)) :=
  r.move (.refl R) (K*(D*A)) (D*(K*A)) (exch K D A) (r.stack K x hx)

variable [∀ ω, (W ω).Trays]

/-- A paired glow with the second component starting at a repetition. -/
def TwinGlow (W : Ω → RowWeb I C) [∀ ω, (W ω).TrayData] (common : CommonPred W)
    (x : Profile W R (D*A)) (y : Profile W R A) (f g : Roads W R (D*A)) : Prop :=
  Glow W common (A := duo*(D*A))
    (fun ω => (W ω).pairStack (x ω) ((W ω).diag D (y ω)))
    (fun ω t => (W ω).pairStack (f ω t) (g ω t))

omit r in
private theorem diag_pair (D : Slot) (ω) {B : Slot} (x y : W ω R B.row) :
    (W ω).reindex (fun _ => exch D duo B) ((W ω).diag D ((W ω).pairStack x y)) =
      (W ω).pairStack ((W ω).diag D x) ((W ω).diag D y) :=
  exch_pairStack (W ω) D (fun _ => x) (fun _ => y)

omit r in
private theorem spin (ω) (x y : W ω R (D.row*A.row)) :
    (W ω).reindex (fun _ => exch duo D (D*A))
      ((W ω).reindex (fun _ => eitherIx (.refl (D*(D*A) : Slot)) (exch D D A))
        ((W ω).reindex (fun _ => exch D duo (D*A)) ((W ω).diag D ((W ω).pairStack x y)))) =
      duoBack (W ω) ((W ω).diag D x) (extra (W ω) D y) := by
  rw [diag_pair, either_pair]
  exact congrArg _ (congrArg₂ ((W ω).pairStack) ((W ω).move_refl _) rfl)

theorem TwinGlow.lift {x : Profile W R (D*A)} {y : Profile W R A} {f g : Roads W R (D*A)}
    (h : TwinGlow W common x y f g) :
    Glow W common (A := D*(duo*(D*A)))
      (dup W D (fun ω => (W ω).pairStack (x ω) ((W ω).diag D (y ω))))
      (fun ω t => duoBack (W ω) ((W ω).diag D (f ω t)) (extra (W ω) D (g ω t))) := by
  unfold TwinGlow at h
  have h₁ := Glow.stack r D (fun _ => _) (fun _ => _) (fun _ => h)
  have h₂ := Glow.reindex r (exch D duo (D*A)) h₁
  have h₃ := Glow.reindex r (eitherIx (.refl (D*(D*A) : Slot)) (exch D D A)) h₂
  refine (Glow.reindex r (exch duo D (D*A)) h₃).congr ?_ (fun ω t _ => spin ω (f ω t) (g ω t))
  intro ω
  refine (spin ω _ _).trans ?_
  rw [extra_diag, duoBack_diag]
  rfl

theorem twin_weave (K : Slot) (a : K → Profile W R (D*A)) (y : Profile W R A)
    (c : K → ℝ) (d : ℝ) (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, c k ≤ d) :
    TwinGlow W common (D := D)
      (fun ω => behind (W ω) K (fun k => a k ω))
      (dup W K y)
      (fun ω t => shift (behind (W ω) K (fun k => a k ω)) (d*t))
      (fun ω t => extra (W ω) K (weave K c (fun k => a k ω) ((W ω).diag D (y ω)) t)) := by
  have h := glow_weave r K a (dup W D y) c d hc hd
  refine (Glow.reindex r (eitherIx (exch K D A) (exch K D A)) h).congr ?_ ?_
  · intro ω
    rw [either_pair]
    exact congrArg _ (extra_diag (W ω) K (y ω))
  · intro ω t _
    rw [either_pair]
    exact congrArg₂ (W ω).pairStack ((W ω).move_shift _ _ _ _) rfl

theorem TwinGlow.lift_spec {x : Profile W R (D*A)} {y : Profile W R A} {f g : Roads W R (D*A)}
    (h : TwinGlow W common x y f g) (hx : common x) (hy : common y) (d : ℝ)
    (hf : ∀ ω t, 0 ≤ t → x ω ≤ f ω t ∧ f ω t ≤ shift (x ω) (d*t))
    (hg : ∀ ω t, 0 ≤ t →
      (W ω).diag D (y ω) ≤ g ω t ∧ g ω t ≤ shift ((W ω).diag D (y ω)) (d*t)) :
    ∃ (B : Slot) (p : Profile W R B) (z : Roads W R (D*B)),
      common p ∧ Glow W common (dup W D p) z ∧
      ∀ ω t, 0 ≤ t →
        (W ω).diag D (p ω) ≤ z ω t ∧ z ω t ≤ shift ((W ω).diag D (p ω)) (d*t) ∧
        ∀ gate : Gate D, disp (W ω) gate (z ω t)^2 = disp (W ω) gate (g ω t)^2 / 2 := by
  refine ⟨_, _, _, r.pair hx (r.dup D hy), h.lift r, ?_⟩
  intro ω t ht
  dsimp only [dup]
  rw [← duoBack_diag, ← extra_diag, duoBack_le, ← duoBack_shift, duoBack_le,
    ← diag_shift, ← extra_shift, diag_le_diag_iff, diag_le_diag_iff, extra_le, extra_le]
  exact ⟨⟨(hf ω t ht).1, (hg ω t ht).1⟩, ⟨(hf ω t ht).2, (hg ω t ht).2⟩, fun _ => by
    rw [disp_duoBack, disp_diag, disp_extra, zero_pow (by decide), zero_add]⟩

omit r in
theorem weave_bounds {X : Type*} [BT X] (K : Slot) (a : K → X) (b : X)
    (c : K → ℝ) {d t : ℝ} (h : 0 ≤ d) (hd : ∀ k, c k ≤ d) (ht : 0 ≤ t) :
    b ≤ weave K c a b t ∧ weave K c a b t ≤ shift b (d*t) := by
  refine ⟨le_trans le_sup_right
    (Finset.le_sup' (fun k => shift (a k ⊓ b) (c k*t) ⊔ b) (Finset.mem_univ (Classical.ofNonempty : K))), ?_⟩
  rw [weave, Finset.sup'_le_iff]
  exact (fun k _ => sup_le
    (shift_le_shift inf_le_right (mul_le_mul_of_nonneg_right (hd k) ht))
    (le_shift b (mul_nonneg h ht)))

/-- The literal construction, up to choosing primary/secondary inputs. -/
theorem weave_spec (K : Slot) (a : K → Profile W R (D*A)) (y : Profile W R A)
    (ha : ∀ k, common (a k)) (hy : common y)
    (c : K → ℝ) (d : ℝ) (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, c k ≤ d) :
    ∃ (B : Slot) (p : Profile W R B) (z : Roads W R (D*B)),
      common p ∧ Glow W common (dup W D p) z ∧
      ∀ ω t, 0 ≤ t →
        (W ω).diag D (p ω) ≤ z ω t ∧ z ω t ≤ shift ((W ω).diag D (p ω)) (d*t) ∧
        ∀ gate : Gate D, disp (W ω) gate (z ω t)^2 =
          disp (W ω) gate (weave K c (fun k => a k ω) ((W ω).diag D (y ω)) t)^2 / 2 := by
  have h0 := (hc Classical.ofNonempty).trans (hd _)
  have h := twin_weave r K a y c d hc hd
  have hz := h.lift_spec r (r.behind K ha) (r.dup K hy) d
    (fun _ _ ht => ⟨le_shift _ (mul_nonneg h0 ht), le_rfl⟩) (fun ω t ht => by
      dsimp only [dup]
      rw [← extra_diag, ← extra_shift, extra_le, extra_le]
      exact weave_bounds K _ _ c h0 hd ht)
  simpa only [disp_extra] using hz

end Pair
end OAI.NumberTheory.BSD.C02.Fixed
