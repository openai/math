import Mathlib.Data.Fintype.Order

/-!
Two noncrossing matchings record alternate passages of an essential closed curve across a seam.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace PageCuts

variable {E : Type} [LinearOrder E]

structure AlternatingItinerary (E : Type) [LinearOrder E] where
  Point : Type
  [finit : Finite Point]
  [order : LinearOrder Point]
  edge : Point → E
  mono : Monotone edge
  turn : Bool → Point → Point
  twice : ∀ b, Function.Involutive (turn b)
  leaves : ∀ b x, edge (turn b x) ≠ edge x

  clear : ∀ b x y, edge x = edge y → x ≠ y →
    ((y < x ↔ y < turn b x) ↔ (turn b y < x ↔ turn b y < turn b x))
  active (p : Point → Prop) : (∀ b x, p x → p (turn b x)) →
    ∀ x, p x → ∀ y, p y

attribute [instance] AlternatingItinerary.order AlternatingItinerary.finit

namespace AlternatingItinerary

variable (A B : AlternatingItinerary E)

lemma cmp (x y) (h : A.edge x ≠ A.edge y) :
    x < y ↔ A.edge x < A.edge y :=
  ⟨fun p => lt_of_le_of_ne (A.mono p.le) h, fun p => lt_of_not_ge (fun q => (A.mono q).not_gt p)⟩

lemma rotate (b : Bool) (x y) (h : A.edge x = A.edge y) (ne : x ≠ y) :
    ((y < x ↔ A.edge y < A.edge (A.turn b x)) ↔
      (A.edge (A.turn b y) < A.edge x ↔ A.turn b y < A.turn b x)) := by
  rw [← A.cmp y _ (h ▸ (A.leaves b x).symm),
      ← A.cmp _ x (h.symm ▸ A.leaves b y)]
  exact A.clear b x y h ne

lemma reverse (b : Bool) {x y} (hy : y < x) (he : A.edge x = A.edge y)
    (he' : A.edge (A.turn b x) = A.edge (A.turn b y)) :
    A.turn b x < A.turn b y := by
  have nr := (A.twice b).injective.ne hy.ne
  have r := A.rotate b x y he hy.ne.symm
  rw [he, he'] at r
  rcases lt_or_gt_of_ne (A.leaves b y) with h|h <;> grind

def route (x : A.Point) : List Bool → E
  | [] => A.edge x
  | b :: l => route (A.turn b x) l

lemma route_edge {x y} (h : A.route x = B.route y) : A.edge x = B.edge y := by
  simpa only [route] using congrFun h []

lemma route_turn {x y} (h : A.route x = B.route y) (b : Bool) :
    A.route (A.turn b x) = B.route (B.turn b y) := by
  funext l
  simpa only [route] using congrFun h (b :: l)

/-- An alternating path of length n with final side b. -/
private def zig (b : Bool) : ℕ → A.Point → A.Point
 | 0, x => x
 | n+1, x => A.turn b (zig (!b) n x)

private lemma zig_step (b) (n) (x) :
    A.zig b (n + 1) x = A.turn b (A.zig (!b) n x) := by rw [zig]

private lemma zig_zag (b : Bool) (n : ℕ) (x : A.Point) :
    A.zig (!b) (n * 2 + 1 + 1) x =
      A.zig (!b) (n * 2 + 1) (A.turn b x) := by
  induction n with
  | zero => simp [zig]
  | succ n ih =>
    rw [Nat.succ_mul]
    change A.zig (!b) (n * 2 + 2 + 2) _ = _
    rw [A.zig_step, A.zig_step (!(!b)), Bool.not_not, ih, A.zig_step (!b) (n * 2 + 2),
        A.zig_step (!(!b)), Bool.not_not]

private lemma route_zig (b : Bool) (n : ℕ) {x y} (h : A.route x = A.route y) :
    A.route (A.zig b n x) = A.route (A.zig b n y) := by
  induction n generalizing b with
  | zero => simpa only [zig]
  | succ n ih =>
    simp only [zig]
    exact A.route_turn A (ih (!b)) b

private lemma odd (b : Bool) (n : ℕ) (x : A.Point) :
    A.route (A.zig b (n * 2 + 1) x) ≠ A.route x := by
  induction n generalizing b x with
  | zero =>
    simp only [zig]
    exact fun h => A.leaves b x (A.route_edge A h)
  | succ n ih =>
    rw [Nat.succ_mul, A.zig_step, A.zig_zag]
    intro h
    have q := A.route_turn A h b
    rw [A.twice] at q
    exact ih _ _ q

private lemma route_rev {x y} (h : A.route x = A.route y) (hy : y < x) (b : Bool) :
    A.turn b x < A.turn b y :=
  A.reverse _ hy (A.route_edge A h) (A.route_edge A (A.route_turn A h b))

private lemma zig_lt (b : Bool) (n : ℕ) {x y} (h : A.route x = A.route y)
    (hxy : x < y) :
    A.zig b (n * 2) x < A.zig b (n * 2) y := by
  induction n with
  | zero => simpa only [Nat.zero_mul, zig]
  | succ n ih =>
    have q := A.route_zig b (n * 2) h
    simp only [Nat.succ_mul, zig, Bool.not_not]
    exact A.route_rev (A.route_turn A q (!b)) (A.route_rev q.symm ih _) _

/-- An even alternating path preserves order on each class. If it lands again in that class it
is the identity by finiteness. -/
private lemma even (b : Bool) (n : ℕ) (x : A.Point)
    (h : A.route (A.zig b (n * 2) x) = A.route x) :
    A.zig b (n * 2) x = x := by
  let S := {y // A.route y = A.route x}
  let f (y : S) : S := ⟨A.zig b (n * 2) y.val, (A.route_zig b _ y.property).trans h⟩
  have m : StrictMono f := by
    intro r s hrs
    exact A.zig_lt _ _ (r.property.trans s.property.symm) hrs
  exact congrArg Subtype.val
    (le_antisymm (m.le_id ⟨x, rfl⟩) (m.id_le ⟨x, rfl⟩))

private lemma reach (x y : A.Point) :
    ∃ b n, A.zig b n x = y := by
  refine A.active (fun z => ∃ b n, A.zig b n x = z) ?_ x ⟨false, 0, by rw [zig]⟩ y
  rintro b _ ⟨c, n, rfl⟩
  by_cases hc : c = b
  · subst c
    cases n with
    | zero => exact ⟨b, 1, by simp [zig]⟩
    | succ n => exact ⟨!b, n, by rw [A.zig_step b, A.twice]⟩
  · have : c = !b := by cases b <;> cases c <;> first | rfl | contradiction
    exact ⟨b, n + 1, by rw [A.zig_step, this]⟩

theorem injective : Function.Injective A.route := by
  intro x y h
  obtain ⟨b, n, rfl⟩ := A.reach y x
  let m := n / 2
  rcases show n = m * 2 ∨ n = m * 2 + 1 by dsimp [m]; omega with eq|eq
  · rw [eq] at h ⊢
    exact A.even _ _ _ h
  · rw [eq] at h
    exact False.elim (A.odd _ _ _ h)

theorem identify (a c) (h : A.route a = B.route c) :
    ∃ e : A.Point ≃o B.Point,
      (∀ x, B.edge (e x) = A.edge x) ∧
      (∀ b x, e (A.turn b x) = B.turn b (e x)) := by
  have forth : ∀ x, ∃ y, A.route x = B.route y := by
    refine A.active _ ?_ a ⟨c, h⟩
    rintro b _ ⟨y, xy⟩
    exact ⟨B.turn b y, A.route_turn B xy b⟩
  choose f hf using forth
  have fe (x) : B.edge (f x) = A.edge x :=
    (A.route_edge B (hf x)).symm
  have ft (b x) : f (A.turn b x) = B.turn b (f x) :=
    B.injective ((hf _).symm.trans (A.route_turn B (hf x) b))
  have fi : Function.Injective f := by
    intro x y e
    apply A.injective
    rw [hf, hf, e]
  have fs : Function.Surjective f := by
    refine B.active (fun z => ∃ y, f y = z) ?_ (f a) ⟨a, rfl⟩
    rintro b _ ⟨x, rfl⟩
    exact ⟨_, ft b x⟩

  have cmp_edge (x y) (e : A.edge x ≠ A.edge y) : f x < f y ↔ x < y := by
    rw [B.cmp (f x) (f y) (by rw [fe, fe]; exact e), fe, fe]
    exact (A.cmp x y e).symm
  have comp (l : List Bool) (x y) (e : A.route x l ≠ A.route y l) : f x < f y ↔ x < y := by
    induction l generalizing x y with
    | nil =>
      simp only [route] at e
      exact cmp_edge x y e
    | cons b l ih =>
      by_cases near : A.edge y = A.edge x
      · have ne : y ≠ x := fun he => e (he ▸ rfl)
        simp only [route] at e
        have ra := A.rotate b y x near ne
        have rb := B.rotate b (f y) (f x) (by simpa only [fe] using near) (fi.ne ne)
        rw [←ft, ←ft, fe, fe, fe, fe, ih _ _ e] at rb
        have par {p q r : Prop} : ((p ↔ r) ↔ (q ↔ r)) → (p ↔ q) := by grind
        exact par (rb.trans ra.symm)
      exact cmp_edge x y (Ne.symm near)
  have mono : StrictMono f := by
    intro x y hxy
    obtain ⟨l, ne⟩ := Function.ne_iff.mp (A.injective.ne hxy.ne)
    exact (comp l x y ne).mpr hxy
  refine ⟨{ toEquiv := Equiv.ofBijective f ⟨fi, fs⟩, map_rel_iff' := mono.le_iff_le },
    fe, ft⟩

end AlternatingItinerary
end PageCuts

end

end OAI.Geometry.ExoticSphere
