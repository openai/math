module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Word
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Lin

/-!
# Diagonal pair lemma

Rational dual, word-symbol form of the idea of computing Steinberg-square
coinvariants. Compare Galatius-Kupers-Randal-Williams.
No buildings, Steinberg representation theory or external results on these
coinvariants are needed here.

* `altern_top`: in the bottom degree with support on spanning words
  (so, support on bases), closed implies alternating.
* `IsPair.zero`: a rational cocycle in each variable supported on pairs
  of bases, invariant under simultaneous automorphisms, is detected by
  its values on the diagonal.

## Proof guide

Words of interest are bases relative to a fixed subspace A inside the ambient
interval [A,B], so they really give bases of B/A. All spans include A; "scaling"
etc may use nonzero scalar multiplication *modulo A*.

We are given a function f on pairs of words, red and blue respectively. In
each variable it's zero off bases, alternating and satisfies the relation on
a redundant word (the signed sum on faces is zero), on words with letters
in B but not A. In particular in any *block* of one of the bases, if we have
a valid letter z in the span of that block, we can express the value as a sum
of values replacing a letter of that block by z. For if we prepend z and use
the relation, the terms deleting outside that block contribute zero
(dependence); moving z to the vacated position also ends up making all signs
positive. We only need certain consequences:

1. Invariance under scaling a letter.
2. The fork formula. For a block of two letters (x,y), we can use x−y; then,
   writing only these two letters:
   `(x,y) ↦ (x, y−x) + (x−y, y)` (preserves value; in fact unconditionally).
3. If we have nonzero value we can do some replacement as above, within the
   block, keeping it nonzero and preserving the span of that block.

A "path" from u is a special piece of the red/blue pair: red block x,y,…,
corresponding blue block x−u,y−x,… . "Path" alone means from zero.

**Merge.** When we have two successive path blocks from u, we can express
the value as a (nonempty, all-positive-sign) sum using a single merged path
from u in their place. This is a shuffle: if paths have head letters x,y,
use fork on x−u,y−u. In the first term we have taken x with blue letter x−u,
followed by two paths now from x (one is the tail of the first path; the
other starts with y with blue letter y−x). The other term is similar with
y taken first (move y up to front, reordering red and blue simultaneously,
hence with no sign). Continue recursively. The lemma `merge` doesn't even
keep track of the shuffles, just says that any property of the values closed
under binary addition and true on the merged paths (any permutation of
these red letters, with corresponding differences as blue letters) is
true on the original split paths.

**Diagonal kills path.** On full paths with red basis, the value is
constant, by automorphism transitivity. Now any diagonal pair of bases
is built out of length-one paths. Successively merging from the right,
its value is thus a positive multiple of this constant; if zero, the constant
is zero as well.

**Reduction to paths.** Say we're in the following situation with nonzero
value:

* Last blocks form a path p;
* Remaining (initial) blocks have equal span.

Starting with p empty, this is automatic (both words are bases). If initial
blocks are already empty, we're in the full path case. Otherwise we're going
to peel off a new path and merge it into p, thus reducing these blocks.

During peeling, we keep p fixed. We have:

* Some remaining nonempty initial blocks with equal span. Set x the head
  of the red one.
* Then a path t from x (initially empty).
* Then p.

In the common span, take the hyperplane H spanned by the remaining red
letters of the initial block other than x. Adapt the initial blue block to
H: keeping value nonzero we can arrange that all but one of its letters
span H. For as long as at least two are outside, their span meets H in some
valid vector; we can replace one of them by this vector as above. (Lean:
we grow a sub-block in H, treating two or more remaining letters the same
way whether each of them is in H or not.) Scale the single outlier so it's
x−z where z lies in H and either z is zero or it's valid.

Move x and x−z by permutations to bring them right before t. Now we have
smaller initial blocks (spanning H), and a path from z. If z is valid,
we can continue peeling: arrange that z heads the red initial block using
replacement. If zero, we're ready for the merge with p.
-/

public section

noncomputable section

/-! ## Word relations -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.RankSlope

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B H : Submodule F V} {x y z : V} {w l m r : List V}
variable {f : List V → ℚ}

structure TopRule (A B : Submodule F V) (f : List V → ℚ) : Prop where
  basis (w : List V) : f w ≠ 0 → Basis A B w
  closed (w : List V) : Valid A B w → δ f w = 0

namespace TopRule

variable (h : TopRule A B f)
include h

lemma zero (hw : ¬Basis A B w) : f w = 0 :=
  not_ne_iff.mp fun hn => hw (h.basis _ hn)

variable [FiniteDimensional F V]

private lemma repeated (l m r : List V) (x : V) :
    f (l ++ x :: (m ++ x :: r)) = 0 := by
  apply h.zero
  intro hw
  exact hw.back.notMem_span (mem_span _ (List.mem_append_right _ List.mem_cons_self))

lemma altern : Altern f := by
  intro l x y r
  by_cases hw : Basis A B (l ++ x :: y :: r)
  · obtain ⟨hl, hr⟩ := valid_append.mp hw.valid
    simp only [valid_cons] at hr
    have he := h.closed (l ++ x :: y :: x :: r)
      (hl.append (by simp only [valid_cons]; exact ⟨hr.1, hr.2.1, hr.1, hr.2.2⟩))
    rw [δ_append, δ_eq_zero, zero_add] at he
    · have he := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      rw [δ_cons, δ_cons, δ_cons, δ_eq_zero, sub_zero] at he
      · have he' := h.repeated l [] r x
        dsimp only [List.nil_append] at he'
        rw [he', zero_sub, sub_neg_eq_add] at he
        exact eq_neg_of_add_eq_zero_right he
      exact fun _ _ => h.repeated l [y] _ x
    exact fun _ _ => h.repeated _ [y] r x
  rw [h.zero hw, h.zero, neg_zero]
  exact fun h' => hw (h'.perm ((List.Perm.swap ..).append_left _))

lemma perm (hw : f w ≠ 0) (p : w.Perm l) : f l ≠ 0 :=
  fun he => hw (h.altern.perm p he)

/-- Redundant word relation local to the front block: inserting
`z` there, the faces omitting a letter of the rear block do not contribute. -/
lemma insert (hw : Basis A B (w ++ r)) (hz : z ∈ span A w) (hne : z ∉ A) :
    f (w ++ r) = δ (fun u => f (z :: (u ++ r))) w := by
  have he := h.closed _ (hw.valid.cons (hw.back.le hz) hne)
  rw [δ_cons, δ_append, δ_eq_zero (w := r), mul_zero, add_zero] at he
  · exact sub_eq_zero.mp he
  intro u _
  apply h.zero
  intro hu
  exact hu.notMem_span (span_mono le_rfl (List.subset_append_left ..) hz)

lemma replace (hn : f (w ++ r) ≠ 0) (hz : z ∈ span A w) (hne : z ∉ A) :
    ∃ w', w'.length + 1 = w.length ∧ span A (z :: w') = span A w ∧
      f ((z :: w') ++ r) ≠ 0 := by
  have hw := h.basis _ hn
  rw [h.insert hw hz hne] at hn
  have : ∃ w', Face w' w ∧ f ((z :: w') ++ r) ≠ 0 := by
    by_contra! hn'
    exact hn (δ_eq_zero hn')
  obtain ⟨w', hp, hn'⟩ := this
  refine ⟨w', hp.length, eq_of_rank_le ?_ ?_, hn'⟩
  · rw [span_cons', span_singleton_le]
    exact ⟨span_mono le_rfl hp.subset, hz⟩
  rw [← hw.front.2, ← (h.basis _ hn').front.2, List.length_cons, hp.length]

lemma scale (hw : Basis A B (x :: w)) (hz : z ∈ span A [x]) (hne : z ∉ A) :
    f (x :: w) = f (z :: w) := by
  simpa [δ_cons] using h.insert (w := [x]) hw hz hne

lemma neg (x : V) (w : List V) : f (-x :: w) = f (x :: w) := by
  have key (x) (hn : f (x :: w) ≠ 0) : f (x :: w) = f (-x :: w) :=
    h.scale (h.basis _ hn) (Submodule.neg_mem _ (mem_span_singleton A x))
      (by simpa using (h.basis _ hn).head)
  by_cases hn : f (x :: w) = 0
  · by_cases hn' : f (-x :: w) = 0
    · exact hn'.trans hn.symm
    simpa using key _ hn'
  exact (key _ hn).symm

omit h [FiniteDimensional F V] in
private lemma basis_sub :
    Basis A B ((x - y) :: y :: w) ↔ Basis A B (x :: y :: w) := by
  let C := span A (y :: w)
  have hy : y ∈ C := mem_span _ List.mem_cons_self
  have he : span C [x - y] = span C [x] := by
    refine eq_of_forall_ge_iff fun D => ?_
    rw [span_singleton_le, span_singleton_le]
    refine and_congr_right fun h => ⟨fun hz => ?_, fun hx => D.sub_mem hx (h hy)⟩
    exact sub_add_cancel x y ▸ D.add_mem hz (h hy)
  rw [Basis, Basis, span_cons' A (x - y), span_cons' A x, he]
  rfl

private lemma fork₀ (x y : V) (w : List V) :
    f (x :: y :: w) = f (x :: (y - x) :: w) + f ((x - y) :: y :: w) := by
  rw [h.altern.swap x (y - x)]
  by_cases hw : Basis A B (x :: y :: w)
  · have hz : x - y ∈ span A [x, y] :=
      (span A [x, y]).sub_mem (mem_span _ (by simp)) (mem_span _ (by simp))
    rw [← neg_sub x y, h.neg, add_comm, ← sub_eq_add_neg]
    simpa [δ_cons] using h.insert (w := [x, y]) hw hz (basis_sub.mpr hw).head
  have hx := mt basis_sub.mp hw
  have hy : ¬Basis A B ((y - x) :: x :: w) :=
    fun h => hw ((basis_sub.mp h).perm (.swap ..))
  rw [h.zero hw, h.zero hx, h.zero hy, neg_zero, add_zero]

/-- The two-term subdivision. -/
lemma fork (l : List V) (x : V) (m : List V) (y : V) (r : List V) :
    f (l ++ x :: (m ++ y :: r)) =
      f (l ++ x :: (m ++ (y - x) :: r)) +
      f (l ++ (x - y) :: (m ++ y :: r)) := by
  have hr (x y : V) :
      f (l ++ x :: (m ++ y :: r)) =
        (-1) ^ l.length * ((-1) ^ (l ++ m).length * f (x :: y :: ((l ++ m) ++ r))) := by
    rw [h.altern.rotate, ← List.append_assoc]
    rw [(h.altern.cons x).rotate]
  rw [hr x y, hr x (y - x), hr (x - y) y, h.fork₀, mul_add, mul_add]

/-! ## Adapting to a hyperplane -/

variable {C : Submodule F V}

private lemma adaptAux (ha : A ≤ H) (hc : H ≤ C) (hrk : rank C = rank H + 1)
    (hw : f ((w ++ m) ++ r) ≠ 0)
    (hc' : span A (w ++ m) = C) (hh : span A m ≤ H) :
    ∃ y t, span A t = H ∧ span H [y] = C ∧ f (y :: (t ++ r)) ≠ 0 := by
  induction hn : w.length generalizing w m with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hn
    rw [List.nil_append] at hc'
    have := rank_mono (hc' ▸ hh : C ≤ H)
    omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hn
      rw [List.singleton_append, span_cons'] at hc'
      have he : span A m = H := by
        refine eq_of_rank_le hh ?_
        have hle := rank_span_le (span A m) [y]
        rw [hc', hrk] at hle
        exact Nat.le_of_succ_le_succ hle
      rw [he] at hc'
      exact ⟨y, m, he, hc', hw⟩
    -- A line in the hyperplane coming from the not-yet-adapted block.
    have hi : A < span A w ⊓ H := by
      refine lt_of_le_not_ge (le_inf (le_span ..) ha) fun hle => ?_
      have he := rank_sup_inf (span A w) H
      have h₁ := rank_mono hle
      have hwb := (h.basis _ hw).front
      have he' := hwb.front.2
      have h₂ := rank_mono (sup_le (hc' ▸ hwb.back.le : span A w ≤ C) hc)
      omega
    obtain ⟨z, ⟨hz, hzh⟩, hne⟩ := exists_notMem hi
    rw [List.append_assoc] at hw
    obtain ⟨w', hl, he, hw'⟩ := h.replace hw hz hne
    have p : ((z :: w') ++ m).Perm (w' ++ z :: m) := List.perm_middle.symm
    rw [← List.append_assoc] at hw'
    apply ih (h.perm hw' (p.append_right r)) _ _ (by omega)
    · rw [← span_perm A p, span_append, he, ← span_append, hc']
    · rw [span_cons', span_singleton_le]
      exact ⟨hh, hzh⟩

/-- Adapt a front block to a hyperplane; normalize the outlier against a
prescribed vector `x`. -/
lemma adapt (hw : f (w ++ r) ≠ 0) (ha : A ≤ H)
    (hx : x ∉ H) (he : span A w = span H [x]) :
    ∃ z t, z ∈ H ∧ (z = 0 ∨ z ∉ A) ∧ span A t = H ∧
      f (t ++ (x - z) :: r) ≠ 0 := by
  obtain ⟨y, t, ht, hy, hn⟩ := h.adaptAux (w := w) (m := []) (r := r) ha (le_span ..)
    (rank_span_singleton hx) (by rwa [List.append_nil]) (by rwa [List.append_nil])
    (by rwa [span_nil])
  obtain ⟨b, hb⟩ := mem_span_singleton_iff.mp (hy.symm ▸ mem_span_singleton H x :
    x ∈ span H [y])
  suffices ∃ z ∈ H, (z = 0 ∨ z ∉ A) ∧ x - z ∈ span A [y] by
    obtain ⟨z, hz, hz', hm⟩ := this
    refine ⟨z, t, hz, hz', ht, h.perm ?_ List.perm_middle.symm⟩
    have hne : x - z ∉ A := fun h => hx (sub_add_cancel x z ▸ H.add_mem (ha h) hz)
    rwa [← h.scale (h.basis _ hn) hm hne]
  by_cases hz : x - b • y ∈ A
  · exact ⟨0, H.zero_mem, Or.inl rfl, by
      rw [sub_zero]
      exact mem_span_singleton_iff.mpr ⟨b, hz⟩⟩
  refine ⟨_, hb, Or.inr hz, ?_⟩
  rw [sub_sub_cancel]
  exact Submodule.smul_mem _ b (mem_span_singleton A y)

end TopRule

/-- Top closed cochains supported on bases are automatically alternating. -/
lemma altern_top [FiniteDimensional F V]
    (h : ∀ w, f w ≠ 0 → Basis A B w)
    (hd : ∀ w, Valid A B w → δ f w = 0) :
    Altern f := TopRule.altern (A := A) (B := B) ⟨h, hd⟩

end BSD.RankSlope

/-! ## Pair lemma -/

namespace BSD.RankSlope

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B : Submodule F V}

structure IsPair (A B : Submodule F V) (f : List V → List V → ℚ) : Prop where
  le : A ≤ B
  dleft (xs ys) : Valid A B xs → Valid A B ys → δ (fun zs => f zs ys) xs = 0
  dright (xs ys) : Valid A B xs → Valid A B ys → δ (f xs) ys = 0
  support (xs ys) : f xs ys ≠ 0 → Basis A B xs ∧ Basis A B ys
  symm (e : V ≃ₗ[F] V) : Fix e A → image e B = B →
    ∀ xs ys, f (xs.map e) (ys.map e) = f xs ys

namespace IsPair

private def pace (u : V) : List V → List V
  | [] => []
  | x :: xs => (x - u) :: pace x xs

private lemma pace_length (u : V) (xs : List V) : (pace u xs).length = xs.length := by
  induction xs generalizing u <;> simp_all [pace]

private lemma pace_map (e : V ≃ₗ[F] V) (u : V) (xs : List V) :
    pace (e u) (xs.map e) = (pace u xs).map e := by
  induction xs generalizing u <;> simp_all [pace]

variable [FiniteDimensional F V] {f : List V → List V → ℚ} (h : IsPair A B f)
include h

private lemma red (ys : List V) : TopRule A B (fun xs => f xs ys) where
  basis xs hn := (h.support xs ys hn).1
  closed xs hx := by
    by_cases hy : Valid A B ys
    · exact h.dleft xs ys hx hy
    exact δ_eq_zero fun _ _ => not_ne_iff.mp fun hn => hy (h.support _ _ hn).2.valid

private lemma blue (xs : List V) : TopRule A B (f xs) where
  basis ys hn := (h.support xs ys hn).2
  closed ys hy := by
    by_cases hx : Valid A B xs
    · exact h.dright xs ys hx hy
    exact δ_eq_zero fun _ _ => not_ne_iff.mp fun hn => hx (h.support _ _ hn).1.valid

private lemma rotate (l k m n : List V) (hlen : m.length = n.length) (x y : V) (r s : List V) :
    f (l ++ (m ++ x :: r)) (k ++ (n ++ y :: s)) =
    f (l ++ x :: (m ++ r)) (k ++ y :: (n ++ s)) := by
  have hr := ((h.red (k ++ (n ++ y :: s))).altern.append_left l).rotate m x r
  rw [hr, ((h.blue _).altern.append_left k).rotate n y s, ← mul_assoc, hlen, ← mul_pow]
  rw [neg_mul_neg, mul_one, one_pow, one_mul]

/-- The two-head step of path merging at branch point u. -/
private lemma split (l k : List V) (u x y : V) (xs ys : List V) :
    f (l ++ ((x :: xs) ++ y :: ys)) (k ++ (pace u (x :: xs) ++ pace u (y :: ys))) =
    f (l ++ x :: (xs ++ y :: ys)) (k ++ (x - u) :: (pace x xs ++ pace x (y :: ys))) +
    f (l ++ y :: ((x :: xs) ++ ys)) (k ++ (y - u) :: (pace y (x :: xs) ++ pace y ys)) := by
  simp only [pace, List.cons_append]
  rw [(h.blue _).fork, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  exact congrArg (_ + ·) (h.rotate l k (x :: xs) ((x - y) :: pace x xs)
    (by simp [pace_length]) y (y - u) ys (pace y ys))

/-- Two paths from a common branch point merge positively. -/
private lemma merge (P : ℚ → Prop) (add : ∀ a b, P a → P b → P (a + b))
    (l k : List V) (u : V) (xs ys : List V)
    (good : ∀ zs, (xs ++ ys).Perm zs → P (f (l ++ zs) (k ++ pace u zs))) :
    P (f (l ++ (xs ++ ys)) (k ++ (pace u xs ++ pace u ys))) := by
  induction xs generalizing l k u ys with
  | nil =>
    simpa [pace] using good _ (.refl _)
  | cons x xs ih =>
    induction ys generalizing l k u with
    | nil =>
      simpa [pace] using good _ (.refl _)
    | cons y ys ih' =>
      rw [h.split]
      apply add
      · have hi := ih (l ++ [x]) (k ++ [x - u]) x (y :: ys)
        simp only [List.append_assoc, List.singleton_append] at hi
        apply hi
        intro zs p
        simpa only [pace] using good _ (p.cons x)
      · have hi := ih' (l ++ [y]) (k ++ [y - u]) y
        simp only [List.append_assoc, List.singleton_append] at hi
        apply hi
        intro zs p
        simpa only [pace] using good _ (List.perm_middle.trans (p.cons y))

private lemma path_zero (diag : ∀ xs, f xs xs = 0) (w : List V) (hw : Basis A B w) :
    f w (pace 0 w) = 0 := by
  -- The diagonal is a positive multiple of the path.
  let P (a : ℚ) := ∃ n : ℕ, n ≠ 0 ∧ a = n * f w (pace 0 w)
  have add : ∀ a b, P a → P b → P (a + b) := by
    rintro _ _ ⟨n, hn, rfl⟩ ⟨m, hm, rfl⟩
    exact ⟨n + m, by omega, by rw [Nat.cast_add, add_mul]⟩
  suffices ∀ l xs, Basis A B (l ++ xs) → P (f (l ++ xs) (l ++ pace 0 xs)) by
    obtain ⟨n, hn, he⟩ := this w [] (by rwa [List.append_nil])
    rw [pace, diag] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hn)
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro xs hx
    simp only [List.nil_append] at hx ⊢
    refine ⟨1, one_ne_zero, ?_⟩
    obtain ⟨e, he, he', rfl⟩ := hw.transitive hx
    simpa only [← pace_map, map_zero, Nat.cast_one, one_mul] using h.symm e he he' w (pace 0 w)
  | append_singleton l x ih =>
    intro xs hx
    rw [List.append_assoc] at hx
    simpa [pace] using h.merge P add l l 0 [x] xs
      (fun _ p => ih _ (hx.perm (p.append_left l)))

private lemma peel (n : ℕ)
    (small : ∀ xs ys p, xs.length < n → span A xs = span A ys →
      f (xs ++ p) (ys ++ pace 0 p) = 0)
    (x : V) (xs ys t p : List V) (hx : xs.length < n)
    (he : span A (x :: xs) = span A ys) :
    f ((x :: xs) ++ (t ++ p)) (ys ++ (pace x t ++ pace 0 p)) = 0 := by
  induction hk : xs.length using Nat.strong_induction_on generalizing x xs ys t with
  | _ k ih =>
    by_contra hn
    have hxb := (h.support _ _ hn).1.front
    rw [span_cons'] at he
    obtain ⟨z, zs, hz, hz', he', hn'⟩ :=
      (h.blue _).adapt hn (le_span ..) hxb.notMem_span he.symm
    rw [List.cons_append] at hn'
    have hn'' : f (xs ++ ((x :: t) ++ p)) (zs ++ (pace z (x :: t) ++ pace 0 p)) ≠ 0 := by
      rw [pace, List.cons_append, List.cons_append]
      exact (h.red _).perm hn' List.perm_middle.symm
    obtain rfl | hne := hz'
    · exact hn'' (h.merge (· = 0) (by rintro _ _ rfl rfl; exact add_zero _)
        xs zs 0 (x :: t) p (fun _ _ => small _ _ _ hx he'.symm))
    obtain ⟨zs', hl, he'', hn'''⟩ := (h.red _).replace hn'' hz hne
    exact hn''' (ih zs'.length (by omega) z zs' zs (x :: t) (by omega)
      (he''.trans he'.symm) rfl)

private lemma reduce (diag : ∀ xs, f xs xs = 0)
    (xs ys p : List V) (he : span A xs = span A ys) :
    f (xs ++ p) (ys ++ pace 0 p) = 0 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs ys p with
  | _ n ih =>
    obtain _ | ⟨x, xs⟩ := xs
    · by_contra hn
      obtain ⟨hb, hb'⟩ := h.support _ _ hn
      have hl := hb'.length.trans hb.length.symm
      rw [List.nil_append, List.length_append, pace_length] at hl
      obtain rfl := List.length_eq_zero_iff.mp (by omega : ys.length = 0)
      exact hn (h.path_zero diag p hb)
    rw [List.length_cons] at hn
    simpa [pace] using h.peel n (fun _ _ _ lt e => ih _ lt _ _ _ e rfl)
      x xs ys [] p (by omega) he

/-- Diagonal detection for rational-valued invariant pairings satisfying the
word relations separately in each variable. -/
theorem zero (diag : ∀ xs, f xs xs = 0) (xs ys : List V) : f xs ys = 0 := by
  by_contra hn
  obtain ⟨hx, hy⟩ := h.support xs ys hn
  apply hn
  simpa [pace] using h.reduce diag xs ys [] (hx.1.trans hy.1.symm)

end IsPair
end BSD.RankSlope

end OAI.NumberTheory.BirchSwinnertonDyer
