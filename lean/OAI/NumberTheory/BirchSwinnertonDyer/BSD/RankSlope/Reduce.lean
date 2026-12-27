module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Alternate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Lin
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

open Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B C D : Submodule F V} {x y : V} {w u : List V} {e : V ≃ₗ[F] V}

/-- Full span and no coloop; equivalently deleting any letter leaves a spanning word,
and excluding the empty word unless A=B.

We use inequalities instead of equality here and in Tight; with valid words it is the same.
-/
structure Dense (A B : Submodule F V) (w : List V) : Prop where
  full : B ≤ span A w
  faces : ∀ ⦃u⦄, Face u w → B ≤ span A u

/-- Cochain descends to orbits of automorphisms fixing A. Values on invalid words ignored. -/
def Invariant (A B : Submodule F V) (f : List V → ℚ) : Prop :=
  ∀ ⦃e : V ≃ₗ[F] V⦄, Fix e A → image e B = B → ∀ ⦃w⦄, Valid A B w → f (w.map e) = f w

/-- Reduced cochains: invariant, alternating, only see dense words. -/
structure Reduced (A B : Submodule F V) (f : List V → ℚ) : Prop where
  inv : Invariant A B f
  alt : Altern f
  support : ∀ ⦃w⦄, Valid A B w → f w ≠ 0 → Dense A B w

def At (A B : Submodule F V) (k : ℕ) (f g : List V → ℚ) : Prop :=
  ∀ ⦃w⦄, Valid A B w → w.length = k → f w = g w

def ClosedAt (A B : Submodule F V) (k : ℕ) (f : List V → ℚ) : Prop :=
  ∀ ⦃w⦄, Valid A B w → w.length = k+1 → δ f w = 0

/-- Invariant cohomology vanishes. -/
def Vanishes (A B : Submodule F V) (k : ℕ) : Prop :=
  ∀ ⦃f⦄, Invariant A B f → ClosedAt A B k f →
    ∃ g, Invariant A B g ∧ At A B k (δ g) f

variable {f g : List V → ℚ} {k : ℕ}

lemma Valid.face (h : Valid A B w) (t : Face u w) : Valid A B u := h.subset t.subset

lemma valid_perm (p : w.Perm u) : Valid A B w ↔ Valid A B u :=
  ⟨fun h ↦ h.subset p.symm.subset, fun h ↦ h.subset p.subset⟩

lemma valid_map (he : Fix e A) (he' : image e B = C) : Valid A C (w.map e) ↔ Valid A B w :=
  by simpa only [he.image, he'] using (valid_image (w:=w) (e:=e) (A:=A) (B:=B))

lemma Invariant.add (h : Invariant A B f) (h' : Invariant A B g) :
    Invariant A B (fun w ↦ f w + g w) :=
  fun _ he he' _ hw ↦ congrArg₂ _ (h he he' hw) (h' he he' hw)

lemma Invariant.sub (h : Invariant A B f) (h' : Invariant A B g) :
    Invariant A B (fun w ↦ f w - g w) :=
  fun _ he he' _ hw ↦ congrArg₂ _ (h he he' hw) (h' he he' hw)

lemma Invariant.cob (h : Invariant A B f) : Invariant A B (δ f) := by
  intro e he he' w hw
  rw [δ_map]
  exact δ_congr fun _ t ↦ h he he' (hw.face t)

lemma Invariant.average (h : Invariant A B f) : Invariant A B (alt f) := by
  intro e he he' w hw
  rw [alt_map]
  exact alt_congr fun _ p ↦ h he he' (hw.subset p.subset)

lemma Invariant.hom (h : Invariant A B f) (n : ℕ) : Invariant A B (Average.hom n f) := by
  intro e he he' w hw
  rw [Average.hom_map, ← sub_eq_zero, ← Average.hom_sub]
  exact Average.hom_zero _ _ _ fun _ s _ ↦ sub_eq_zero.mpr (h he he' (hw.subset s))

lemma At.average (h : At A B k f g) : At A B k (alt f) (alt g) :=
  fun _ hw l ↦ alt_congr fun _ p ↦ h (hw.subset p.subset) (p.length_eq.trans l)

lemma At.cob (h : At A B k f g) : At A B (k+1) (δ f) (δ g) :=
  fun _ hw l ↦ δ_congr fun _ t ↦ h (hw.face t) (Nat.succ.inj (t.length.trans l))

lemma ClosedAt.average (h : ClosedAt A B k f) : ClosedAt A B k (alt f) := by
  intro w hw l
  rw [← alt_δ]
  exact (At.average (g:=fun _ ↦ 0) h hw l).trans (Altern.zero.fixed w)

namespace Fresh

def point (S B : Submodule F V) : V :=
  if h : S < B then (exists_notMem h).choose else 0

/-- Insertion of a letter outside the current span if possible. -/
def cone (A B : Submodule F V) (f : List V → ℚ) (w : List V) : ℚ :=
  if span A w < B then f (point (span A w) B :: w) else 0

lemma eq_zero (h : B ≤ span A w) (f : List V → ℚ) : cone A B f w = 0 :=
  _root_.ite_eq_right (not_lt_of_ge h)

lemma alternating (h : Altern f) : Altern (cone A B f) := by
  unfold cone
  intro l x y r
  dsimp only
  rw [span_perm A ((List.Perm.swap y x r).append_left l)]
  split
  · exact h (_ :: l) x y r
  · rw [neg_zero]

lemma support (h : ∀ ⦃u⦄, Valid A B u → u.length = w.length + 1 → f u ≠ 0 → Dense A B u)
    (hw : Valid A B w) : cone A B f w = 0 := by
  unfold cone
  split
  · rename_i hl
    rw [point, _root_.dite_eq_left hl]
    obtain ⟨hx,hx'⟩ := (exists_notMem hl).choose_spec
    by_contra n
    exact hl.not_ge ((h (hw.cons hx (fun ha ↦ hx' (le_span _ _ ha))) rfl n).faces (.head ..))
  · rfl

variable [FiniteDimensional F V] (hAB : A ≤ B) (h : Invariant A B f)
include hAB h

lemma eval (hw : Valid A B w) (hx : x ∈ B) (hx' : x ∉ span A w) :
    cone A B f w = f (x :: w) := by
  have lt := lt_of_le_not_ge (hw.span_le hAB) (fun he ↦ hx' (he hx))
  obtain ⟨hy,hy'⟩ := (exists_notMem lt).choose_spec
  obtain ⟨e,he,he',ex⟩ := transitive hx hy hx' hy'
  have t := h ((fix_span.mp he).1) he' (hw.cons hx (fun ha ↦ hx' (le_span _ _ ha)))
  rw [List.map_cons, ex, (fix_span.mp he).2] at t
  rw [cone, _root_.ite_eq_left lt, point, _root_.dite_eq_left lt]
  exact t

lemma invariant : Invariant A B (cone A B f) := by
  intro e he he' w hw
  have hs : image e (span A w) = span A (w.map e) := by rw [image_span, he.image]
  rcases (hw.span_le hAB).eq_or_lt with eq|lt
  · rw [eq, he'] at hs
    rw [eq_zero hs.le, eq_zero eq.ge]
  · obtain ⟨x,hx,hx'⟩ := exists_notMem lt
    have hyn : e x ∉ span A (w.map e) := by rw [← hs, apply_mem_image]; exact hx'
    rw [eval hAB h ((valid_map he he').mpr hw) (image_le.mp he'.le x hx) hyn,
        eval hAB h hw hx hx', ← List.map_cons]
    exact h he he' (hw.cons hx (fun ha ↦ hx' (le_span _ _ ha)))

variable (ha : Altern f)
include ha

/- Two fresh letters cancel. -/

lemma cone_fresh (hw : Valid A B w) (hx : x ∈ B) (hx' : x ∉ span A w) :
    cone A B f (x :: w) = 0 := by
  have hw' := hw.cons hx (fun ha ↦ hx' (le_span _ _ ha))
  rcases (hw'.span_le hAB).eq_or_lt with eq|lt
  · exact eq_zero eq.ge _
  obtain ⟨y,hy,hy'⟩ := exists_notMem lt
  rw [eval hAB h hw' hy hy']
  obtain ⟨v,hv⟩ := exists_basis (span_singleton_le.mpr ⟨lt.le, hy⟩)
  have basis : Basis (span A w) B (x :: y :: v) := by
    rw [basis_cons, ← span_cons', basis_cons]; exact ⟨hx',hy',hv⟩
  obtain ⟨e,he,he',eq⟩ := (basis.perm (.swap ..)).transitive basis
  simp only [List.map_cons, List.cons.injEq] at eq
  have t := h (fix_span.mp he).1 he' (hw'.cons hy (fun ha ↦ hy' (le_span _ _ ha)))
  rw [List.map_cons, List.map_cons, eq.1, eq.2.1, (fix_span.mp he).2, ha.swap] at t
  exact neg_eq_self.mp t

end Fresh

/-- Project alternating cochains further to reduced cochains. -/
def reduce (A B : Submodule F V) (f : List V → ℚ) (w : List V) : ℚ :=
  f w - δ (Fresh.cone A B f) w - Fresh.cone A B (δ f) w

variable [FiniteDimensional F V]

lemma reduced (hAB : A ≤ B) (hi : Invariant A B f) (ha : Altern f) : Reduced A B (reduce A B f) := by
  have ar : Altern (reduce A B f) :=
    (ha.sub (Fresh.alternating ha).cob).sub (Fresh.alternating ha.cob)
  refine ⟨(hi.sub (Fresh.invariant hAB hi).cob).sub (Fresh.invariant hAB hi.cob), ar, ?_⟩
  intro w hw n
  have hs : B ≤ span A w := by
    by_contra ns
    obtain ⟨x,hx,hx'⟩ := exists_notMem (lt_of_le_not_ge (hw.span_le hAB) ns)
    apply n
    rw [reduce, Fresh.eval hAB hi.cob hw hx hx', δ_cons]
    rw [δ_congr (fun u t ↦ Fresh.eval hAB hi (hw.face t) hx
      (fun h ↦ hx' (span_mono le_rfl t.subset h))), sub_self]
  refine ⟨hs, ?_⟩
  intro u t
  by_contra ns
  obtain ⟨x,p⟩ := t.apart
  have hx := (valid_cons.mp ((valid_perm p).mp hw)).1.1
  rw [span_perm A p] at hs
  have hx' : x ∉ span A u := by
    intro he
    rw [span_cons', span_singleton_of_mem he] at hs
    contradiction
  apply n
  apply ar.perm p
  rw [reduce, Fresh.eq_zero hs, δ_cons, Fresh.eval hAB hi (hw.face t) hx hx',
      δ_eq_zero, sub_zero, sub_zero, sub_self]
  intro v t'
  exact Fresh.cone_fresh hAB hi ha ((hw.face t).face t') hx
    (fun h ↦ hx' (span_mono le_rfl t'.subset h))

/- Reducing preserves a target coboundary already supported on dense words. -/
omit [FiniteDimensional F V] in
lemma reduce_preserves (h : ∀ ⦃w⦄, Valid A B w → w.length = k → δ f w ≠ 0 → Dense A B w) :
    At A B k (δ (reduce A B f)) (δ f) := by
  intro w hw l
  unfold reduce
  rw [δ_sub, δ_sub, δ_square, sub_zero, sub_eq_self]
  exact δ_eq_zero fun u t ↦ Fresh.support (fun _ hv lv ↦ h hv (lv.trans (t.length.trans l)))
    (hw.face t)

/-- Given exactness, can choose reduced primitives. -/
lemma Vanishes.reduced (hAB : A ≤ B) (h : Vanishes A B k) (hf : Reduced A B f)
    (hc : ClosedAt A B k f) : ∃ g, Reduced A B g ∧ At A B k (δ g) f := by
  obtain ⟨g,hg,e⟩ := h hf.inv hc
  have e' : At A B k (δ (alt g)) f := by
    intro w hw l
    rw [← alt_δ, e.average hw l, hf.alt.fixed]
  refine ⟨_, RankSlope.reduced hAB hg.average (altern_alt g), ?_⟩
  intro w hw l
  rw [reduce_preserves _ hw l, e' hw l]
  intro u hu lu
  rw [e' hu lu]
  exact hf.support hu

/-- To show exactness, it suffices to construct primitives for reduced cocycles. -/
lemma Vanishes.mk (hAB : A ≤ B)
    (h : ∀ f, Reduced A B f → ClosedAt A B k f → ∃ g, Invariant A B g ∧ At A B k (δ g) f) :
    Vanishes A B k := by
  intro f hi hc
  have e₁ : At A B k (reduce A B (alt f)) (fun w ↦ alt f w - δ (Fresh.cone A B (alt f)) w) := by
    intro w hw l
    dsimp only
    rw [reduce, Fresh.support _ hw, sub_zero]
    intro u hu lu n
    exact False.elim (n (hc.average hu (l ▸ lu)))
  have c₁ : ClosedAt A B k (reduce A B (alt f)) := by
    intro w hw l
    rw [e₁.cob hw l, δ_sub, hc.average hw l, δ_square, sub_zero]
  obtain ⟨g,hg,e⟩ := h _ (RankSlope.reduced hAB hi.average (altern_alt f)) c₁
  refine ⟨_, (hg.add (Fresh.invariant hAB hi.average)).add (hi.hom (k-1)), ?_⟩
  intro w hw l
  rw [δ_add, δ_add, e hw l, e₁ hw l, sub_add_cancel]
  have t := Average.hom_δ f k w l
  rw [Average.hom_zero, eq_comm, sub_eq_zero] at t
  · rw [← t, add_sub_cancel]
  · exact fun u s lu ↦ hc (hw.subset s) (l ▸ lu)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
