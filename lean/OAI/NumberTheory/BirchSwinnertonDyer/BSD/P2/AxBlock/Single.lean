module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Block

/-! Single-axis blocks. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock

variable {A A' I J : Type}

def spot (i : I) : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => rfl⟩
@[simp] lemma spot_apply (i : I) (x : Unit) : spot i x = i := rfl
@[simp] lemma spot_trans (i : I) (e : I ↪ J) : (spot i).trans e = spot (e i) := rfl

/-- A single axis with minimal support. -/
@[instance_reducible]
def single (a : A) : AxBlock A Unit where
  k := spot a
  s := {a}
  mem _ := Set.mem_singleton _

@[simp] lemma single_k (a : A) : (single a).k = spot a := rfl
@[simp] lemma single_s (a : A) : (single a).s = {a} := rfl

lemma map_single (a : A) (f : A ↪ A') :
    (single a).map f = single (f a) := by
  ext <;> simp

lemma single_sub {a : A} {B : AxBlock A I} {i : I} (h : B.k i = a) :
    (single a).Sub (spot i) B := by
  subst a
  exact ⟨Set.singleton_subset_iff.mpr (B.mem i), fun _ => rfl⟩

/-- Just the axis at `i`. -/
abbrev only (B : AxBlock A I) (i : I) := single (B.k i)

lemma only_sub (B : AxBlock A I) (i : I) :
    (B.only i).Sub (spot i) B :=
  single_sub rfl

lemma only_disjoint (B : AxBlock A I) {i j : I} (h : i ≠ j) :
    Disjoint (B.only i).s (B.only j).s := by
  simpa [only] using B.k.injective.ne h

lemma Sub.only {B : AxBlock A I} {B' : AxBlock A J} {e : I ↪ J} (h : B.Sub e B')
    (i : I) : B'.only (e i) = B.only i := congrArg single (h.eq i)

/-- Restrict to a block of axes, also restricting to minimal support. -/
def select (B : AxBlock A I) (e : J ↪ I) : AxBlock A J := of (e.trans B.k)

@[simp] lemma select_k (B : AxBlock A I) (e : J ↪ I) :
    (B.select e).k = e.trans B.k := rfl

lemma select_sub (B : AxBlock A I) (e : J ↪ I) :
    (B.select e).Sub e B :=
  ⟨Set.range_subset_iff.mpr (fun _ => B.mem _), fun _ => rfl⟩

lemma only_select_disjoint (B : AxBlock A I) (e : J ↪ I) (i : I) (h : ∀ j, e j ≠ i) :
    Disjoint (B.only i).s (B.select e).s := by
  rw [only, single_s, Set.disjoint_singleton_left]
  rintro ⟨j,hj⟩
  exact h j (B.k.injective hj)

lemma select_disjoint (B : AxBlock A I) (e : J ↪ I) {K : Type} (e' : K ↪ I)
    (h : Disjoint (Set.range e) (Set.range e')) :
    Disjoint (B.select e).s (B.select e').s :=
  Set.disjoint_range_iff.mpr fun j k hjk =>
    Set.disjoint_range_iff.mp h j k (B.k.injective hjk)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock
