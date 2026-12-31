module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Text
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Binder.Bind

/-!
# Reading on fewer vertices
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] {η : ℝ} {A : Set ℕ} {M : Roll F J} {spin : F.Spin}

variable {B : Set ℕ}

open scoped Classical in
def mask (B : Set ℕ) : pages S F J d →ₗ[R] pages S F J d :=
  LinearMap.pi fun x => if x ∈ B then LinearMap.proj x else 0

omit [Fintype J] in
lemma mask_in (u : pages S F J d) {x} (h : x ∈ B) :
    mask B u x = u x := by simp [mask,h]

omit [Fintype J] in
lemma mask_out (u : pages S F J d) {x} (h : x ∉ B) :
    mask B u x = 0 := by simp [mask,h]

lemma mask_fair {u : pages S F J d}
    (k : ∀ x ∈ B, Keeps (u x))
    (dotted : ∀ x ∈ B, ∀ n j, u x n j ∈ spin.dot ∅ (nest S d x n) 1)
    (ride : ∀ x y e, x ∈ B → y ∈ B → x ≠ y → Short η e →
      Ride S M d x y e (u x) (u y)) :
    Fair S η B M spin d (mask B u) where
  outside _ h := mask_out u h
  keeps x := by
    by_cases h : x ∈ B
    · rw [mask_in u h]; exact k x h
    · rw [mask_out u h]; exact (port ..).zero_mem
  dot x n j := by
    by_cases h : x ∈ B
    · rw [mask_in u h]; exact dotted x h n j
    · rw [mask_out u h]; exact Submodule.zero_mem _
  ride x y e hx hy := by
    rw [mask_in u hx, mask_in u hy]
    exact ride x y e hx hy

def readOn (h : B ⊆ A) :
    Volume S η A M spin d →ₗ[R] Volume S η B M spin d :=
  (mask B).restrict fun _ hu =>
    let h' := mem_volume.mp hu
    mask_fair (fun x _ => h'.keeps x) (fun x _ => h'.dot x)
      (fun x y e hx hy => h'.ride x y e (h hx) (h hy))

variable {x : ℕ}

lemma readOn_in (h : B ⊆ A) (hx : x ∈ B) (u : Volume S η A M spin d) :
    (readOn h u).val x = u.val x :=
  mask_in _ hx

lemma view_readOn (h : B ⊆ A) (hx : x ∈ B) (u : Volume S η A M spin d) (δ) :
    view x δ (readOn h u) = view x δ u := by
  funext j
  rw [view_apply, view_apply, read_apply, read_apply, readOn_in h hx]

lemma Volume.ext {u v : Volume S η A M spin d}
    (h : ∀ x ∈ A, u.val x = v.val x) : u = v := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ A
  · exact h x hx
  · rw [u.fair.outside x hx, v.fair.outside x hx]

/-- Raw reconstruction property. -/
structure Recovers (S : Finset (Place ℚ)) (η : ℝ) (M : Roll F J)
    (spin : F.Spin) (d : Shift (HD I K)) : Prop where
  unique {A : Set ℕ} {x} (hx : x ∈ A) {u v : Volume S η A M spin d} :
    u.val x = v.val x → u = v
  onto {A : Set ℕ} : A.Nontrivial → Function.Surjective
    (readOn (Set.subset_univ A) : Volume S η Set.univ M spin d →ₗ[R] _)

lemma Recovers.bijective (r : Recovers S η M spin d)
    (h : B ⊆ A) (hb : B.Nontrivial) :
    Function.Bijective (readOn h : Volume S η A M spin d →ₗ[R] _) := by
  constructor
  · intro u v e
    obtain ⟨x,hx,-⟩ := hb
    apply r.unique (h hx)
    rw [← readOn_in h hx, e, readOn_in h hx]
  · intro v
    obtain ⟨w,rfl⟩ := r.onto hb v
    refine ⟨readOn (Set.subset_univ A) w, Volume.ext (fun x hx => ?_)⟩
    rw [readOn_in h hx, readOn_in _ (h hx), readOn_in _ hx]

abbrev Leaf (S : Finset (Place ℚ)) (F : Fabric R (HD I K)) (J : Type)
    (d : Shift (HD I K)) (x : ℕ) := Port F J ∅ (nest S d x)

def Volume.leaf (u : Volume S η A M spin d) (x) : Leaf S F J d x :=
  ⟨u.val x, u.fair.keeps x⟩

def GoodLeaf (spin : F.Spin) {x} (u : Leaf S F J d x) : Prop :=
  ∀ n j, u.val n j ∈ spin.dot ∅ (nest S d x n) 1

def Related (η : ℝ) (M : Roll F J) {x y}
    (u : Leaf S F J d x) (v : Leaf S F J d y) : Prop :=
  ∀ e, Short η e → Ride S M d x y e u.val v.val

lemma Volume.rel (u : Volume S η A M spin d) (x) (hx : x ∈ A)
    (y) (hy : y ∈ A) (h : x ≠ y) :
    Related η M (u.leaf x) (u.leaf y) :=
  fun e => u.fair.ride x y e hx hy h

lemma Binder.recovers (b : Binder (Leaf S F J d) (GoodLeaf spin) (Related η M)) :
    Recovers S η M spin d where
  unique {A x} hx {u v} h := by
    apply Volume.ext
    intro y hy
    rcases eq_or_ne y x with rfl|ne
    · exact h
    have hx' : u.leaf x = v.leaf x := Subtype.ext h
    exact congrArg Subtype.val (b.unique ne (u.rel y hy x hx ne)
      (hx'.symm ▸ v.rel y hy x hx ne))
  onto {A} ha u := by
    obtain ⟨w,agree,good,rel⟩ := b.extend A ha u.leaf (fun x _ => u.fair.dot x) u.rel
    have f : Fair S η Set.univ M spin d (fun x => (w x).val) :=
      ⟨fun x h => (h trivial).elim, fun x => (w x).property, good,
        fun x y e _ _ ne => rel x y ne e⟩
    refine ⟨⟨_,f⟩,Volume.ext (fun x hx => ?_)⟩
    rw [readOn_in _ hx]
    exact congrArg Subtype.val (agree x hx)

namespace Recovers

variable (r : Recovers S η M spin d)

def extend (ha : A.Nontrivial) :
    Volume S η A M spin d ≃ₗ[R] Volume S η Set.univ M spin d :=
  (LinearEquiv.ofBijective _ (r.bijective (Set.subset_univ A) ha)).symm

lemma extend_here (ha : A.Nontrivial) (u : Volume S η A M spin d) (hx : x ∈ A) :
    (r.extend ha u).val x = u.val x :=
  (readOn_in (Set.subset_univ A) hx _).symm.trans
    (congrArg (fun w => w.val x) ((r.extend ha).symm_apply_apply u))

lemma extend_eq (ha : A.Nontrivial) (hb : B.Nontrivial)
    {u : Volume S η A M spin d} {v : Volume S η B M spin d}
    (hxa : x ∈ A) (hxb : x ∈ B) (h : u.val x = v.val x) :
    r.extend ha u = r.extend hb v := by
  apply r.unique (Set.mem_univ x)
  rw [r.extend_here _ _ hxa, r.extend_here _ _ hxb, h]

/-- View at any axis, even inactive: recover by unique extension. -/
def recover (ha : A.Nontrivial) (x δ) :
    Volume S η A M spin d →ₗ[R] J → (F.slot ∅ (glimpse S d x δ)).H 1 :=
  view x δ ∘ₗ (r.extend ha).toLinearMap

lemma recover_here (ha : A.Nontrivial) (hx : x ∈ A) (δ) :
    r.recover ha x δ = view x δ := by
  apply LinearMap.ext
  intro u
  funext j
  change read _ _ (r.extend ha u).val _ = read _ _ u.val _
  rw [read_apply, read_apply, r.extend_here _ _ hx]

lemma extend_readOn (ha : A.Nontrivial) (hb : B.Nontrivial) (h : B ⊆ A)
    (u : Volume S η A M spin d) :
    r.extend hb (readOn h u) = r.extend ha u := by
  obtain ⟨x,hx⟩ := hb.nonempty
  exact r.extend_eq hb ha hx (h hx) (readOn_in h hx _)

lemma recover_readOn (ha : A.Nontrivial) (hb : B.Nontrivial) (h : B ⊆ A)
    (u : Volume S η A M spin d) (x δ) :
    r.recover hb x δ (readOn h u) = r.recover ha x δ u :=
  congrArg (view x δ) (r.extend_readOn ha hb h u)

end Recovers

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
