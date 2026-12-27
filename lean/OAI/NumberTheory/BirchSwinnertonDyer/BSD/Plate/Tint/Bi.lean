module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BladeTint

/-!
# Compatible bidegrees

Three algebra gradings `t` (total), `l`, `r` with compatible decompositions
and left + right = total degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tint

variable {A : Type} [Ring A] [Algebra ℂ A]

/-- Compatible bidegrees: common generating set. -/
structure Bi (t l r : Tint A) : Prop where
  split {P : A → Prop}
      (both : ∀ i j a, l.Deg i a → r.Deg j a → t.Deg (i+j) a → P a)
      (add : ∀ a b, P a → P b → P (a+b)) (a) : P a

namespace Bi
variable {t l r : Tint A} (g : Bi t l r)

/-- Bihomogeneous. Parameter `g` for attached total degree. -/
structure Both (g : Bi t l r) (i j : ℤ) (a : A) : Prop where
  left : l.Deg i a
  right : r.Deg j a

include g

lemma swap : Bi t r l :=
  ⟨fun both add => g.split (fun _ _ _ hl hr ht =>
    both _ _ _ hr hl (ht.congr (add_comm ..))) add⟩

lemma both_zero (i j) : g.Both i j 0 := ⟨l.deg_zero i,r.deg_zero j⟩
lemma both_one : g.Both 0 0 1 := ⟨l.deg_one,r.deg_one⟩

@[elab_as_elim] lemma induction {P : A → Prop}
    (both : ∀ i j a, g.Both i j a → P a)
    (add : ∀ a b, P a → P b → P (a+b)) (a) : P a :=
  g.split (fun _ _ _ hl hr _ => both _ _ _ ⟨hl,hr⟩) add a

lemma comm (i j a) : l.part i (r.part j a) = r.part j (l.part i a) := by
  induction a using g.induction with
  | add => simp [*]
  | both k m a h =>
    simp only [h.left.part,h.right.part]
    split_ifs <;> simp [h.left.part,h.right.part, *]

lemma left_total (i k a) : l.part i (t.part k a) = t.part k (l.part i a) := by
  revert a; refine g.split ?_ ?_
  · intro p q a hl _ ht
    simp only [hl.part,ht.part]
    split_ifs <;> simp [hl.part,ht.part, *]
  · intros; simp [*]

lemma right_total (j k a) : r.part j (t.part k a) = t.part k (r.part j a) :=
  g.swap.left_total ..

lemma fuse (i j a) : l.part i (r.part j a) = t.part (i+j) (l.part i a) := by
  rw [g.comm]
  revert a; refine g.split ?_ ?_
  · intro p q a hl hr ht
    rw [hl.part]
    split
    · subst p; rw [hr.part,ht.part]; simp
    · simp
  · intros; simp [*]

lemma fuse' (i j a) : l.part i (r.part j a) = t.part (i+j) (r.part j a) := by
  rw [g.comm, g.swap.fuse, add_comm j i]

variable {i j k p q : ℤ} {a b : A}

lemma both_part (i j a) : g.Both i j (l.part i (r.part j a)) :=
  ⟨l.deg_part .., by rw [g.comm]; exact r.deg_part ..⟩

namespace Both
variable {g}

lemma degree (ha : g.Both i j a) : t.Deg (i+j) a := by
  simpa only [deg_iff,ha.left.eq,ha.right.eq] using (g.fuse i j a).symm

lemma swap (ha : g.Both i j a) : g.swap.Both j i a := ⟨ha.right,ha.left⟩

lemma congr (ha : g.Both i j a) (h : i = p) (e : j = q) : g.Both p q a :=
  h ▸ e ▸ ha

lemma add (ha : g.Both i j a) (hb : g.Both i j b) : g.Both i j (a+b) :=
  ⟨ha.left.add hb.left,ha.right.add hb.right⟩

lemma neg (ha : g.Both i j a) : g.Both i j (-a) :=
  ⟨ha.left.neg,ha.right.neg⟩

lemma sub (ha : g.Both i j a) (hb : g.Both i j b) : g.Both i j (a-b) :=
  ⟨ha.left.sub hb.left,ha.right.sub hb.right⟩

lemma smul (ha : g.Both i j a) (c : ℂ) : g.Both i j (c • a) :=
  ⟨ha.left.smul _,ha.right.smul _⟩

lemma mul (ha : g.Both i j a) (hb : g.Both p q b) : g.Both (i+p) (j+q) (a*b) :=
  ⟨ha.left.mul hb.left,ha.right.mul hb.right⟩

lemma pow (ha : g.Both i j a) (n : ℕ) : g.Both (n*i) (n*j) (a^n) :=
  ⟨ha.left.pow n,ha.right.pow n⟩

end Both

lemma both_sum {ι : Type*} {s : Finset ι} {v : ι → A} (h : ∀ n ∈ s, g.Both i j (v n)) :
    g.Both i j (∑ n ∈ s, v n) :=
  ⟨l.deg_sum (fun n hn => (h n hn).left),r.deg_sum (fun n hn => (h n hn).right)⟩

lemma of_left (ha : l.Deg i a) (j) : g.Both i j (r.part j a) := by
  have h := g.both_part i j a
  rwa [g.comm,ha.eq] at h

lemma of_right (ha : r.Deg j a) (i) : g.Both i j (l.part i a) :=
  (g.swap.of_left ha i).swap

lemma right_of_left (ha : l.Deg i a) (j) : r.part j a = t.part (i+j) a := by
  have h := g.fuse i j a
  rwa [g.comm,ha.eq] at h

lemma left_of_right (ha : r.Deg j a) (i) : l.part i a = t.part (i+j) a := by
  simpa [add_comm j i] using g.swap.right_of_left ha i

lemma both_of_left (ha : l.Deg i a) (ht : t.Deg (i+j) a) : g.Both i j a :=
  ⟨ha,(g.right_of_left ha j).trans ht.eq⟩

lemma both_of_right (ha : r.Deg j a) (ht : t.Deg (i+j) a) : g.Both i j a :=
  ⟨(g.left_of_right ha i).trans ht.eq, ha⟩

lemma left_right_of_total (ha : t.Deg k a) (i) : l.part i a = r.part (k-i) a := by
  have h := (g.fuse i (k-i) a).symm.trans (g.fuse' i (k-i) a)
  rwa [show i + (k-i) = k by omega, ← g.left_total, ← g.right_total, ha.eq] at h

lemma of_total (ha : t.Deg k a) (i) : g.Both i (k-i) (l.part i a) :=
  ⟨l.deg_part .., by rw [g.left_right_of_total ha]; exact r.deg_part ..⟩

lemma part_of_left (ha : l.Deg i a) (k) : l.Deg i (t.part k a) := by
  rw [deg_iff, g.left_total, ha.eq]

lemma right_high (h : l.High p a) (j) : l.High p (r.part j a) :=
  fun i hi => by rw [g.comm,h _ hi,map_zero]

lemma total_high (h : l.High p a) (k) : l.High p (t.part k a) :=
  fun i hi => by rw [g.left_total,h _ hi,map_zero]

lemma high_inter (ha : l.High i a) (hb : r.High j a) : t.High (i+j) a := by
  intro k hk
  apply l.part_ext
  intro p
  rw [map_zero]
  rcases lt_or_ge p i with h|h
  · rw [g.left_total,ha _ h,map_zero]
  · rw [g.left_right_of_total (t.deg_part ..), g.right_total, hb _ (by omega), map_zero]

lemma part_inter (ha : l.High i a) (hb : r.High j a) : t.part (i+j) a = l.part i (r.part j a) := by
  rw [g.fuse]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact g.high_inter ha.sub_part (hb.sub (g.swap.right_high hb _)) _ (by omega)

lemma high_total (ha : l.High i a) : t.High i a := by
  simpa using g.high_inter ha (r.high_of_nonpos le_rfl a)

lemma high_iff_of_right (ha : r.Deg j a) : l.High i a ↔ t.High (i+j) a :=
  ⟨fun h => g.high_inter h ha.high,
   fun h p hp => by rw [g.left_of_right ha]; exact h _ (by omega)⟩

lemma both_inter (ha : l.High i a) (hb : r.High j a) (hc : t.Deg (i+j) a) :
    g.Both i j a := by rw [← hc.eq,g.part_inter ha hb]; exact g.both_part ..

lemma induction_left {P : A → Prop}
    (both : ∀ j a, g.Both i j a → P a)
    (add : ∀ a b, l.Deg i a → l.Deg i b → P a → P b → P (a+b))
    (ha : l.Deg i a) : P a := by
  rw [← ha.eq]
  clear ha
  induction a using r.induction with
  | deg j a hr => exact both _ _ (g.of_right hr _)
  | add a b x y => rw [map_add]; exact add _ _ (l.deg_part ..) (l.deg_part ..) x y

section Map

variable {B : Type} [Ring B] [Algebra ℂ B] (u : Tint B)
    {H : Type*} [FunLike H A B] [AddMonoidHomClass H A B]

lemma map_left_shift (f : H) (k)
    (h : ∀ p q x, g.Both p q x → u.Deg (p+k) (f x)) (i) (a) :
    f (l.part i a) = u.part (i+k) (f a) :=
  l.map_part_shift u f k (fun p _ => g.induction_left (P := fun x => u.Deg (p+k) (f x))
    (h p) (fun _ _ _ _ e d => by rw [map_add]; exact e.add d)) i a

lemma map_left (f : H) (h : ∀ p q x, g.Both p q x → u.Deg p (f x)) (i) (a) :
    f (l.part i a) = u.part i (f a) := by
  simpa using g.map_left_shift u f 0 (by simpa using h) i a

variable {u} {l' r' : Tint B} (d : Bi u l' r')

include d in
lemma map_right_of_total (f : H) (p q)
    (hl : ∀ i a, f (l.part i a) = l'.part (i+p) (f a))
    (ht : ∀ i a, f (t.part i a) = u.part (i+(p+q)) (f a)) (j) (a) :
    f (r.part j a) = r'.part (j+q) (f a) := by
  refine g.swap.map_left_shift _ _ _ (fun k i x h => ?_) j a
  have h₁ : l'.Deg (i+p) (f x) := by rw [deg_iff,← hl,h.right.eq]
  apply (d.both_of_left h₁ _).right
  rw [show i+p+(k+q) = k+i+(p+q) by omega, deg_iff, ← ht,h.degree.eq]

end Map

omit g

/-- Check on the projectors. -/
lemma of_parts
    (comm : ∀ i j a, l.part i (r.part j a) = r.part j (l.part i a))
    (tot : ∀ i j a, t.Deg (i+j) (l.part i (r.part j a))) :
    Bi t l r := by
  constructor
  intro P both add
  refine r.induction (fun j x hx => ?_) add
  rw [← hx.eq]
  clear hx
  induction x using l.induction with
  | add => rw [map_add]; exact add _ _ ‹_› ‹_›
  | deg i x hx =>
    have e : l.Deg i (r.part j x) := by rw [deg_iff,comm,hx.eq]
    exact both i j _ e (r.deg_part j x) (by rw [← e.eq]; exact tot ..)

lemma pi {ι : Type} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℂ (R i)]
    {t l r : ∀ i, Tint (R i)} (h : ∀ i, Bi (t i) (l i) (r i))
    {ht hl hr} : Bi (Tint.pi t ht) (Tint.pi l hl) (Tint.pi r hr) :=
  of_parts (fun _ _ _ => funext fun i => (h i).comm ..)
    (fun _ _ _ => funext fun i => ((h i).both_part ..).degree.eq)

end Bi

/-! ### Supplements: homogeneous basis -/

open Module

variable (t : Tint A) {ι : Type*} (b : Basis ι ℂ A) (d : ι → ℤ)
    (hb : ∀ j, t.Deg (d j) (b j)) {i : ℤ} {a : A}

include hb

lemma repr_part (i a j) :
    b.repr (t.part i a) j = if i = d j then b.repr a j else 0 := by
  classical
  have e : (b.coord j).comp (t.part i) = if i = d j then b.coord j else 0 := by
    refine b.ext (fun k => ?_)
    rw [LinearMap.comp_apply,(hb k).part]
    obtain rfl|ne := eq_or_ne k j
    · split <;> simp
    · split_ifs <;> simp [Basis.repr_self,ne]
  rw [← Basis.coord_apply, ← LinearMap.comp_apply,e]
  split <;> rfl

lemma deg_iff_repr : t.Deg i a ↔ ∀ j, i ≠ d j → b.repr a j = 0 := by
  rw [deg_iff,b.ext_elem_iff]
  simp only [t.repr_part b d hb]
  exact forall_congr' fun j => by split <;> simp [*,eq_comm]

lemma part_zero_iff_repr : t.part i a = 0 ↔ ∀ j, i = d j → b.repr a j = 0 := by
  rw [b.ext_elem_iff]
  simp [t.repr_part b d hb]

lemma high_iff_repr : t.High i a ↔ ∀ j, d j < i → b.repr a j = 0 := by
  simp only [High,t.part_zero_iff_repr b d hb]
  exact ⟨fun h j hj => h _ hj j rfl, fun h _ hk j e => h j (e ▸ hk)⟩

lemma bound_of_basis {s : Finset ℤ} (h : ∀ j, d j ∈ s) : t.Bound s :=
  fun _ hi _ => (t.part_zero_iff_repr b d hb).mpr fun j e => (hi (e ▸ h j)).elim

omit hb

lemma Bound.mono {s u : Finset ℤ} {t : Tint A} (h : t.Bound s) (e : s ⊆ u) :
    t.Bound u := fun _ hi => h _ (fun hs => hi (e hs))

lemma zero_of_high {s : Finset ℤ} (h : t.Bound s) (ha : t.High i a) (hi : ∀ j ∈ s, j < i) :
    a = 0 := by
  apply t.part_ext
  intro j
  rw [map_zero]
  by_cases e : j ∈ s
  · exact ha j (hi j e)
  · exact h j e a

lemma ext {u v : Tint A} (h : ∀ i a, u.part i a = v.part i a) : u = v := by
  have : u.part = v.part := funext fun i => LinearMap.ext (h i)
  cases u; cases v; cases this; rfl

lemma ext_deg {u v : Tint A} (h : ∀ i a, u.Deg i a → v.Deg i a) : u = v :=
  ext (u.map_part v (LinearMap.id : A →ₗ[ℂ] A) h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tint
