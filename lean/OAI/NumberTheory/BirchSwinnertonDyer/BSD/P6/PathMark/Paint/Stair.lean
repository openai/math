module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Table
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Sparsification by staircase contraction

The alternating sum in `check` vanishes when the number of independently
varied coordinates exceeds the vertical homological degree.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

/-- Chaotic tuples. -/
@[ext] structure Lot (n : ℕ) (α : Type) : Type 1 where
  atI : Fin n → α

namespace Lot

open Rail

variable {α : Type} {n k : ℕ} {d : ℤ}

instance : Category.{0} (Lot n α) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

def chaos {C : Type*} [Category* C] (f : C → Lot n α) : C ⥤ Lot n α where
  obj := f
  map _ := ()

theorem chaos_ext {C : Type*} [Category* C] {F G : C ⥤ Lot n α}
    (h : ∀ x i, (F.obj x).atI i = (G.obj x).atI i) : F = G :=
  CategoryTheory.Functor.ext (fun x => Lot.ext (funext (h x))) (fun _ _ _ => rfl)

def place (f : α → α) : Lot n α ⥤ Lot n α :=
  chaos fun x => ⟨f ∘ x.atI⟩

def quiet (p : Wire k ⥤ Lot n α) (i : Fin n) : Prop :=
  ∀ v w, (p.obj v).atI i = (p.obj w).atI i

/-- Row subspace: spanned by tiles each varying on at most d axes. -/
def sparse (d : ℤ) : Submodule ℚ (Row (Lot n α)) :=
  Submodule.span ℚ {x | ∃ k, ∃ p : Wire k ⥤ Lot n α, ∃ t : Finset (Fin n),
    (t.card : ℤ) ≤ d ∧ (∀ i ∉ t, quiet p i) ∧ dab p = x}


theorem sparse_le (s : Submodule ℚ (Row (Lot n α)))
    (h : ∀ k (p : Wire k ⥤ Lot n α) (t : Finset (Fin n)),
      (t.card : ℤ) ≤ d → (∀ i ∉ t, quiet p i) → dab p ∈ s) : sparse d ≤ s := by
  rw [sparse, Submodule.span_le]
  rintro _ ⟨k,p,t,a,b,rfl⟩; exact h k p t a b

def cut (b : Lot n α) (i : ℕ) : Lot n α ⥤ Lot n α :=
  chaos fun x => ⟨fun j => if j.val < i then x.atI j else b.atI j⟩

def pole : Rail → ℕ
  | west => 0
  | east => 1

def riser (b : Lot n α) (i : Fin n) : Rail × Lot n α ⥤ Lot n α :=
  chaos fun y => (cut b (i.val + pole y.1)).obj y.2

/-- Walk towards a tuple from the base, one coordinate per riser. -/
def stair (b : Lot n α) : Row (Lot n α) →ₗ[ℚ] Row (Lot n α) :=
  ∑ i : Fin n, (push (riser b i)).comp (cross (edge Rail.span))

theorem at_stair (b : Lot n α) {x} (hx : At d x) : At (d+1) (stair b x) := by
  rw [stair, LinearMap.sum_apply, add_comm]
  exact At.sum fun _ _ => ((at_edge _).cross hx).push _

theorem stair_bd (b : Lot n α) (x) :
    x - bd (stair b x) = push ((Functor.const _).obj b) x + stair b (bd x) := by
  suffices bd (stair b x) + stair b (bd x) = x - push ((Functor.const _).obj b) x by
    rw [add_comm, ← sub_eq_iff_eq_add, sub_right_comm, this.symm, add_sub_cancel_left]
  rw [stair, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
  let f := fun i => push (cut b i) x
  calc
    _ = ∑ i : Fin n, (f (i+1 : ℕ) - f i) := Finset.sum_congr rfl fun i _ => by
      simp [← push_bd, bd_cross (at_edge Rail.span), point_cross, push_push, crimp]
      rfl
    _ = f n - f 0 := (Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i) n).trans
      (Finset.sum_range_sub f n)
    _ = _ := by
      have h : cut b 0 = (Functor.const _).obj b := chaos_ext (fun x i => by simp [cut,chaos])
      have g : cut b n = 𝟭 _ := chaos_ext (fun x i => by simp [cut,chaos])
      simp [f,h,g]

theorem stair_place (f : α → α) (b : Lot n α) (x) :
    push (place f) (stair b x) = stair ((place f).obj b) (push (place f) x) := by
  simp only [stair, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [push_push]
  conv_rhs => rw [← push_id (edge _), cross_push, push_push]
  congr 2
  apply chaos_ext; intro y j
  simp [riser, cut, chaos, place, apply_ite f]

theorem stair_sparse (b : Lot n α) {x} (hx : x ∈ sparse (d-1)) :
    stair b x ∈ sparse d := by
  refine sparse_le ((sparse d).comap (stair b)) ?_ hx
  intro k p t ht hp
  rw [Submodule.mem_comap, stair, LinearMap.sum_apply]
  apply Submodule.sum_mem; intro i _
  rw [LinearMap.comp_apply, edge, cross_dab (.std ..), push_dab]
  refine Submodule.subset_span ⟨_,_,insert i t,?_,?_,rfl⟩
  · have := Finset.card_insert_le i t
    omega
  · intro j hj u v
    simp only [Finset.mem_insert, not_or] at hj
    have c (r) : j.val < i.val + pole r ↔ j.val < i.val := by
      cases r <;> simp only [pole] <;> omega
    simp [riser, chaos, cut, c, sew, hp j hj.2 _ 0]

/-- Equivariant homotopy in range. -/
def ankle : ℕ → Row (Lot n α) →ₗ[ℚ] Row (Lot n α)
  | 0 => 0
  | r+1 => Free.lift fun t => stair (t.p.obj 0) (dot t - ankle r (bd (dot t)))

theorem ankle_dab (r : ℕ) (p : Wire k ⥤ Lot n α) :
    ankle (r+1) (dab p) = stair (p.obj 0) (dab p - ankle r (bd (dab p))) := by
  rw [ankle]; exact Free.lift_dot ..

theorem ankle_place (r : ℕ) (f : α → α) (x : Row (Lot n α)) :
    push (place f) (ankle r x) = ankle r (push (place f) x) := by
  induction r generalizing x with
  | zero => simp [ankle]
  | succ r ih =>
    induction x using Row.ind with
    | tile => simp [ankle_dab, stair_place, ih, push_bd]
    | _ => simp_all

theorem at_ankle (r : ℕ) {x : Row (Lot n α)} (hx : At d x) :
    At (d+1) (ankle r x) := by
  induction r generalizing x d with
  | zero => simp [ankle]
  | succ r ih =>
    refine hx.ind ?_ (by simp) ?_ ?_
    · rintro k p rfl
      rw [ankle_dab]
      apply at_stair _ ((at_dab p).sub _)
      simpa using ih (at_dab p).bd
    · intro x y h g; rw [map_add]; exact h.add g
    · intro c x h; rw [map_smul]; exact h.smul _

theorem sparse_ankle (r : ℕ) (hr : d ≤ r) {x : Row (Lot n α)} (hx : At d x) :
    x - ankle r (bd x) - bd (ankle (r+1) x) ∈ sparse d := by
  induction r using Nat.strong_induction_on generalizing x d with
  | h r ih =>
    let op : Row (Lot n α) →ₗ[ℚ] Row (Lot n α) :=
      LinearMap.id - (ankle r).comp bd - bd.comp (ankle (r+1))
    let s := (sparse d).comap op
    change x ∈ s
    refine hx.ind ?_ s.zero_mem (fun _ _ => s.add_mem) (fun c _ => s.smul_mem c)
    intro k p hk
    change dab p - ankle r (bd (dab p)) - bd (ankle (r+1) (dab p)) ∈ sparse d
    rw [ankle_dab, stair_bd]
    apply Submodule.add_mem
    · clear hr ih x hx op s
      generalize p.obj 0 = b
      generalize dab p - _ = y
      induction y using Row.ind with
      | tile k q =>
        rw [push_dab]
        exact Submodule.subset_span ⟨_, _, ∅, by rw [← hk]; simp, fun _ _ _ _ => rfl, rfl⟩
      | zero => simp
      | add x y h g => rw [map_add]; exact Submodule.add_mem _ h g
      | smul c x h => rw [map_smul]; exact Submodule.smul_mem _ _ h
    · apply stair_sparse
      rw [map_sub]
      cases r with
      | zero =>
        have : k = 0 := by omega
        subst k; simp
      | succ r =>
        have hp : At (d-1) (bd (dab p)) := hk ▸ (at_dab p).bd
        simpa using ih r (by omega) (by omega) hp

end Lot

/-! ### Homogeneous tiles of the single-object category -/

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {X : C} {n k : ℕ} {d : ℤ}

def chair (X : C) : Table X := .seat

abbrev Coin (X : C) := chair X ⟶ chair X

abbrev Pile (X : C) (n : ℕ) := Lot n (Coin X)

def uniform (g : Coin X) : Pile X n := ⟨fun _ => g⟩

def prepend (h : Coin X) : Pile X n ⥤ Pile X n := Lot.place (h ≫ ·)

def fares (p : Wire k ⥤ Table X) : Wire k ⥤ Pile X n :=
  Lot.chaos (fun v => uniform (p.map (hop 0 v)))

theorem fares_pre {ℓ} (F : Wire ℓ ⥤ Wire k) (p : Wire k ⥤ Table X) :
    F ⋙ fares (n := n) p =
    fares (F ⋙ p) ⋙ prepend (p.map (hop 0 (F.obj 0))) :=
  Lot.chaos_ext (fun _ _ => p.map_comp _ _)

def hoard : Row (Table X) →ₗ[ℚ] Row (Pile X n) :=
  Free.lift fun t => dab (fares t.p)

theorem hoard_dab (p : Wire k ⥤ Table X) :
    hoard (n := n) (dab p) = dab (fares p) := Free.lift_dot ..

theorem hoard_at {x : Row (Table X)} (hx : At d x) : At d (hoard (n := n) x) := by
  refine hx.ind ?_ (by simp) ?_ ?_
  · rintro k p rfl; rw [hoard_dab]; exact at_dab _
  · intro x y h g; rw [map_add]; exact h.add g
  · intro c x h; rw [map_smul]; exact h.smul _

theorem hoard_bd (K : Row (Pile X n) →ₗ[ℚ] Row D)
    (h : ∀ g x, K (push (prepend g) x) = K x) (x) :
    K (bd (hoard x)) = K (hoard (bd x)) := by
  induction x using Row.ind with
  | tile k p =>
    rw [hoard_dab]; cases k
    · simp
    · simp only [bd_dab, door, map_sum, map_smul, map_sub, fares_pre, hoard_dab]
      simp only [← push_dab, h]
  | _ => simp_all

/-! ### Cube cross effect -/

/-- Homogeneous tuples to a fixed vertex, parametrized by toggled sets. -/
structure Patch (X : C) (n : ℕ) (D : Type 1) [Category.{0} D] where
  Y : D
  go : Finset (Fin n) → Pile X n → Pile X n → (Y ⟶ Y)
  refl s v : go s v v = 𝟙 Y
  comp s v w z : go s v w ≫ go s w z = go s v z
  stable s g v w : go s ((prepend g).obj v) ((prepend g).obj w) = go s v w
  skip s i v w : v.atI i = w.atI i → go (insert i s) v w = go s v w

namespace Patch

variable (p : Patch X n D) (s : Finset (Fin n))

def castLot : Pile X n ⥤ D where
  obj _ := p.Y
  map {v w} _ := p.go s v w
  map_id := p.refl s
  map_comp _ _ := (p.comp ..).symm

theorem prepend_castLot (g) : prepend g ⋙ p.castLot s = p.castLot s :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (p.stable s g _ _))

theorem castLot_skip (q : Wire k ⥤ Pile X n) (i) (hi : Lot.quiet q i) :
    q ⋙ p.castLot (insert i s) = q ⋙ p.castLot s :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (p.skip _ _ _ _ (hi _ _)))

theorem go_uniform (g h : Coin X) :
    p.go s (uniform g) (uniform (g ≫ h)) = p.go s (uniform (𝟙 _)) (uniform h) := by
  have e := p.stable s g (uniform (𝟙 _)) (uniform h)
  change p.go s (uniform (g ≫ 𝟙 _)) (uniform (g ≫ h)) = _ at e
  rwa [Category.comp_id] at e

def showAt : Table X ⥤ D where
  obj _ := p.Y
  map f := p.go s (uniform (𝟙 _)) (uniform f)
  map_id _ := p.refl ..
  map_comp g h := by rw [← p.go_uniform s g h, p.comp]

theorem fares_castLot (q : Wire k ⥤ Table X) :
    fares q ⋙ p.castLot s = q ⋙ p.showAt s :=
  Functor.hext (fun _ => rfl) (fun v _ f => heq_of_eq (by
    change p.go s (uniform (q.map (hop 0 v))) (uniform (q.map (hop 0 v ≫ f))) = _
    rw [q.map_comp]; exact p.go_uniform ..))

theorem cast_hoard (x) : push (p.castLot s) (hoard x) = push (p.showAt s) x := by
  induction x using Row.ind <;> simp_all [hoard_dab, fares_castLot]

/-- Inclusion-exclusion cancellation. -/
theorem bin_zero {E : Type*} [AddCommGroup E] [Module ℚ E]
    (f : Finset (Fin n) → E) (i : Fin n) (h : ∀ t, f (insert i t) = f t) :
    ∑ t, sgn t.card • f t = 0 := by
  rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ i),
    Finset.sum_powerset_insert (Finset.notMem_erase _ _), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro t ht
  have hi : i ∉ t := fun g => Finset.notMem_erase _ _ (Finset.mem_powerset.mp ht g)
  rw [h, Finset.card_insert_of_notMem hi, sgn_succ, neg_smul, add_neg_cancel]

theorem sparse_zero (hd : d < n) {x} (hx : x ∈ Lot.sparse d) :
    ∑ s : Finset (Fin n), sgn s.card • push (p.castLot s) x = 0 := by
  let K := ∑ s : Finset (Fin n), sgn s.card • push (p.castLot s)
  suffices K x = 0 by simpa [K, LinearMap.sum_apply]
  refine Lot.sparse_le K.ker ?_ hx
  intro k q t ht hq
  have : ∃ i, i ∉ t := by
    by_contra! hall
    have : t = Finset.univ := Finset.eq_univ_of_forall hall
    simp [this] at ht
    omega
  obtain ⟨i,hi⟩ := this
  simp only [K, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.smul_apply, push_dab]
  exact bin_zero _ i (fun s => congrArg dab (p.castLot_skip s q i (hq i hi)))

theorem ankle_kill (r : ℕ) (x : Cy (Table X) d) :
    push (p.castLot s) (Lot.ankle r (bd (hoard x))) = 0 := by
  have h := hoard_bd ((push (p.castLot s)).comp (Lot.ankle r)) (by
    intro g y; simp only [LinearMap.comp_apply]
    rw [prepend, ← Lot.ankle_place, push_push]
    rw [← prepend, p.prepend_castLot]) x.val
  simpa using h

/-- Cube cross effect. -/
theorem check (hd : d < n) (x : V (Table X) d) :
    ∑ s : Finset (Fin n), sgn s.card • run (p.showAt s) x = 0 := by
  obtain ⟨x,rfl⟩ := rep x
  simp only [run_mark, ← map_smul, ← map_sum, mark_zero]
  refine ⟨∑ s : Finset (Fin n), sgn s.card •
    push (p.castLot s) (Lot.ankle (n+1) (hoard x)), ?_, ?_⟩
  · exact At.sum (fun _ _ => ((Lot.at_ankle _ (hoard_at (at_cy x))).push _).smul _)
  · have h := p.sparse_zero hd (Lot.sparse_ankle _ hd.le (hoard_at (at_cy x)))
    simp only [map_sub, ankle_kill, sub_zero, cast_hoard, smul_sub, Finset.sum_sub_distrib,
      sub_eq_zero] at h
    simpa [← push_bd] using h.symm

end Patch
end BSD.P6.PathMark.Paint

end
end OAI.NumberTheory.BirchSwinnertonDyer
