module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair
public import Mathlib.Data.DFinsupp.BigOperators
public import Mathlib.Data.DFinsupp.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex.LensSimplex

/-!
Totalization for a DG cosimplicial complex (with maps for all simplex vertex
functions).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Plate

/-- DG columns and maps functorial in simplex vertex functions. -/
structure Slices where
  X : ℕ → DG
  map {m n : ℕ} : (Fin (m+1) → Fin (n+1)) → (X m).Hom (X n)
  unit {n} (x : X n) : map id x = x
  comp {m n t : ℕ} (g : Fin (n+1) → Fin (t+1)) (f : Fin (m+1) → Fin (n+1)) (x) :
    map (g ∘ f) x = map g (map f x)

namespace Slices

variable (S : Slices) {m n : ℕ}

/-- Horizontal differential on columns. -/
def δ (n : ℕ) : (S.X n).Hom (S.X (n+1)) :=
  ∑ i : Fin (n+2), ((-1:ℤ)^i.val) • S.map i.succAbove

theorem δ_apply (x : S.X n) :
    S.δ n x = ∑ i : Fin (n+2), ((-1:ℤ)^i.val) • S.map i.succAbove x := by
  simp [δ, DG.Hom.sum_apply]

theorem map_δ (f : Fin (n+2) → Fin (m+1)) (x : S.X n) :
    S.map f (S.δ n x) = Simplex.δ (fun v => S.map v x) f := by
  simp [S.δ_apply, map_sum, Simplex.δ, S.comp]

@[simp] theorem δ_sq (x : S.X n) : S.δ (n+1) (S.δ n x) = 0 := by
  rw [← S.unit (S.δ (n+1) (S.δ n x)), S.map_δ, funext (fun v => S.map_δ v x),
    Simplex.δ_sq]
  rfl

namespace Internal

abbrev Carrier := Π₀ n : ℕ, (S.X n).carrier

open DFinsupp

def P (k : ℤ) : Carrier S →+ Carrier S :=
  mapRange.addMonoidHom (fun n => (S.X n).part (k-n))

@[simp] theorem P_apply (k : ℤ) (x : Carrier S) (n) :
    P S k x n = (S.X n).part (k-n) (x n) := rfl

theorem sum_part (x : Carrier S) : ∃ s : Finset ℤ, ∑ i ∈ s, P S i x = x := by
  classical
  let s := x.support.biUnion (fun n => ((S.X n).supp (x n)).image (·+(n:ℤ)))
  refine ⟨s, ?_⟩
  ext n
  simp only [finsetSum_apply, P_apply]
  apply DG.part_ext
  intro k
  simp only [map_sum, DG.part_part, eq_sub_iff_add_eq, Finset.sum_ite_eq]
  by_cases hk : (S.X n).part k (x n) = 0
  · simp [hk]
  have hn : n ∈ x.support := by
    rw [mem_support_iff]
    exact fun h => hk (by simp [h])
  have : k+n ∈ s :=
    Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_image_of_mem _ (DG.mem_supp.mpr hk)⟩
  rw [_root_.ite_eq_left this]

def D : Carrier S →+ Carrier S :=
  sumAddHom fun n =>
    (singleAddHom _ n).comp ((twHom n).comp (S.X n).d) +
    (singleAddHom _ (n+1)).comp (S.δ n).toAddMonoidHom

theorem D_single (n) (x : S.X n) :
    D S (single n x) =
      single n (tw n ((S.X n).d x)) + single (n+1) (S.δ n x) := by
  rw [D, sumAddHom_single]
  rfl

@[elab_as_elim]
theorem induction {p : Carrier S → Prop} (x : Carrier S)
    (single : ∀ n x, p (single n x))
    (add : ∀ x y, p x → p y → p (x+y)) : p x := by
  refine DFinsupp.induction x ?_ (fun n z y _ _ hy => add _ _ (single n z) hy)
  simpa using single 0 0

theorem D_sq (x : Carrier S) : D S (D S x) = 0 := by
  induction x using Internal.induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]
  | single n x =>
    rw [D_single, map_add, D_single, D_single]
    simp

@[simp] theorem D_zero (x : Carrier S) :
    D S x 0 = (S.X 0).d (x 0) := by
  induction x using Internal.induction with
  | add => simp [*]
  | single n x => cases n <;> simp [D_single]

@[simp] theorem D_succ (x : Carrier S) (n : ℕ) :
    D S x (n+1) = tw (n+1 : ℕ) ((S.X (n+1)).d (x (n+1))) + S.δ n (x n) := by
  induction x using Internal.induction with
  | add x y hx hy =>
    simp only [map_add, add_apply, tw_add, hx, hy]
    exact add_add_add_comm ..
  | single i x =>
    rw [D_single, add_apply]
    congr 1
    · by_cases h : n + 1 = i
      · subst i; simp
      · simp [single_eq_of_ne h]
    · by_cases h : n = i
      · subst i; simp
      · simp [single_eq_of_ne h, single_eq_of_ne (show n+1 ≠ i+1 by omega)]

end Internal

open Internal

/-- Direct sum total, differential horizontal plus vertical signed by
column parity. -/
@[instance_reducible]
def total : DG where
  carrier := Carrier S
  d := D S
  d_d := D_sq S
  part := P S
  part_d k x := by
    ext i
    cases i with
    | zero => simp
    | succ i =>
      simp
      rw [show k - ((i:ℤ)+1) - 1 = k - 1 - ((i:ℤ)+1) by omega,
          show k - ((i:ℤ)+1) = k - 1 - i by omega]
  part_part i j x := by
    by_cases h : i = j
    · subst j; rw [_root_.ite_eq_left rfl]; ext; simp
    · rw [_root_.ite_eq_right h]; ext; simp [h]
  sum_part := sum_part S

def get (n : ℕ) : S.total →+ S.X n :=
  DFinsupp.evalAddMonoidHom n

def atCol (n : ℕ) : S.X n →+ S.total :=
  DFinsupp.singleAddHom (fun i => (S.X i).carrier) n

@[ext] theorem ext {x y : S.total} (h : ∀ n, S.get n x = S.get n y) : x = y :=
  DFinsupp.ext h

@[simp] theorem get_atCol (n) (x) : S.get n (S.atCol n x) = x :=
  DFinsupp.single_eq_same

theorem get_atCol_ne (h : m ≠ n) (x) : S.get m (S.atCol n x) = 0 :=
  DFinsupp.single_eq_of_ne h

theorem atCol_injective (n) : Function.Injective (S.atCol n) :=
  Function.LeftInverse.injective (S.get_atCol n)

@[simp] theorem atCol_eq_zero (n) (x) : S.atCol n x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ (S.atCol_injective n)

@[simp] theorem get_part (n) (k) (x : S.total) :
    S.get n (S.total.part k x) = (S.X n).part (k-n) (S.get n x) := rfl

theorem get_d_zero (x : S.total) :
    S.get 0 (S.total.d x) = (S.X 0).d (S.get 0 x) :=
  D_zero ..

theorem get_d_succ (n : ℕ) (x : S.total) :
    S.get (n+1) (S.total.d x) =
      tw (n+1 : ℕ) ((S.X (n+1)).d (S.get (n+1) x)) + S.δ n (S.get n x) :=
  D_succ ..

theorem d_atCol (n) (x : S.X n) :
    S.total.d (S.atCol n x) =
      S.atCol n (tw n ((S.X n).d x)) + S.atCol (n+1) (S.δ n x) :=
  D_single ..

@[simp] theorem part_atCol (k) (n) (x : S.X n) :
    S.total.part k (S.atCol n x) = S.atCol n ((S.X n).part (k-n) x) := by
  apply S.ext
  intro m
  by_cases h : m = n
  · subst m; simp
  · simp [S.get_atCol_ne h]

theorem atCol_ofDeg (n) : (S.X n).OfDeg S.total n (S.atCol n) :=
  .of_part fun _ _ => S.part_atCol ..

theorem odd_atCol (n) (x : S.X n) :
    S.total.odd (S.atCol n x) = S.atCol n (tw n ((S.X n).odd x)) := by
  rw [(S.atCol_ofDeg n).odd, map_tw]

@[simp] theorem deg_atCol (k) (n) (x : S.X n) :
    S.total.Deg k (S.atCol n x) ↔ (S.X n).Deg (k-n) x := by
  rw [DG.deg_iff, S.part_atCol, (S.atCol_injective n).eq_iff, DG.deg_iff]

theorem deg_iff {k x} :
    S.total.Deg k x ↔ ∀ n, (S.X n).Deg (k-n) (S.get n x) :=
  ⟨fun h n => congrArg (S.get n) h, fun h => S.ext h⟩

@[elab_as_elim]
theorem induction {motive : S.total → Prop} (x : S.total)
    (atCol : ∀ n x, motive (S.atCol n x))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x :=
  Internal.induction S x atCol add

@[elab_as_elim]
theorem of_deg {k} {motive : S.total → Prop} {x : S.total} (hx : S.total.Deg k x)
    (atCol : ∀ n x, (S.X n).Deg (k-n) x → motive (S.atCol n x))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  rw [← hx.eq]
  clear hx
  induction x using S.induction with
  | atCol n x => rw [S.part_atCol]; exact atCol _ _ (DG.deg_part ..)
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

theorem finite (x : S.total) : ∃ k, ∀ n > k, S.get n x = 0 := by
  induction x using S.induction with
  | atCol n x => exact ⟨n, fun _ h => S.get_atCol_ne h.ne' _⟩
  | add x y hx hy =>
    obtain ⟨k,hk⟩ := hx
    obtain ⟨l,hl⟩ := hy
    exact ⟨max k l, fun n hn => by
      rw [map_add, hk n (by omega), hl n (by omega), add_zero]⟩

theorem exists_get (f : ∀ n, S.X n) (k : ℕ) (h : ∀ n > k, f n = 0) :
    ∃ x : S.total, ∀ n, S.get n x = f n := by
  refine ⟨∑ n ∈ Finset.range (k+1), S.atCol n (f n), fun n => ?_⟩
  rw [map_sum, Finset.sum_eq_single n, S.get_atCol]
  · intro m _ hmn; exact S.get_atCol_ne (Ne.symm hmn) _
  · intro hn
    rw [Finset.mem_range] at hn
    rw [S.get_atCol, h n (by omega)]

def desc {A : Type*} [AddCommMonoid A] (f : ∀ n, S.X n →+ A) :
    S.total →+ A :=
  DFinsupp.sumAddHom f

@[simp] theorem desc_atCol {A : Type*} [AddCommMonoid A]
    (f : ∀ n, S.X n →+ A) (n) (x) :
    S.desc f (S.atCol n x) = f n x :=
  DFinsupp.sumAddHom_single ..

/-- Maps of cosimplicial complexes. -/
structure Hom (S T : Slices) where
  app (n : ℕ) : (S.X n).Hom (T.X n)
  natural {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (x) :
    app n (S.map f x) = T.map f (app m x)

namespace Hom

variable {S} {T : Slices} (f : S.Hom T)

theorem natural_δ (n) (x) :
    f.app (n+1) (S.δ n x) = T.δ n (f.app n x) := by
  simp [δ_apply,map_sum,f.natural]

def total : S.total.Hom T.total := by
  let g : S.total →+ T.total :=
    DFinsupp.mapRange.addMonoidHom (fun n => (f.app n).toAddMonoidHom)
  have hg n x : T.get n (g x) = f.app n (S.get n x) := rfl
  exact {
    toAddMonoidHom := g
    map_deg := DG.ofDeg_zero.mpr fun _ _ hx =>
      T.deg_iff.mpr fun n => (f.app n).deg₀ (S.deg_iff.mp hx n)
    d_map := fun x => T.ext fun n => by
      cases n <;> simp [get_d_zero,get_d_succ,hg,f.natural_δ] }

@[simp] theorem get_total (n) (x) :
    T.get n (f.total x) = f.app n (S.get n x) := rfl

@[simp] theorem total_atCol (n) (x) :
    f.total (S.atCol n x) = T.atCol n (f.app n x) := by
  apply T.ext
  intro m
  by_cases h : m = n
  · subst m; simp
  · simp [S.get_atCol_ne h, T.get_atCol_ne h]

end Hom

/-- A map to column zero whose horizontal differential vanishes. -/
structure Start (A : DG) (S : Slices) where
  base : A.Hom (S.X 0)
  δ_base (x) : S.δ 0 (base x) = 0

namespace Start

variable {S} {A : DG} (s : Start A S)

def total : A.Hom S.total where
  toAddMonoidHom := (S.atCol 0).comp s.base.toAddMonoidHom
  map_deg := DG.ofDeg_zero.mpr fun k x h => by
    simpa [S.deg_atCol] using s.base.deg₀ h
  d_map x := by simp [S.d_atCol,s.δ_base]

theorem total_apply (x) : s.total x = S.atCol 0 (s.base x) := rfl

end Start

/-- Projection to column zero. -/
def first : S.total.Hom (S.X 0) where
  toAddMonoidHom := S.get 0
  map_deg := DG.ofDeg_zero.mpr fun _ _ h => by simpa using S.deg_iff.mp h 0
  d_map x := (S.get_d_zero x).symm

@[simp] theorem first_apply (x) : S.first x = S.get 0 x := rfl

/-- A pairing of DG cosimplicial complexes. -/
structure Pair (S T U : Slices) where
  app (n : ℕ) : (S.X n).Pair (T.X n) (U.X n)
  natural {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (x y) :
    U.map f (app m x y) = app n (S.map f x) (T.map f y)

namespace Pair

open Simplex hiding δ

variable {S} {T U : Slices} (p : S.Pair T U)
variable {k : ℕ}

/-- Unsigned column overlap. -/
def stitch (h : m+n=k) : (S.X m).Pair (T.X n) (U.X k) :=
  (p.app k).comp (S.map (front h)) (T.map (back h))

theorem stitch_zero (x) (y) :
    p.stitch (m := 0) (n := 0) rfl x y = p.app 0 x y := by
  simp only [stitch, DG.Pair.comp_apply, front_id, back_id, unit]

theorem stitch_nat (h : m+n=k) (x) (y) (f : Fin (k+1) → Fin (k+2)) :
    U.map f (p.stitch h x y) =
      aw (p.app _).toAddMonoidHom (fun v => S.map v x) (fun v => T.map v y) h f := by
  simp [stitch, aw, p.natural, S.comp, T.comp]

private theorem sign (n : ℕ) {A : Type} [AddCommGroup A] (x : A) :
    ((-1 : ℤ) ^ n) • x = tw n x := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

theorem δ_stitch (h : m+n=k) (x) (y) :
    U.δ k (p.stitch h x y) =
      p.stitch (by omega) (S.δ m x) y + tw m (p.stitch (by omega) x (T.δ n y)) := by
  rw [← U.unit (U.δ k _), U.map_δ, funext (p.stitch_nat h x y), δ_aw, sign]
  simp [aw, stitch, S.map_δ, T.map_δ]

def overlap : S.total →+ T.total →+ U.total :=
  S.desc fun m => (T.desc fun n =>
    biHom (fun y x => U.atCol (m+n) (p.stitch rfl ((S.X m).par n x) y)) (by simp) (by simp)).flip

theorem overlap_atCol (h : m+n=k) (x) (y) :
    p.overlap (S.atCol m x) (T.atCol n y) = U.atCol k (p.stitch h ((S.X m).par n x) y) := by
  subst k
  simp [overlap]

theorem overlap_deg {a b x y} (hx : S.total.Deg a x) (hy : T.total.Deg b y) :
    U.total.Deg (a+b) (p.overlap x y) := by
  refine S.of_deg hx ?_ ?_
  · intro m x hx
    refine T.of_deg hy ?_ ?_
    · intro n y hy
      rw [p.overlap_atCol rfl,U.deg_atCol]
      exact ((p.stitch rfl).deg (DG.deg_par.mpr hx) hy).cast (by omega)
    · intro y y' hy hy'
      rw [map_add]; exact hy.add hy'
  · intro x x' hx hx'
    rw [map_add]; exact hx.add hx'

theorem d_overlap (x y) :
    U.total.d (p.overlap x y) =
      p.overlap (S.total.d x) y + p.overlap (S.total.odd x) (T.total.d y) := by
  induction x using S.induction with
  | add x z hx hz =>
    simp only [map_add, AddMonoidHom.add_apply, hx, hz]
    exact add_add_add_comm ..
  | atCol m x =>
    induction y using T.induction with
    | add y z hy hz =>
      simp only [map_add, hy, hz]
      exact add_add_add_comm ..
    | atCol n y =>
      rw [S.d_atCol, T.d_atCol, S.odd_atCol, map_add, AddMonoidHom.add_apply, map_add,
          p.overlap_atCol rfl, p.overlap_atCol rfl, p.overlap_atCol (by omega : (m+1)+n=m+n+1),
          p.overlap_atCol rfl, p.overlap_atCol rfl,
          U.d_atCol, p.δ_stitch]
      simp [DG.odd_par,tw_add_apply,DG.par_add]
      rw [tw_comm (↑n) (↑m)]
      exact add_add_add_comm ..

/-- Cup on totals via Alexander–Whitney overlap, sign paying in the first
slot for crossing with the second index. -/
def total : S.total.Pair T.total U.total where
  toAddMonoidHom := p.overlap
  map_deg := fun _ _ _ _ => p.overlap_deg
  d_map := p.d_overlap

theorem total_atCol (h : m+n=k) (x) (y) :
    p.total (S.atCol m x) (T.atCol n y) = U.atCol k (p.stitch h ((S.X m).par n x) y) :=
  p.overlap_atCol ..

theorem total_atCol_zero (x) (y) :
    p.total (S.atCol 0 x) (T.atCol 0 y) = U.atCol 0 (p.app 0 x y) := by
  rw [p.total_atCol rfl, stitch_zero]
  rfl

end Pair

end Slices
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
