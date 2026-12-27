module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spelling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary

/-!
# Ordinary algebraic forms on a framed chart, wedge operators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

variable {X Y : QP ℂ} {I : Type} [Fintype I]

/-- Global algebraic de Rham complex. -/
abbrev A (X : QP ℂ) : DG :=
  ((Boundary.none X).forms .alg).Γ

/-- Restriction. -/
abbrev pull (u : Y ⟶ X) : (A X).Hom (A Y) :=
  ((Boundary.none Y).formsPull _ .alg u (Boundary.mapsTo_none ..)).Γ

def raw : A X →+ X.Raw where
  toFun s x := (Boundary.none X).value .alg (Boundary.mem_inner_none _) (s x)
  map_zero' := funext fun _ => (Boundary.none X).value_zero .alg _
  map_add' _ _ := funext fun _ => (Boundary.none X).value_add .alg _ _ _

lemma raw_injective : Function.Injective (raw (X := X)) :=
  fun _ _ h => (Boundary.none X).ext_global .alg fun x _ => congrFun h x

lemma raw_sec (α : X.Raw) (h) :
    raw ((Boundary.none X).sec .alg α h) = α :=
  funext fun _ => (Boundary.none X).value_sec .alg _ _

lemma valid (s : A X) (x : X.space.All) :
    (Boundary.none X).Valid .alg (raw s) x := by
  obtain ⟨α,h,rfl⟩ := (Boundary.none X).exists_sec .alg s
  rw [raw_sec]
  exact h x

lemma raw_smul (c : ℂ) (s : A X) (x : X.space.All) :
    raw (c • s) x = x.r c • raw s x :=
  (Boundary.none X).value_smul .alg _ c _

lemma raw_part (i) (s : A X) :
    raw ((A X).part i s) = X.part i (raw s) :=
  funext fun _ => (Boundary.none X).value_part .alg _ _ _

lemma raw_d (s : A X) :
    raw ((A X).d s) = X.d (raw s) := by
  obtain ⟨α,h,rfl⟩ := (Boundary.none X).exists_sec .alg s
  rw [Boundary.d_sec, raw_sec, raw_sec]

lemma raw_pull (u : Y ⟶ X) (s : A X) :
    raw (pull u s) = u.raw (raw s) := by
  obtain ⟨α,h,rfl⟩ := (Boundary.none X).exists_sec .alg s
  rw [pull, (Boundary.actsPull ..).sec, raw_sec, raw_sec]

abbrev pair : (A X).Pair (A X) (A X) :=
  ((Boundary.none X).mul .alg).Γ

/-- Exterior multiplication operator. -/
def mul : A X →ₗ[ℂ] A X →ₗ[ℂ] A X :=
  ((Boundary.none X).mul_bilinear .alg).Γ.map

lemma mul_apply (s t : A X) : mul s t = pair s t := rfl

lemma raw_mul (s t : A X) : raw (mul s t) = raw s * raw t :=
  funext fun _ => (Boundary.none X).value_mul .alg _ _ _

abbrev unit (X : QP ℂ) : A X := (Boundary.none X).one .alg

lemma raw_unit : raw (unit X) = 1 :=
  funext fun _ => (Boundary.none X).value_one .alg _

lemma mul_unit_left (s : A X) : mul (unit X) s = s :=
  raw_injective (by rw [raw_mul, raw_unit, one_mul])

variable (q : X ⟶ ga ℂ)

def val (x : X.space.All) : ℂ :=
  q.hom.app x.r x.pt

lemma val_chart (c : X.space.AffChart)
    {x} (hx : x ∈ c.region) :
    val q x = c.value (q.hom.app c.a c.pt) x := by
  have e := q.hom.naturality _ (c.lift_a hx) c.pt
  rw [c.map_lift] at e
  rw [c.value_eq hx]
  exact e

lemma val_algAt (x) : Sch.AlgAt (val q) x := by
  obtain ⟨c,hx,-⟩ := Sch.AffChart.exists_region (x:=x) (Filter.eventually_true _)
  exact ⟨_, _, hx, (c.region_mem hx).mono (fun _ => val_chart q c)⟩

def funForm : A X :=
  (Boundary.none X).sec .alg _ (fun x => .fn (.of_algAt (val_algAt q x)))

lemma raw_funForm : raw (funForm q) = X.fn (val q) :=
  raw_sec ..

lemma deg_funForm : (A X).Deg 0 (funForm q) :=
  (Boundary.none X).deg_sec .alg _ (X.deg_fn _)

lemma deg_d_funForm : (A X).Deg 1 ((A X).d (funForm q)) :=
  (deg_funForm q).d

def times : A X →ₗ[ℂ] A X := mul (funForm q)
def wedge : A X →ₗ[ℂ] A X := mul ((A X).d (funForm q))

lemma raw_times (s) : raw (times q s) = X.fn (val q) * raw s := by
  rw [times, raw_mul, raw_funForm]

lemma raw_wedge (s) : raw (wedge q s) = X.df (val q) * raw s := by
  rw [wedge, raw_mul, raw_d, raw_funForm]
  rfl

lemma d_times (s) :
    (A X).d (times q s) = wedge q s + times q ((A X).d s) := by
  unfold times wedge
  rw [mul_apply, DG.Pair.d_apply, (deg_funForm q).odd, tw_zero_apply]
  rfl

lemma d_wedge (s) :
    (A X).d (wedge q s) = -wedge q ((A X).d s) := by
  rw [wedge, mul_apply, DG.Pair.d_apply, DG.d_d, (deg_d_funForm q).odd, tw_one,
    map_zero, AddMonoidHom.zero_apply, zero_add, map_neg]
  rfl

lemma part_wedge (s) (i) :
    (A X).part i (wedge q s) = wedge q ((A X).part (i-1) s) :=
  pair.part_left (deg_d_funForm q) i s

lemma wedge_times (r) (s) :
    wedge q (times r s) = times r (wedge q s) := by
  apply raw_injective
  rw [raw_wedge, raw_times, raw_times, raw_wedge,
    ← mul_assoc, X.mul_fn, ← X.fn_mul, mul_assoc]

lemma anti (r) (s) : wedge q (wedge r s) = -wedge r (wedge q s) := by
  apply raw_injective
  simp only [map_neg, raw_wedge, ← mul_assoc]
  rw [X.mul_comm_of_deg (X.deg_df _) (X.deg_df _), mul_one, zpow_one,
    neg_one_smul, neg_mul]

lemma square (s) : wedge q (wedge q s) = 0 := by
  apply raw_injective
  rw [raw_wedge, raw_wedge, map_zero, ← mul_assoc,
    X.mul_self_of_deg_one (X.deg_df _), zero_mul]

variable {d : ℕ}

/-- Affine vanishing input. -/
lemma high {n : ℤ} (h : ∀ x : X.space.All,
    (Module.finrank ℂ (X.space.Tangent x.pt) : ℤ) ≤ n) : (A X).LE n := by
  intro i hi s hs
  apply raw_injective
  rw [map_zero, ← hs, raw_part]
  funext x
  have := (valid s x).high ((h x).trans_lt hi)
  exact ((Boundary.eventually_punct ..).mp this).self_of_nhds (Boundary.mem_inner_none x)

/-- Data for the local computation: chart covering all of X,
framed by d coordinate differentials, each coordinate drawn from e. -/
structure Frame (e : X ⟶ affine ℂ I) (d : ℕ) where
  p : (Boundary.none X).Plaque
  all : ∀ x, x ∈ p.c.region
  card : Fintype.card p.ι = d
  index : p.ι → I
  coord (i) : p.coordFn i = val (e ≫ affineπ _ (index i))

namespace Frame

variable {e : X ⟶ affine ℂ I} (f : Frame e d)

def coordMap (i : f.p.ι) : X ⟶ ga ℂ := e ≫ affineπ _ (f.index i)
def axis (i : f.p.ι) : A X →ₗ[ℂ] A X := wedge (f.coordMap i)

lemma hook_coord (i j) :
    f.p.hook i (X.df (val (f.coordMap j))) = if i = j then 1 else 0 := by
  have hi : i ∉ Set.range f.p.slot := by rintro ⟨k,_⟩; cases k.val
  funext x
  rw [coordMap, ← f.coord, f.p.hook_coord _ (f.all x) (Boundary.mem_inner_none x),
    Boundary.Plaque.denom, _root_.ite_eq_right hi]
  split <;> simp

lemma hook_mul (i) (α β : X.Raw) :
    f.p.hook i (α * β) =
      f.p.hook i α * β + X.odd α * f.p.hook i β :=
  funext fun _ => Blade.cut_mul ..

/-- Contraction by the coordinate vector field. -/
lemma free (i) (s : A X) (hs : f.axis i s = 0) :
    ∃ t, f.axis i t = s ∧ ∀ j ≠ i, f.axis j s = 0 → f.axis j t = 0 := by
  let t : A X := (Boundary.none X).sec .alg (f.p.hook i (raw s))
    (fun x => f.p.hook_valid _ (f.all x) (valid s x))
  have aux (j) (h : f.axis j s = 0) :
      raw (f.axis j t) = (if i = j then 1 else 0) * raw s := by
    replace h := congrArg (f.p.hook i) (congrArg raw h)
    rw [axis, raw_wedge, hook_mul, hook_coord,
      X.odd_of_deg_one (X.deg_df _), neg_mul, ← sub_eq_add_neg,
      map_zero, map_zero] at h
    rw [axis, raw_wedge, raw_sec]
    exact (sub_eq_zero.mp h).symm
  exact ⟨t,
    raw_injective (by rw [aux i hs, _root_.ite_eq_left rfl, one_mul]),
    fun j hj h => raw_injective (by rw [aux j h, _root_.ite_eq_right (Ne.symm hj), zero_mul, map_zero])⟩

lemma low_aux (J : Finset f.p.ι) (s : A X) (h : ∀ j ∈ J, f.axis j s = 0)
    (n : ℤ) (hn : n < J.card) : (A X).part n s = 0 := by
  induction J using Finset.induction_on generalizing s n with
  | empty =>
    apply ((Boundary.none X).forms_ge .alg).Γ (by simpa using hn)
    exact (A X).deg_part _ _
  | @insert i J hi ih =>
    obtain ⟨t,rfl',ht⟩ := f.free i s (h i (Finset.mem_insert_self ..))
    have ht' j (hj : j ∈ J) :=
      ht j (ne_of_mem_of_not_mem hj hi) (h j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hi] at hn
    rw [← rfl', axis, part_wedge, ih t ht' _ (by omega), map_zero]

/-- Killed by wedging all coordinate differentials ⇒ only top degree. -/
lemma low (s : A X) (h : ∀ j, f.axis j s = 0)
    (n : ℤ) (hn : n < d) : (A X).part n s = 0 :=
  f.low_aux Finset.univ s (fun j _ => h j) n (by rwa [Finset.card_univ, f.card])

def expand (b : Finset f.p.ι → f.p.c.S) : A X :=
  (Boundary.none X).sec .alg
    (∑ J, f.p.c.value (b J) • f.p.mono J)
    (fun x => .sum _ fun J _ =>
      (f.p.valid_mono (x := x) (v := .alg) (f.all x) J).smul (.of_algAt (f.p.c.algAt (f.all x) _)))

lemma raw_expand (b) (x) :
    raw (f.expand b) x = ∑ J, f.p.c.value (b J) x • f.p.mono J x := by
  rw [expand, raw_sec, Finset.sum_apply]
  rfl

lemma expand_surjective : Function.Surjective f.expand := by
  intro s
  obtain ⟨b,hb⟩ :=
    (f.p.existsUnique_mono (raw s) (fun x _ => valid s x)).exists
  refine ⟨b, raw_injective ?_⟩
  funext x
  exact (f.raw_expand b x).trans (hb x (f.all x) (Boundary.mem_inner_none x)).symm

lemma expand_add (a b) : f.expand (a + b) = f.expand a + f.expand b := by
  apply raw_injective
  funext x
  simp only [map_add, Pi.add_apply, raw_expand, Sch.AffChart.value_add,
    add_smul, Finset.sum_add_distrib]

lemma expand_smul (c : ℂ) (b) :
    f.expand (fun J => f.p.c.a c * b J) = c • f.expand b := by
  apply raw_injective
  funext x
  rw [raw_smul]
  simp only [raw_expand, Sch.AffChart.value_mul, Pi.mul_apply,
    f.p.c.value_a (f.all x), mul_smul, Finset.smul_sum]

open Cardinal

lemma rank_finiteType (S : Type) [CommRing S] [Algebra ℂ S]
    (h : Algebra.FiniteType ℂ S) : Module.rank ℂ S ≤ ℵ₀ := by
  obtain ⟨s,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  apply (π.toLinearMap.rank_le_of_surjective hπ).trans
  rw [← (MvPolynomial.basisMonomials ..).mk_eq_rank'']
  have : Countable (s →₀ ℕ) := (Finsupp.equivFunOnFinite.injective).countable
  exact mk_le_aleph0

/-- Global algebraic forms have countable dimension. -/
lemma rank (f : Frame e d) : Module.rank ℂ (A X) ≤ ℵ₀ := by
  let := f.p.c.a.toAlgebra
  let m : (Finset f.p.ι → f.p.c.S) →ₗ[ℂ] A X :=
    { toFun := f.expand
      map_add' := f.expand_add
      map_smul' := f.expand_smul }
  apply (m.rank_le_of_surjective f.expand_surjective).trans
  rw [rank_fun]
  exact (mul_le_mul' natCast_le_aleph0
    (rank_finiteType _ f.p.c.finiteType)).trans_eq aleph0_mul_aleph0

end Frame

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl
