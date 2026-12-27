module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Noncommutative affine recurrences

Evaluation on a DAG, allowing polynomials of paths, evaluated in
a log ring. We give the precise version needed: a sum over incoming
edges, affine in the incoming state, with coefficients on both sides.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound

namespace BSD.Log
variable {I J : Type} {R : Type*} [Ring R] {b : Budget I} {L : Plot R}

@[expose] public section

/-- The graph can have infinitely many vertices, but all paths ending
at a given vertex start at bounded depth. Each vertex has finitely
many predecessors. -/
structure DAG (b : Budget I) where
  E : I → Shape
  src : (Σ i, E i) → I
  depth : I → ℕ
  fits : b.Fits E
  poly : Poly b.v (fun i => depth i)
  rel (e) : |b.v (src e)| ≤ |b.v e.1|
  scale (e) : b.T (src e) = b.T e.1
  lower (e) : depth (src e) < depth e.1

namespace DAG
variable (D : DAG b)
abbrev Edge := Σ i, D.E i
abbrev dst (e : D.Edge) := e.1

lemma src_le : (b.comp D.src).Le (b.comp D.dst) :=
  .of_same_scale ((Poly.refl _).of_le D.rel) (funext D.scale)

@[elab_as_elim]
lemma induction {p : I → Prop}
    (step : ∀ i, (∀ e, p (D.src ⟨i,e⟩)) → p i) (i : I) : p i :=
  WellFounded.induction (measure D.depth).wf i
    fun i ih => step i (fun e => ih _ (D.lower ⟨i,e⟩))

end DAG

namespace Plot.Tame

lemma list_prod (x : I → List R) (hh : Poly b.v (fun i => (x i).length))
    (hx : L.Tame (b.comp Sigma.fst)
      (fun t : (Σ i, Fin (x i).length) => (x t.1).get t.2)) :
    L.Tame b (fun i => (x i).prod) := by
  simpa using L.prod (fun i => (x i).get) hh hx

lemma path_prod (p : I → List J) {c : Budget J} {x : J → R}
    (hx : L.Tame c x) (hh : Poly b.v (fun i => (p i).length))
    (he : ∀ i, ∀ j ∈ p i, |c.v j| ≤ |b.v i| ∧ c.T j = b.T i) :
    L.Tame b (fun i => ((p i).map x).prod) := by
  let f (i : I) (k : Fin (p i).length) := (p i).get k
  refine (L.prod (fun i k => x (f i k)) hh (hx.reindex (fun t : (Σ i, Fin (p i).length) => f t.1 t.2) ?_)).congr ?_
  · exact .of_same_scale ((Poly.refl _).of_le fun _ => (he _ _ (List.get_mem ..)).1)
      (funext fun _ => (he _ _ (List.get_mem ..)).2)
  intro i
  congr 1
  ext k z
  simp [f]

end Plot.Tame
end

namespace DAG

variable (D : DAG b)

inductive Path : I → Type
  | nil (i) : Path i
  | cons {i} (e : D.E i) (p : Path (D.src ⟨i,e⟩)) : Path i


def pathEquiv (i) : Unit ⊕ (Σ e : D.E i, D.Path (D.src ⟨i,e⟩)) ≃ D.Path i where
  toFun
  | .inl _ => .nil i
  | .inr ⟨e,p⟩ => .cons e p
  invFun
  | .nil _ => .inl ()
  | .cons e p => .inr ⟨e,p⟩
  left_inv := by rintro (_|⟨_,_⟩) <;> rfl
  right_inv := by rintro (_|_) <;> rfl

instance pathFinite (i) : Finite (D.Path i) := by
  induction i using D.induction with
  | step i ih =>
    exact Finite.of_equiv _ (D.pathEquiv i)

instance (i) : Fintype (D.Path i) := Fintype.ofFinite _

lemma path_count : ScaledModerate b.v b.T (fun i => Fintype.card (D.Path i)) := by
  obtain ⟨P,hP⟩ := ((ScaledModerate.const b.v b.T 1).add D.fits).bound
  refine (ScaledModerate.scaled_exp
    (D.poly.mul ((Poly.refl _).abs.growth P))).of_le' fun i => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm (Bound.scale (b.T i)), Real.exp_nat_mul]
  let K i := Real.exp (Bound.scale (b.T i) * P |b.v i|)
  have k i : 1 + (Fintype.card (D.E i) : ℝ) ≤ K i := (le_abs_self _).trans (hP i)
  have k1 i : 1 ≤ K i := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (k i)
  change (Fintype.card (D.Path i) : ℝ) ≤ K i ^ D.depth i
  induction i using D.induction with
  | step i ih =>
    rw [← Fintype.card_congr (D.pathEquiv i), Fintype.card_sum, Fintype.card_sigma,
      Fintype.card_unit, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    cases hd : D.depth i with
    | zero =>
      have : IsEmpty (D.E i) := ⟨fun e => by
        have h := D.lower ⟨i,e⟩
        simp [hd] at h⟩
      simp
    | succ d =>
      rw [pow_succ']
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (k i) (pow_nonneg (Real.exp_pos _).le _))
      rw [add_mul,one_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine add_le_add (one_le_pow₀ (k1 i)) (Finset.sum_le_sum fun e _ => (ih e).trans ?_)
      have hl := D.lower ⟨i,e⟩
      change _ < D.depth i at hl
      refine (pow_le_pow_right₀ (k1 _) (show D.depth (D.src ⟨i,e⟩) ≤ d by omega)).trans ?_
      refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) _
      rw [D.scale]
      exact mul_le_mul_of_nonneg_left (P.mono (D.rel _)) (scale_pos _).le

namespace Path
variable {D} {i : I}

def edges {i : I} : D.Path i → List D.Edge
  | .nil _ => []
  | .cons e p => ⟨_,e⟩ :: edges p

def start {i : I} : D.Path i → I
  | .nil i => i
  | .cons _ p => start p

lemma length (p : D.Path i) : p.edges.length ≤ D.depth i := by
  induction p with
  | nil => simp [edges]
  | cons e _ ih =>
    rw [edges, List.length_cons]
    exact lt_of_le_of_lt ih (D.lower ⟨_,e⟩)

lemma start_le (p : D.Path i) : |b.v p.start| ≤ |b.v i| ∧ b.T p.start = b.T i := by
  induction p with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons _ _ ih => exact ⟨ih.1.trans (D.rel _), ih.2.trans (D.scale _)⟩

lemma edge_le (p : D.Path i) (e : D.Edge) (he : e ∈ p.edges) :
    |b.v e.1| ≤ |b.v i| ∧ b.T e.1 = b.T i := by
  induction p with
  | nil => simp [edges] at he
  | cons _ _ ih =>
    rw [edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨le_rfl,rfl⟩
    · exact ⟨(ih he).1.trans (D.rel _), (ih he).2.trans (D.scale _)⟩

def weight (c : I → R) (u v : D.Edge → R) (p : D.Path i) : R :=
  (p.edges.map u).prod * c p.start * (p.edges.reverse.map v).prod

end Path

variable {c x : I → R} {u v : D.Edge → R}

lemma expand (hr : ∀ i, x i = c i + ∑ e, u ⟨i,e⟩ * x (D.src ⟨i,e⟩) * v ⟨i,e⟩)
    (i) : ∑ p : D.Path i, p.weight c u v = x i := by
  induction i using D.induction with
  | step i ih =>
    rw [hr i, ← Equiv.sum_comp (D.pathEquiv i), Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_sigma]
    congr 1
    · change (Path.nil i).weight c u v = _
      simp [Path.weight, Path.edges, Path.start]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [← ih e, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      change (Path.cons e p).weight c u v = _
      simp [Path.weight, Path.edges, Path.start, mul_assoc]

/-- Solution of an affine scalar recurrence is tame, given jointly tame
constants and edge terms. -/
public lemma tame (hc : L.Tame b c) (hu : L.Tame (b.comp D.dst) u) (hv : L.Tame (b.comp D.dst) v)
    (hr : ∀ i, x i = c i + ∑ e, u ⟨i,e⟩ * x (D.src ⟨i,e⟩) * v ⟨i,e⟩) :
    L.Tame b x := by
  refine (L.sum (fun i (p : D.Path i) => p.weight c u v) D.path_count ?_).congr (D.expand hr)
  let J := (Σ i, D.Path i)
  have hl : Poly (b.comp Sigma.fst).v (fun p : J => p.2.edges.length) :=
    (D.poly.comp Sigma.fst).of_le' fun p => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr p.2.length
  have hs : (b.comp (fun p : J => p.2.start)).Le (b.comp Sigma.fst) :=
    .of_same_scale ((Poly.refl _).of_le fun p => p.2.start_le.1)
      (funext fun p => p.2.start_le.2)
  exact ((hu.path_prod (fun p : J => p.2.edges) hl (fun p => p.2.edge_le)).mul
    (hc.reindex (fun p : J => p.2.start) hs)).mul
    (hv.path_prod (fun p : J => p.2.edges.reverse) (by simpa using hl)
      (fun p e he => p.2.edge_le e (List.mem_reverse.mp he)))

end DAG

namespace DAG
variable (D : DAG b) {m n : I → Shape} {c x : CMat R m n}

/-- Nodes split according to coordinates; each incoming edge also
ranges over the coordinates at its source. -/
@[instance_reducible]
def split {s : I → Shape} (hs : b.Fits s) : DAG (b.comp (Sigma.fst (β := fun i => s i))) where
  E i := .sigma (fun e : D.E i.1 => s (D.src ⟨i.1,e⟩))
  src e := ⟨D.src ⟨e.1.1,e.2.1⟩, e.2.2⟩
  depth i := D.depth i.1
  fits := (D.fits.sigma (hs.reindex D.src D.src_le)).comp Sigma.fst
  poly := D.poly.comp Sigma.fst
  rel e := D.rel ⟨e.1.1,e.2.1⟩
  scale e := D.scale ⟨e.1.1,e.2.1⟩
  lower e := D.lower ⟨e.1.1,e.2.1⟩

/-- Matrix affine recurrence, with varying shapes. -/
public lemma good
    {u : CMat R (fun e => m (D.dst e)) (fun e => m (D.src e))}
    {v : CMat R (fun e => n (D.src e)) (fun e => n (D.dst e))}
    (hc : L.Good b c) (hu : L.Good (b.comp D.dst) u) (hv : L.Good (b.comp D.dst) v)
    (hr : ∀ i, x i = c i + ∑ e, u ⟨i,e⟩ * x (D.src ⟨i,e⟩) * v ⟨i,e⟩) :
    L.Good b x := by
  refine ⟨hc.row, hc.col, ?_⟩
  let D' := D.split (hc.row.mul hc.col)
  let down (e : D'.Edge) : D.Edge := ⟨e.1.1,e.2.1⟩
  refine D'.tame hc.tame
    (hu.entry_reindex down .rfl (fun e => e.1.2.1) (fun e => e.2.2.1))
    (hv.entry_reindex down .rfl (fun e => e.2.2.2) (fun e => e.1.2.2)) ?_
  rintro ⟨i,a,b⟩
  change x i a b = c i a b + ∑ t : (Σ e : D.E i, m (D.src ⟨i,e⟩) × n (D.src ⟨i,e⟩)),
    u ⟨i,t.1⟩ a t.2.1 * x (D.src ⟨i,t.1⟩) t.2.1 t.2.2 * v ⟨i,t.1⟩ t.2.2 b
  erw [hr, Matrix.add_apply, Matrix.sum_apply, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_assoc, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

end DAG

public section

variable {K : Type}

namespace Plot.Good
variable {m n : I → Shape} {x : CMat R m n}

lemma of_factor {f : J → I} {g : K → I} (r : J → K) (h : ∀ j, g (r j) = f j)
    (hx : L.Good (b.comp g) (m := fun t => m (g t)) (n := fun t => n (g t))
      (fun t => x (g t))) :
    L.Good (b.comp f) (m := fun t => m (f t)) (n := fun t => n (f t))
      (fun t => x (f t)) := by
  rw [← funext h]
  exact hx.comp r

lemma of_surjective {g : K → I} (h : Function.Surjective g)
    (hx : L.Good (b.comp g) (m := fun t => m (g t)) (n := fun t => n (g t))
      (fun t => x (g t))) : L.Good b x := by
  choose r hr using h
  exact of_factor (x := x) (f := fun i => i) r hr hx

lemma on_range {g : K → I}
    (hx : L.Good (b.comp g) (m := fun t => m (g t)) (n := fun t => n (g t))
      (fun t => x (g t))) :
    L.Good (b.comp Subtype.val) (m := fun t : Set.range g => m t) (n := fun t => n t)
      (fun t => x t) := by
  choose r hr using fun t : Set.range g => t.property
  exact of_factor (x := x) r hr hx


lemma cover₂ (f : J → I) (g : K → I)
    (h : ∀ i, (∃ j, f j = i) ∨ (∃ k, g k = i))
    (hf : L.Good (b.comp f) (m := fun t => m (f t)) (n := fun t => n (f t)) (fun t => x (f t)))
    (hg : L.Good (b.comp g) (m := fun t => m (g t)) (n := fun t => n (g t)) (fun t => x (g t))) :
    L.Good b x := by
  refine cover (fun t : Bool => if t then Set.range g else Set.range f)
    (fun i => (h i).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)) ?_
  rintro (_|_)
  · exact on_range (x := x) hf
  · exact on_range (x := x) hg

end Plot.Good

/-- DAG principle for a single incoming edge (except at initial nodes). -/
structure SingleStep (b : Budget I) (start : K → I) (prev post : J → I) : Prop where
  cover (i) : (∃ k, start k = i) ∨ (∃ j, post j = i)
  separate (j k) : post j ≠ start k
  inj : Function.Injective post
  rel (j) : |b.v (prev j)| ≤ |b.v (post j)|
  scale (j) : b.T (prev j) = b.T (post j)
  depth : ∃ d : I → ℕ, Poly b.v (fun i => d i) ∧ ∀ j, d (prev j) < d (post j)

namespace SingleStep
variable {start : K → I} {prev post : J → I} (h : SingleStep b start prev post)

include h
lemma le : (b.comp prev).Le (b.comp post) :=
  .of_same_scale ((Poly.refl _).of_le h.rel) (funext h.scale)

lemma good {m n : I → Shape} {x : CMat R m n}
    {u : CMat R (fun j => m (post j)) (fun j => m (prev j))}
    {v : CMat R (fun j => n (prev j)) (fun j => n (post j))}
    {c : CMat R (fun j => m (post j)) (fun j => n (post j))}
    (hx : L.Good (b.comp start) (m := fun k => m (start k)) (n := fun k => n (start k))
      (fun k => x (start k)))
    (hc : L.Good (b.comp post) c)
    (hu : L.Good (b.comp post) u)
    (hv : L.Good (b.comp post) v)
    (hr : ∀ j, x (post j) = c j + u j * x (prev j) * v j) :
    L.Good b x := by
  classical
  have hs (i) : Subsingleton {j // post j = i} :=
    ⟨fun a b => Subtype.ext (h.inj (a.2.trans b.2.symm))⟩
  let (i : I) : Fintype {j // post j = i} := Fintype.ofFinite _
  obtain ⟨d,hd,hl⟩ := h.depth
  let D : DAG b :=
    { E := fun i => .of {j // post j = i}
      src := fun e => prev e.2.1
      depth := d
      fits := by
        refine (ScaledModerate.const _ _ 1).of_le' fun i => ?_
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        change (Fintype.card {j // post j = i} : ℝ) ≤ 1
        exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr (hs i)
      poly := hd
      rel := by rintro ⟨_,_,rfl⟩; exact h.rel _
      scale := by rintro ⟨_,_,rfl⟩; exact h.scale _
      lower := by rintro ⟨_,_,rfl⟩; exact hl _ }
  let f (j : J) : D.Edge := ⟨post j,j,rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_,j,rfl⟩
    exact ⟨j,rfl⟩
  let U : CMat R (fun e => m (D.dst e)) (fun e => m (D.src e)) := by
    rintro ⟨_,j,rfl⟩; exact u j
  let V : CMat R (fun e => n (D.src e)) (fun e => n (D.dst e)) := by
    rintro ⟨_,j,rfl⟩; exact v j
  have hU : L.Good (b.comp D.dst) U := Plot.Good.of_surjective hf hu
  have hV : L.Good (b.comp D.dst) V := Plot.Good.of_surjective hf hv
  let w (i) (e : D.E i) : Matrix (m i) (n i) R :=
    U ⟨i,e⟩ * x (D.src ⟨i,e⟩) * V ⟨i,e⟩
  let y : CMat R m n := fun i => x i - ∑ e, w i e
  refine D.good (c := y) ?_ hU hV (fun i => (sub_add_cancel (x i) _).symm)
  refine Plot.Good.cover₂ start post h.cover (hx.congr fun k => ?_) (hc.congr fun j => ?_)
  · have : IsEmpty (D.E (start k)) := ⟨fun e => h.separate e.1 k e.2⟩
    dsimp only [y]
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  · dsimp only [y]
    erw [Fintype.sum_eq_single (⟨j,rfl⟩ : D.E (post j))]
    · exact eq_sub_iff_add_eq.mpr (hr j).symm
    intro e he
    exact absurd ((hs (post j)).allEq _ _) he


@[elab_as_elim]
lemma induction {p : I → Prop} (init : ∀ k, p (start k))
    (step : ∀ j, p (prev j) → p (post j)) (i : I) : p i := by
  obtain ⟨d,_,hd⟩ := h.depth
  induction i using WellFounded.induction (measure d).wf with
  | h i ih =>
    rcases h.cover i with ⟨k,rfl⟩ | ⟨j,rfl⟩
    · exact init k
    · exact step j (ih _ (hd j))

omit h

lemma bump (b : Budget I) :
    SingleStep b.bump (fun i => (i,0)) (fun t => t) (fun t => (t.1,t.2+1)) where
  cover := by
    rintro ⟨i,_|k⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨(i,k),rfl⟩
  separate := by simp
  inj := by rintro ⟨_,_⟩ ⟨_,_⟩ e; simpa using e
  rel t := by
    simp only [Budget.bump_v]
    rw [abs_of_nonneg (by positivity)]
    apply le_trans _ (le_abs_self _)
    gcongr; omega
  scale _ := rfl
  depth := ⟨Prod.snd, b.bump_bound.poly, fun _ => Nat.lt_succ_self _⟩

lemma chain {n : I → ℕ} (hn : Poly b.v (fun i => n i)) :
    SingleStep (b.comp Sigma.fst)
      (fun i => (⟨i,0⟩ : (Σ i, Fin (n i + 1))))
      (fun t : (Σ i, Fin (n i)) => ⟨t.1,t.2.castSucc⟩)
      (fun t => ⟨t.1,t.2.succ⟩) where
  cover := by
    rintro ⟨i,k⟩
    induction k using Fin.cases with
    | zero => exact .inl ⟨i,rfl⟩
    | succ k => exact .inr ⟨⟨i,k⟩,rfl⟩
  separate := by
    rintro ⟨i,k⟩ j h
    have : i = j := congrArg Sigma.fst h
    subst j
    simp at h
  inj := by
    rintro ⟨i,_⟩ ⟨j,_⟩ h
    have : i = j := congrArg Sigma.fst h
    subst j
    simpa using h
  rel _ := le_rfl
  scale _ := rfl
  depth := by
    refine ⟨(fun t => t.2.val), (hn.comp Sigma.fst).of_le' (fun t => ?_), fun _ => Nat.lt_succ_self _⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp t.2.isLt)

end SingleStep

namespace Plot.Good

lemma sum {m n : I → Shape} (hm : b.Fits m) (hn : b.Fits n)
    {ι : I → Type} [∀ i, Fintype (ι i)]
    (hι : ScaledModerate b.v b.T (fun i => Fintype.card (ι i)))
    (x : ∀ i, ι i → Matrix (m i) (n i) R)
    (hx : L.Good (b.comp Sigma.fst)
      (m := fun t => m t.1) (n := fun t => n t.1)
      (fun t : (Σ i, ι i) => x t.1 t.2)) :
    L.Good b (m := m) (n := n) (fun i => ∑ j, x i j) := by
  apply test hm hn
  intro J r a c
  refine (L.sum (fun j t => x (r j) t (a j) (c j)) (hι.comp r) ?_).congr ?_
  · exact hx.entry_reindex (fun t : (Σ j, ι (r j)) => ⟨r t.1,t.2⟩) .rfl
      (fun t => a t.1) (fun t => c t.1)
  · intro j
    rw [Matrix.sum_apply]

lemma list_prod {m : I → Shape} (hm : b.Fits m)
    (x : ∀ i, List (Matrix (m i) (m i) R))
    (hl : Poly b.v (fun i => (x i).length))
    (hx : L.Good (b.comp Sigma.fst)
      (m := fun t => m t.1) (n := fun t => m t.1)
      (fun t : (Σ i, Fin (x i).length) => (x t.1).get t.2)) :
    L.Good b (m := m) (n := m) (fun i => (x i).prod) := by
  let P := (Σ i, Fin ((x i).length+1))
  let y : CMat R (fun t : P => m t.1) (fun t => m t.1) :=
    fun t => ((x t.1).take t.2.val).prod
  have hh := hm.comp (fun t : (Σ i, Fin (x i).length) => t.1)
  have hy : L.Good (b.comp Sigma.fst) y := by
    refine (SingleStep.chain hl).good ?_ (zero hh hh) (one hh) hx ?_
    · exact (one (L := L) hm).congr fun i => by simp [y]
    rintro ⟨i,k⟩
    change ((x i).take (k.val+1)).prod =
      0 + 1 * ((x i).take k.val).prod * (x i).get k
    rw [List.take_succ_eq_append_getElem k.isLt]
    simp
  exact (hy.comp (fun i => ⟨i,Fin.last _⟩)).congr fun i => by simp [y]

lemma prod {m : I → Shape} (hm : b.Fits m)
    {n : I → ℕ} (hn : Poly b.v (fun i => n i))
    (x : ∀ i, Fin (n i) → Matrix (m i) (m i) R)
    (hx : L.Good (b.comp Sigma.fst)
      (m := fun t => m t.1) (n := fun t => m t.1)
      (fun t : (Σ i, Fin (n i)) => x t.1 t.2)) :
    L.Good b (m := m) (n := m) (fun i => (List.ofFn (x i)).prod) := by
  refine list_prod hm _ (by simpa using hn) ?_
  let f (t : (Σ i, Fin (List.ofFn (x i)).length)) : (Σ i, Fin (n i)) :=
    ⟨t.1, Fin.cast (by simp) t.2⟩
  refine (hx.comp f).congr ?_
  rintro ⟨i,k⟩
  simp [f]
  rfl

lemma pow {m : I → Shape} {x : CMat R m m} {n : I → ℕ}
    (hx : L.Good b x) (hn : Poly b.v (fun i => n i)) :
    L.Good b (m := m) (n := m) (fun i => x i ^ n i) := by
  refine (prod hx.row hn (fun i _ => x i) (hx.comp Sigma.fst)).congr fun i => ?_
  simp

end Plot.Good

end
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
