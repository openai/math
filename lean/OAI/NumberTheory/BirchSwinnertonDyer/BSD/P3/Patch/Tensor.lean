module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Strict

/-!
# Composition of simultaneous modifications

Crucial for using only unary insertions to construct general modifications.
This really gives the simultaneous kernel criterion on the tensor product grid;
normal-form strictness for the inner modification allows doing the completed
tests for the outer factor through it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {N : Net I T}

variable {ι : Type*}
variable {a : Cut T} {P : Period}

theorem Map.HasDuration.arr {f : Map X X} (h : f.HasDuration a) (ι : Type*) :
    (f.arr ι).HasDuration a := by
  obtain ⟨g, hb, hd, he⟩ := h
  rw [he]
  exact ⟨_, Map.bijective_arr hb ι, hd.arr ι, rfl⟩

theorem range_shift_arr (x : X.arr ι) (a) :
    x ∈ Set.range ((X.arr ι).shift a) ↔ ∀ i, proj i x ∈ Set.range (X.shift a) := by
  refine ⟨fun h i => (proj i).map_range_shift h, fun h => ?_⟩
  exact ⟨piMk _ fun i => (h i).choose, pi_ext fun i => (h i).choose_spec⟩

namespace Desk

variable (d : Desk X a P)

def arr (ι : Type*) : Desk (X.arr ι) a P where
  act := (X.arrEnd ι).comp d.act
  degree r := (d.degree r).arr ι
  dur := d.dur.arr ι
  reg := injective_shift_pi fun _ => d.reg

theorem respects_proj (i : ι) : (d.arr ι).Respects d (proj i) := fun _ _ => rfl

theorem scalar_mul_rev {p q : P.L} {k l : ℕ} (h : P.Fits p k) (g : P.Fits q l) :
    d.scalar (h.mul g) = d.scalar g * d.scalar h := by
  rw [d.scalar_mul h g]
  exact Map.ext fun _ => (d.respects_scalar h).scalar g _

variable {s t : Type*} [Fintype s] [Fintype t]
variable {k l : ℕ}

theorem curry_kronecker {A : Matrix s s P.L} {B : Matrix t t P.L}
    (h : P.Clears A k) (g : P.Clears B l) (x) :
    X.curry s t (d.cleared (h.kronecker g) x) =
      (d.cleared g).arr s ((d.arr t).cleared h (X.curry s t x)) := by
  apply pi_ext; intro i
  apply pi_ext; intro j
  rw [proj_proj_curry, proj_cleared, Fintype.sum_prod_type, Finset.sum_comm,
    Map.proj_arr, proj_cleared]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [proj_cleared, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [(d.respects_proj j').scalar, proj_proj_curry]
  exact Map.congr_fun (d.scalar_mul_rev (h i i') (g j j')) _

variable [DecidableEq s]

theorem Respects.range_cleared {d : Desk X a P} {e : Desk Y a P} {f : Map X Y}
    (hf : d.Respects e f)
    (hs : ∀ (n : ℕ) x, f x ∈ Set.range (Y.shift (n • a)) ↔ x ∈ Set.range (X.shift (n • a)))
    {A : (Matrix s s P.L)ˣ} (h : P.Clears A.val k) (x) :
    f.arr s x ∈ Set.range (e.cleared h) ↔ x ∈ Set.range (d.cleared h) := by
  obtain ⟨l, g⟩ := P.clear_matrix (A⁻¹).val
  rw [e.range_cleared h g, d.range_cleared h g, ← hf.cleared, range_shift_arr, range_shift_arr]
  simp only [Map.proj_arr, hs]

end Desk

variable {s t : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
variable {A : Grid I N.P s} {B : Grid I N.P t} {k l : I → ℕ}
variable {u : Win N X} {v : Win N Y}

namespace Win

variable (u)

theorem pass_reindex (hk : A.Clears k) (e : s ≃ t) (i x) :
    u.Pass (hk.reindex e) i (X.reindex e x) ↔ u.Pass hk i x := by
  unfold Pass
  rw [Map.arr_reindex]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (bijective_reindex _ e).2 y
    exact ⟨z, (bijective_reindex _ e).1 (((u.desk i).reindex_cleared e e (hk i) z).trans hy)⟩
  · rintro ⟨z, hz⟩
    rw [← hz, Desk.reindex_cleared _ e e]
    exact ⟨_, rfl⟩

theorem pass_tensor (hk : A.Clears k) (hl : B.Clears l) (i x) :
    u.Pass (hk.tensor hl) i (X.uncurry s t x) ↔
    ((X.toComp (N.c i)).arr t).arr s x ∈
      Set.range ((((u.desk i).cleared (hl i)).arr s).comp (((u.desk i).arr t).cleared (hk i))) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨_, (((u.desk i).curry_kronecker (hk i) (hl i) z).symm.trans
      (congrArg (curry _ s t) hz))⟩
  · rintro ⟨z, hz⟩
    refine ⟨uncurry _ s t z, ?_⟩
    exact congrArg (uncurry _ s t)
      (((u.desk i).curry_kronecker (hk i) (hl i) (uncurry _ s t z)).trans hz)

theorem pass_tensor_right (hk : A.Clears k) (hl : B.Clears l) {i x}
    (h : u.Pass (hk.tensor hl) i (X.uncurry s t x)) (a) :
    u.Pass hl i (proj a x) := by
  rw [u.pass_tensor hk hl] at h
  obtain ⟨z, hz⟩ := h
  exact ⟨proj a (((u.desk i).arr t).cleared (hk i) z), congrArg (proj a) hz⟩

end Win

namespace IsPatch

variable [Finite I]

theorem pass_tensor_iff {θ : Map Y (X.arr t)} (q : IsPatch u B l θ)
    (h : v.RespectsArr u θ) (hk : A.Clears k) (i y) :
    u.Pass (hk.tensor q.clears) i (X.uncurry s t (θ.arr s y)) ↔ v.Pass hk i y := by
  rw [u.pass_tensor hk q.clears]
  have hr : (v.desk i).Respects ((u.desk i).arr t) (q.norm i) := q.norm_act h i
  unfold Win.Pass
  rw [← hr.range_cleared (q.strict i)]
  have he : ((X.toComp (N.c i)).arr t).arr s (θ.arr s y) =
      ((u.desk i).cleared (q.clears i)).arr s
        ((q.norm i).arr s ((Y.toComp (N.c i)).arr s y)) :=
    pi_ext fun a => (q.cleared_norm_toComp i (proj a y)).symm
  rw [he]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, Map.injective_arr ((u.desk i).injective_cleared (q.clears i)) s hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [Map.comp_apply, hz]⟩

theorem tensor {η : Map Z (Y.arr s)} {θ : Map Y (X.arr t)}
    (p : IsPatch v A k η) (q : IsPatch u B l θ) (h : v.RespectsArr u θ) :
    IsPatch u (A.tensor B) (k+l) ((X.uncurry s t).comp ((θ.arr s).comp η)) where
  clears := p.clears.tensor q.clears
  degree := by
    rw [N.cost_add]
    exact (X.degree_uncurry ..).zero_comp ((q.degree.arr s).comp p.degree)
  injective _ _ e := p.injective (Map.injective_arr q.injective s (congrArg (X.curry s t) e))
  range x := by
    constructor
    · rintro ⟨z, rfl⟩ i
      exact (q.pass_tensor_iff h p.clears i _).mpr (p.pass i z)
    · rw [← uncurry_curry x]
      generalize X.curry s t x = x'
      intro hx
      have : x' ∈ Set.range (θ.arr s) := by
        have ha (a) : proj a x' ∈ Set.range θ :=
          (q.range _).mpr fun i => u.pass_tensor_right p.clears q.clears (hx i) a
        exact ⟨piMk _ (fun a => (ha a).choose), pi_ext fun a => (ha a).choose_spec⟩
      obtain ⟨y, rfl⟩ := this
      obtain ⟨z, rfl⟩ := (p.range y).mpr fun i => (q.pass_tensor_iff h p.clears i _).mp (hx i)
      exact ⟨_, rfl⟩

/-- Conversely, through a compatible inner splice, the outer splice can be
tested on the composition. -/
theorem of_tensor {η : Map Z (Y.arr s)} {θ : Map Y (X.arr t)}
    (q : IsPatch u B l θ) (h : v.RespectsArr u θ) (hk : A.Clears k)
    (hd : η.Degree (N.cost k))
    (p : IsPatch u (A.tensor B) (k+l) ((X.uncurry s t).comp ((θ.arr s).comp η))) :
    IsPatch v A k η where
  clears := hk
  degree := hd
  injective _ _ e := p.injective (by simp [e])
  range y := by
    constructor
    · rintro ⟨z, rfl⟩ i
      exact (q.pass_tensor_iff h hk i _).mp (p.pass i z)
    · intro hy
      obtain ⟨z, hz⟩ := (p.range _).mpr fun i => (q.pass_tensor_iff h hk i _).mpr (hy i)
      exact ⟨z, Map.injective_arr q.injective s (congrArg (X.curry _ _) hz)⟩

theorem one {η : Map Y (X.arr s)} (hb : Bijective η) (hd : η.Degree 0) :
    IsPatch u 1 0 η where
  clears := .one
  degree := by rw [N.cost_zero]; exact hd
  injective := hb.1
  range _ := iff_of_true (hb.2 _) (fun i => u.pass_trivial _ i rfl rfl _)

theorem bijective_one {η : Map Y (X.arr s)} (p : IsPatch u 1 0 η) : Bijective η :=
  ⟨p.injective, fun x => (p.range _).mpr fun i => u.pass_trivial _ i rfl rfl x⟩

theorem reindex {η : Map Y (X.arr s)} (p : IsPatch u A k η) (e : s ≃ t) :
    IsPatch u (A.reindex e) k ((X.reindex e).comp η) where
  clears := p.clears.reindex e
  degree := (degree_reindex ..).zero_comp p.degree
  injective := (bijective_reindex ..).1.comp p.injective
  range x := by
    constructor
    · rintro ⟨y, rfl⟩ i
      exact (u.pass_reindex p.clears e i _).mpr (p.pass i y)
    · obtain ⟨z, rfl⟩ := (bijective_reindex _ e).2 x
      intro hx
      obtain ⟨y, rfl⟩ := (p.range z).mpr fun i => (u.pass_reindex p.clears e i _).mp (hx i)
      exact ⟨_, rfl⟩

end IsPatch
end Space

namespace Grid

variable {s t : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
variable {P : Period}

@[simp] theorem reindex_symm (A : Grid I P s) (e : s ≃ t) :
    (A.reindex e).reindex e.symm = A := by
  ext
  simp

end Grid

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {N : Net I T}

theorem injective_shift_compAt_of_slot {a b : Cut T}
    (h : ∀ n : ℕ, Injective ((X.slot [n • a]).shift b)) :
    Injective ((X.compAt a).shift b) := fun _ _ he =>
  comp_ext fun n => h n (by rw [← Map.map_shift, ← Map.map_shift, he])

private theorem BoxReg.cost_compAt [Finite I] (h : BoxReg N X) (i k) :
    Injective ((X.compAt (N.c i)).shift (N.cost k)) := by
  refine injective_shift_cost (fun j => ?_) k
  by_cases e : j = i
  · subst j; exact injective_shift_compAt (h.one i)
  · exact injective_shift_compAt_of_slot (h.pair e)

namespace Win

variable {u : Win N X} {v : Win N Y} {z : Win N Z}

theorem respects_id (u : Win N X) : u.Respects u (Map.id X) :=
  fun i => (u.w i).respects_id

theorem respects_zero (u : Win N X) (v : Win N Y) : u.Respects v 0 := by
  intro i r x; simp

theorem respects_shift (u : Win N X) (b) : u.Respects u (X.shift b) :=
  fun i => (u.w i).respects_shift b

theorem Respects.comp {f : Map X Y} {g : Map Y Z}
    (hg : v.Respects z g) (hf : u.Respects v f) : u.Respects z (g.comp f) :=
  fun i => (hg i).comp (hf i)

theorem Respects.of_comp {f : Map X Y} {g : Map Y Z}
    (hg : v.Respects z g) (hi : ∀ i, Injective (g.compAt (N.c i)))
    (h : u.Respects z (g.comp f)) : u.Respects v f := by
  intro i r x; apply hi
  rw [hg i r]
  simpa only [Map.compAt_comp, Map.comp_apply] using h i r x

theorem respects_shift_cost [Finite I] (u : Win N X) (v : Win N Y) (k) (f : Map X Y) :
    u.Respects v ((Y.shift (N.cost k)).comp f) ↔ u.Respects v f :=
  ⟨(v.respects_shift _).of_comp
      (fun i => by rw [Map.compAt_shift]; exact v.box.cost_compAt i k),
    (v.respects_shift _).comp⟩

theorem Respects.add {f g : Map X Y} (hf : u.Respects v f) (hg : u.Respects v g) :
    u.Respects v (f + g) := by
  intro i r x
  rw [Map.compAt_add, Map.add_apply, Map.add_apply, hf i r, hg i r, map_add]

theorem Respects.sum {ι : Type*} {s : Finset ι} {f : ι → Map X Y}
    (hf : ∀ j ∈ s, u.Respects v (f j)) : u.Respects v (∑ j ∈ s, f j) :=
  Finset.sum_induction f (u.Respects v) (fun _ _ => add) (u.respects_zero v) hf

end Win
end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
