import OAI.CategoryTheory.HorizontalBar.FreeBasis

/-!
Height truncations of morphism complexes and a criterion for lifting maps on cohomology across
opposite height bounds.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! ## Upper good truncations as strict subobjects -/

structure Height where
  weight : Degree → ℤ
  add : ∀ d e, weight (d+e) = weight d + weight e
  step : weight step = 1

namespace Height
variable (h : Height)

lemma zero : h.weight 0 = 0 := by
  have := h.add 0 0
  rw [zero_add] at this
  omega

lemma sub (d e) : h.weight (d-e) = h.weight d - h.weight e := by
  have := h.add (d-e) e
  rw [sub_add_cancel] at this
  omega

local notation "Δ" => OAI.Algebra.BigradedComplex.step

def low (k : ℤ) (X : Cochain) : Submodule ℂ X where
  carrier := {x | ∀ d, k < h.weight d → X.cx.proj d x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun a b d p => by rw [map_add,a d p,b d p,add_zero]
  smul_mem' := fun _ _ a d p => by rw [map_smul,a d p,smul_zero]

lemma low_stable (k) (X : Cochain) : X.cx.toGrading.IsGraded (h.low k X) := by
  intro e x a d p
  by_cases t : d = e
  · subst e; rw [X.cx.proj_idempotent, a d p]
  · exact X.cx.proj_orthogonal d e x t

def cut (k : ℤ) (X : Cochain) : Morita.Subcomplex X where
  sub := h.low k X ⊓ Submodule.comap X.d (h.low k X)
  stable := fun d x a => ⟨h.low_stable _ _ _ _ a.1,
    show X.d _ ∈ h.low k X from (X.proj_d d x).symm ▸ h.low_stable _ _ _ (X.d x) a.2⟩
  diff := fun _ a => ⟨a.2, by
    change X.d (X.d _) ∈ h.low k X
    rw [X.dd]
    exact Submodule.zero_mem _⟩

variable {X Y Z : Cochain} {k l : ℤ}

lemma low_mem {d} {x : X} (g : x ∈ X.G d) (b : h.weight d ≤ k) :
    x ∈ h.low k X :=
  fun _ p => X.cx.proj_eq_zero_of_ne (fun t => p.not_ge (t.symm ▸ b)) g

lemma low_ind (r : X → Prop)
    (z : r 0)
    (add : ∀ x y, r x → r y → r (x+y))
    (g : ∀ d, h.weight d ≤ k → ∀ x ∈ X.G d, r x) :
    ∀ x ∈ h.low k X, r x := by
  intro x a
  refine X.cx.induction_proj r z add x (fun d => ?_)
  rcases le_or_gt (h.weight d) k with b|b
  · exact g d b _ (X.cx.mem_component.mpr (X.cx.proj_idempotent ..))
  · exact (a d b).symm ▸ z

lemma low_pair (p : Pairing X Y Z) :
    ∀ x ∈ h.low k X, ∀ y ∈ h.low l Y,
      p.e x y ∈ h.low (k+l) Z := by
  apply h.low_ind
  · intros; rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · intro x z a b y hy
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (a y hy) (b y hy)
  intro d hd x gx
  apply h.low_ind
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro y z a b
    rw [map_add]
    exact Submodule.add_mem _ a b
  · intro e he y gy
    exact h.low_mem (p.deg gx gy) (by rw [h.add]; omega)

lemma cut_pair (p : Pairing X Y Z) {x : X} {y : Y}
    (a : x ∈ (h.cut k X).sub) (b : y ∈ (h.cut l Y).sub) :
    p.e x y ∈ (h.cut (k+l) Z).sub := by
  refine ⟨h.low_pair p x a.1 y b.1, ?_⟩
  change Z.d _ ∈ h.low _ _
  rw [p.deriv]
  apply Submodule.add_mem _ (h.low_pair p _ a.2 y b.1)
  refine h.low_pair p _ ?_ _ b.2
  refine h.low_ind (fun z => X.parity z ∈ h.low k X) ?_ ?_ ?_ x a.1
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro _ _ i j; rw [map_add]; exact Submodule.add_mem _ i j
  · intro _ u _ g; rw [X.parity_G g]; exact Submodule.smul_mem _ _ (h.low_mem g u)

lemma mem_cut {d} {x : X} (g : x ∈ X.G d) (c : X.d x = 0) (b : h.weight d ≤ k) :
    x ∈ (h.cut k X).sub :=
  ⟨h.low_mem g b, show X.d x ∈ h.low k X from c.symm ▸ Submodule.zero_mem _⟩

lemma cut_high {d} {x : (h.cut k X).c} (g : x ∈ (h.cut k X).c.G d) (b : k < h.weight d) :
    x = 0 :=
  Subtype.ext ((X.cx.mem_component.mp ((h.cut k X).graded.mp g)).symm.trans
    ((Subtype.property x).1 d b))

lemma class_high {d} {x : Morita.Cohomology (h.cut k X).c} (g : Morita.Homogeneous d x)
    (b : k < h.weight d) :
    x = 0 := by
  obtain ⟨y, hy, _, rfl⟩ := (h.cut k X).c.surj_G g
  obtain rfl := h.cut_high hy b
  exact (h.cut k X).c.cl_zero _

lemma class_inj {d} {x : Morita.Cohomology (h.cut k X).c} (g : Morita.Homogeneous d x)
    (n : Morita.CohomologyMap.ofMap (h.cut k X).inc x = 0) : x = 0 := by
  rcases le_or_gt (h.weight d) k with b | b
  · obtain ⟨y, hy, c, rfl⟩ := (h.cut k X).c.surj_G g
    obtain ⟨v, hv⟩ := (X.cl_eq0 _).mp n
    have e : X.d (X.cx.proj (d-Δ) v) = (h.cut k X).inc y := by
      rw [X.proj_d, hv, sub_add_cancel]
      exact X.cx.mem_component.mp ((h.cut k X).inc.preservesDegree hy)
    have m : X.cx.proj (d-Δ) v ∈ (h.cut k X).sub :=
      ⟨h.low_mem (X.cx.mem_component.mpr (X.cx.proj_idempotent ..)) (by rw [h.sub, h.step]; omega),
       show X.d _ ∈ h.low k X from e.symm ▸ (Subtype.property y).1⟩
    exact ((h.cut k X).c.cl_eq0 _).mpr ⟨⟨_, m⟩, Subtype.ext e⟩
  · exact h.class_high g b

lemma class_lift {d} {y : Morita.Cohomology X} (g : Morita.Homogeneous d y) (b : h.weight d ≤ k) :
    ∃ x, Morita.Homogeneous d x ∧ Morita.CohomologyMap.ofMap (h.cut k X).inc x = y := by
  obtain ⟨z, gz, c, rfl⟩ := X.surj_G g
  have cz : (h.cut k X).c.d ⟨z, h.mem_cut gz c b⟩ = 0 := Subtype.ext c
  exact ⟨_, (h.cut k X).c.cl_G cz ((h.cut k X).graded.mpr gz), rfl⟩

open Filter

lemma eventual_cut (x : X) : ∀ᶠ n in atTop, x ∈ (h.cut n X).sub := by
  induction x using X.cx.toGrading.induction with
  | A _ _ a b => exact (a.and b).mono fun _ p => Submodule.add_mem _ p.1 p.2
  | H d x g =>
    refine (eventually_ge_atTop (h.weight d+1)).mono ?_
    intro n b
    exact ⟨h.low_mem g (by omega), h.low_mem (X.cx.d_mem g) (by rwa [h.add, h.step])⟩

lemma class_injective : Function.Injective (Morita.CohomologyMap.ofMap (h.cut k X).inc) := by
  let f := Morita.CohomologyMap.ofMap (h.cut k X).inc
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  let L := (h.cut k X).c.coh.cx.toGrading
  refine L.induction_proj (· = 0) rfl (by simp) x ?_
  intro d
  refine h.class_inj (L.mem_component.mpr (L.proj_idempotent ..)) ?_
  exact (L.map_proj X.coh.cx.toGrading f.toLinearMap (fun _ _ g => f.map_degree g) d x).trans
    ((congrArg (X.coh.cx.proj d) hx).trans (map_zero _))

lemma class_bij (a : ∀ d, k < h.weight d → ∀ x : Morita.Cohomology X, Morita.Homogeneous d x → x =
      0) :
    Function.Bijective (Morita.CohomologyMap.ofMap (h.cut k X).inc) := by
  refine ⟨h.class_injective, ?_⟩
  intro x
  induction x using X.coh.cx.toGrading.induction with
  | A _ _ p q =>
    obtain ⟨x, rfl⟩ := p
    obtain ⟨y, rfl⟩ := q
    exact ⟨x+y, map_add ..⟩
  | H d x g =>
    rcases le_or_gt (h.weight d) k with b | b
    · obtain ⟨z, _, e⟩ := h.class_lift g b
      exact ⟨z, e⟩
    rw [a d b x g]
    exact ⟨0, map_zero _⟩

variable {I J : Type}

def truncateCategory (A : Morita.IndexedCategory I) : Morita.IndexedCategory I where
  homComplex i j := (h.cut 0 (A.homComplex i j)).c
  compPair i j l := (h.cut 0 _).liftPair
    (((A.compPair i j l).arg₁ (h.cut 0 _).inc).arg₂ (h.cut 0 _).inc)
    (fun x y => h.cut_pair (k := 0) (l := 0) (A.compPair i j l) (Subtype.property x) (Subtype.property y))
  assoc _ _ _ := Subtype.ext (A.assoc ..)
  id i := ⟨A.id i, h.mem_cut (A.id_degree i) (A.id_closed i) h.zero.le⟩
  id_degree i := (h.cut 0 _).graded.mpr (A.id_degree i)
  id_closed i := Subtype.ext (A.id_closed i)
  id_comp _ _ _ := Subtype.ext (A.id_comp ..)
  comp_id _ _ _ := Subtype.ext (A.comp_id ..)

def incl (A : Morita.IndexedCategory I) : Morita.DGFunctor (h.truncateCategory A) A where
  obj := id
  map _ _ := (h.cut 0 _).inc
  map_comp _ _ := rfl
  map_unit _ := rfl

variable {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}

def truncateBimodule (k : ℤ) (P : Morita.Bimodule A B) :
    Morita.Subbimodule (P.res (h.incl A) (h.incl B)) where
  entry i j := h.cut k (P.c i j)
  left i i' j a x hx := by
    have := h.cut_pair (k := 0) (l := k) (P.pairLeft i i' j) (Subtype.property a) hx
    rw [zero_add] at this
    exact this
  right i j j' x a hx := by
    have := h.cut_pair (k := k) (l := 0) (P.pairRight i j j') hx (Subtype.property a)
    rw [add_zero] at this
    exact this

lemma ground_mem_cut {i j : Unit} (x : Morita.scalarAlgebra.homComplex i j) :
    x ∈ (h.cut 0 (Morita.scalarAlgebra.homComplex i j)).sub :=
  h.mem_cut (DGCat.TensorUnit.mem_degree_zero x) rfl h.zero.le

def truncateRightModule (k : ℤ) (M : Morita.RightModule B) :
    Morita.Subbimodule (M.resR (h.incl B)) where
  entry i j := h.cut k (M.c i j)
  left i i' j a x hx := by
    have := h.cut_pair (k := 0) (l := k) (M.pairLeft i i' j) (h.ground_mem_cut a) hx
    rw [zero_add] at this
    exact this
  right i j j' x a hx := (h.truncateBimodule k M).right i j j' x a hx

lemma incl_ff (a : ∀ i j d, 0 < h.weight d → ∀ x : A.cohomHom i j, Morita.Homogeneous d x → x = 0) :
    (Morita.toQuasiFunctor (h.incl A)).FullyFaithful := by
  intro i j
  rw [funext (Morita.toQuasiFunctor_cohomology (h.incl A) i j)]
  exact h.class_bij (a i j)

end Height

end

end OAI.CategoryTheory.DG

/-! ## Weight bounds -/

namespace OAI.CategoryTheory.DG.Height

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y : Cochain} (w : Height)

def CohomologyNonpositive (X : Cochain) :=
  ∀ d (x : Morita.Cohomology X), Morita.Homogeneous d x → 0 < w.weight d → x = 0

def CohomologyNonnegative (X : Cochain) :=
  ∀ d (x : Morita.Cohomology X), Morita.Homogeneous d x → w.weight d < 0 → x = 0

def Concentrated (X : Cochain) :=
  ∀ d (x : Morita.Cohomology X), Morita.Homogeneous d x → w.weight d ≠ 0 → x = 0

def Nonpositive (X : Cochain) := ∀ d (x : X), x ∈ X.G d → 0 < w.weight d → x = 0

def Nonnegative (X : Cochain) := ∀ d (x : X), x ∈ X.G d → w.weight d < 0 → x = 0

def cohomological : Height := ⟨Prod.fst, fun _ _ => rfl, rfl⟩

variable {w}

lemma Concentrated.below (h : w.Concentrated X) : w.CohomologyNonpositive X :=
  fun _ _ g d => h _ _ g d.ne'

lemma Concentrated.above (h : w.Concentrated X) : w.CohomologyNonnegative X :=
  fun _ _ g d => h _ _ g d.ne

lemma Nonpositive.below (h : w.Nonpositive X) : w.CohomologyNonpositive X := by
  intro d x g s
  obtain ⟨y, gy, _, rfl⟩ := X.surj_G g
  obtain rfl := h d y gy s
  exact X.cl_zero _

lemma Nonnegative.above (h : w.Nonnegative X) : w.CohomologyNonnegative X := by
  intro d x g s
  obtain ⟨y, gy, _, rfl⟩ := X.surj_G g
  obtain rfl := h d y gy s
  exact X.cl_zero _

lemma CohomologyNonpositive.of_injective (h : w.CohomologyNonpositive Y)
    (f : Morita.CohomologyMap X Y) (hf : Injective f) :
    w.CohomologyNonpositive X := by
  intro d x g s
  apply hf
  rw [map_zero]
  exact h d _ (f.graded g) s

lemma CohomologyNonnegative.of_injective (h : w.CohomologyNonnegative Y)
    (f : Morita.CohomologyMap X Y) (hf : Injective f) :
    w.CohomologyNonnegative X := by
  intro d x g s
  apply hf
  rw [map_zero]
  exact h d _ (f.graded g) s

lemma CohomologyNonnegative.of_bijective (h : w.CohomologyNonnegative X)
    (f : Morita.CohomologyMap X Y) (hf : Bijective f) :
    w.CohomologyNonnegative Y :=
  h.of_injective (f.inv hf) (f.inv_bijective hf).injective

end

end OAI.CategoryTheory.DG.Height

/-! ## Strict orthogonality -/

namespace OAI.CategoryTheory.DG.Height

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y Z : Cochain} {w : Height}

lemma Nonpositive.closed (b : w.Nonpositive X) {d} {x : X} (g : x ∈ X.G d)
    (s : w.weight d = 0) : X.d x = 0 :=
  b _ _ (X.cx.d_mem g) (by rw [w.add, w.step, s]; decide)

lemma Nonnegative.eq (a : w.Nonnegative X) {d} {x y : X}
    (gx : x ∈ X.G d) (gy : y ∈ X.G d) (s : w.weight d = 0)
    {cx : X.d x = 0} {cy : X.d y = 0} (e : X.cl x cx = X.cl y cy) : x = y := by
  obtain ⟨z, hz⟩ := (X.cl_eq _ _).mp e
  rw [← sub_eq_zero, ← X.cx.mem_component.mp (Submodule.sub_mem _ gx gy), ← hz, X.d_proj,
    a _ _ (X.cx.mem_component.mpr (X.cx.proj_idempotent ..)) (by rw [w.sub,w.step,s]; decide), map_zero]

lemma Nonpositive.induct (b : w.Nonpositive X) (p : X → Prop) (z : p 0)
    (a : ∀ x y, p x → p y → p (x+y))
    (h : ∀ d, w.weight d ≤ 0 → ∀ x ∈ X.G d, p x) (x) : p x := by
  induction x using X.cx.toGrading.induction with
  | A => exact a _ _ ‹_› ‹_›
  | H d x g =>
    rcases le_or_gt (w.weight d) 0 with l|l
    · exact h d l x g
    · rwa [b d x g l]

lemma hom_ext (b : w.Nonpositive X) (a : w.Nonnegative Y) (f g : Hom X Y)
    (h : ∀ x, mapH f x = mapH g x) : ∀ x, f x = g x := by
  refine b.induct _ (by simp) ?_ ?_
  · intro _ _ u v; simp [u, v]
  · intro d l x m
    rcases l.lt_or_eq with l|l
    · rw [a d (f x) (f.preservesDegree m) l, a d (g x) (g.preservesDegree m) l]
    · have := h (X.cl x (b.closed m l))
      rw [mapH_cl, mapH_cl] at this
      exact a.eq (f.preservesDegree m) (g.preservesDegree m) l this

lemma pair_ext (b : w.Nonpositive X) (c : w.Nonpositive Y) (a : w.Nonnegative Z)
    (p q : Pairing X Y Z) (h : ∀ x y, p.H.e x y = q.H.e x y) :
    ∀ x y, p.e x y = q.e x y := by
  refine b.induct _ (by simp) ?_ ?_
  · intro _ _ u v y; simp [u, v]
  intro d l x m
  refine c.induct _ (by simp) ?_ ?_
  · intro _ _ u v; rw [map_add, map_add, u, v]
  intro e r y n
  by_cases s : w.weight (d+e) < 0
  · rw [a _ _ (p.deg m n) s, a _ _ (q.deg m n) s]
  rw [w.add] at s
  have := h (X.cl x (b.closed m (by omega))) (Y.cl y (c.closed n (by omega)))
  rw [Pairing.H_cl, Pairing.H_cl] at this
  exact a.eq (p.deg m n) (q.deg m n) (by rw [w.add];omega) this

lemma pair_square (b : w.Nonpositive X) (c : w.Nonpositive Y) (a : w.Nonnegative Z)
    {X' Y' Z' : Cochain} (p : Pairing X Y Z') (q : Pairing X' Y' Z)
    (f : Hom X X') (g : Hom Y Y') (k : Hom Z' Z)
    (h : ∀ x y, mapH k (p.H.e x y) = q.H.e (mapH f x) (mapH g y)) :
    ∀ x y, k (p.e x y) = q.e (f x) (g y) := by
  refine pair_ext b c a (p.post k) ((q.arg₁ f).arg₂ g) ?_
  intro x y
  obtain ⟨x, cx, rfl⟩ := X.surj x
  obtain ⟨y, cy, rfl⟩ := Y.surj y
  exact h (X.cl x cx) (Y.cl y cy)

end

end OAI.CategoryTheory.DG.Height

/-!
## Strict negative tail

All degrees of negative weight and their differentials.
-/

namespace OAI.CategoryTheory.DG.Height

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y Z : Cochain} {w : Height}

lemma nonpositive_cut : w.Nonpositive (w.cut 0 X).c :=
  fun _ _ => w.cut_high

lemma Nonpositive.mem (b : w.Nonpositive X) (x : X) :
    x ∈ (w.cut 0 X).sub :=
  ⟨fun _ d => b _ _ (X.cx.mem_component.mpr (X.cx.proj_idempotent ..)) d,
   fun _ d => b _ _ (X.cx.mem_component.mpr (X.cx.proj_idempotent ..)) d⟩

private def exactTop (w : Height) (X : Cochain) : Submodule ℂ X where
  carrier := {x | ∀ d, w.weight d = 0 → X.cx.proj d x ∈ LinearMap.range X.d}
  zero_mem' := fun _ _ => by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := fun a b d l => by rw [map_add];exact Submodule.add_mem _ (a d l) (b d l)
  smul_mem' := fun c _ a d l => by rw [map_smul]; exact Submodule.smul_mem _ c (a d l)

def tail (w : Height) (X : Cochain) : Morita.Subcomplex X where
  sub := (w.cut 0 X).sub ⊓ w.exactTop X
  stable d x h := ⟨(w.cut 0 X).stable d x h.1, fun e l => by
    by_cases t : e = d
    · subst d; rw [X.cx.proj_idempotent]; exact h.2 _ l
    · rw [X.cx.proj_orthogonal e d x t]
      exact Submodule.zero_mem _⟩
  diff _ h := ⟨(w.cut 0 X).diff h.1, fun d _ => by rw [X.d_proj];exact ⟨_, rfl⟩⟩

variable {d : Degree} {x : X}

lemma tail_neg (g : x ∈ X.G d) (l : w.weight d < 0) :
    x ∈ (w.tail X).sub :=
  ⟨⟨w.low_mem g l.le, w.low_mem (X.cx.d_mem g) (by rw [w.add, w.step]; omega)⟩,
    fun e t => by
      rw [X.cx.proj_eq_zero_of_ne (by rintro rfl; omega) g]
      exact Submodule.zero_mem _⟩

lemma tail_exact (g : x ∈ X.G d) (l : w.weight d = 0) (c : X.d x = 0) :
    x ∈ (w.tail X).sub ↔ X.cl x c = 0 := by
  rw [X.cl_eq0]
  exact ⟨fun h => X.cx.mem_component.mp g ▸ h.2 _ l, fun ⟨y, hy⟩ =>
    ⟨w.mem_cut g c l.le, fun _ _ => by rw [← hy,X.d_proj]; exact ⟨_,rfl⟩⟩⟩

lemma nonpositive_tail : w.Nonpositive (w.tail X).c :=
  fun d x g l => Subtype.ext
    ((X.cx.mem_component.mp ((w.tail X).graded.mp g)).symm.trans ((Subtype.property x).1.1 d l))

lemma CohomologyNonnegative.acyclic_tail (a : w.CohomologyNonnegative X) :
    (w.tail X).c.cx.Acyclic := by
  intro d x hx
  obtain ⟨g, c⟩ := (w.tail X).c.cx.mem_cycles.mp hx
  rcases le_or_gt (w.weight d) 0 with l|l
  · have m := (w.tail X).inc.preservesDegree g
    have n := map_closed (w.tail X).inc c
    have e : X.cl _ n = 0 := l.lt_or_eq.elim
      (fun h => a _ _ (X.cl_G n m) h)
      (fun h => (tail_exact m h n).mp (Subtype.property x))

    obtain ⟨y, hy⟩ := (X.cl_eq0 _).mp e
    have z : X.cx.proj (d - Algebra.BigradedComplex.step) y ∈ X.G (d - Algebra.BigradedComplex.step) :=
      X.cx.mem_component.mpr (X.cx.proj_idempotent ..)
    refine ⟨⟨_, tail_neg z (by rw [w.sub, w.step]; omega)⟩, (w.tail X).graded.mpr z, Subtype.ext ?_⟩
    change X.d (X.cx.proj _ y) = _
    rw [X.proj_d, hy, sub_add_cancel]
    exact X.cx.mem_component.mp m
  · rw [nonpositive_tail _ x g l]
    exact Submodule.zero_mem _

lemma tail_map (f : Hom X Y) (h : x ∈ (w.tail X).sub) :
    f x ∈ (w.tail Y).sub := by
  refine nonpositive_tail.induct
    (fun z => f ((w.tail X).inc z) ∈ (w.tail Y).sub) ?_ ?_ ?_ ⟨x, h⟩
  · simp
  · intro _ _ a b; simp; exact Submodule.add_mem _ a b
  · intro d l z g
    have m := (w.tail X).inc.preservesDegree g
    rcases l.lt_or_eq with l|l
    · exact tail_neg (f.preservesDegree m) l
    have c := map_closed (w.tail X).inc (nonpositive_tail.closed g l)
    refine (tail_exact (f.preservesDegree m) l (map_closed f c)).mpr ?_
    change mapH f (X.cl _ c) = 0
    rw [(tail_exact (x := (w.tail X).inc z) m l c).mp (Subtype.property z)]
    simp

private lemma pair_tail (p : Pairing X Y Z)
    (b : w.Nonpositive X) (c : w.Nonpositive Y)
    (h : ∀ d e (x : Morita.Cohomology X) (y : Morita.Cohomology Y), Morita.Homogeneous d x →
        Morita.Homogeneous e y →
      w.weight d = 0 → w.weight e = 0 → p.H.e x y = 0) :
    ∀ x y, p.e x y ∈ (w.tail Z).sub := by
  refine b.induct _ (by simp) ?_ ?_
  · intro _ _ u v y
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (u y) (v y)
  intro d l x m
  refine c.induct _ (by simp) ?_ ?_
  · intro _ _ u v; rw [map_add]; exact Submodule.add_mem _ u v
  intro e r y n
  by_cases s : w.weight (d+e) < 0
  · exact tail_neg (p.deg m n) s
  rw [w.add] at s
  have l0 : w.weight d = 0 := by omega
  have r0 : w.weight e = 0 := by omega
  exact (tail_exact (p.deg m n) (by rw [w.add]; omega)
    (p.deriv_closed (b.closed m l0) (c.closed n r0))).mpr
      (h d e _ _ (X.cl_G (b.closed m l0) m) (Y.cl_G (c.closed n r0) n) l0 r0)

lemma tail_inc_zero {x : Morita.Cohomology (w.tail X).c} (g : Morita.Homogeneous d x)
    (l : w.weight d = 0) :
    mapH (w.tail X).inc x = 0 := by
  obtain ⟨z, m, c, rfl⟩ := (w.tail X).c.surj_G g
  exact (tail_exact ((w.tail X).inc.preservesDegree m) l
    (map_closed (w.tail X).inc c)).mp (Subtype.property z)

lemma pair_left_tail (p : Pairing X Y Z) (c : w.Nonpositive Y)
    (h : x ∈ (w.tail X).sub) (y : Y) :
    p.e x y ∈ (w.tail Z).sub := by
  refine pair_tail (p.arg₁ (w.tail X).inc) nonpositive_tail c ?_ ⟨x, h⟩ y
  intro d e z t g _ l _
  trans p.H.e (mapH (w.tail X).inc z) t
  · obtain ⟨_, _, rfl⟩ := (w.tail X).c.surj z
    obtain ⟨_, _, rfl⟩ := Y.surj t
    rfl
  · rw [tail_inc_zero g l, map_zero]; rfl

lemma pair_right_tail (p : Pairing X Y Z) (b : w.Nonpositive X)
    (x : X) {y : Y} (h : y ∈ (w.tail Y).sub) :
    p.e x y ∈ (w.tail Z).sub := by
  refine pair_tail (p.arg₂ (w.tail Y).inc) b nonpositive_tail ?_ x ⟨y, h⟩
  intro d e z t _ g _ l
  trans p.H.e z (mapH (w.tail Y).inc t)
  · obtain ⟨_, _, rfl⟩ := X.surj z
    obtain ⟨_, _, rfl⟩ := (w.tail Y).c.surj t
    rfl
  · rw [tail_inc_zero g l, map_zero]

end

end OAI.CategoryTheory.DG.Height

/-! `BigradedDG.Morita.IndexedCategory.cohomologyCategory` cohomology DG category over the same
objects. -/

namespace OAI.CategoryTheory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {I J : Type} {X Y Z : Cochain}

/-- Cohomology DG category. -/
def BigradedDG.Morita.IndexedCategory.cohomologyCategory (A : Morita.IndexedCategory I) :
    Morita.IndexedCategory I where
  homComplex i j := (A.homComplex i j).coh
  compPair i j k := (A.compPair i j k).H
  assoc x y z := (Morita.cohomComp_assoc x y z).symm
  id := A.one
  id_degree := A.one_degree
  id_closed _ := rfl
  id_comp _ _ := Morita.id_cohomComp
  comp_id _ _ := Morita.cohomComp_id

namespace BigradedDG.Morita.CohomologyMap

private def quotientExtension (V : Cochain) : V →ₗ[ℂ] Cohomology V :=
  Classical.choose (LinearMap.exists_extend V.onto)

private def classProjection (V : Cochain) : V →ₗ[ℂ] Cohomology V :=
  V.cx.sumMaps fun g => (V.coh.cx.proj g).comp (quotientExtension V)

private theorem classProjection_degree {g} {x : X} (hx : x ∈ X.G g) :
    Homogeneous g (classProjection X x) := by
  rw [classProjection, X.cx.sumMaps_apply hx]
  exact X.coh.cx.mem_component.mpr (X.coh.cx.proj_idempotent ..)

private theorem classProjection_on {x : X} (c : X.d x = 0) : classProjection X x = X.cl x c := by
  suffices ∀ z : X.cycles, classProjection X z = X.onto z from this ⟨x, c⟩
  intro z
  induction z using X.cycleComplex.induction with
  | A => simp_all
  | H g z hz =>
    have hv : (z : X) ∈ X.G g :=
      X.cx.mem_component.mpr (congrArg Subtype.val (X.cycleComplex.mem_component.mp hz))
    rw [classProjection, X.cx.sumMaps_apply hv, LinearMap.comp_apply]
    have e : quotientExtension X z = X.onto z := DFunLike.congr_fun
      (Classical.choose_spec (LinearMap.exists_extend X.onto)) z
    rw [e]
    exact X.coh.cx.mem_component.mp (X.cl_G z.property hv)

def liftToCohomology (f : CohomologyMap X Y) : Hom X Y.coh where
  map := f.toLinearMap.comp (classProjection X)
  preservesDegree := fun _ _ g => f.map_degree (classProjection_degree g)
  comm x := by
    change f (classProjection X (X.d x)) = 0
    rw [classProjection_on (X.dd x), (X.cl_eq0 _).mpr ⟨x, rfl⟩, map_zero]

lemma liftToCohomology_on (f : CohomologyMap X Y) {x} (c : X.d x = 0) :
    f.liftToCohomology x = f (X.cl x c) :=
  congrArg f (classProjection_on c)

def iteratedCohomology (X : Cochain) : CohomologyMap X X.coh where
  toFun x := X.coh.cl x rfl
  map_add' _ _ := X.coh.cl_add _ _
  map_smul' _ _ := X.coh.cl_smul _ _
  graded _ _ := X.coh.cl_G rfl

lemma iteratedCohomology_bijective (X : Cochain) : Bijective (iteratedCohomology X) := by
  constructor
  · intro x y e
    obtain ⟨_, h⟩ := (X.coh.cl_eq rfl rfl).mp e
    exact sub_eq_zero.mp h.symm
  · intro x
    obtain ⟨y, _, rfl⟩ := X.coh.surj x
    exact ⟨y, rfl⟩

lemma liftToCohomology_cohomology (f : CohomologyMap X Y) (x) :
    ofMap f.liftToCohomology x = iteratedCohomology Y (f x) := by
  obtain ⟨x, c, rfl⟩ := X.surj x
  exact Y.coh.cl_congr (f.liftToCohomology_on c)

end BigradedDG.Morita.CohomologyMap

namespace DG.Height
variable (h : Height)

/-- Strict upper bound zero. -/
def NonpositiveSupport (X : Cochain) : Prop := ∀ d, 0 < h.weight d → ∀ x ∈ X.G d, x = 0

/-- Derived upper bound zero. -/
def BoundedCohomologyAbove (X : Cochain) : Prop := h.NonpositiveSupport X.coh

/-- Derived lower bound zero. -/
def BoundedCohomologyBelow (X : Cochain) : Prop :=
  ∀ d, h.weight d < 0 → ∀ x : Morita.Cohomology X, Morita.Homogeneous d x → x = 0

lemma nonpositiveSupport_cut (X : Cochain) : h.NonpositiveSupport (h.cut 0 X).c :=
  fun _ b _ g => h.cut_high g b

variable {h}

lemma BoundedCohomologyBelow.cut (a : h.BoundedCohomologyBelow X) :
    h.BoundedCohomologyBelow (h.cut 0 X).c :=
  fun _ b _ g => h.class_inj g (a _ b _ ((Morita.CohomologyMap.ofMap (h.cut 0 X).inc).map_degree g))

lemma NonpositiveSupport.upper (a : h.NonpositiveSupport X) : h.BoundedCohomologyAbove X := by
  intro d b x g
  obtain ⟨x, gx, _, rfl⟩ := X.surj_G g
  obtain rfl := a d b x gx
  exact X.cl_zero _

lemma NonpositiveSupport.top (a : h.NonpositiveSupport X) {d} {x} (g : x ∈ X.G d)
    (b : 0 ≤ h.weight d) :
    X.d x = 0 :=
  a _ (by rw [h.add, h.step]; omega) _ (X.cx.d_mem g)

lemma liftToCohomology_eq (s : h.NonpositiveSupport X) (t : h.BoundedCohomologyBelow Y)
    (p : Hom X Y.coh) (f : Morita.CohomologyMap X Y)
    (e : ∀ x, Morita.CohomologyMap.ofMap p x = (Morita.CohomologyMap.iteratedCohomology Y) (f x))
      (x) :
    p x = f.liftToCohomology x := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H d x g =>
    rcases lt_or_ge (h.weight d) 0 with b|b
    · exact (t d b _ (p.preservesDegree g)).trans
        (t d b _ (f.liftToCohomology.preservesDegree g)).symm
    · have c := s.top g b
      rw [f.liftToCohomology_on c]
      exact (Morita.CohomologyMap.iteratedCohomology_bijective Y).injective (e (X.cl x c))

lemma liftToCohomology_pair {U V W : Cochain} (s : h.NonpositiveSupport X)
    (s' : h.NonpositiveSupport Y) (t : h.BoundedCohomologyBelow W)
    (p : Pairing X Y Z) (q : Pairing U V W)
    (f : Morita.CohomologyMap X U) (g : Morita.CohomologyMap Y V) (k : Morita.CohomologyMap Z W)
    (e : ∀ x y, k (p.H.e x y) = q.H.e (f x) (g y)) (x y) :
    k.liftToCohomology (p.e x y) = q.H.e (f.liftToCohomology x) (g.liftToCohomology y) := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H d x hx =>
    induction y using Y.cx.toGrading.induction with
    | A => simp [*]
    | H d' y hy =>
      by_cases bx : 0 < h.weight d
      · simp [s d bx x hx]
      by_cases by' : 0 < h.weight d'
      · simp [s' d' by' y hy]
      rcases lt_or_ge (h.weight (d+d')) 0 with b|b
      · exact (t _ b _ (k.liftToCohomology.preservesDegree (p.deg hx hy))).trans
          (t _ b _ (q.H.deg (f.liftToCohomology.preservesDegree hx) (g.liftToCohomology.preservesDegree hy))).symm
      · rw [h.add] at b
        have cx := s.top hx (by omega)
        have cy := s'.top hy (by omega)
        rw [f.liftToCohomology_on cx, g.liftToCohomology_on cy, ←e, Pairing.H_cl,
            k.liftToCohomology_on]

end DG.Height
open scoped BigradedDG.Morita

/-- Multiplicative graded map on cohomology. -/
structure BigradedDG.Morita.GradedAlgebraMap (A B : Morita.DGAlgebra) where
  toCohomologyMap : Morita.CohomologyMap (A.homComplex () ()) (B.homComplex () ())
  mul : ∀ x y, toCohomologyMap (x ⋄ y) = toCohomologyMap x ⋄ toCohomologyMap y
  one : toCohomologyMap (A.one ()) = B.one ()

variable {A B : Morita.DGAlgebra} {h : DG.Height}

def BigradedDG.Morita.GradedAlgebraMap.ofRing (r : Morita.AlgebraCohomology A →ₐ[ℂ]
      Morita.AlgebraCohomology B)
    (gr : ∀ g x, Morita.Homogeneous g x.val → Morita.Homogeneous g (r x).val) :
    Morita.GradedAlgebraMap A B where
  toCohomologyMap := ⟨r.toLinearMap, gr⟩
  mul := map_mul r
  one := map_one r

def BigradedDG.Morita.GradedAlgebraMap.id (A : Morita.DGAlgebra) : Morita.GradedAlgebraMap A A :=
  ⟨Morita.CohomologyMap.id _, fun _ _ => rfl, rfl⟩

namespace DG.Height

def toCohomology (s : h.NonpositiveSupport (A.homComplex () ()))
    (t : h.BoundedCohomologyBelow (B.homComplex () ()))
    (f : Morita.GradedAlgebraMap A B) : Morita.DGFunctor A B.cohomologyCategory where
  obj := id
  map _ _ := f.toCohomologyMap.liftToCohomology
  map_comp := liftToCohomology_pair s s t _ _ _ _ _ f.mul
  map_unit _ := (f.toCohomologyMap.liftToCohomology_on (A.id_closed ())).trans f.one

lemma toCohomology_h (s : h.NonpositiveSupport (A.homComplex () ()))
    (t : h.BoundedCohomologyBelow (B.homComplex () ())) (f : Morita.GradedAlgebraMap A B) (x) :
    Morita.CohomologyMap.ofMap ((toCohomology s t f).map () ()) x =
      (Morita.CohomologyMap.iteratedCohomology _) (f.toCohomologyMap x) :=
  f.toCohomologyMap.liftToCohomology_cohomology x

def project (s : h.NonpositiveSupport (A.homComplex () ()))
    (t : h.BoundedCohomologyBelow (A.homComplex () ())) :
    Morita.DGFunctor A A.cohomologyCategory :=
  toCohomology s t (.id A)

lemma project_h (s : h.NonpositiveSupport (A.homComplex () ()))
    (t : h.BoundedCohomologyBelow (A.homComplex () ())) :
    Morita.CohomologyMap.ofMap ((project s t).map () ()) = Morita.CohomologyMap.iteratedCohomology
      (A.homComplex () ()) :=
  DFunLike.ext _ _ (toCohomology_h s t (.id A))

lemma project_quasi (s : h.NonpositiveSupport (A.homComplex () ()))
    (t : h.BoundedCohomologyBelow (A.homComplex () ())) :
    ((project s t).map () ()).QuasiIso := by
  rw [quasi_iff_total]
  change Bijective (Morita.CohomologyMap.ofMap _)
  rw [project_h]
  exact Morita.CohomologyMap.iteratedCohomology_bijective _

end DG.Height

end

end OAI.CategoryTheory
