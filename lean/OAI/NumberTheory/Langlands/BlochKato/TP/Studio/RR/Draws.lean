module

public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Arrows of submodule systems

We represent arrows as functions, required to be linear only on each stage,
modulo equality on stages. Thus can compose and further restrict without
changing any of the data. In applications the domain stages are directed;
if they cover then one gets an honest linear map.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {R : Type*} [Ring R] {A B C : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- One-stage arrowhood. -/
structure Draw (a : Submodule R A) (b : Submodule R B) (f : A → B) : Prop where
  mem : ∀ ⦃x⦄, x ∈ a → f x ∈ b
  add : ∀ ⦃x⦄, x ∈ a → ∀ ⦃y⦄, y ∈ a → f (x+y) = f x + f y
  smul : ∀ r : R, ∀ ⦃x⦄, x ∈ a → f (r • x) = r • f x

namespace Draw

variable {a a' : Submodule R A} {b b' : Submodule R B} {c : Submodule R C}
  {f g : A → B}

def lin (hf : Draw a b f) : a →ₗ[R] b where
  toFun x := ⟨f x, hf.mem x.property⟩
  map_add' x y := Subtype.ext (hf.add x.property y.property)
  map_smul' r x := Subtype.ext (hf.smul r x.property)

theorem zero (hf : Draw a b f) : f 0 = 0 :=
  congrArg Subtype.val (map_zero hf.lin)

theorem neg (hf : Draw a b f) {x} (hx : x ∈ a) : f (-x) = -f x :=
  congrArg Subtype.val (map_neg hf.lin (⟨x,hx⟩:a))

theorem sub (hf : Draw a b f) {x} (hx : x ∈ a) {y} (hy : y ∈ a) :
    f (x-y) = f x - f y :=
  congrArg Subtype.val (map_sub hf.lin (⟨x,hx⟩:a) (⟨y,hy⟩:a))

theorem of_lin {f : A →ₗ[R] B} (h : ∀ ⦃x⦄, x ∈ a → f x ∈ b) :
    Draw a b f where
  mem := h
  add _ _ _ _ := map_add _ _ _
  smul _ _ _ := map_smul _ _ _

theorem of_id (a : Submodule R A) : Draw a a id :=
  of_lin (f := LinearMap.id) (fun _ => id)

theorem restrict (hf : Draw a b f) (h : a' ≤ a)
    (m : ∀ ⦃x⦄, x ∈ a' → f x ∈ b') :
    Draw a' b' f where
  mem := m
  add _ hx _ hy := hf.add (h hx) (h hy)
  smul r _ hx := hf.smul r (h hx)

theorem mono (hf : Draw a b f) (h : a' ≤ a) (k : b ≤ b') :
    Draw a' b' f :=
  hf.restrict h (fun _ hx => k (hf.mem (h hx)))

theorem congr (hf : Draw a b f) (eq : Set.EqOn f g a) : Draw a b g where
  mem _ hx := (eq hx) ▸ hf.mem hx
  add _ hx _ hy := by rw [← eq (a.add_mem hx hy), ← eq hx, ← eq hy, hf.add hx hy]
  smul r _ hx := by rw [← eq (a.smul_mem r hx), ← eq hx, hf.smul r hx]

theorem comp {g : B → C} (hg : Draw b c g) (hf : Draw a b f) :
    Draw a c (g ∘ f) where
  mem _ hx := hg.mem (hf.mem hx)
  add _ hx _ hy := by
    simp only [Function.comp_apply, hf.add hx hy, hg.add (hf.mem hx) (hf.mem hy)]
  smul r _ hx := by simp only [Function.comp_apply, hf.smul r hx, hg.smul r (hf.mem hx)]

theorem inverse (hf : Draw a b f) {g : B → A}
    (m : ∀ ⦃y⦄, y ∈ b → g y ∈ a)
    (l : ∀ ⦃x⦄, x ∈ a → g (f x) = x)
    (r : ∀ ⦃y⦄, y ∈ b → f (g y) = y) :
    Draw b a g where
  mem := m
  add _ hx _ hy := by
    simpa only [hf.add (m hx) (m hy), r hx, r hy] using (l (a.add_mem (m hx) (m hy)))
  smul k _ hx := by
    simpa only [hf.smul k (m hx), r hx] using (l (a.smul_mem k (m hx)))

end Draw

variable {ι : Type*}

def Draws (U : ι → Submodule R A) (V : ι → Submodule R B)
    (f : A → B) : Prop := ∀ i, Draw (U i) (V i) f

def Same (U : ι → Submodule R A) (f g : A → B) : Prop := ∀ i, Set.EqOn f g (U i)

def Fills (U : ι → Submodule R A) : Prop := ∀ x, ∃ i, x ∈ U i

variable {U : ι → Submodule R A} {V : ι → Submodule R B}
  {W : ι → Submodule R C} {f g : A → B}

omit [AddCommGroup B] [Module R B] in
theorem Same.ext (e : Same U f g) (fill : Fills U) : f = g := by
  funext x
  obtain ⟨i,h⟩ := fill x
  exact e i h

namespace Draws

theorem of_lin {f : A →ₗ[R] B} (h : ∀ i, ∀ ⦃x⦄, x ∈ U i → f x ∈ V i) :
    Draws U V f := fun i => Draw.of_lin (h i)

theorem comp {g : B → C} (hg : Draws V W g) (hf : Draws U V f) :
    Draws U W (g ∘ f) := fun i => (hg i).comp (hf i)

theorem of_id (U : ι → Submodule R A) : Draws U U id := fun _ => Draw.of_id _

theorem congr (hf : Draws U V f) (e : Same U f g) : Draws U V g :=
  fun i => (hf i).congr (e i)

/-- Coercion definally the original function. -/
def linear (hf : Draws U V f) (dir : Directed (· ≤ ·) U) (fill : Fills U) :
    A →ₗ[R] B where
  toFun := f
  map_add' x y := by
    obtain ⟨i,h⟩ := fill x
    obtain ⟨j,k⟩ := fill y
    obtain ⟨l,m,n⟩ := dir i j
    exact (hf l).add (m h) (n k)
  map_smul' r x := by
    obtain ⟨i,h⟩ := fill x
    exact (hf i).smul r h

theorem linear_injective (hf : Draws U V f) (dir : Directed (· ≤ ·) U) (fill : Fills U)
    (inj : ∀ i, Set.InjOn f (U i)) : Function.Injective (hf.linear dir fill) := by
  intro x y e
  obtain ⟨i,h⟩ := fill x
  obtain ⟨j,k⟩ := fill y
  obtain ⟨l,m,n⟩ := dir i j
  exact inj l (m h) (n k) e

end Draws

structure DrawsIso (U : ι → Submodule R A) (V : ι → Submodule R B)
    (f : A → B) : Prop where
  draws : Draws U V f
  inj : ∀ i, Set.InjOn f (U i)
  surj : ∀ i, Set.SurjOn f (U i) (V i)

namespace DrawsIso

theorem comp {g : B → C} (hg : DrawsIso V W g) (hf : DrawsIso U V f) :
    DrawsIso U W (g ∘ f) where
  draws := hg.draws.comp hf.draws
  inj i := (hg.inj i).comp (hf.inj i) (hf.draws i).mem
  surj i := (hg.surj i).comp (hf.surj i)

theorem from_inv {g : B → A} (hf : Draws U V f)
    (m : ∀ i, ∀ ⦃y⦄, y ∈ V i → g y ∈ U i)
    (l : Same U (g ∘ f) id) (r : Same V (f ∘ g) id) :
    DrawsIso U V f where
  draws := hf
  inj i := by
    intro x hx y hy e
    exact (l i hx).symm.trans ((congrArg g e).trans (l i hy))
  surj i y hy := ⟨_,m i hy,r i hy⟩

theorem of_id (U : ι → Submodule R A) : DrawsIso U U id :=
  from_inv (g := id) (Draws.of_id U) (fun _ _ => id)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Existence of an inverse arrow. -/
theorem inverse (hf : DrawsIso U V f) (dir : Directed (· ≤ ·) U) :
    ∃ g : B → A, DrawsIso V U g ∧ Same U (g ∘ f) id ∧ Same V (f ∘ g) id := by
  classical
  let g (y : B) : A :=
    if h : ∃ x, f x = y ∧ ∃ i, x ∈ U i then h.choose else 0
  have l (i) {x} (hx : x ∈ U i) : g (f x) = x := by
    have h : ∃ z, f z = f x ∧ ∃ j, z ∈ U j := ⟨_,rfl,_,hx⟩
    unfold g; rw [dite_eq_left h]
    obtain ⟨e,j,hj⟩ := h.choose_spec
    obtain ⟨k,a,b⟩ := dir i j
    exact hf.inj k (b hj) (a hx) e
  have m (i) {y} (hy : y ∈ V i) : g y ∈ U i := by
    obtain ⟨x,hx,rfl⟩ := hf.surj i hy
    rwa [l i hx]
  have r (i) {y} (hy : y ∈ V i) : f (g y) = y := by
    obtain ⟨x,hx,rfl⟩ := hf.surj i hy
    rw [l i hx]
  refine ⟨g, from_inv ?_ (fun i => (hf.draws i).mem) @r @l, @l, @r⟩
  exact fun i => (hf.draws i).inverse (@m i) (@l i) (@r i)

def equiv (hf : DrawsIso U V f) (i) : U i ≃ₗ[R] V i :=
  LinearEquiv.ofBijective (hf.draws i).lin
    ⟨fun x y e => Subtype.ext (hf.inj i x.property y.property (congrArg Subtype.val e)), by
      intro y
      obtain ⟨x,hx,e⟩ := hf.surj i y.property
      exact ⟨⟨_,hx⟩,Subtype.ext e⟩⟩

end DrawsIso

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
