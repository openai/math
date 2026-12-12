import OAI.CategoryTheory.DG.SimplicialSets

/-!
Coinduction from componentwise lifts constructs factorizations for the injective model structure on
diagrams.
-/

/-! ## Injective model structure -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category
namespace SimplicialHomotopy
open SSet Simplicial
open SSet.modelCategoryQuillen
open HomotopicalAlgebra
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel
open MorphismProperty

namespace Coinduce

section
universe u
variable {C : Type u} [Category.{0} C]
variable {D : ℕ → C} (d : ∀ n, D (n+1) ⟶ D n)

structure Tower {L : C} (p : ∀ n, L ⟶ D n) : Prop where
  w (n : ℕ) : p (n+1) ≫ d n = p n
  lift {T : C} (u : ∀ n, T ⟶ D n) (h : ∀ n, u (n+1) ≫ d n = u n) :
    ∃ f : T ⟶ L, ∀ n, f ≫ p n = u n
  ext {T : C} {u v : T ⟶ L} (e : ∀ n, u ≫ p n = v ≫ p n) : u = v

theorem tower_of_limit (F : ℕᵒᵖ ⥤ C)
    (d : ∀ n : ℕ, F.obj (.op (n+1)) ⟶ F.obj (.op n))
    (eqn : ∀ n, F.map (homOfLE (Nat.le_succ n)).op = d n)
    {c : Cone F} (h : IsLimit c) :
    Tower d (fun n => c.π.app (.op n)) where
  w n := by rw [← eqn]; exact c.w _
  lift {T} u w := by
    let t : Cone F := ⟨T, NatTrans.ofOpSequence u fun n => by
      rw [eqn, w]; exact id_comp _⟩
    exact ⟨h.lift t, fun n => h.fac t (.op n)⟩
  ext e := h.hom_ext (fun i => e i.unop)

variable {d} {L : C} {p : ∀ n, L ⟶ D n}

theorem Tower.zero (t : Tower d p) (M : MorphismProperty C)
    (h : ∀ n, M.rlp (d n)) : M.rlp (p 0) := by
  intro X Y i hi
  constructor
  intro a b sq
  let S n := { c : Y ⟶ D n // a ≫ p n = i ≫ c }
  have e (n) (c : S n) : ∃ c' : S (n+1), c'.1 ≫ d n = c.1 := by
    have s : CommSq (a ≫ p (n+1)) i (d n) c.1 :=
      ⟨by rw [assoc, t.w]; exact c.2⟩
    have := h n i hi
    exact ⟨⟨s.lift, s.fac_left.symm⟩, s.fac_right⟩
  let c : ∀ n, S n := Nat.rec (motive := S) ⟨b, sq.w⟩ fun n c => (e n c).choose
  obtain ⟨f, r⟩ := t.lift (fun n => (c n).1) fun n => (e n (c n)).choose_spec
  exact .mk' ⟨f, t.ext fun n => by rw [assoc, r]; exact (c n).2.symm, r 0⟩

theorem Tower.interleave (t : Tower d p)
    {A : ℕ → C} (r : ∀ n, D (n+1) ⟶ A n) (s : ∀ n, A n ⟶ D n)
    (h : ∀ n, r n ≫ s n = d n) :
    Tower (fun n => s (n+1) ≫ r n) (fun n => p (n+1) ≫ r n) where
  w n := by rw [assoc, ← assoc (r _), h, ← assoc, t.w]
  lift u w := by
    obtain ⟨f, a⟩ := t.lift (fun n => u n ≫ s n) fun n => by
      rw [← h, assoc, ← assoc (s _), ← assoc, w]
    exact ⟨f, fun n => by rw [← assoc, a, assoc, w]⟩
  ext e := t.ext fun n => by
    rw [← t.w, ← h, ← assoc (p _), ← assoc, e, assoc]

end

section
variable {E : Type} [SmallCategory E]

variable {Y : E ⥤ SmallSSet} {A : E → SmallSSet} (s : ∀ x, A x ⟶ Y.obj x)

@[ext]
structure Choice (x : E) (n : SimplexCategoryᵒᵖ) where
  bottom : (Y.obj x).obj n
  lift {z : E} : (x ⟶ z) → (A z).obj n
  eqn {z : E} (g : x ⟶ z) :
    (s z).app n (lift g) = (Y.map g).app n bottom

def fiber (x : E) : SmallSSet where
  obj := Choice s x
  map f := ↾fun c =>
    { bottom := (Y.obj x).map f c.bottom
      lift := fun {z} g => (A z).map f (c.lift g)
      eqn := fun {z} g => by
        rw [NatTrans.naturality_apply, Choice.eqn, NatTrans.naturality_apply] }
  map_id n := ConcreteCategory.ext_apply fun c => Choice.ext
    (Functor.map_id_apply _ _ _) (by
      funext z g; exact Functor.map_id_apply _ _ _)
  map_comp _ _ := ConcreteCategory.ext_apply fun c => Choice.ext
    (Functor.map_comp_apply _ _ _ _) (by
      funext z g; exact Functor.map_comp_apply _ _ _ _)

def bottom (x : E) : fiber s x ⟶ Y.obj x where
  app _ := ↾Choice.bottom
  naturality _ _ _ := rfl

def proj {x z : E} (g : x ⟶ z) : fiber s x ⟶ A z where
  app _ := ↾fun c => c.lift g
  naturality _ _ _ := rfl

theorem proj_s {x z : E} (g : x ⟶ z) :
    proj s g ≫ s z = bottom s x ≫ Y.map g := by
  ext
  exact Choice.eqn _ _

def introFiber {x : E} {T : SmallSSet} (b : T ⟶ Y.obj x)
    (p : ∀ z : E, (x ⟶ z) → (T ⟶ A z))
    (h : ∀ z g, p z g ≫ s z = b ≫ Y.map g) :
    T ⟶ fiber s x where
  app n := ↾fun t =>
    ⟨b.app n t, fun {z} g => (p z g).app n t,
      fun g => ConcreteCategory.congr_hom (congr_app (h _ g) n) t⟩
  naturality _ _ f := ConcreteCategory.ext_apply fun _ => Choice.ext
    (b.naturality_apply _ _) (by
      funext z g; exact (p z g).naturality_apply f _)

theorem fiber_ext {x : E} {T : SmallSSet} {p q : T ⟶ fiber s x}
    (b : p ≫ bottom s x = q ≫ bottom s x)
    (h : ∀ z (g : x ⟶ z), p ≫ proj s g = q ≫ proj s g) :
    p = q := by
  ext n t
  have e := ConcreteCategory.congr_hom (congr_app b n) t
  apply Choice.ext
  · exact e
  funext z g
  have d := ConcreteCategory.congr_hom (congr_app (h z g) n) t
  exact d

def push {x y : E} (f : x ⟶ y) : fiber s x ⟶ fiber s y :=
  introFiber s (bottom s x ≫ Y.map f) (fun _ g => proj s (f ≫ g))
    fun _ _ => by rw [proj_s, assoc, map_comp]

theorem push_bottom {x y : E} (f : x ⟶ y) :
    push s f ≫ bottom s y = bottom s x ≫ Y.map f := rfl

theorem push_proj {x y z : E} (f : x ⟶ y) (g : y ⟶ z) :
    push s f ≫ proj s g = proj s (f ≫ g) := rfl

def cofibrant : E ⥤ SmallSSet where
  obj := fiber s
  map := push s
  map_id _ := fiber_ext s
    (by rw [push_bottom, Y.map_id, comp_id, id_comp])
    (fun _ _ => by rw [push_proj, id_comp, id_comp])
  map_comp _ _ := fiber_ext s
    (by rw [push_bottom, assoc, push_bottom, ← assoc (push ..), push_bottom, assoc, map_comp])
    (fun _ _ => by rw [assoc, push_proj, push_proj, push_proj, assoc])

def forget : cofibrant s ⟶ Y where
  app := bottom s
  naturality _ _ f := push_bottom s f

def curry {F : E ⥤ SmallSSet} (b : F ⟶ Y)
    (p : ∀ x : E, F.obj x ⟶ A x) (h : ∀ x, p x ≫ s x = b.app x) (x : E) :
    F.obj x ⟶ fiber s x :=
  introFiber s (b.app x) (fun _ g => F.map g ≫ p _) fun _ _ => by rw [assoc, h, b.naturality]

section
variable {F : E ⥤ SmallSSet} (b : F ⟶ Y)
    (p : ∀ x : E, F.obj x ⟶ A x) (h : ∀ x, p x ≫ s x = b.app x)

theorem curry_bottom (x : E) : curry s b p h x ≫ bottom s x = b.app x := rfl

theorem curry_proj {x z : E} (g : x ⟶ z) :
    curry s b p h x ≫ proj s g = F.map g ≫ p z := rfl

def curryNat (h : ∀ x, p x ≫ s x = b.app x) : F ⟶ cofibrant s where
  app := curry s b p h
  naturality _ _ f := by
    change _ = _ ≫ push _ _
    exact fiber_ext s (by
      rw [assoc, curry_bottom, assoc, push_bottom, ← assoc, curry_bottom, b.naturality])
      (fun _ _ => by rw [assoc, curry_proj, assoc, push_proj, curry_proj, map_comp, assoc])

theorem curry_eval (x : E) : (curryNat s b p h).app x ≫ proj s (𝟙 x) = p x :=
  (curry_proj s b p h _).trans (by rw [F.map_id, id_comp])

end

theorem eval_s (x : E) : proj s (𝟙 x) ≫ s x = (forget s).app x :=
  (proj_s ..).trans (by rw [Y.map_id, comp_id]; rfl)

theorem nat_ext {F : E ⥤ SmallSSet} {a b : F ⟶ cofibrant s}
    (e : ∀ x, a.app x ≫ proj s (𝟙 x) = b.app x ≫ proj s (𝟙 x)) : a = b := by
  ext1
  funext x
  apply fiber_ext s
  · change _ ≫ (forget s).app x = _ ≫ (forget s).app x
    rw [← eval_s, ← assoc, e, assoc]
  · intro z g
    have p : (cofibrant s).map g ≫ proj s (𝟙 z) = proj s g := by
      change push _ _ ≫ _ = _
      rw [push_proj, comp_id]
    rw [← p, ← assoc, ← a.naturality, assoc, e, ← assoc, b.naturality, assoc]

theorem rlp (M : MorphismProperty SmallSSet) (h : ∀ x, M.rlp (s x)) :
    (M.functorCategory E).rlp (forget s) := by
  intro F G i hi
  constructor
  intro a b sq
  have t (x : E) : CommSq (a.app x ≫ proj s (𝟙 x)) (i.app x) (s x) (b.app x) :=
    ⟨by rw [assoc, eval_s]; exact congr_app sq.w x⟩
  have inst (x : E) : HasLiftingProperty (i.app x) (s x) := h x _ (hi x)
  exact .mk' ⟨curryNat s b (fun x => (t x).lift) (fun x => (t x).fac_right),
    nat_ext s fun x => by rw [NatTrans.comp_app, assoc, curry_eval]; exact (t x).fac_left,
    NatTrans.ext (funext fun _ => rfl)⟩

theorem eval_rlp (M : MorphismProperty SmallSSet) (h : ∀ x, M.rlp (s x)) (x : E) :
    M.rlp (proj s (𝟙 x)) := by
  intro T U i hi
  constructor
  intro a b sq
  let u := b ≫ s x
  have hu : a ≫ bottom s x = i ≫ u := by
    change _ ≫ (forget s).app x = i ≫ b ≫ s x
    rw [← eval_s, ← assoc, sq.w, assoc]
  let P (t : Σ z, x ⟶ z) (r : U ⟶ A t.1) :=
    i ≫ r = a ≫ proj s t.2 ∧ r ≫ s t.1 = u ≫ Y.map t.2
  have hx : P ⟨x, 𝟙 x⟩ b := ⟨sq.w.symm, by dsimp; rw [Y.map_id, comp_id]⟩
  have hp (t) : ∃ r, P t r := by
    have k : CommSq (a ≫ proj s t.2) i (s t.1) (u ≫ Y.map t.2) :=
      ⟨by rw [assoc, proj_s, ← assoc, hu, assoc]⟩
    have := h t.1 i hi
    exact ⟨k.lift, k.fac_left, k.fac_right⟩
  classical
  let r := Function.update (fun t => (hp t).choose) ⟨x, 𝟙 x⟩ b
  have hr (t) : P t (r t) := by
    by_cases eqn : t = ⟨x, 𝟙 x⟩
    · subst t; simpa [r] using hx
    · simp only [r, Function.update_of_ne eqn]
      exact (hp t).choose_spec
  exact .mk' ⟨introFiber s u (fun z g => r ⟨z, g⟩) (fun _ _ => (hr _).2),
    fiber_ext s (by rw [assoc]; exact hu.symm)
      (fun z g => by rw [assoc]; exact (hr ⟨z, g⟩).1),
    (show r ⟨x,𝟙 x⟩ = b by simp [r])⟩

end

variable {E : Type} [SmallCategory E]

structure Step (M : MorphismProperty SmallSSet) {X Y : E ⥤ SmallSSet} (f : X ⟶ Y) where
  Z : E ⥤ SmallSSet
  i : X ⟶ Z
  d : Z ⟶ Y
  fac : i ≫ d = f
  right : (M.functorCategory E).rlp d
  A : E → SmallSSet
  r : ∀ x, Z.obj x ⟶ A x
  s : ∀ x, A x ⟶ Y.obj x
  rs (x : E) : r x ≫ s x = d.app x
  rh (x : E) : M.rlp (r x)
  sh (x : E) : M.rlp (s x)
  ih (x : E) : M (i.app x ≫ r x)

def step {M R : MorphismProperty SmallSSet} [IsWeakFactorizationSystem M R]
    {X Y : E ⥤ SmallSSet} (f : X ⟶ Y) : Step M f := by
  let d x := factorizationData M R (f.app x)
  let s x := (d x).p
  have h (x : E) : M.rlp (s x) := by
    rw [rlp_eq_of_wfs M R]; exact (d x).hp
  exact
    { Z := cofibrant s
      i := curryNat s f (fun x => (d x).i) (fun x => (d x).fac)
      d := forget s
      fac := NatTrans.ext (funext fun _ => rfl)
      right := rlp s M h
      A := fun x => (d x).Z
      r := fun x => proj s (𝟙 x)
      s := s
      rs := eval_s s
      rh := eval_rlp s M h
      sh := h
      ih := fun x => by rw [curry_eval]; exact (d x).hi }

private abbrev Lc := (cofibrations SmallSSet).functorCategory E

private abbrev La := (trivialCofibrations SmallSSet).functorCategory E

theorem component
    {D : ℕ → SmallSSet} (d : ∀ n, D (n+1) ⟶ D n)
    {L : SmallSSet} (p : ∀ n, L ⟶ D n) (t : Tower d p)
    {A : ℕ → SmallSSet} (r : ∀ n, D (n+1) ⟶ A n) (s : ∀ n, A n ⟶ D n)
    (rs : ∀ n, r n ≫ s n = d n)
    (rh : ∀ n, (trivialCofibrations _).rlp (r n))
    (sh : ∀ n, (trivialCofibrations _).rlp (s n))
    {X : SmallSSet} (i : X ⟶ L) (hi : ∀ n, trivialCofibrations _ (i ≫ p (n+1) ≫ r n)) :
    trivialCofibrations _ i := by
  let h := t.interleave r s rs
  have q : trivialFibrations SmallSSet (p 1 ≫ r 0) := by
    rw [← rlp_eq_of_wfs (cofibrations _) (trivialFibrations _)]
    apply h.zero
    intro n
    rw [rlp_eq_of_wfs (cofibrations _) (trivialFibrations _)]
    constructor
    · rw [← rlp_eq_of_wfs (trivialCofibrations _) (fibrations _)]
      exact (trivialCofibrations _).rlp.comp_mem _ _ (sh _) (rh _)
    · rw [← (_root_.HomotopicalAlgebra.weakEquivalences SmallSSet).precomp_iff _ _ (hi (n+1)).2,
          assoc, h.w]
      exact (hi n).2
  have : Mono (i ≫ p 1 ≫ r 0) := (hi 0).1
  exact ⟨mono_of_mono i (p 1 ≫ r 0),
    ((_root_.HomotopicalAlgebra.weakEquivalences SmallSSet).postcomp_iff i _ q.2).mp (hi 0).2⟩

private theorem factor :
    (La (E := E)).HasFactorization La.rlp := by
  constructor
  intro X Y f
  let mk {Z : E ⥤ SmallSSet} (g : X ⟶ Z) : Step (trivialCofibrations SmallSSet) g :=
    step (R := fibrations SmallSSet) _
  let u : ℕ → Σ Z, X ⟶ Z :=
    Nat.rec (motive := fun _ => Σ Z, X ⟶ Z) ⟨Y, f⟩
      fun _ t => ⟨_, (mk t.2).i⟩
  let m n := mk (u n).2
  let d n : (u (n+1)).1 ⟶ (u n).1 := (m n).d
  let F := ofOpSequence (X := fun n => (u n).1) d
  have t := tower_of_limit F d (ofOpSequence_map_homOfLE_succ _) (limit.isLimit F)
  obtain ⟨i, w⟩ := t.lift (fun n => (u n).2) (fun n => (m n).fac)
  refine ⟨⟨limit F, i, limit.π F (.op 0), w 0, ?_,
    t.zero La (fun n => (m n).right)⟩⟩
  intro x
  let v := (evaluation E SmallSSet).obj x
  have tv := tower_of_limit (F ⋙ v) (fun n => v.map (d n)) (fun n => by
    dsimp only [F, Functor.comp_map]
    rw [ofOpSequence_map_homOfLE_succ])
    (isLimitOfPreserves v (limit.isLimit F))
  exact component _ _ tv (fun n => (m n).r x) (fun n => (m n).s x)
    (fun n => (m n).rs x) (fun n => (m n).rh x) (fun n => (m n).sh x) _
    (fun n => by
      change trivialCofibrations _ (i.app x ≫ ((limit.cone F).π.app (.op (n+1))).app x ≫ _)
      rw [← assoc, ← NatTrans.comp_app, w]
      exact (m n).ih x)

private theorem trivialFib_factor :
    (Lc (E := E)).HasFactorization (Lc.rlp ⊓ equivs _) where
  nonempty_mapFactorizationData f := by
    let m := step (M := cofibrations SmallSSet) (R := trivialFibrations SmallSSet) f
    exact ⟨⟨_, m.i, m.d, m.fac,
      fun x => by
        have : Mono (m.i.app x ≫ m.r x) := m.ih x
        exact mono_of_mono _ (m.r x),
      m.right,
      fun x => by
        have h := (cofibrations _).rlp.comp_mem _ _ (m.rh x) (m.sh x)
        rw [m.rs, rlp_eq_of_wfs (cofibrations _) (trivialFibrations _)] at h
        exact h.2⟩⟩

private theorem weak_fib_lifts :
    (La (E := E)).rlp ⊓ equivs _ ≤ Lc.rlp := by
  intro _ _ p h
  let := trivialFib_factor (E := E)
  let d := factorizationData Lc (Lc.rlp ⊓ equivs _) p
  have i : La d.i := by
    intro x
    constructor
    · exact d.hi x
    · have hp : WeakEq d.p := d.hp.2
      have hi : WeakEq d.i := hp.left.mp (d.fac.symm ▸ h.2)
      exact hi x
  have := h.1 d.i i
  exact of_retract (RetractArrow.ofRightLiftingProperty d.fac) d.hp.1

private theorem tf_eq :
    (La (E := E)).rlp ⊓ equivs _ = Lc.rlp ⊓ equivs _ := by
  exact le_antisymm (le_inf weak_fib_lifts inf_le_right)
    (inf_le_inf_right _ (antitone_rlp (fun _ _ _ h x => (h x).1)))

private theorem wfs_a :
    IsWeakFactorizationSystem (La (E := E)) La.rlp := by
  let := factor (E := E)
  exact .mk' _ _ fun i p hi hp => hp i hi

private theorem wfs_c :
    IsWeakFactorizationSystem (Lc (E := E)) (La.rlp ⊓ equivs _) := by
  let : HasFactorization Lc (La.rlp (C := E ⥤ SmallSSet) ⊓ equivs _) :=
    (Coinduce.tf_eq (E := E)) ▸ trivialFib_factor
  have : (equivs (E ⥤ SmallSSet)).IsStableUnderRetracts :=
    inferInstanceAs ((_root_.HomotopicalAlgebra.weakEquivalences SmallSSet).functorCategory E).IsStableUnderRetracts
  exact .mk' _ _ fun i p hi hp => weak_fib_lifts p hp i hi

end Coinduce

namespace InjectivelyFibrantModel
variable {E : Type} [SmallCategory E]

scoped instance : CategoryWithCofibrations (E ⥤ SmallSSet) := ⟨(cofibrations SmallSSet).functorCategory E⟩
scoped instance : CategoryWithFibrations (E ⥤ SmallSSet) := ⟨((trivialCofibrations SmallSSet).functorCategory E).rlp⟩
scoped instance : CategoryWithWeakEquivalences (E ⥤ SmallSSet) := ⟨equivs _⟩

theorem tc_eq : trivialCofibrations (E ⥤ SmallSSet) =
    (trivialCofibrations SmallSSet).functorCategory E := by
  ext
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

local instance : (weakEquivalences (E ⥤ SmallSSet)).HasTwoOutOfThreeProperty := Relative.three

local instance :
    IsWeakFactorizationSystem (trivialCofibrations (E ⥤ SmallSSet)) (fibrations _) := by
  rw [tc_eq]
  exact Coinduce.wfs_a

local instance :
    IsWeakFactorizationSystem (cofibrations (E ⥤ SmallSSet)) (trivialFibrations _) :=
  Coinduce.wfs_c

@[instance_reducible]
scoped instance : ModelCategory (E ⥤ SmallSSet) := .mk' _

scoped instance (X : E ⥤ SmallSSet) : IsCofibrant X := by
  refine ⟨?_⟩
  change (∀ x, Mono ((initial.to X).app x))
  intro x
  let t := initialIsInitial.isInitialObj ((evaluation E SmallSSet).obj x) _
  let a := t.to (⊥_ SmallSSet)
  have : IsIso a := ⟨initial.to _, t.hom_ext _ _, Subsingleton.elim _ _⟩
  rw [t.hom_ext ((initial.to X).app x) (a ≫ initial.to _)]
  infer_instance

end InjectivelyFibrantModel

variable {E : Type} [SmallCategory E]

open scoped InjectivelyFibrantModel in
/-- Injective diagram (fibrant in the injective model structure). -/
def InjectivelyFibrant (X : E ⥤ SmallSSet) := IsFibrant X

open scoped InjectivelyFibrantModel in
theorem inject (X : E ⥤ SmallSSet) :
    ∃ (Y : E ⥤ SmallSSet) (i : X ⟶ Y), WeakEq i ∧ InjectivelyFibrant Y := by
  let d := factorizationData (trivialCofibrations _) (fibrations _) (terminal.from X)
  exact ⟨_, d.i, d.hi.2, ⟨by rw [terminal.hom_ext (terminal.from _) d.p]; exact d.hp⟩⟩

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG
