module
public import OAI.NumberTheory.Beal.Cone.Body
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {X Y I J : Type}

namespace Fam
variable {K : Type} [CommRing K] {R : Subring K}
variable [Finite I] {D : Layout Plane I} {e : X → I}

theorem sim_basis_kernel {t : Fam K X} {k : X × t.idx → R}
    (hk : ((D.view.comap e).prod t.lay.view).Pure k)
    (h : ∀ x j, t.coeff x j = k (x,j)) :
    (basis D e).Sim R t := by
  change ((D.prod t.lay).view.comap (Prod.map e id)).Pure k at hk
  obtain ⟨g,hg,he⟩ := hk.exists_extend
  let := Fintype.ofFinite I
  refine sim_iff.mpr ⟨g,hg, fun x j => ?_⟩
  rw [h, ← he]
  simp [basis]

theorem init_basis : (basis D e).Init R :=
  sim_basis_kernel (View.pure_const _ 1) (fun _ _ => rfl)

theorem sim_basis [Finite J] {D' : Layout Plane J} {g : X → J}
    (h : D'.view.comap g ≤ D.view.comap e) :
    (basis D e).Sim R (basis D' g) := by
  apply sim_basis_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq D'.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro x j
    dsimp only [basis]
    split <;> rfl

end Fam

namespace Body
variable (L : PriceModel) [Finite X]

/-- Taps according to an arbitrary view. -/
def view (V : View Plane X) : Body L X := ofFam L (Fam.view _ V) Fam.init_basis

def tap (a : Plane) (f : X → Y) : Body L X := view L (.copy a f)

def taps (S : Finset Plane) (f : X → Y) : Body L X := view L (.copies S f)

variable (V W : View Plane X)

theorem view_gen : (view L V).Gen (Fam.view _ V) := rfl

theorem view_mono {V W : View Plane X} (h : V ≤ W) : view L V ≤ view L W :=
  ((view_gen L _).le_iff (view_gen L _)).mpr
    (Fam.sim_basis (by rwa [View.comap_encode, View.comap_encode]))

/-- In any realization, `view` gives basis vectors. -/
theorem view_gen_basis [Finite I] (D : Layout Plane I) (e : X → I)
    (h : D.view.comap e = V) :
    (view L V).Gen (Fam.basis D e) :=
  (view_gen L V).change (Fam.sim_basis (by rw [View.comap_encode,h]))
    (Fam.sim_basis (by rw [View.comap_encode,h]))

@[simp] theorem view_bot : view L (⊥ : View Plane X) = 0 := by
  let D := Layout.subsingle Plane Unit
  have hg := view_gen_basis L (⊥ : View Plane X) D (fun _ => ()) (View.ext fun _ _ _ => Iff.rfl)
  apply (hg.eq_iff zero_gen).mpr
  refine Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp [Fam.basis]

theorem view_sup : view L (V ⊔ W) = view L V + view L W := by
  let D := V.layout.prod W.layout
  let e : X → V.Space × W.Space := fun x => (V.encode x, W.encode x)
  have h : D.view.comap e = V ⊔ W := by
    ext
    simp [D,e]
  apply ((view_gen_basis L _ D e h).eq_iff ((view_gen L V).add (view_gen L W))).mpr
  refine Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  rintro x ⟨i,j⟩
  by_cases hi : V.encode x = i <;> simp [Fam.tmul,Fam.view,Fam.basis,e,hi]
  split <;> simp_all

@[simp] theorem view_add_self : view L V + view L V = view L V := by
  rw [← view_sup,sup_idem]

theorem view_join {I : Type*} [Fintype I] (v : I → View Plane X) :
    view L (.join v) = ∑ i, view L (v i) := by
  rw [View.join_eq_sup]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sup_insert, view_sup, ih, Finset.sum_insert h]

@[simp] theorem comap_view [Finite Y] (f : Y → X) :
    (view L V).comap f = view L (V.comap f) :=
  ((view_gen L V).comap f).unique <|
    view_gen_basis L _ V.layout (V.encode ∘ f) (by ext; simp)

@[simp] theorem map_view (p : Plane → Plane) : (view L V).map p = view L (V.map p) :=
  ((view_gen L V).map p).unique <|
    view_gen_basis L _ (V.layout.map p) V.encode (by ext; simp)

@[simp] theorem shift_view (a : Plane) :
    (view L V).shift a = view L (V.map (· + a)) := map_view ..

variable {Z : Type} (a : Plane) (S T : Finset Plane) (f : X → Y)

@[simp] theorem tap_add_self : tap L a f + tap L a f = tap L a f := view_add_self ..
@[simp] theorem taps_add_self : taps L S f + taps L S f = taps L S f := view_add_self ..

theorem tap_mono {f : X → Y} {g : X → Z} (h : ∀ x x', g x = g x' → f x = f x') :
    tap L a f ≤ tap L a g :=
  view_mono L (fun _ _ _ k ha => h _ _ (k ha))

theorem taps_mono {S T : Finset Plane} {f : X → Y} {g : X → Z} (hs : S ⊆ T)
    (h : ∀ x x', g x = g x' → f x = f x') :
    taps L S f ≤ taps L T g :=
  view_mono L (fun _ _ _ k ha => h _ _ (k (hs ha)))

theorem tap_pair (g : X → Z) :
    tap L a (fun x => (f x, g x)) = tap L a f + tap L a g := by
  unfold tap
  rw [← view_sup]
  exact congrArg _ (View.ext fun _ _ _ => by simp [imp_and])

@[simp] theorem tap_const (y : Y) : tap L a (fun _ : X => y) = 0 := by
  unfold tap; rw [← view_bot]
  exact congrArg _ (View.ext fun _ _ _ => by simp)

@[simp] theorem taps_empty : taps L ∅ f = 0 := by simp [taps]

@[simp] theorem taps_singleton : taps L {a} f = tap L a f := by simp [taps,tap]

theorem taps_union : taps L (S ∪ T) f = taps L S f + taps L T f := by
  simp only [taps,View.copies_union,view_sup]

theorem tap_le_taps {a : Plane} {S : Finset Plane} (ha : a ∈ S) : tap L a f ≤ taps L S f :=
  view_mono L (View.has_copies ha f).copy_le

@[simp] theorem comap_tap [Finite Z] (g : Z → X) :
    (tap L a f).comap g = tap L a (f ∘ g) := comap_view ..

@[simp] theorem comap_taps [Finite Z] (g : Z → X) :
    (taps L S f).comap g = taps L S (f ∘ g) := comap_view ..

@[simp] theorem map_tap (p : Plane → Plane) :
    (tap L a f).map p = tap L (p a) f := by simp only [tap,map_view,View.map_copy]

@[simp] theorem map_taps (p : Plane → Plane) :
    (taps L S f).map p = taps L (S.image p) f := by simp only [taps,map_view,View.map_copies]

@[simp] theorem shift_tap (p : Plane) : (tap L a f).shift p = tap L (a+p) f :=
  map_tap L _ _ (· + p)

@[simp] theorem shift_taps (p : Plane) :
    (taps L S f).shift p = taps L (S.image (· + p)) f := map_taps ..

end Body
end OAI.NumberTheory.Beal.Cone
