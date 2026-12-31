module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Typed.Support

/-!
# Read format coupons from corners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Typed
open Filter
open scoped Classical

variable {O I K : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
namespace Reading

variable (C : Base O K s) (h : C.Valid)

def fiber (X : Fmt C.S) : Submodule K C.V where
  carrier := {x | Fixed C X x}
  zero_mem' _ := map_zero _
  add_mem' hx hy i := by rw [map_add,hx i,hy i]
  smul_mem' a x hx i := by rw [map_smul,hx i]

variable {C} {X Y Z : Fmt C.S}

lemma fixed (x : fiber C X) : Fixed C X x := x.2

def prod (h : C.Valid) : fiber C X →ₗ[K] fiber C Y →ₗ[K] fiber C (X * Y) :=
  LinearMap.mk₂ K
    (fun x y => ⟨C.t x y, show Fixed C _ _ from fun i => by
      rw [Fmt.mul_apply, h.nat, fixed x i, fixed y i]⟩)
    (by intros; ext; simp) (by intros; ext; simp)
    (by intros; ext; simp) (by intros; ext; simp)

@[simp] lemma prod_val (x : fiber C X) (y : fiber C Y) :
    (prod h x y : C.V) = C.t x y := rfl

def page (f : Mor X Y) : Finset s := f.eventually_source.exists.choose

lemma page_eventually (f : Mor X Y) (x : fiber C X) :
    ∀ᶠ p in atTop, C.op (page f) f x = C.op p f x :=
  ((fixed x).op_eventually f.eventually_source.exists.choose_spec).mono fun _ => Eq.symm

lemma by_large {s : Set I} {P : Prop} (h : ∀ᶠ _ : Finset s in atTop, P) : P :=
  h.exists.choose_spec

lemma page_mem (f : Mor X Y) (x : fiber C X) :
    Fixed C Y (C.op (page f) f x) := by
  intro i
  apply by_large (s := s)
  filter_upwards [page_eventually f x,eventually_ge_atTop ({i}:Finset s)] with p e hi
  rw [e, ← Module.End.mul_apply,
    C.act_mul_op (hi (Finset.mem_singleton.mpr rfl)) _ (f.l i) (fun _ _ _ => rfl)]

def send (f : Mor X Y) : fiber C X →ₗ[K] fiber C Y :=
  ((C.op (page f) f).comp (fiber C X).subtype).codRestrict _ (page_mem f)

lemma event (f : Mor X Y) (x : fiber C X) :
    ∀ᶠ p in atTop, (send f x : C.V) = C.op p f x :=
  page_eventually f x

lemma split (f g : Mor X Y) (x : fiber C X) (i) (hfg : ∀ j, j ≠ i → f j = g j) :
    ∀ᶠ p : Finset s in atTop, (send f x : C.V) = C.act i (f i) (C.op (p.erase i) g x) := by
  filter_upwards [event f x,eventually_ge_atTop ({i}:Finset s)] with p e hi
  have hip : i ∈ p := hi (Finset.mem_singleton.mpr rfl)
  have eq : C.op (p.erase i) f = C.op (p.erase i) g :=
    C.op_congr fun j hj => hfg j (Finset.mem_erase.mp hj).1
  rw [e, ← eq, ← Module.End.mul_apply, ← C.op_insert (Finset.notMem_erase _ _),
    Finset.insert_erase hip]

lemma op_id (x : fiber C X) (p) : C.op p X x = x :=
  C.op_fix fun i _ => fixed x i

def panel (h : C.Valid) : Panel K C.S where
  T X := fiber C X
  map := send
  map_id x := by
    apply Subtype.ext
    exact op_id x _
  map_comp g f x := by
    apply Subtype.ext
    apply by_large (s := s)
    filter_upwards [event (g.comp f) x,event g (send f x),event f x] with p e e' e''
    rw [e,e',e'', C.op_op]; rfl
  map_add i f g m same sum x := by
    apply Subtype.ext
    apply by_large (s := s)
    filter_upwards [
      split m m x i (fun _ _ => rfl),
      split f m x i (fun _ h => (same _ h).1),
      split g m x i (fun _ h => (same _ h).2)] with p a b c
    rw [a,Submodule.coe_add,b,c,sum,map_add,LinearMap.add_apply]
  map_smul i f m a same eq x := by
    apply Subtype.ext
    apply by_large (s := s)
    filter_upwards [split m m x i (fun _ _ => rfl), split f m x i same] with p b c
    rw [b,Submodule.coe_smul_of_tower,c,eq,map_smulₛₗ,LinearMap.smul_apply]
  u := ⟨C.u,h.eu⟩
  t := prod h
  nat f g x y := by
    apply Subtype.ext
    apply by_large (s := s)
    filter_upwards [event (f.tensor g) (prod h x y),event f x,event g y] with p a b c
    rw [a,prod_val,prod_val,b,c]
    exact C.op_nat h.nat _ _ _ _ _
  left {X} x := by
    apply Subtype.ext
    let u : fiber C 1 := ⟨C.u,h.eu⟩
    obtain ⟨p,e,hx⟩ := ((event (.left X) (prod h u x)).and (fixed x).eventually_on).exists
    exact e.trans ((h.left p X hx).trans (op_id x p))
  right {X} x := by
    apply Subtype.ext
    let u : fiber C 1 := ⟨C.u,h.eu⟩
    obtain ⟨p,e,hx⟩ := ((event (.right X) (prod h x u)).and (fixed x).eventually_on).exists
    exact e.trans ((h.right p X hx).trans (op_id x p))
  braid {X Y} x y := by
    apply Subtype.ext
    apply by_large (s := s)
    filter_upwards [event (.braid X Y) (prod h x y),
      (fixed x).eventually_on,(fixed y).eventually_on] with p e hx hy
    exact e.trans ((h.braid p X Y hx hy).trans (by rw [op_id y,op_id x,prod_val]))
  assoc {X Y Z} x y z := by
    apply Subtype.ext
    apply by_large (s := s)
    filter_upwards [event (.assoc X Y Z) (prod h (prod h x y) z),
      (fixed x).eventually_on,(fixed y).eventually_on,(fixed z).eventually_on] with p e hx hy hz
    exact e.trans ((h.assoc p X Y Z hx hy hz).trans (by
      rw [op_id x,op_id y,op_id z,prod_val,prod_val]))

def fits (h : C.Valid) : Fits C (panel h) where
  ink {X} := (fiber C X).subtype
  inj := fun e => Subtype.ext e
  image _ _ := ⟨fun hv => ⟨⟨_,hv⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩
  total := fixed_some h
  action f p hp x :=
    ((((event f x).and ((fixed x).op_eventually hp)).mono
      fun _ e => e.1.trans e.2).exists.choose_spec)
  u := rfl
  t _ _ := rfl

end Reading

theorem read (C : Base O K s) (h : C.Valid) :
    ∃ D, Nonempty (Fits C D) :=
  ⟨_,⟨Reading.fits h⟩⟩

end Typed
end OAI.NumberTheory.Langlands.BlochKato.Price
