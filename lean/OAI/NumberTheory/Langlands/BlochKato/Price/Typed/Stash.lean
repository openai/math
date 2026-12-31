module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Typed.Support

/-!
# Directed union of typed fibers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Typed
open Filter
open scoped Classical

variable {O I K : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable {S : s → Site O} (D : Panel K S)

/-- Abstract the basic properties for convenience. -/
structure Stash where
  V : Type
  [add : AddCommGroup V]
  [mod : Module K V]
  ink {X} : D.T X →ₗ[K] V
  inj {X} : Function.Injective (ink (X := X))
  bump {X Y} (h : X ≤ Y) (x) : ink (D.map (.incl h) x) = ink x
  total (v) : ∃ X, ∃ x : D.T X, ink x = v

attribute [instance] Stash.add Stash.mod

namespace Cache

variable {X Y : Fmt S}

/-- A concrete model: use projections to every format. -/
def pin {X} : D.T X →ₗ[K] (∀ Z, D.T Z) :=
  LinearMap.pi fun Z => D.map (.meet X Z)

lemma bump (h : X ≤ Y) (x) : pin D (D.map (.incl h) x) = pin D x := by
  funext Z
  have e : (Mor.meet Y Z).comp (.incl h) = .meet X Z := by
    ext i; simp [mul_assoc,(h i).1]
  exact (D.map_comp _ _ x).symm.trans (by rw [e]; rfl)

def pool : Submodule K (∀ Z, D.T Z) where
  carrier := {v | ∃ X, ∃ x : D.T X, pin D x = v}
  zero_mem' := ⟨1,0,map_zero _⟩
  smul_mem' := by
    rintro a _ ⟨X,x,rfl⟩
    exact ⟨X, a • x, map_smul _ _ _⟩
  add_mem' := by
    rintro _ _ ⟨X,x,rfl⟩ ⟨Y,y,rfl⟩
    obtain ⟨Z,h,g⟩ := exists_ge_ge X Y
    exact ⟨Z, D.map (.incl h) x + D.map (.incl g) y, by rw [map_add,bump,bump]⟩

def stash : Stash D where
  V := pool D
  ink := (pin D).codRestrict _ fun _ => ⟨_,_,rfl⟩
  inj {X} x y h := by
    have e : Mor.meet X X = .id X := by ext i; simp
    have : D.map (.meet X X) x = D.map (.meet X X) y :=
      congrFun (congrArg Subtype.val h) X
    simpa [e,D.map_id] using this
  bump h x := Subtype.ext (bump _ h x)
  total v := by
    obtain ⟨X,x,e⟩ := v.2
    exact ⟨X,x,Subtype.ext e⟩

end Cache

namespace Stash

variable {D} (R : Stash D)

lemma late (v : R.V) : ∀ᶠ X in atTop, ∃ x : D.T X, R.ink x = v := by
  obtain ⟨Y,y,rfl⟩ := R.total v
  exact (eventually_ge_atTop Y).mono fun _ h => ⟨_,R.bump h y⟩

lemma by_late {P : Prop} (h : ∀ᶠ _ : Fmt S in atTop, P) : P :=
  h.exists.choose_spec

variable {X Y Z : Fmt S}

lemma t_shift (h : X ≤ Z) (g : Y ≤ Z) (x y) :
    R.ink (D.t (D.map (.incl h) x) (D.map (.incl g) y)) = R.ink (D.t x y) := by
  rw [← D.nat]
  exact R.bump (Fmt.mul_le_mul h g) _

lemma t_exists (v w : R.V) :
    ∃ z, ∀ X Y, ∀ (x : D.T X) (y : D.T Y), R.ink x = v → R.ink y = w → z = R.ink (D.t x y) := by
  obtain ⟨X,⟨x,rfl⟩,y,rfl⟩ := ((R.late v).and (R.late w)).exists
  refine ⟨R.ink (D.t x y), ?_⟩
  intro A B a b ha hb
  apply by_late (S := S)
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop A,eventually_ge_atTop B]
    with Z h f g
  have e : D.map (.incl f) a = D.map (.incl h) x := R.inj (by rw [R.bump,R.bump,ha])
  have e' : D.map (.incl g) b = D.map (.incl h) y := R.inj (by rw [R.bump,R.bump,hb])
  rw [← R.t_shift f g, e,e', R.t_shift]

def proto (v w : R.V) : R.V := (R.t_exists v w).choose

lemma proto_ink (x : D.T X) (y : D.T Y) :
    R.proto (R.ink x) (R.ink y) = R.ink (D.t x y) :=
  (R.t_exists _ _).choose_spec X Y x y rfl rfl

def tensor : R.V →ₗ[K] R.V →ₗ[K] R.V := by
  refine LinearMap.mk₂ K R.proto ?_ ?_ ?_ ?_
  · intro u v w
    obtain ⟨X,⟨x,rfl⟩,⟨y,rfl⟩,z,rfl⟩ := ((R.late u).and ((R.late v).and (R.late w))).exists
    rw [← map_add, proto_ink,proto_ink,proto_ink,map_add,LinearMap.add_apply,map_add]
  · intro c u v
    obtain ⟨X,⟨x,rfl⟩,y,rfl⟩ := ((R.late u).and (R.late v)).exists
    rw [← map_smul, proto_ink,proto_ink,map_smul,LinearMap.smul_apply,map_smul]
  · intro u v w
    obtain ⟨X,⟨x,rfl⟩,⟨y,rfl⟩,z,rfl⟩ := ((R.late u).and ((R.late v).and (R.late w))).exists
    rw [← map_add, proto_ink,proto_ink,proto_ink,map_add,map_add]
  · intro c u v
    obtain ⟨X,⟨x,rfl⟩,y,rfl⟩ := ((R.late u).and (R.late v)).exists
    rw [← map_smul, proto_ink,proto_ink,map_smul,map_smul]

lemma tensor_ink (x : D.T X) (y : D.T Y) :
    R.tensor (R.ink x) (R.ink y) = R.ink (D.t x y) :=
  R.proto_ink _ _

end Stash

end Typed
end OAI.NumberTheory.Langlands.BlochKato.Price
