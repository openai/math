module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Symbol
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Tally

/-!
# Ledger cuts

Shape-indexed cuts, rank and degree. These are the carpet lattices.
Here we give the basic algebraic interface, not yet requiring
recognition or cut theory.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

def Ledger (X : Shape c) :=
  (a : c.g.G) → Chip c.S (c.g.R a) (X.Slot a)

namespace Ledger

def mk (x : (a : c.g.G) → Chip c.S (c.g.R a) (X.Slot a)) : Ledger X := x

@[ext] lemma ext {x y : Ledger X} (h : ∀ a, x a = y a) : x = y :=
  congrArg mk (funext h)

def tiles (x : Ledger X) : Tiling c.S.X X := fun a => (x a).tile

lemma tiles_injective : Function.Injective (tiles : Ledger X → _) :=
  fun _ _ h => ext fun a => Chip.tile_injective (congrFun h a)

instance : Lattice (Ledger X) :=
  inferInstanceAs (Lattice ((a : c.g.G) → Chip c.S (c.g.R a) (X.Slot a)))
instance : BoundedOrder (Ledger X) :=
  inferInstanceAs (BoundedOrder ((a : c.g.G) → Chip c.S (c.g.R a) (X.Slot a)))

lemma le_iff {x y : Ledger X} : x ≤ y ↔ ∀ a, x a ≤ y a := Iff.rfl

@[simp] lemma bot_apply (a) : (⊥ : Ledger X) a = ⊥ := rfl
@[simp] lemma top_apply (a) : (⊤ : Ledger X) a = ⊤ := rfl
@[simp] lemma inf_apply (x y : Ledger X) (a) : (x ⊓ y) a = x a ⊓ y a := rfl
@[simp] lemma sup_apply (x y : Ledger X) (a) : (x ⊔ y) a = x a ⊔ y a := rfl

instance : Len (Ledger X) := ⟨fun x => ∑ᶠ a, c.g.weight a * (x a).mass⟩

lemma tally_len (x : Ledger X) :
    Tally c.g.weight (fun a => (x a).mass) (len x) :=
  Tally.of_empty X (fun _ _ => Chip.mass_empty _)

instance : ValLat (Ledger X) where
  len_mono x y h := (tally_len x).le (tally_len y) fun a => Chip.mass_mono (h a)
  len_val x y := ((tally_len _).add (tally_len _)).same
    ((tally_len x).add (tally_len y)) fun _ => Chip.mass_val ..

lemma len_bot : len (⊥ : Ledger X) = 0 :=
  (tally_len _).same (.zero _) (fun _ => Chip.mass_bot)

def rk (X : Shape c) : ℝ := len (⊤ : Ledger X)

lemma tally_rk (X : Shape c) :
    Tally c.g.weight (fun a => (Fintype.card (X.Slot a) : ℝ)) (rk X) := by
  simpa [rk] using (tally_len (⊤ : Ledger X))

lemma rk_dot (a : c.g.G) : rk (Shape.dot a) = c.g.weight a := by
  rw [(tally_rk _).only a]
  · have : Unique ((Shape.dot a).Slot a) :=
      ⟨⟨Shape.spot a⟩,fun i => (Shape.spot_eq i).symm⟩
    simp
  · intro j h
    have : IsEmpty ((Shape.dot a).Slot j) := ⟨fun i => h (Shape.slot_dot i)⟩
    simp

def Clean (x : Ledger X) := ∀ a, (x a).Clean
def Reg (x : Ledger X) := ∀ a, (x a).Reg

def deg (p : Palette X) (x : Ledger X) : ℝ :=
  ∑ᶠ a, c.g.weight a * Chip.deg (p a) (x a)

def D (p : Palette X) : Deg (Ledger X) ℝ := ⟨Reg,deg p⟩

lemma tally_deg (p : Palette X) (x : Ledger X) :
    Tally c.g.weight (fun a => Chip.deg (p a) (x a)) (deg p x) :=
  Tally.of_empty X (fun _ _ => Chip.deg_empty ..)

lemma clean_top : Clean (⊤ : Ledger X) := fun _ => Chip.clean_top

lemma Clean.reg {x : Ledger X} (h : x.Clean) : x.Reg :=
  fun a => (h a).reg

lemma Clean.deg {x : Ledger X} (h : x.Clean) : deg 0 x = 0 :=
  (tally_deg 0 x).same (.zero _) (fun a => (h a).deg)

lemma reg_top : Reg (⊤ : Ledger X) := clean_top.reg

lemma deg_nonpos (x : Ledger X) : deg 0 x ≤ 0 :=
  (tally_deg 0 x).le (.zero _) (fun _ => Chip.deg_nonpos _)

lemma deg_mono {p q : Palette X} (h : p ≤ q) (x : Ledger X) :
    deg p x ≤ deg q x :=
  (tally_deg p x).le (tally_deg q x) (fun a => Chip.deg_mono (h a) _)

lemma deg_indep (d a b o : Palette X)
    (h : ∀ v, d.layer v = a.layer v ∧ o.layer v = b.layer v ∨
      d.layer v = b.layer v ∧ o.layer v = a.layer v)
    (x : Ledger X) :
    deg d x + deg o x = deg a x + deg b x := by
  apply ((tally_deg d x).add (tally_deg o x)).same
    ((tally_deg a x).add (tally_deg b x))
  intro i
  refine Chip.deg_indep _ _ _ _ (fun v => ?_) _
  rcases h v with e|e
  · exact .inl ⟨congrFun e.1 i,congrFun e.2 i⟩
  · exact .inr ⟨congrFun e.1 i,congrFun e.2 i⟩

lemma deg_inc_le {p q : Palette X} {t : c.P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (h : ∀ v a, q.layer v a ≤ (p.layer v a).slide (t v))
    {x y : Ledger X} (k : x ≤ y) :
    deg q y - deg p y - (deg q x - deg p x) ≤ (∑ᶠ v, c.ν v * t v) * (len y - len x) :=
  (((tally_deg q y).sub (tally_deg p y)).sub ((tally_deg q x).sub (tally_deg p x))).le
    (((tally_len y).sub (tally_len x)).scale _)
    fun a => Chip.deg_inc_le ht (fun v => h v a) (k a)

end Ledger
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
