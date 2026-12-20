module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Frame


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory _root_.AlgebraicGeometry

variable {k : Type} [CommRing k]
  {X Y X' Y' : AGp (Sp k)}
variable {R S : Type} [CommRing R] [CommRing S]
  [IsLocalRing R] [IsLocalRing S]
  {s : (Sp k).pt R} {t : (Sp k).pt S}

/-- Adjoint pair of homs. `val x y` is the shift for transporting
a frame in B over (x, gy) to a frame in C over (fx, y). -/
@[ext] structure SBend (B : Biext X Y) (C : Biext X' Y')
    (f : X ⟶ X') (g : Y' ⟶ Y) where
  val {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} :
    X.pt s → Y'.pt s → Ink R
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {s : (Sp k).pt R} {t : (Sp k).pt S} (φ : R →+* S) (h : s.map φ = t)
    (x : X.pt s) (y : Y'.pt s) :
    val (X.map φ h x) (Y'.map φ h y) =
      gap C.L φ (f.pt s x) y - gap B.L φ x (g.pt s y) + Ink.map φ (val x y)
  left {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
    (x x' : X.pt s) (y : Y'.pt s) :
    val (x + x') y = C.l (f.pt s x) (f.pt s x') y -
      B.l x x' (g.pt s y) + val x y + val x' y
  right {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
    (x : X.pt s) (y y' : Y'.pt s) :
    val x (y + y') = C.r (f.pt s x) y y' -
      B.r x (g.pt s y) (g.pt s y') + val x y + val x y'

namespace SBend

variable {B : Biext X Y} {C : Biext X' Y'} {f : X ⟶ X'} {g : Y' ⟶ Y}
  (σ : SBend B C f g)

def gauge : Gauge (B.pull (𝟙 X) g) (C.pull f (𝟙 Y')) where
  val x y := σ.val x y
  move := by intros; simp [σ.move]
  left := by intros; simp [σ.left]
  right := by intros; simp [σ.right]

def ofGauge (e : Gauge (B.pull (𝟙 X) g) (C.pull f (𝟙 Y'))) : SBend B C f g where
  val x y := e.val x y
  move := by intros; simp [e.move]
  left := by intros; simp [e.left]
  right := by intros; simp [e.right]

@[simp] lemma zero_left (y : Y'.pt s) : σ.val 0 y = 0 := σ.gauge.zero_left y
@[simp] lemma zero_right (x : X.pt s) : σ.val x 0 = 0 := σ.gauge.zero_right x

lemma at_local (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t)
    (x : X.pt s) (y : Y'.pt s) :
    σ.val (X.map φ h x) (Y'.map φ h y) = Ink.map φ (σ.val x y) := by simp [σ.move]

def refl (B : Biext X Y) : SBend B B (𝟙 X) (𝟙 Y) :=
  ofGauge (.refl _)

@[simp] lemma refl_val (x : X.pt s) (y : Y.pt s) :
    (refl B).val x y = 0 := rfl

def flip : SBend C.flip B.flip g f where
  val y x := -σ.val x y
  move := by intros; simp [σ.move]; abel
  left := by intros; simp [σ.right]; abel
  right := by intros; simp [σ.left]; abel

@[simp] lemma flip_val (y : Y'.pt s) (x : X.pt s) :
    σ.flip.val y x = -σ.val x y := rfl

section
variable {X'' Y'' : AGp (Sp k)} {f' : X' ⟶ X''} {g' : Y'' ⟶ Y'} {D : Biext X'' Y''}
  (τ : SBend C D f' g')

def trans : SBend B D (f ≫ f') (g' ≫ g) where
  val x z := σ.val x (g'.pt _ z) + τ.val (f.pt _ x) z
  move := by intros; simp [σ.move, τ.move]; abel
  left := by intros; simp [σ.left, τ.left]; abel
  right := by intros; simp [σ.right, τ.right]; abel

@[simp] lemma trans_val (x : X.pt s) (z : Y''.pt s) :
    (σ.trans τ).val x z = σ.val x (g'.pt s z) + τ.val (f.pt s x) z := rfl

end

variable {k₀ : Type} [CommRing k₀] {u : Sp k₀ ⟶ Sp k}
  {X₀ Y₀ X₁ Y₁ : AGp (Sp k₀)}
  {a : Cart u X₀ X} {b : Cart u Y₀ Y} {a' : Cart u X₁ X'} {b' : Cart u Y₁ Y'}
  {f₀ : X₀ ⟶ X₁} {g₀ : Y₁ ⟶ Y₀}
  (hf : a.Comm a' f₀ f) (hg : b'.Comm b g₀ g)

def base (hf : a.Comm a' f₀ f) (hg : b'.Comm b g₀ g) :
    SBend (B.base a b) (C.base a' b') f₀ g₀ where
  val x y := σ.val (a.pt rfl x) (b'.pt rfl y)
  move φ h := by
    intros
    simp [Cart.pt_map _ rfl rfl φ h (along u φ h), σ.move, gap_carry _ _ _ rfl,
      hf.pt, hg.pt]
  left := by intros; simp [σ.left,Biext.base_l _ _ _ rfl,hf.pt,hg.pt]
  right := by intros; simp [σ.right,Biext.base_r _ _ _ rfl,hf.pt,hg.pt]

lemma base_val {s₀ : (Sp k₀).pt R} (e : u.pt s₀ = s) (x : X₀.pt s₀) (y : Y₁.pt s₀) :
    (σ.base hf hg).val x y = σ.val (a.pt e x) (b'.pt e y) := by subst s; rfl

end SBend
end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
