module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Haze

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tent
public import OAI.NumberTheory.Langlands.SGPi0
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Specs
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Drawer specifications for raw sensors

The raw groupoid for Paper 1 realization. Objects actual sequences;
arrows germs. To subdivide arbitrary numbers of repetitions into equal
blocks, one may need a leftover block of zero rate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Patchwork Filter
open scoped SG Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]

namespace Shelf

def HasSize (X : ℕ → Type) (r : ℝ) : Prop :=
  Tendsto (fun s => Real.log (Nat.card (X s)) / (2 * scale s ^ 2)) haze.f (𝓝 r)

lemma HasSize.congr {X Y} {r} (h : HasSize X r) (e : ∀ s, X s ≃ Y s) :
    HasSize Y r := Tendsto.congr (fun s => by rw [Nat.card_congr (e s)]) h

lemma HasSize.prod {X Y} [∀ s, Finite (X s)] [∀ s, Nonempty (X s)]
    [∀ s, Finite (Y s)] [∀ s, Nonempty (Y s)]
    {r r'} (h : HasSize X r) (h' : HasSize Y r') :
    HasSize (fun s => X s × Y s) (r+r') :=
  (h.add h').congr (fun s => by
    rw [Nat.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), add_div])

lemma HasSize.nonneg {X} [∀ s, Finite (X s)] [∀ s, Nonempty (X s)]
    {r} (h : HasSize X r) : 0 ≤ r := by
  apply ge_of_tendsto' h
  intro s
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.card_pos)) (by positivity)

variable (D : Type)

structure Decor (S : Sensor ℕ) where
  drawer : D → Sensor ℕ
  grows (d : D) : ∃ r, HasSize (drawer d) r
  openAt (s : ℕ) : S s ≃ ((d : D) → drawer d s)

namespace Decor

lemma unit_grows : HasSize (Sensor.unit ℕ) 0 := by
  change Tendsto (fun s => Real.log (Nat.card Unit) / (2 * scale s ^ 2)) haze.f (𝓝 0)
  simp

@[instance_reducible] def unit : Decor D (.unit _) where
  drawer _ := .unit _
  grows _ := ⟨_,unit_grows⟩
  openAt _ := ⟨fun _ _ => (), fun _ => (), fun _ => rfl, fun _ => rfl⟩

variable {D} {S T : Sensor ℕ}

def size (a : Decor D S) (d : D) : ℝ := (a.grows d).choose

lemma ok (a : Decor D S) (d : D) : HasSize (a.drawer d) (a.size d) :=
  (a.grows d).choose_spec

lemma size_unit (d : D) : (unit D).size d = 0 :=
  tendsto_nhds_unique ((unit D).ok d) unit_grows

abbrev zip {X Y : D → Type} :
    ((∀ d, X d) × (∀ d, Y d)) ≃ (∀ d, X d × Y d) where
  toFun p d := (p.1 d, p.2 d)
  invFun q := (fun d => (q d).1, fun d => (q d).2)
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
def prod (a : Decor D S) (b : Decor D T) : Decor D (S.prod T) where
  drawer d := (a.drawer d).prod (b.drawer d)
  grows d := ⟨_,(a.ok d).prod (b.ok d)⟩
  openAt s := ((a.openAt s).prodCongr (b.openAt s)).trans zip

def Allows (a : Decor D S) (b : Decor D T) (s : ℕ) (g : S s ≃ T s) : Prop :=
  ∀ d, ∃ e : a.drawer d s ≃ b.drawer d s,
    ∀ x, b.openAt s (g x) d = e (a.openAt s x d)

end Decor

@[instance_reducible] def specs : Specs ℕ where
  fog := haze
  dec := Decor D
  unit := .unit D
  prod := Decor.prod
  allows := Decor.Allows
  id _ _ _ := ⟨.refl _, fun _ => rfl⟩
  symm h d := by
    obtain ⟨e,he⟩ := h d
    exact ⟨e.symm, fun _ => e.injective (by rw [← he, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])⟩
  trans h h' d := by
    obtain ⟨e,he⟩ := h d
    obtain ⟨f,hf⟩ := h' d
    exact ⟨e.trans f, fun _ => by rw [Equiv.trans_apply, Equiv.trans_apply,hf,he]⟩
  tensor h h' d := by
    obtain ⟨e,he⟩ := h d
    obtain ⟨f,hf⟩ := h' d
    exact ⟨e.prodCongr f, fun x => Prod.ext (he x.1) (hf x.2)⟩
  assoc _ _ _ _ _ := ⟨Equiv.prodAssoc .., fun _ => rfl⟩
  braid _ _ _ _ := ⟨Equiv.prodComm .., fun _ => rfl⟩
  lunit _ _ _ := ⟨Equiv.punitProd .., fun _ => rfl⟩
  runit _ _ _ := ⟨Equiv.prodPUnit .., fun _ => rfl⟩

end Shelf

abbrev Shelf (D : Type) := (Shelf.specs D).sensors


namespace Shelf

variable {D : Type} {S T U : Shelf D}

lemma card_ae (g : GA S T) :
    ∀ᶠ s in haze.f, ∀ d, Nat.card (S.dec.drawer d s) = Nat.card (T.dec.drawer d s) := by
  filter_upwards [g.allows] with s ⟨_,a,_⟩ d
  exact Nat.card_congr (a d).choose

lemma grade (g : GA S T) (d : D) : S.dec.size d = T.dec.size d :=
  tendsto_nhds_unique_of_eventuallyEq (S.dec.ok d) (T.dec.ok d)
    ((card_ae g).mono fun s e => by simp only [e d])

/-- Assemble a gate from drawer isomorphisms. -/
def cable (s) (e : ∀ d, S.dec.drawer d s ≃ T.dec.drawer d s) :
    S.flat s ≃ T.flat s :=
  ((S.dec.openAt s).trans (Equiv.piCongrRight e)).trans (T.dec.openAt s).symm

lemma cable_allows (s) (e : ∀ d, S.dec.drawer d s ≃ T.dec.drawer d s) :
    (specs D).allows S.dec T.dec s (cable s e) :=
  fun d => ⟨e d, fun _ => congrFun ((T.dec.openAt s).apply_symm_apply _) d⟩

open SG

lemma cl_iff : cl S = cl T ↔
    ∀ᶠ s in haze.f, ∀ d, Nat.card (S.dec.drawer d s) = Nat.card (T.dec.drawer d s) := by
  constructor
  · intro h
    exact card_ae (GA.link h)
  · intro h
    have z : ∀ᶠ s in haze.f, ∃ f, Specs.Safe S T s f := by
      filter_upwards [h] with s k
      exact ⟨_, _, cable_allows _ (fun d => (Finite.card_eq.mp (k d)).some), rfl⟩
    obtain ⟨f,hf⟩ := haze.eventually_exists.mp z
    exact GA.cl_eq (Specs.Gate.of f hf)

instance : IsCancelMul (Shelf D).Pi0 :=
  @CommMagma.IsLeftCancelMul.toIsCancelMul _ _ ⟨by
    intro x y z
    induction x using Pi0.induction with | _ X =>
    induction y using Pi0.induction with | _ Y =>
    induction z using Pi0.induction with | _ Z =>
    dsimp only
    rw [← cl_prod, ← cl_prod, cl_iff, cl_iff]
    intro h
    filter_upwards [h] with s h d
    specialize h d
    change Nat.card ((X.dec.drawer d s) × (Y.dec.drawer d s)) =
      Nat.card ((X.dec.drawer d s) × (Z.dec.drawer d s)) at h
    rw [Nat.card_prod, Nat.card_prod] at h
    exact Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (X.dec.drawer d s) from Nat.card_pos) h⟩

instance : Subsingleton (GA (Shelf D).one (Shelf D).one) :=
  ⟨fun _ _ => Specs.Gate.ext (Eventually.of_forall fun _ _ => rfl)⟩

/-! ## Presentations by uncoded alphabets

Throughout, indices are ordered sample then drawer. -/

abbrev Tiles (D : Type) := ℕ → D → Type

def pair (X Y : Tiles D) : Tiles D := fun s d => X s d × Y s d

/-- Drawerwise identification with standard tiles. -/
structure Plot (S : Shelf D) (X : Tiles D) where
  iso : ∀ s d, S.dec.drawer d s ≃ X s d

namespace Plot
variable {X Y : Tiles D}

def see (p : Plot S X) (s : ℕ) : S.flat s ≃ ((d : D) → X s d) :=
  (S.dec.openAt s).trans (Equiv.piCongrRight (p.iso s))

def std (S : Shelf D) : Plot S (fun s d => S.dec.drawer d s) :=
  ⟨fun _ _ => .refl _⟩

def one (D : Type) : Plot (Shelf D).one (fun _ _ => Unit) := std _

def prod (p : Plot S X) (q : Plot T Y) : Plot (S ⋄₉ T) (pair X Y) :=
  ⟨fun s d => (p.iso s d).prodCongr (q.iso s d)⟩

@[simp] lemma see_prod (p : Plot S X) (q : Plot T Y) (s) (w : S.flat s × T.flat s) (d) :
    (p.prod q).see s w d = (p.see s w.1 d, q.see s w.2 d) := rfl

def change (p : Plot S X) (e : ∀ s d, X s d ≃ Y s d) : Plot S Y :=
  ⟨fun s d => (p.iso s d).trans (e s d)⟩

@[simp] lemma see_change (p : Plot S X) (e : ∀ s d, X s d ≃ Y s d) (s w d) :
    (p.change e).see s w d = e s d (p.see s w d) := rfl

def wire (p : Plot S X) (q : Plot T Y) (e : ∀ s d, X s d ≃ Y s d)
    (s) : S.flat s ≃ T.flat s :=
  cable s fun d => ((p.iso s d).trans (e s d)).trans (q.iso s d).symm

@[simp]
lemma see_wire (p : Plot S X) (q : Plot T Y) (e : ∀ s d, X s d ≃ Y s d) (s w d) :
    q.see s (p.wire q e s w) d = e s d (p.see s w d) := by
  dsimp [wire, cable, see]
  simp

def gate (p : Plot S X) (q : Plot T Y) (e : ∀ s d, X s d ≃ Y s d) : GA S T :=
  Specs.Gate.total (p.wire q e) fun _ => cable_allows _ _

lemma mark (p : Plot S X) (q : Plot T Y) (e : ∀ s d, X s d ≃ Y s d) :
    (p.gate q e).Mark (fun s => p.wire q e s) := rfl

/-! Every array of finite tiles of the right growth occurs. -/

private theorem tiny (X : ℕ → Type) [∀ s, Finite (X s)] [∀ s, Nonempty (X s)] :
    ∃ W : Sensor ℕ, Nonempty (∀ s, W s ≃ X s) :=
  ⟨⟨fun s => Abc.of (X s), fun _ => (Abc.equiv _).nonempty⟩, ⟨fun _ => Abc.equiv _⟩⟩

theorem available [Finite D] (X : Tiles D)
    [∀ s d, Finite (X s d)] [∀ s d, Nonempty (X s d)]
    (h : ∀ d, ∃ r, HasSize (fun s => X s d) r) :
    ∃ S, Nonempty (Plot S X) := by
  choose W hW using fun d => tiny (fun s => X s d)
  let e (d) := (hW d).some
  obtain ⟨F, ⟨f⟩⟩ := tiny (fun s => ∀ d, W d s)
  choose r hr using h
  let d : Decor D F :=
    ⟨W, fun j => ⟨r j,(hr j).congr (fun s => (e j s).symm)⟩, f⟩
  exact ⟨⟨F, d⟩, ⟨⟨fun s j => e j s⟩⟩⟩

end Plot

end Shelf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
