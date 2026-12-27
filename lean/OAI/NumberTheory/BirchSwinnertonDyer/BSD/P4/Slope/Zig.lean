module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.View
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import Mathlib.CategoryTheory.ComposableArrows.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open Category Rect

inductive Zig (n : ℕ)
| base : Fin (n + 1) → Zig n
| left : Fin n → Zig n
| both : Fin n → Zig n
| right : Fin n → Zig n

inductive Zig.Edge {n} : Zig n → Zig n → Type
| f (i : Fin n) : Edge (.base i.castSucc) (.left i)
| back (i : Fin n) : Edge (.both i) (.left i)
| next (i : Fin n) : Edge (.both i) (.right i)
| g (i : Fin n) : Edge (.right i) (.base i.succ)

instance (n) : Quiver (Zig n) := ⟨Zig.Edge⟩

abbrev Track (n : ℕ) (C : Type*) [Category* C] := View (Zig n) C

variable {C D : Type*} [Category* C] [Category* D]
  {n : ℕ} {X Y Z : Track n C}

/-- Backwards arrows invertible. -/
def Back (X : Track n C) : Prop :=
  ∀ i, IsIso (X.map (Zig.Edge.back i))

namespace Back

variable (x : Back X) (y : Back Y)
def step (x : Back X) (i : Fin n) :
    X.obj (.base i.castSucc) ⟶ X.obj (.base i.succ) :=
  have := x i
  X.map (.f i) ≫ inv (X.map (.back i)) ≫ X.map (.next i) ≫ X.map (.g i)

def run (x : Back X) : ComposableArrows C n :=
  .mkOfObjOfMapSucc (fun i => X.obj (.base i)) x.step

def across {i j : Fin (n+1)} (x : Back X) (h : i ≤ j) :
    X.obj (.base i) ⟶ X.obj (.base j) :=
  x.run.map (homOfLE h)

lemma across_comp {i j k} (a : i ≤ j) (b : j ≤ k) :
    x.across (a.trans b) = x.across a ≫ x.across b :=
  x.run.map_comp (homOfLE a) (homOfLE b)

lemma across_succ (i : Fin n) :
    x.across (Fin.castSucc_lt_succ (i := i)).le = x.step i :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ (fun i => X.obj (.base i)) x.step i.val i.isLt

lemma step_nat (m : X ⟶ Y) (i : Fin n) :
    x.step i ≫ m.app (.base i.succ) = m.app (.base i.castSucc) ≫ y.step i := by
  have := x i; have := y i
  let b := Zig.Edge.back i
  have h : inv (X.map b) ≫ m.app _ = m.app _ ≫ inv (Y.map b) := by
    rw [← cancel_mono (Y.map b)]
    simp [← m.naturality]
  unfold step
  rw [assoc, assoc, assoc, m.naturality, m.naturality_assoc,
    ← assoc (inv (X.map b)), h, assoc, m.naturality_assoc]

lemma across_same (i : Fin (n+1)) :
    x.across (le_refl i) = 𝟙 _ :=
  x.run.map_id _

/-- Induct over forward indices. -/
@[elab_as_elim]
theorem next_induction {i : Fin (n+1)} {P : (j : Fin (n+1)) → i ≤ j → Prop}
    (same : P _ le_rfl)
    (next : ∀ k : Fin n, ∀ h : i ≤ k.castSucc,
      P _ h → P k.succ (h.trans Fin.castSucc_lt_succ.le))
    (j : Fin (n+1)) (h : i ≤ j) : P j h := by
  induction j using Fin.induction with
  | zero => obtain rfl := h.antisymm (Fin.zero_le _); exact same
  | succ k ih =>
    rcases h.eq_or_lt with he|hlt
    · subst i; exact same
    · exact next k (Nat.le_of_lt_succ hlt) (ih _)

lemma across_nat (m : X ⟶ Y) {i j} (h : i ≤ j) :
    x.across h ≫ m.app (.base j) = m.app (.base i) ≫ y.across h := by
  induction j, h using next_induction with
  | same => simp [across_same]
  | next k h ih =>
    rw [x.across_comp h Fin.castSucc_lt_succ.le, y.across_comp h Fin.castSucc_lt_succ.le,
      across_succ, across_succ, assoc, x.step_nat y, ← assoc, ih, assoc]

lemma post (x : Back X) (F : C ⥤ D) : Back (X.post F) := fun i =>
  have := x i; F.map_isIso _

lemma step_post (F : C ⥤ D) (i : Fin n) :
    (x.post F).step i = F.map (x.step i) := by
  have := x i
  unfold step
  simp

lemma across_post (F : C ⥤ D) {i j} (h : i ≤ j) :
    (x.post F).across h = F.map (x.across h) := by
  induction j, h using next_induction with
  | same => simp [across_same]
  | next k h ih =>
    rw [(x.post F).across_comp h Fin.castSucc_lt_succ.le,
      x.across_comp h Fin.castSucc_lt_succ.le,
      across_succ, across_succ, step_post x, ih, F.map_comp]

end Back

variable [Abelian C] [Abelian D]
variable {d e : ℕ}

/-- Vanishes in d links. -/
structure Van (d : ℕ) (X : Track n C) : Prop where
  back : Back X
  zero {i j} (h : i ≤ j) (dist : i.val + d ≤ j.val) : back.across h = 0

namespace Van

lemma longer (x : Van d X) (h : d ≤ e) : Van e X :=
  ⟨x.back, fun g _ => x.zero g (by omega)⟩

lemma one (b : Back X) (h : ∀ i, b.step i = 0) : Van 1 X := by
  refine ⟨b, fun {i j} g d => ?_⟩
  induction j, g using Back.next_induction with
  | same => omega
  | next k a _ =>
    rw [b.across_comp a Fin.castSucc_lt_succ.le, Back.across_succ, h, comp_zero]

lemma post (x : Van d X) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    Van d (X.post F) := by
  refine ⟨x.back.post F, fun g h => ?_⟩
  rw [x.back.across_post, x.zero g h, F.map_zero]

lemma of_mono (y : Van d Y) (b : Back X)
    (m : X ⟶ Y) (h : ∀ q, Mono (m.app q)) : Van d X := by
  refine ⟨b, fun {i j} g d => ?_⟩
  rw [← cancel_mono (m.app (.base j)), b.across_nat y.back,
    y.zero g d, comp_zero, zero_comp]

lemma of_epi (x : Van d X) (b : Back Y)
    (m : X ⟶ Y) (h : ∀ q, Epi (m.app q)) : Van d Y := by
  refine ⟨b, fun {i j} g d => ?_⟩
  rw [← cancel_epi (m.app (.base i)), ← x.back.across_nat b,
    x.zero g d, comp_zero, zero_comp]

lemma push (x : Van d X) (m : X ⟶ Y) (h : ∀ q, IsIso (m.app q)) : Van d Y := by
  refine x.of_epi (fun i => ?_) m (fun q => by infer_instance)
  have := x.back i
  refine @IsIso.of_isIso_comp_left _ _ _ _ _ (m.app _) _ _ ?_
  rw [← m.naturality]
  infer_instance

lemma pull (y : Van d Y) (m : X ⟶ Y) (h : ∀ q, IsIso (m.app q)) : Van d X := by
  refine y.of_mono (fun i => ?_) m (fun q => by infer_instance)
  have := y.back i
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (m.app _) _ ?_
  rw [m.naturality]
  infer_instance

lemma retract (y : Van d Y)
    (m : X ⟶ Y) (p : Y ⟶ X) (h : ∀ q, m.app q ≫ p.app q = 𝟙 _) : Van d X := by
  refine y.of_mono (fun i => ?_) m (fun q => mono_of_mono_fac (h q))
  have := y.back i
  refine ⟨m.app _ ≫ inv (Y.map (.back i)) ≫ p.app _, ?_, ?_⟩
  · rw [m.naturality_assoc, IsIso.hom_inv_id_assoc, h]
  · rw [assoc, assoc, ← p.naturality, IsIso.inv_hom_id_assoc, h]

lemma extend (x : Van d X) (z : Van e Z)
    (b : Back Y) (m : X ⟶ Y) (p : Y ⟶ Z)
    (h : ∀ q, ExactPair (m.app q) (p.app q)) : Van (d + e) Y := by
  refine ⟨b, fun {i j} a dist => ?_⟩
  let k : Fin (n+1) := ⟨i.val + e, by omega⟩
  have l : i ≤ k := Nat.le_add_right _ _
  have dk : k.val + d ≤ j.val := by dsimp [k]; omega
  have r : k ≤ j := by omega
  rw [b.across_comp l r]
  apply (h _).comp_eq_zero
  · rw [b.across_nat z.back, z.zero l le_rfl, comp_zero]
  · rw [← x.back.across_nat b, x.zero r dk, zero_comp]

end Van

abbrev VC (C : Type*) [Category* C] [Abelian C] := CochainComplex C ℤ

open _root_.HomologicalComplex HomologicalComplex

abbrev H (X : Track n (VC C)) (i : ℤ) := X.post (homologyFunctor C _ i)

abbrev onH {X Y : Track n (VC C)} (m : X ⟶ Y) (i : ℤ) :
    H X i ⟶ H Y i :=
  m.post _

abbrev Falls (d : ℕ) (k : ℤ) (X : Track n (VC C)) : Prop :=
  ∀ i ≤ k, Van d (H X i)

namespace Falls

variable {k l : ℤ} {X Y Z : Track n (VC C)}

lemma earlier (x : Falls d k X) (h : l ≤ k) : Falls d l X :=
  fun i hi => x i (hi.trans h)

lemma longer (x : Falls d k X) (h : d ≤ e) : Falls e k X :=
  fun i hi => (x i hi).longer h

lemma push (x : Falls d k X) (m : X ⟶ Y) (h : ∀ q, IsIso (m.app q)) :
    Falls d k Y := fun i hi =>
  (x i hi).push (onH m i) (fun q => (homologyFunctor C _ i).map_isIso (m.app q))

lemma pull (y : Falls d k Y) (m : X ⟶ Y) (h : ∀ q, IsIso (m.app q)) :
    Falls d k X := fun i hi =>
  (y i hi).pull (onH m i) (fun q => (homologyFunctor C _ i).map_isIso (m.app q))

lemma retract (y : Falls d k Y) (m : X ⟶ Y) (p : Y ⟶ X)
    (h : ∀ q, m.app q ≫ p.app q = 𝟙 _) :
    Falls d k X := by
  intro i hi
  refine (y i hi).retract (onH m i) (onH p i) (fun q => ?_)
  change homologyMap (m.app q) i ≫ homologyMap (p.app q) i = _
  erw [← homologyMap_comp, h, homologyMap_id]
  rfl

lemma quotient (x : Falls d k X) (y : Falls e k Y)
    (m : X ⟶ Y) (p : Y ⟶ Z)
    (h : ∀ q, IsSES (m.app q) (p.app q)) : Falls (e+d) (k-1) Z := by
  intro i hi
  have hi' : i ≤ k := by omega
  have hi'' : i+1 ≤ k := by omega
  let δ : H Z i ⟶ H X (i+1) :=
    ⟨fun q => (h q).δ i,
      fun a => (h _).δ_natural (h _) (X.map a) (Y.map a) (Z.map a)
        (m.naturality a) (p.naturality a) i⟩
  refine (y i hi').extend (x _ hi'') (fun j => ?_) (onH p i) δ (fun q => (h q).exact₃ i)
  let a := Zig.Edge.back j
  have := (x i hi').back j
  have := (y _ hi'').back j
  exact ((h _).exact₂ i).five ((h _).exact₃ i) ((h _).exact₁ i)
    ((h _).exact₂ i) ((h _).exact₃ i) ((h _).exact₁ i)
    _ _ _ _ _ ((onH m i).naturality a) ((onH p i).naturality a)
    (δ.naturality a) ((onH m _).naturality a)
    (inferInstanceAs (Epi ((H X i).map a))) ((y i hi').back j) ((x _ hi'').back j)
    (inferInstanceAs (Mono ((H Y (i+1)).map a)))

end Falls
end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
