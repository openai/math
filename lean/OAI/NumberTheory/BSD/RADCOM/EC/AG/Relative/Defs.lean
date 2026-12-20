module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Bundle

/-!
# Relative spaces of sections: interface

`RelRow L V e` says that the bundle `V` on `Y` realizes the relative
sections of the line `L` on `T × Y`, with `e` the evaluation map.
Test after every specialization of parameters into any ring.

`relVB` and `relRow` choose such data (given expected rank) if it exists.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]

/-- An arbitrary ring-valued point, bundling the structure morphism. -/
structure FiberPt (Y : Space A) (R : Type) [CommRing R] where
  φ : A →+* R
  y : Space.pt R ⟶ Y.base φ

namespace FiberPt

variable (q : FiberPt Y R)

def map (f : R →+* S) : FiberPt Y S where
  φ := f.comp q.φ
  y := q.y.base f

def post (g : Y ⟶ X) : FiberPt X R where
  φ := q.φ
  y := q.y ≫ g.base q.φ

def slice (T : Space A) : T.base q.φ ⟶ (T.prod Y).base q.φ :=
  Hom.pair (𝟙 _) (toPt _ ≫ q.y)

def ev : Y.Fn →+* (Space.pt R).Fn :=
  q.y.comap.toRingHom.comp (Y.extend q.φ)

def spec (T : Space A) : (T.prod Y).Fn →+* (T.base q.φ).Fn :=
  (q.slice T).comap.toRingHom.comp ((T.prod Y).extend q.φ)

/-- Fiber of a vector bundle. -/
def vb (V : Bundle Y m) : Bundle (pt R) m :=
  (V.base q.φ).pull q.y

/-- Specialization to the parameter `q`. -/
def fiber (L : Line (T.prod Y)) : Line (T.base q.φ) :=
  (L.base q.φ).pull (q.slice T)

variable {L : Line (T.prod Y)} {V : Bundle Y m} {e : Matrix Unit m (T.prod Y).Fn}

lemma spec_eval_mem (he : e ∈ (V.pull (snd T Y)).hom L.bundle) :
    e.map (q.spec T) ∈ ((q.vb V).pull (toPt _)).hom (q.fiber L).bundle := by
  have h := Bundle.comap_mem (q.slice T) (Bundle.extend_mem q.φ he)
  exact h

/-- Map on sections induced by a prospective relative evaluation. -/
def pushEval (he : e ∈ (V.pull (snd T Y)).hom L.bundle) :
    (q.vb V).sects →ₗ[R] (q.fiber L).sects :=
  (q.fiber L).sectsEquiv.symm.toLinearMap ∘ₗ
    Bundle.Γmap (q.spec_eval_mem he) ∘ₗ
    (q.vb V).Γpull (toPt (T.base q.φ))

lemma pushEval_val (he : e ∈ (V.pull (snd T Y)).hom L.bundle) (s : (q.vb V).sects) :
    (q.pushEval he s).val =
      (e.map (q.spec T) * s.val.map (toPt (T.base q.φ)).comap) () () := rfl

end FiberPt

/-- A relative evaluation row. -/
structure RelRow (L : Line (T.prod Y)) (V : Bundle Y m)
    (e : Matrix Unit m (T.prod Y).Fn) : Prop where
  mem : e ∈ (V.pull (snd T Y)).hom L.bundle
  bijective {R : Type} [CommRing R] (q : FiberPt Y R) :
    Function.Bijective (q.pushEval mem)

namespace RelRow

variable (L : Line (T.prod Y)) (r : ℕ)

/-- Internal choice record, opaque for defeq performance. -/
structure Choice where
  V : Bundle Y (Fin r)
  e : Matrix Unit (Fin r) (T.prod Y).Fn
  spec : (∃ (W : Bundle Y (Fin r)), ∃ f, RelRow L W f) → RelRow L V e

opaque choice : Choice L r :=
  Classical.choice (by
    by_cases h : ∃ (W : Bundle Y (Fin r)), ∃ f, RelRow L W f
    · obtain ⟨W, f, hw⟩ := h
      exact ⟨⟨W, f, fun _ => hw⟩⟩
    · exact ⟨⟨.free Y _, 0, fun w => (h w).elim⟩⟩)

end RelRow

def relVB (L : Line (T.prod Y)) (r : ℕ) : Bundle Y (Fin r) :=
  (RelRow.choice L r).V

def relRow (L : Line (T.prod Y)) (r : ℕ) : Matrix Unit (Fin r) (T.prod Y).Fn :=
  (RelRow.choice L r).e

/-- Existence of a rank `r` bundle realizing relative sections. -/
abbrev HasRel (L : Line (T.prod Y)) (r : ℕ) : Prop :=
  RelRow L (relVB L r) (relRow L r)

lemma RelRow.hasRel {L : Line (T.prod Y)} {r : ℕ} {V : Bundle Y (Fin r)} {e}
    (h : RelRow L V e) : HasRel L r :=
  (RelRow.choice L r).spec ⟨V, e, h⟩

namespace RelRow

variable {L : Line (T.prod Y)} {V : Bundle Y m} {e : Matrix Unit m (T.prod Y).Fn}

/-- Relativity over the ground ring. -/
lemma base (h : RelRow L V e) (φ : A →+* R) :
    RelRow (T := T.base φ) (Y := Y.base φ) (L.base φ) (V.base φ)
      (e.map ((T.prod Y).extend φ)) where
  mem := by
    have h' := Bundle.extend_mem φ h.mem
    exact h'
  bijective q := by
    have h' := h.bijective ⟨q.φ.comp φ, q.y⟩
    exact h'

/-- Relativity in parameters. -/
lemma pull (h : RelRow L V e) (f : X ⟶ Y) :
    RelRow (L.pull (Hom.prod (𝟙 T) f)) (V.pull f)
      (e.map (Hom.prod (𝟙 T) f).comap) where
  mem := by
    have h' := Bundle.comap_mem (Hom.prod (𝟙 T) f) h.mem
    exact h'
  bijective q := by
    have h' := h.bijective (q.post f)
    exact h'

end RelRow

end OAI.NumberTheory.BSD.RADCOM.AG
