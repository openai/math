module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Enamel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Sectors

/-!
# Packet colors with sectors indexed by a field

We consider all the nonempty sectors at an ambient finite field.
No masses in this criterion. Also: tuple support iff componentwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


open Horiz

/-- A nonempty fiber of the embedding choice at ambient field F. -/
structure Sector (V : Venue) (F : GField) (p : Nat.Primes) where
  emb : F →+* QpBar p
  occ : emb ∈ Set.range (index F V p)

variable {F : GField} {p : Nat.Primes}

namespace Sector

variable (c : Sector V F p)

def samples := {j | index F V p j = c.emb}

lemma nonempty : c.samples.Nonempty := c.occ

def pre {G : GField} (h : G ≤ F) : G →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp (c.emb.comp (GField.incl h))

/-- Embedding incorporating palette color. -/
def color (P : Palette) (h : P.F ≤ F) : P.F →+* Cp p :=
  (c.pre h).comp P.color.toRingEquiv.toRingHom

lemma frozen (P : Palette) (h : P.F ≤ F) :
    Frozen P c.samples (c.color P h) := by
  intro i hi
  have e : c.emb.comp (GField.incl h) = index P.F V p i.2.1 := by
    rw [← show index F V p i.2.1 = c.emb from hi]
    ext; simp [index]
  unfold color pre
  rw [e]
  rfl

lemma agree {j k} (hs : ∀ G ∈ V.fields, G ≤ F)
    (hj : j ∈ c.samples) (hk : k ∈ c.samples) :
    ∀ G ∈ V.fields, index G V p j = index G V p k :=
  fun _ g => restrict (hs _ g) (Eq.trans hj (Eq.symm hk))

end Sector


lemma sector_cover (F : GField) (i : Sight V p) :
    ∃ c : Sector V F p, i.Through c.samples := by
  have : Finite (F →+* QpBar p) :=
    Finite.of_injective RingHom.toRatAlgHom (fun _ _ h => congrArg AlgHom.toRingHom h)
  obtain ⟨e,h⟩ : ∃ e, ∀ᶠ σ in through, index F V p (i σ).2.1 = e :=
    (Ultrafilter.eventually_exists_iff
      (P := fun e σ => index F V p (i σ).2.1 = e)).mp (.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨_,j⟩ := h.exists
  exact ⟨⟨e,_,j⟩,h⟩

variable [SaveAPI] {L X : Type} [Finite L] [Nonempty L] [Finite X]
variable {s : Raster V L} {x : L → X}

lemma writes_iff_sector {l : Leaf} (h : l.P.F ≤ F) {y : X → 𝓞 l.P.F}
    (hx : ∀ w : View V, w.Home s (info x)) (eq : info (y ∘ x) = info x) :
    l.Writes s (y ∘ x) ↔
      l.P.Box (y ∘ x) l.N ∧ ∀ p (c : Sector V F p),
        Enamel l s c.samples (c.color l.P h) x y := by
  let R := fun p A e => ∃ c : Sector V F p, A = c.samples ∧ e = c.color l.P h
  have fr : ∀ p A e, R p A e → Frozen l.P A e := by
    rintro p _ _ ⟨c,rfl,rfl⟩
    exact c.frozen _ _
  have cover : ∀ p (i : Sight V p), ∃ A e, R p A e ∧ i.Through A := by
    intro p i
    obtain ⟨c,hi⟩ := sector_cover F i
    exact ⟨_,_,⟨c,rfl,rfl⟩,hi⟩
  rw [writes_iff_enamel R fr cover hx eq]
  refine and_congr_right fun _ => ⟨fun g p c => g _ _ _ ⟨c,rfl,rfl⟩, ?_⟩
  rintro g p _ _ ⟨c,rfl,rfl⟩
  exact g _ c

/-- Wall criterion for encoding a tuple of signals. -/
lemma wall_tuple {J : Type} [Finite J] {Y : J → Type} [∀ j, Finite (Y j)]
    {A : Set (V.B.sample p)} (a : Apt V.N) (d)
    (hx : ∀ i : Sight V p, i.Through A → i.view.Home s (info x))
    (y : (j : J) → L → Y j) (encode : info x = ⨆ j, info (y j)) :
    Wall s A a x d ↔ ∀ j, Wall s A a (y j) d := by
  have le j : info (y j) ≤ info x := encode.symm ▸ le_iSup (fun j => info (y j)) j
  rw [wall_iff_sight hx]
  refine Iff.trans ?_ (forall_congr' (fun j => (wall_iff_sight
    (fun i h => (hx i h).mono (le j))).symm))
  refine ⟨fun g j i h => (g i h).mono (le j),fun g i h => ?_⟩
  rw [encode]
  exact .iSup (fun j => g j i h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
