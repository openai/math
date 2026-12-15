module

public import OAI.NumberTheory.Beal.JetBounds.Strip

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open Cone ProbeCalculus Profile Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {p : Nat.Primes} {b : Budget p}
variable {A X Y : ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

structure Tracks (P : Strip b → BProbe L I X) : Prop where
  ceil {t g} : g.Ceil t → (P g).Ceil t
  sup {f g h} : (∀ r, 0 < r → h r = max (f r) (g r)) → P h = P f ⊔ P g
  cool {f g t} : 0 ≤ t → (∀ r, 0 < r → g r = max 0 (f r - t)) → (P f).cool t = P g
  curved : Curved P

lemma read_atom_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (x : ∀ i, A i → X i) :
    ((P.pull f).raw.read x : Read L (fun i => Env.atom I (A i))) =
      P.raw.read (fun i a => f i (x i a)) := by
  refine Read.ext fun W v hv => ?_
  have ⟨ht,ha⟩ := World.assigns_atom.mp hv
  rw [World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      BProbe.has_pull, and_iff_right (World.has_tap.mpr ⟨ht.map x,ha.map x⟩)]

variable {P : Strip b → BProbe L I Y}

lemma curved_pull (hp : Curved P) (f : ∀ i, X i →+ Y i) :
    Curved (fun g => (P g).pull f) := by
  intro _ _ _ _ hc _ _ _ x
  simp only [read_atom_pull]
  exact hp hc _

lemma Tracks.pull (hp : Tracks P) (f : ∀ i, X i →+ Y i) :
    Tracks (fun g => (P g).pull f) where
  ceil hc := (hp.ceil hc).pull hc.nonneg f
  sup hs := by rw [hp.sup hs, BProbe.pull_sup]
  cool ht hc := by rw [BProbe.cool_pull, hp.cool ht hc]
  curved := curved_pull hp.curved f

lemma curved_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Curved (fun g => (P g).pull f)) : Curved P := by
  intro _ _ _ _ hc _ _ _ x
  simpa only [read_atom_pull, Function.surjInv_eq]
    using hp hc (fun i a => Function.surjInv (hf i) (x i a))

lemma tracks_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Tracks (fun g => (P g).pull f)) : Tracks P where
  ceil {t g} hc := Probe.le_iff.mpr fun W _ hy => by
    simpa only [Function.surjInv_eq] using (BProbe.has_pull.mp
      ((BProbe.tap_map hy (fun i => Function.surjInv (hf i))).mono (hp.ceil hc))).2
  sup hs := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [BProbe.pull_sup]
    exact hp.sup hs)
  cool ht hc := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [← BProbe.cool_pull]
    exact hp.cool ht hc)
  curved := curved_of_pull hf hp.curved

variable {Q : Strip b → BProbe L I Y}

lemma curved_sup (hp : Curved P) (hq : Curved Q) :
    Curved (fun g => P g ⊔ Q g) := by
  intro _ _ _ _ hc _ _ _ x
  simp only [BProbe.raw_sup, Probe.read_sup (Eventually.of_forall fun _ => Env.typed_atom)]
  exact (hp hc x).sup (hq hc x)

lemma Tracks.join (hp : Tracks P) (hq : Tracks Q) :
    Tracks (fun g => P g ⊔ Q g) where
  ceil hc := (hp.ceil hc).sup (hq.ceil hc)
  sup hs := by rw [hp.sup hs, hq.sup hs, sup_sup_sup_comm]
  cool ht hc := by rw [BProbe.cool_sup, hp.cool ht hc, hq.cool ht hc]
  curved := curved_sup hp.curved hq.curved

lemma tracks_bot : Tracks (fun _ : Strip b => (⊥ : BProbe L I X)) where
  ceil hc := BProbe.ceil_bot hc.nonneg
  sup _ := (sup_idem _).symm
  cool _ _ := BProbe.cool_bot _
  curved := by intro _ _ _ _ _ _ _ _ _; exact Read.interp_refl ..

lemma tracks_finset_sup {D : Type*} (s : Finset D) {F : D → Strip b → BProbe L I X}
    (h : ∀ d, Tracks (F d)) : Tracks (fun g => s.sup (fun d => F d g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using tracks_bot
  | @insert d s _ ih => simpa only [Finset.sup_insert] using (h d).join ih

end OAI.NumberTheory.Beal.Jets.Build
