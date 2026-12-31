module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay

/-!
# Local shape laws
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio CX CX.Stream REC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J]
  {F : Fabric R (HD I K)}
  {d : Desk K} {M : Roll F J}

lemma van_empty {L : Set (HD I K)} (zg : 0 ∈ L) (t) : (F.slot L t).Van 1 := by
  have guard := F.guard_mem zg le_rfl
  apply DC.van_of
  intro z
  have w := guard.zero (le_refl t) (by simp) ((F.slot _ t).p 1 z)
  rw [Fabric.up_self] at w
  exact w

namespace Desk

section
variable {x y : ℕ} {l : Label K}
  {a a' : d.Rollup F J x} {b b' : d.Rollup F J y}

lemma On.zero : d.On M x y l 0 0 :=
  fun _ _ _ _ _ _ => Leg.zero

lemma On.add (h : d.On M x y l a b) (h' : d.On M x y l a' b') :
    d.On M x y l (a+a') (b+b') :=
  fun n m _ f p q => Leg.add (h n m f p q) (h' n m f p q)

lemma On.smul (h : d.On M x y l a b) (r : R) :
    d.On M x y l (r • a) (r • b) :=
  fun n m _ f p q => Leg.smul (h n m f p q) r

variable (d M)

lemma on_congr {l'} (e : l.e = l'.e) :
    d.On M x y l a b ↔ d.On M x y l' a b := by
  unfold On; rw [e]

lemma on_empty (e : l.e = 0) :
    d.On M x y l a b := by
  have zg : 0 ∈ (edge x y l.e : Set (HD I K)) := by simp [edge,e]
  intro n m _ f _ _ _ _ _ _
  funext j
  exact (van_empty zg _).allEq ..

end

variable (d M)

structure Shapes : Prop where
  shrink {x y} (ne : x ≠ y) {l l' : Label K} (v : l.Valid) (v' : l'.Valid) (le : l'.e ≤ l.e)
      {a b} : d.On M x y l a b → d.On M x y l' a b
  turn {x y} (ne : x ≠ y) {l l' : Label K} (v : l.Valid) (v' : l'.Valid)
      (eq : turn l.e = l'.e) (a b) : d.On M x y l a b ↔ d.On M y x l' b a

open Filter

structure Bends : Prop where
  shrink {x y} (ne : x ≠ y) {l l' k m} (dk : Drive l k) (dm : Drive l' m)
      (le : ∀ᶠ n in uf.f, (l' n).e ≤ (l n).e) (rt : m ≤ᶠ[uf.f] k)
      (lf : following l' m ≤ᶠ[uf.f] following l k) {u v} (h : d.Match M x y l k u v) :
    d.Match M x y l' m (d.lower _ _ _ u) (d.lower _ _ _ v)
  turn {x y} (ne : x ≠ y) {l l' k m} (dk : Drive l k) (dm : Drive l' m)
      (eq : ∀ᶠ n in uf.f, turn (l n).e = (l' n).e) (lf : m ≤ᶠ[uf.f] following l k)
      (rt : following l' m ≤ᶠ[uf.f] k) {u v} (h : d.Match M x y l k u v) :
    d.Match M y x l' m (d.lower _ _ _ v) (d.lower _ _ _ u)
  empty {x y l k} (dk : Drive l k) (eq : ∀ᶠ n in uf.f, (l n).e = 0) (u v) :
    d.Match M x y l k u v

end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
