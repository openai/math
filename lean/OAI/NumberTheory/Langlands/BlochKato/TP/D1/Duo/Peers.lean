module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.Realign

/-!
# Transport sections as cycles

Peer comparison of doubled, transferred section modules attached to a
pair of positive lift-chain complexes. Primitive arrows from the portfolio
are comparable; composites follow.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo

open Scale Studio
open scoped LiftChain DC

variable {E : Point} (T : Zoom E) (p : ℕ)

abbrev page (M : Tower E.R) :=
  Double T (fun i => M.X (height p i))

abbrev entry {A B : Tower E.R} (f : Tower.Hom A B) :
    page T p A →ₗ[T.target.R] page T p B :=
  twice T (fun i => f.f (height p i))

lemma entry_comp {A B C : Tower E.R} (g : Tower.Hom B C) (f : Tower.Hom A B) (v) :
    entry T p (g.comp f) v = entry T p g (entry T p f v) :=
  (twice_tri T (fun _ _ => rfl) v).symm

def front {A : LiftChain E.R} (h : ∀ n, (A.X n).Nonneg) :
    page T p (A.cycles 0) ≃ₗ[T.target.R] page T p (A.H 0) :=
  LinearEquiv.ofBijective (entry T p (A.mkH 0)) (twice_bij T (fun _ => (h _).bij))

lemma front_comm {A B : LiftChain E.R} (ha : ∀ n, (A.X n).Nonneg)
    (hb : ∀ n, (B.X n).Nonneg) (f : A ⟶l B) (v) :
    entry T p (f.H 0) (front T p ha v) =
      front T p hb (entry T p (f.cycles 0) v) :=
  twice_sq T (fun _ => (f.f _).H_mkH _) v

variable (p' : ℕ)

structure Peer (A A' : LiftChain E.R) where
  iso : page T p (A.cycles 0) ≃ₗ[T.target.R] page T p' (A'.cycles 0)

namespace Peer

variable {T p p'}
  {A B C A' B' C' : LiftChain E.R}

def ofH (ha : ∀ n, (A.X n).Nonneg) (ha' : ∀ n, (A'.X n).Nonneg)
    (e : page T p (A.H 0) ≃ₗ[T.target.R] page T p' (A'.H 0)) :
    Peer T p p' A A' where
  iso := (front T p ha).trans (e.trans (front T p' ha').symm)

def Knows (a : Peer T p p' A A') (b : Peer T p p' B B')
    (f : A ⟶l B) (f' : A' ⟶l B') : Prop :=
  ∀ v, b.iso (entry T p (f.cycles 0) v) = entry T p' (f'.cycles 0) (a.iso v)

lemma Knows.comp {a : Peer T p p' A A'} {b : Peer T p p' B B'} {c : Peer T p p' C C'}
    {f : A ⟶l B} {g : B ⟶l C} {f' : A' ⟶l B'} {g' : B' ⟶l C'}
    (h₂ : b.Knows c g g') (h₁ : a.Knows b f f') : a.Knows c (g.comp f) (g'.comp f') := by
  intro v
  change c.iso (entry _ _ ((g.cycles _).comp (f.cycles _)) _) =
    entry _ _ ((g'.cycles _).comp (f'.cycles _)) _
  rw [entry_comp, entry_comp, h₂, h₁]

lemma knows_ofH
    {ha : ∀ n, (A.X n).Nonneg} {ha' : ∀ n, (A'.X n).Nonneg}
    {hb : ∀ n, (B.X n).Nonneg} {hb' : ∀ n, (B'.X n).Nonneg}
    {a : page T p (A.H 0) ≃ₗ[T.target.R] page T p' (A'.H 0)}
    {b : page T p (B.H 0) ≃ₗ[T.target.R] page T p' (B'.H 0)}
    {f : A ⟶l B} {f' : A' ⟶l B'}
    (h : ∀ v, b (entry T p (f.H 0) v) = entry T p' (f'.H 0) (a v)) :
    (ofH ha ha' a).Knows (ofH hb hb' b) f f' := by
  intro v
  apply (front T p' hb').injective
  simp only [ofH, LinearEquiv.trans_apply]
  rw [← front_comm T p' ha', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    ← front_comm T p ha, h]

end Peer

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def Clear (D : Day K E) : Prop :=
  ∀ x c γ n, ((D.staff.patch x c γ).F n).Pos

variable {y : ℕ}

structure Portfolio.Pages (q : Floor K) (D D' : Day K E)
    (S : Finset (Place ℚ)) (k : ℝ) (bad : Set ℝ) (R : Rungs K y)
    extends Portfolio T q D D' S k bad R where
  clear : Clear D
  clear' : Clear D'

namespace Portfolio.Pages

variable {T} {q : Floor K} {D D' : Day K E} {S : Finset (Place ℚ)}
  {k : ℝ} {bad : Set ℝ} {R : Rungs K y}
  {b : Boom K} {x z : ℕ} {a c : ℝ} {J : Set (Paint K)} {d e : Paint K}
  (g : Portfolio.Pages T q D D' S k bad R)

local notation "Good" => Base q y bad R.widths

def peer (γ : ℝ) (h : Good b x c J d) :
    Peer T D.p D'.p ((D.staff.patch x c γ).slot J d) ((D'.staff.patch x c γ).slot J d) :=
  .ofH (fun n => (g.clear x c γ n).slot J d)
    (fun n => (g.clear' x c γ n).slot J d) (g.iso γ h)

lemma up (γ : ℝ) (h : Good b x c J d) (h' : Good b x c J e) (le : d ≤ e) :
    (g.peer γ h).Knows (g.peer γ h') (Warp.up _ J le) (Warp.up _ J le) :=
  Peer.knows_ofH (g.iso_grow γ h h' le)

lemma res (γ : ℝ) (h : Good .nil x c ∅ d) (h' : Good b x c J d) :
    (g.peer γ h).Knows (g.peer γ h')
      (Warp.res _ (Set.empty_subset J) d) (Warp.res _ (Set.empty_subset J) d) :=
  Peer.knows_ofH (g.iso_inlay γ h h')

lemma raise (α γ : ℝ) (h : Good b x a J d) (h' : Good b x c J d) (le : a ≤ c) :
    (g.peer α h).Knows (g.peer γ h')
      ((climber D x a α c γ J).map (add_zero d).le)
      ((climber D' x a α c γ J).map (add_zero d).le) :=
  Peer.knows_ofH (g.iso_climb α γ h h' le)

lemma move {B : Seam K} {s' t' s t α γ l u b r r'}
    (h : Good (.edge x B.flip s' t') z a {seam x z B} d)
    (h' : Good (.edge z B s t) x c {seam x z B} e)
    (visa : Visa S k x B l u b c a r')
    (L : Crossing D x z B c γ a α r r')
    (M : Crossing D' x z B c γ a α r r')
    (pr : d + r ≤ e) :
    (g.peer α h).Knows (g.peer γ h')
      ((D.staff.move x z B c γ a α r).map pr)
      ((D'.staff.move x z B c γ a α r).map pr) :=
  Peer.knows_ofH (g.iso_ride h h' visa L M pr)

end Portfolio.Pages

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo
