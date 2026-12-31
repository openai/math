module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Generic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub

/-!
# Closure properties of proper finiteness predicates
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

set_option autoImplicit false

open CategoryTheory

variable {S : Site} {X Y W : Spc} {F G J : Sh S X}

lemma Exact.small {a : F.Hom G} {b : G.Hom J} (e : Exact a b)
    (p) (x : Subsingleton (F.pt p)) (y : Subsingleton (J.pt p)) : Subsingleton (G.pt p) := by
  have s : Function.Surjective (a.pt p) := fun z => (e p z).mp (Subsingleton.elim ..)
  exact s.subsingleton

lemma Exact.constructible [S.Generic] {a : F.Hom G} {b : G.Hom J} (e : Exact a b)
    (x : F.Constructible) (y : J.Constructible) : G.Constructible := by
  refine b.ses_factor.constructible ?_ (y.sub _ b.range.injective)
  refine x.quotient (b.ker.lift a (fun p z => (e p _).mpr ⟨z,rfl⟩)) ?_
  rintro p ⟨z,hz⟩
  obtain ⟨t,rfl⟩ := (e p z).mp hz
  exact ⟨t,rfl⟩

def Blank (F : Sh S X) : Prop := ∀ p, Subsingleton (F.pt p)

namespace Blank

lemma lisse (h : F.Blank) : F.FinLisse := by
  unfold Blank at h
  let : ∀ p, Unique (F.pt p) := fun _ => ⟨⟨0⟩,fun _ => Subsingleton.elim ..⟩
  exact ⟨fun _ => inferInstance, fun _ => Filter.Eventually.of_forall fun _ => by simp [mass],
    fun _ _ _ _ _ ne => (ne (Subsingleton.elim ..)).elim⟩

lemma killed (h : F.Blank) (n : ℕ) : F.Killed n :=
  fun p _ => (h p).allEq _ _

lemma of_one (h : F.Killed 1) : F.Blank := fun p => ⟨fun x y => by
  simpa using (h p x).trans (h p y).symm⟩

lemma image (h : F.Blank) (f : X ⟶ Y) (i) : (F.image f i).Blank :=
  of_one ((h.killed 1).image f i)

lemma H (h : F.Blank) (i) : Subsingleton (F.H i) :=
  ⟨fun x y => by simpa using ((h.killed 1).H i x).trans ((h.killed 1).H i y).symm⟩

end Blank

/-- Constructible, and vanishing under condition P. -/
structure Clear (F : Sh S X) (P : Prop) : Prop where
  constructible : F.Constructible
  vanish : P → F.Blank

variable {P Q : Prop}

lemma Blank.clear (h : F.Blank) : F.Clear P :=
  ⟨h.lisse.constructible, fun _ => h⟩

lemma Clear.mono (h : F.Clear P) (e : Q → P) : F.Clear Q :=
  ⟨h.constructible, h.vanish ∘ e⟩

lemma Clear.pull (h : F.Clear P) (u : W ⟶ X) : (F.pull u).Clear P :=
  ⟨h.constructible.pull u, fun e p => h.vanish e (p.map u)⟩

section
variable [S.Generic]

lemma Clear.sub (h : G.Clear P) (a : F.Hom G) (e : a.Injective) : F.Clear P :=
  ⟨h.constructible.sub a e, fun w p => have := h.vanish w p; (e p).subsingleton⟩


lemma Clear.quotient (h : F.Clear P) (a : F.Hom G) (e : a.Surjective) : G.Clear P :=
  ⟨h.constructible.quotient a e, fun w p => have := h.vanish w p; (e p).subsingleton⟩

lemma Exact.clear {a : F.Hom G} {b : G.Hom J} (e : Exact a b)
    (x : F.Clear P) (y : J.Clear P) : G.Clear P :=
  ⟨e.constructible x.constructible y.constructible,
    fun w p => e.small p (x.vanish w p) (y.vanish w p)⟩

end

/-- Constructible images, bounded in degree. -/
def Beam (F : Sh S X) (f : X ⟶ Y) (d : ℕ) : Prop :=
  ∀ i, (F.image f i).Clear (d < i)

variable {f : X ⟶ Y} {d d' : ℕ}

lemma Blank.beam (h : F.Blank) : F.Beam f d :=
  fun i => (h.image f i).clear

lemma Beam.mono (h : F.Beam f d) (e : d ≤ d') : F.Beam f d' :=
  fun i => (h i).mono fun t => e.trans_lt t

variable [S.Generic]

lemma SES.beam {a : F.Hom G} {b : G.Hom J} (s : SES a b)
    (x : F.Beam f d) (y : J.Beam f d) : G.Beam f d :=
  fun i => (s.image_exact_middle f i).clear (x i) (y i)

lemma SES.beam_left {a : F.Hom G} {b : G.Hom J} (s : SES a b)
    (x : G.Beam f d) (y : J.Beam f d') (e : d' < d) : F.Beam f d := by
  intro i
  cases i with
  | zero => exact (x 0).sub _ (s.image_injective f)
  | succ i => exact (s.image_exact_left f i).clear ((y i).mono (by omega)) (x _)

lemma beam_iff (a : F.Hom G) (e : a.Bijective) : F.Beam f d ↔ G.Beam f d :=
  ⟨fun h i => (h i).quotient _ (fun p => (e.image f i p).2),
    fun h i => (h i).sub _ (fun p => (e.image f i p).1)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
