module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Focus

/-!
# Base-changing a family of junctions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter
open scoped Ac

section
variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
variable {S : WireSys K} {T R : I → WireSys K}

def smear (j : S.Junction T) (h : ∀ i, (T i).Emb (R i)) :
    S.Junction R where
  rel p q := ∃ x, j.rel p x ∧ q = fun i => h i (x i)

lemma smear_valid {j : S.Junction T} (v : j.Valid U) (h : ∀ i, (T i).Emb (R i)) :
    ((smear j h).saturate U).Valid U := by
  apply WireSys.Junction.Raw.saturate
  constructor
  · intro _ p
    obtain ⟨x,hx⟩ := v.lifts p
    exact ⟨_,x,hx,rfl⟩
  · exact ⟨_,v.top,funext fun i => (h i).app_top.symm⟩
  · exact ⟨_,v.bot,funext fun i => (h i).app_bot.symm⟩
  · rintro _ _ _ _ _ ⟨_,g,rfl⟩ ⟨_,k,rfl⟩
    exact ⟨_,v.sup g k,funext fun i => ((h i).app_sup ..).symm⟩
  · rintro _ _ _ _ _ ⟨_,g,rfl⟩ ⟨_,k,rfl⟩
    exact ⟨_,v.inf g k,funext fun i => ((h i).app_inf ..).symm⟩
  · rintro _ _ f _ _ ⟨_,g,rfl⟩
    exact ⟨_,v.map f g,funext fun i => ((h i).app_map ..).symm⟩
  · rintro _ _ f _ _ ⟨_,g,rfl⟩
    exact ⟨_,v.pre f g,funext fun i => ((h i).app_pre ..).symm⟩
  · rintro Y _ _ _ ⟨_,g,rfl⟩
    exact ⟨_,v.cyl Y g,funext fun i => ((h i).app_cyl ..).symm⟩
  · rintro _ _ _ ⟨_,g,rfl⟩
    exact (v.rank g).congr (fun i => ((h i).rk_app _).symm)

end

variable {K : Ac.{0}} [Tensor K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

structure Hinge (b : U.Branch V) (S : I → WireSys K) (T : J → WireSys K) where
  raw (i : I) : (S i).Junction T
  valid : ∀ᶠ i in U.f, (raw i).Valid (b.over i)

variable {b : U.Branch V} {S : I → WireSys K} {T R : J → WireSys K}

/-- Focused data. -/
abbrev Local (b : U.Branch V) (Z : I → J → Sort*) :=
  ∀ i j, b.base j = i → Z i j

abbrev Focal (b : U.Branch V) (T : J → WireSys K) (X : I → K) :=
  Local b fun i j => (T j).pred (X i)

def localize (b : U.Branch V) (Z : I → J → Sort*) (g : ∀ j, Z (b.base j) j) :
    Local b Z :=
  fun _ j e => e ▸ g j

def over {Z : I → J → Sort*} (t : Local b Z) (i : I) (j : J) := t i _ (row.base b i j)

namespace Hinge
variable (k : Hinge b S T) {X : I → K}

abbrev focused (i : I) := Focus.aim (k.raw i) (row b i)

/-- Lift an old cut, presenting the lifted cut by focused data. -/
def Plays (X : I → K) (p : ∀ i, (S i).pred (X i)) (q : Focal b T X) : Prop :=
  ∀ᶠ i in U.f, (k.focused i).rel (p i) (over q i)

/-- Lift an old cut. -/
def Lifts (X : I → K) (p : ∀ i, (S i).pred (X i)) (q : ∀ j, (T j).pred (X (b.base j))) :=
  k.Plays X p (localize b _ q)

variable {p p' : ∀ i, (S i).pred (X i)} {k}
variable {q q' : Focal b T X} {g g' : ∀ j, (T j).pred (X (b.base j))}

lemma Plays.congr (h : k.Plays X p q)
    (hp : ∀ᶠ i in U.f, p i = p' i)
    (hq : ∀ᶠ j in V.f, q _ j rfl = q' _ j rfl) : k.Plays X p' q' := by
  filter_upwards [k.valid, h, hp, (row.eventually_iff b
    (P := fun i j e => q i j e = q' i j e)).mpr hq] with i v g e u
  rw [← e]
  exact (Focus.valid _ v).congr g u

lemma Plays.lifts (h : k.Plays X p q) (hq : ∀ᶠ j in V.f, q _ j rfl = g j) :
    k.Lifts X p g :=
  h.congr (Eventually.of_forall fun _ => rfl) hq

lemma Lifts.plays (h : k.Lifts X p g) (hq : ∀ᶠ j in V.f, g j = q _ j rfl) :
    k.Plays X p q :=
  Plays.congr h (Eventually.of_forall fun _ => rfl) hq

lemma Lifts.congr (h : k.Lifts X p g)
    (hp : ∀ᶠ i in U.f, p i = p' i)
    (hq : ∀ᶠ j in V.f, g j = g' j) : k.Lifts X p' g' :=
  Plays.congr h hp hq

lemma raw_test (w : ∀ i j, (T j).pred (X i)) :
    k.Lifts X p (fun j => w _ j) ↔
    ∀ᶠ i in U.f, (k.raw i).rel (p i) (w i) := by
  let u : Focal b T X := fun i j _ => w i j
  constructor
  · intro h
    have hu : k.Plays X p u := h.plays (Eventually.of_forall fun _ => rfl)
    filter_upwards [hu, k.valid] with i a v
    exact (Focus.rel_iff (row b i) v).mp a
  · intro h
    have hu : k.Plays X p u :=
      h.mono fun i a => Focus.aimed (row b i) a
    exact hu.lifts (Eventually.of_forall fun _ => rfl)

def send (k : Hinge b S T) (e : ∀ j, (T j).Emb (R j)) :
    Hinge b S R where
  raw i := (smear (k.raw i) e).saturate (b.over i)
  valid := k.valid.mono fun _ v => smear_valid v e

lemma Lifts.send (e : ∀ j, (T j).Emb (R j)) (h : k.Lifts X p g) :
    (k.send e).Lifts X p (fun j => e j (g j)) := by
  classical
  let w : ∀ i j, (T j).pred (X i) :=
    fun i j => if h : b.base j = i then h ▸ g j else ⊥
  have hw : g = fun j => w _ j := funext fun j => by simp [w]
  rw [hw] at h ⊢
  rw [raw_test] at h
  refine (raw_test (fun i j => e j (w i j))).mpr ?_
  filter_upwards [h] with i hi
  exact WireSys.Junction.saturate_rel ⟨_,hi,rfl⟩

end Hinge

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
