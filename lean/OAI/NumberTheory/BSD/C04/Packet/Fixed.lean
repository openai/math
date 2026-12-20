module
public import OAI.NumberTheory.BSD.C04.Slot.Defs
public import OAI.NumberTheory.BSD.C04.PlaceEnv
public import OAI.NumberTheory.BSD.C04.Panel
public import OAI.NumberTheory.BSD.Dyad
public import OAI.NumberTheory.BSD.Central.Arith.Sector

@[expose] public noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (V : PlaceEnv A pr)
    {ι κ G : Type*}

section Local

/-- One packet flag per label, on a single bundle. -/
structure LocalPanel (B : A.Bundle) (a : ℝ) (y : G → ℝ → B.Cutᵒᵈ) : Prop where
  pos : 0 < a
  mono (g : G) : Monotone (y g)
  good (g : G) (d : ℝ) : B.Good (ofDual (y g d))
  law (s : Finset G) (d : G → ℝ) :
    len (s.sup fun g => y g (d g)) =
      B.rank * min 1 ((∑ g ∈ s, max (d g) 0) / a)
  spread (p : pr) {t : ℝ} (ht : 0 < t) (s : Finset G) (d : G → ℝ)
    (h : (∑ g ∈ s, max (d g) 0) = a) :
    (s.sup fun g => toDual ((V.place p).spec t B (ofDual (y g (d g))))) = ⊤

namespace LocalPanel

variable {V} {B : A.Bundle} {a : ℝ} {y : G → ℝ → B.Cutᵒᵈ}
    (h : LocalPanel V B a y)

def panel (h : LocalPanel V B a y) : Panel B.Cutᵒᵈ G where
  width := a
  pos := h.pos
  pkt := y
  mono := h.mono
  law s d := by
    have he : len (⊤ : B.Cutᵒᵈ) = B.rank := by
      change len (⊤ : B.Cut) - len (⊥ : B.Cut) = B.rank
      rw [Cut.len_bot, sub_zero]
      rfl
    rw [he]
    exact h.law s d

@[simp] theorem width : h.panel.width = a := rfl
@[simp] theorem pkt : h.panel.pkt = y := rfl

include h

theorem len_pkt (g : G) (d : ℝ) :
    len (y g d) = B.rank * min 1 (max d 0 / a) := by
  simpa using h.law {g} (fun _ => d)

theorem bot (g : G) {d : ℝ} (hd : d ≤ 0) : y g d = ⊥ :=
  h.panel.pkt_of_nonpos g hd

theorem top (g : G) {d : ℝ} (hd : a ≤ d) : y g d = ⊤ :=
  h.panel.pkt_of_ge g hd

end LocalPanel
end Local

/-- Abstract sector relabeling test (`p`, shift exponent, sector,
old label, new label, in the *dual* orientation).
In applications the place defining the sector will be a branch of
the base prime place. -/
abbrev Relabel (_V : PlaceEnv A pr) :=
  pr → ℤ → A.BarePlace → Dyad → Dyad → Prop

/-- Packet laws in one direction at fixed width. -/
structure PacketLawOne (rel : Relabel V) (R : RDiag A pr) (a : ℝ)
    (y : (B : Box) → (w : ℝ) → Dyad → ℝ → (R.slot B w).Cutᵒᵈ) : Prop where
  law (B : Box) (w : ℝ) : LocalPanel V (R.slot B w) a (y B w)
  res {B C : Box} (h : C ≤ B) (w : ℝ) (g : Dyad) (d : ℝ) :
    (R.res h w).fiber.map (ofDual (y B w g d)) ≤ ofDual (y C w g d)
  rad (B : Box) (p : pr) {u w : ℝ} (h : u ≤ w) (g : Dyad) (d : ℝ) :
    (R.srad B p h).fiber.map (ofDual (y B u g d)) ≤ ofDual (y B w g d)
  cross (p : pr) {i : ℤ} {t : ℝ} (ht : 0 < t) {B C : Box}
    (hc : CrossAt p i t B C) (w : ℝ) {x : A.BarePlace} {g g' : Dyad}
    (h : rel p i x g g') (d : ℝ) :
    ((x.sel _).comp (R.cross (V.place p) t B C w)).map
      ((V.place p).spec t (R.slot B w) (ofDual (y B w g' d))) ≤
      (V.place p).spec t (R.slot C w) (ofDual (y C w g d))

/-- Raw packet family at fixed width. -/
abbrev PacketData (ι : Type*) (R : RDiag A pr) :=
  (B : Box) → (w : ℝ) → ι → Dyad → ℝ → (R.slot B w).Cutᵒᵈ

/-- Packet laws at fixed width, for commuting directions. -/
structure PacketLaw (rel : Relabel V) (ι : Type*) (R : RDiag A pr)
    (a : ι → ℝ) (y : PacketData ι R) : Prop where
  one (i : ι) : PacketLawOne V rel R (a i) (fun B w => y B w i)
  pair (B : Box) (w : ℝ) {i j : ι} (hne : i ≠ j) (g g' : Dyad) (d d' : ℝ) :
    (R.slot B w).rank * min 1 (max d 0 / a i) * min 1 (max d' 0 / a j) ≤
      len (y B w i g d ⊓ y B w j g' d')

variable {V} {rel : Relabel V} {R : RDiag A pr}

namespace PacketLawOne

variable {a : ℝ} {y : (B : Box) → (w : ℝ) → Dyad → ℝ → (R.slot B w).Cutᵒᵈ}
    (h : PacketLawOne V rel R a y)

include h

theorem pos : 0 < a := (h.law default 0).pos

/-- Use a one-direction law with a subsingleton index type. -/
theorem single [Subsingleton ι] :
    PacketLaw V rel ι R (fun _ => a) (fun B w _ => y B w) where
  one _ := h
  pair _ _ _ _ hne := (hne (Subsingleton.elim ..)).elim

end PacketLawOne

namespace PacketLaw

variable {a : ι → ℝ} {y : PacketData ι R}

theorem of_subsingleton [Subsingleton ι]
    (h : ∀ i, PacketLawOne V rel R (a i) (fun B w => y B w i)) :
    PacketLaw V rel ι R a y where
  one := h
  pair _ _ _ _ hne := (hne (Subsingleton.elim ..)).elim

theorem empty [IsEmpty ι] : PacketLaw V rel ι R a y :=
  of_subsingleton (fun i => isEmptyElim i)

variable (h : PacketLaw V rel ι R a y)

include h

theorem comp {f : κ → ι} (hf : Function.Injective f) :
    PacketLaw V rel κ R (fun i => a (f i)) (fun B w i => y B w (f i)) where
  one i := h.one (f i)
  pair B w _ _ hne := h.pair B w (hf.ne hne)

theorem law (B : Box) (w : ℝ) (i : ι) :
    LocalPanel V (R.slot B w) (a i) (y B w i) :=
  (h.one i).law B w

theorem pos (i : ι) : 0 < a i := (h.one i).pos

theorem mono (B : Box) (w : ℝ) (i : ι) (g : Dyad) : Monotone (y B w i g) :=
  (h.law B w i).mono g

theorem good (B : Box) (w : ℝ) (i : ι) (g : Dyad) (d : ℝ) :
    (R.slot B w).Good (ofDual (y B w i g d)) :=
  (h.law B w i).good g d

theorem len_pkt (B : Box) (w : ℝ) (i : ι) (g : Dyad) (d : ℝ) :
    len (y B w i g d) = (R.slot B w).rank * min 1 (max d 0 / a i) :=
  (h.law B w i).len_pkt g d

/-- Generic panels. -/
def panel (h : PacketLaw V rel ι R a y) (B : Box) (w : ℝ) (i : ι) :
    Panel (R.slot B w).Cutᵒᵈ Dyad :=
  (h.law B w i).panel

@[simp] theorem width (B : Box) (w : ℝ) (i : ι) :
    (h.panel B w i).width = a i := rfl

@[simp] theorem pkt (B : Box) (w : ℝ) (i : ι) :
    (h.panel B w i).pkt = y B w i := rfl

end PacketLaw

end OAI.NumberTheory.BSD
