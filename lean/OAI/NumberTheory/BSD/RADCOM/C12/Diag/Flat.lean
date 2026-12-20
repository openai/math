module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Flatten

/-!
# Witness diagrams for flattened limits

Assume `[FlatTheory.{u,v,w}]` (outer, inner, flat universes)
to access operations. Only Here on systems, FreeUl, Small.
For the vertical claim, in particular, no extra core action axioms:
this propagation just flattens presentations literally.
(For using nonliteral final results, we can apply pack
change-of-base over identity, i.e. Same.)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
universe u v w
open Sheet Coh Filter Topology

variable [UPTheory]
variable {ι : Type u} {κ : ι → Type v} {Ω : Type w}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
  {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
  {W V : Coh} [W.Here] [V.Here] {X : ι → Coh} {D : Coh}
  {F : W.Strong V}
  {K : ∀ i, Joint (S i) V (X i)}
  {L : Limit U X D}
  {N : Joint (fubiniOn U S z) V D}
  (ν : Limit.Flatten z (fun _ => V) K L N)

set_option quotPrecheck false in
local notation "Packs" => ∀ i, Pack F (K i)

namespace Pack

/-- Literal flattening of a family of packs along a generic link.
Termwise terms agree (a.e.); links glue. -/
structure Taut (P : Packs) (m : L.g.UPLink) (Q : Pack F N) : Prop where
  n : ∀ᶠ i in U, ∀ᶠ j in S i, Q.n (z i j) = (P i).n j
  src : ∀ᶠ i in U, ∀ᶠ j in S i, Q.src (z i j) = (P i).src j
  glue : ν.Glue (fun i => (P i).g) m Q.g

/-- Flattening of packs modulo `Same`. We record bundle passage
along the outer link redundantly. -/
structure Flat (P : Packs) (m : L.g.UPLink) (Q : Pack F N) : Prop where
  pass : L.Pass (fun i => (P i).tgt) m Q.tgt
  exact : ∃ R, Taut ν P m R ∧ R.Same Q

/-- Choice of literal flattening if one exists. -/
def flatten (P : Packs) (m : L.g.UPLink) : Pack F N :=
  Classical.epsilon (Taut ν P m)

namespace Flat

section

variable {ν} {P : ∀ i, Pack F (K i)} {m : L.g.UPLink} {Q : Pack F N}
variable (h : Flat ν P m Q)

def link : L.BLink := ⟨_, _, _, h.pass⟩

include h
lemma mid : ∀ᶠ i in U, (P i).base = m.src i := h.link.eta_src
lemma base : Q.base = m.tgt := h.link.eta_tgt
lemma adm : Adm U X (fun i => (P i).tgt) := h.link.adm

end

variable (F K L N)
local notation "Certificate" => Limit.Flatten z (fun _ => V) K L N

class Intro : Prop where
  taut_flatten (ν : Certificate) {P : Packs} {m : L.g.UPLink} :
    (∀ᶠ i in U, (P i).base = m.src i) → Adm U X (fun i => (P i).tgt) →
    Taut ν P m (flatten ν P m)
  flat_flatten (ν : Certificate) {P : Packs} {m : L.g.UPLink} :
    (∀ᶠ i in U, (P i).base = m.src i) → Adm U X (fun i => (P i).tgt) →
    Flat ν P m (flatten ν P m)
  flatten_pass (ν : Certificate) {P : Packs} {m A} :
    L.Pass (fun i => (P i).tgt) m A →
    Flat ν P m (flatten ν P m) ∧ (flatten ν P m).tgt = A
  flatten_nl (ν : Certificate) {P : Packs} {m : L.g.UPLink} :
    (∀ᶠ i in U, (P i).NL) → (∀ᶠ i in U, (P i).base = m.src i) →
    Flat ν P m (flatten ν P m) ∧ (flatten ν P m).NL

export Intro (taut_flatten flat_flatten flatten_pass flatten_nl)

variable {K L N}

class Laws : Prop where
  flat {P : Packs} {m Q} : Taut ν P m Q → Flat ν P m Q
  nl {P : Packs} {m Q} : Taut ν P m Q → (∀ᶠ i in U, (P i).NL) → Q.NL

  zero : Flat ν (0 : Packs) 0 0
  one : Flat ν (1 : Packs) 1 1
  plus {P P' : Packs} {m m' Q Q'} :
    Flat ν P m Q → Flat ν P' m' Q' → Flat ν (P+P') (m.plus m') (Q+Q')
  mul {P P' : Packs} {m m' Q Q'} :
    Flat ν P m Q → Flat ν P' m' Q' → Flat ν (P*P') (m*m') (Q*Q')

  unique {P : Packs} {m Q Q'} : Flat ν P m Q → Flat ν P m Q' → Q.Same Q'
  congr {P P' : Packs} {m Q Q'} :
    Flat ν P m Q → (∀ᶠ i in U, (P i).Same (P' i)) → Q.Same Q' → Flat ν P' m Q'

  price_iff {P : Packs} {m Q x r} :
    Flat ν P m Q →
      (Q.Price x r ↔ ∃ y c, m.Cut y x ∧ (∀ᶠ i in U, (P i).Price (y i) (c i)) ∧
        Tendsto c U (𝓝 r))
  price {P : Packs} {m Q y x c r} :
    Flat ν P m Q → m.Cut y x → (∀ᶠ i in U, (P i).Price (y i) (c i)) →
    Tendsto c U (𝓝 r) → Q.Price x r
  wit {P : Packs} {m Q y x} (h : Flat ν P m Q) :
    h.link.Recover y x → (∀ᶠ i in U, (P i).Wit (y i)) → Q.Wit x
  nl_wit_iff {P : Packs} {m Q x} :
    Flat ν P m Q → (∀ᶠ i in U, (P i).NL) →
      (Q.Wit x ↔ ∃ y, m.Cut y x ∧ (∀ᶠ i in U, (P i).Wit (y i)))
  graph {P P' : Packs} {m m' Q Q' f g} :
    Flat ν P m Q → Flat ν P' m' Q' → m.Arr m' f g →
    (∀ᶠ i in U, (P i).Graph (P' i) (f i)) → Q.Graph Q' g
  arr {P P' : Packs} {m m' Q Q' f g} (h : Flat ν P m Q) (h' : Flat ν P' m' Q') :
    h.link.Arr h'.link f g → (∀ᶠ i in U, (P i).Arr (P' i) (f i)) → Q.Arr Q' g

export Laws (zero one plus mul unique congr price_iff price wit nl_wit_iff graph arr)

end Flat

namespace Taut
export Flat.Laws (flat nl)
end Taut

export Flat (taut_flatten flat_flatten flatten_pass flatten_nl)

end Pack


namespace Rig

variable {G : QGroup} {Φ : CoreAction W G}

/-- A compatible maximal system for the flattened limit.
Ready passes whenever the packs flatten and the realizations
at each translation pass along the same link. -/
structure Flat (R : ∀ i, Rig F (K i) Φ) (M : Rig F N Φ) : Prop where
  ready {P : Packs} {m Q} {c : ∀ i, κ i → ℝ} {d : Ω → ℝ}
    {B : ∀ i, ZSeq G (κ i) → (X i).C.Ob} {C : ZSeq G Ω → D.C.Ob} :
    Pack.Flat ν P m Q → Q.NL →
      (∀ᶠ i in U, (R i).Ready (c i) (P i) (B i)) →
      (∀ᶠ i in U, ∀ᶠ j in S i, d (z i j) = c i j) →
      (∀ t, L.Pass (fun i => B i (t.comp (z i))) m (C t)) →
      M.Ready d Q C

def flatten (R : ∀ i, Rig F (K i) Φ) : Rig F N Φ :=
  Classical.epsilon (Flat ν R)

end Rig

variable (F K L N)

class FlatFamily : Prop where
  intro : Pack.Flat.Intro F K L N
  laws (ν : Limit.Flatten z (fun _ => V) K L N) : Pack.Flat.Laws F ν
  flat_flatten {G : QGroup} {Φ : CoreAction W G} (ν : Limit.Flatten z (fun _ => V) K L N)
    (R : ∀ i, Rig F (K i) Φ) : Rig.Flat ν R (Rig.flatten ν R)

attribute [instance] FlatFamily.intro FlatFamily.laws

namespace Rig
export FlatFamily (flat_flatten)
end Rig

class FlatTheory : Prop where
  family [UPTheory]
    {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
    {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)}
    [FreeUl U] [∀ i, FreeUl (S i)] {z : ∀ i, κ i → Ω}
    {W V : Coh} [W.Here] [V.Here] {X : ι → Coh} {D : Coh}
    [∀ i, (X i).Here] [D.Here]
    (F : W.Strong V)
    (K : ∀ i, Joint (S i) V (X i))
    (L : Limit U X D)
    (N : Joint (fubiniOn U S z) V D) :
    FlatFamily F K L N

attribute [instance] FlatTheory.family

end OAI.NumberTheory.BSD.RADCOM.Diag
