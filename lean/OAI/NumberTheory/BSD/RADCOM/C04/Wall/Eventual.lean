module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Regular
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Mark

/-!
# Eventual wall laws

Laws required **pointwise** eventually in a filter: for each fixed datum
such as a step or section. For transfer to the rank ultraproduct see
`OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ultra`.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Filter

variable {J : Type} {T : Tower} {ι : Type*} {C : ι → Sheet}

section

variable (F : Filter ι) (W : ∀ i, WallRep (C i) J)
  (D : WallDom) (P : HMat ℕ → Prop) (m : ∀ i, MarkMap T (C i))

namespace WallRep

structure ELaws : Prop where
  on {A} {p : Wall J} : D.Valid A → D.Step p → ∀ᶠ i in F,
    (W i).d p A :ₒ (W i).X A ⟶ (W i).X (A + p.wt)
  zero {A} {p : Wall J} : D.Valid A → D.Step p → p.t = 0 → ∀ᶠ i in F,
    (W i).d p A = ((W i).X A).id
  add {A} {p q : Wall J} : D.Valid A → D.Step p → D.Step q → p.Same q → ∀ᶠ i in F,
    (W i).d (p + q) A = (W i).d q (A + p.wt) ⊚ (W i).d p A
  comm {A} {p q : Wall J} : D.Valid A → D.Step p → D.Step q → ∀ᶠ i in F,
    (W i).d q (A + p.wt) ⊚ (W i).d p A = (W i).d p (A + q.wt) ⊚ (W i).d q A

def ECover : Prop :=
  ∀ ⦃A⦄ ⦃p q : Wall J⦄, D.Valid A → D.Step p → D.Step q → p.Alt q →
    ∀ᶠ i in F, ((W i).X A).full ≠ ⊥ →
      ((W i).d q (A + p.wt)).im ⊔ ((W i).d p (A + q.wt)).im =
        ((W i).X (A + p.wt + q.wt)).full

def ELex : Prop :=
  ∀ ⦃A⦄ ⦃p q : Wall J⦄, D.Valid A → D.Step p → D.Step q → p.Alt q →
    ∀ᶠ i in F, IsPullback ((W i).d p A) ((W i).d q A)
      ((W i).d q (A + p.wt)) ((W i).d p (A + q.wt))

/-- Without multiplicativity. -/
structure EMarkAdd : Prop where
  on {A H s} : D.Valid A → P H → s ∈ T.H H → ∀ᶠ i in F,
    m i H A s :ₒ (W i).X A ⟶ (W i).X (A + H)
  one {A} : D.Valid A → ∀ᶠ i in F,
    m i 0 A 1 = ((W i).X A).id
  add {A H s t} : D.Valid A → P H → s ∈ T.H H → t ∈ T.H H → ∀ᶠ i in F,
    m i H A (s + t) = m i H A s + m i H A t
  comm {A H s} {p : Wall J} : D.Valid A → P H → s ∈ T.H H → D.Step p → ∀ᶠ i in F,
    m i H (A + p.wt) s ⊚ (W i).d p A = (W i).d p (A + H) ⊚ m i H A s

structure EMarkLaws : Prop extends EMarkAdd F W D P m where
  mul {A H K s t} : D.Valid A → P H → P K → s ∈ T.H H → t ∈ T.H K → ∀ᶠ i in F,
    m i (H + K) A (t * s) = m i K (A + H) t ⊚ m i H A s

def EMarkLinear [∀ i, (C i).Linear KB] : Prop :=
  ∀ ⦃A⦄, D.Valid A → ∀ a : KB, ∀ᶠ i in F,
    m i 0 A (algebraMap KB T.A a) = ((W i).X A).sca a

def EMarkCover : Prop :=
  ∀ ⦃A H s t⦄, D.Valid A → P H → H.Step → T.Pencil H s t →
    ∀ᶠ i in F, ((W i).X A).full ≠ ⊥ →
      (m i H (A + H) t).im ⊔ (m i H (A + H) s).im = ((W i).X (A + H + H)).full

end WallRep

def MarkMap.ELex : Prop :=
  ∀ ⦃A H s t⦄, D.Valid A → P H → H.Step → T.Pencil H s t →
    ∀ᶠ i in F, IsPullback (m i H A s) (m i H A t) (m i H (A + H) t) (m i H (A + H) s)

end

variable {F : Filter ι} {W : ∀ i, WallRep (C i) J}
  {D : WallDom} {P : HMat ℕ → Prop} {m : ∀ i, MarkMap T (C i)}

namespace WallRep

theorem ELaws.of_eventually (h : ∀ᶠ i in F, Laws (W i) D) :
    ELaws F W D where
  on a p := h.mono fun _ g => g.on a p
  zero a p z := h.mono fun _ g => g.zero a p z
  add a p q s := h.mono fun _ g => g.add a p q s
  comm a p q := h.mono fun _ g => g.comm a p q

theorem ECover.of_eventually (h : ∀ᶠ i in F, Cover (W i) D) :
    ECover F W D :=
  fun _ _ _ a p q s => h.mono fun _ g => g a p q s

theorem ELex.of_eventually (h : ∀ᶠ i in F, Lex (W i) D) :
    ELex F W D :=
  fun _ _ _ a p q s => h.mono fun _ g => g a p q s

theorem EMarkLaws.of_eventually (h : ∀ᶠ i in F, MarkLaws (W i) D P (m i)) :
    EMarkLaws F W D P m where
  on a b s := h.mono fun _ g => g.on a b s
  one a := h.mono fun _ g => g.one a
  add a b s t := h.mono fun _ g => g.add a b s t
  comm a b s p := h.mono fun _ g => g.comm a b s p
  mul a b c s t := h.mono fun _ g => g.mul a b c s t

theorem EMarkLinear.of_eventually [∀ i, (C i).Linear KB]
    (h : ∀ᶠ i in F, MarkLinear (W i) D (m i)) :
    EMarkLinear F W D m :=
  fun _ a x => h.mono fun _ g => g a x

theorem EMarkCover.of_eventually (h : ∀ᶠ i in F, MarkCover (W i) D P (m i)) :
    EMarkCover F W D P m :=
  fun _ _ _ _ a b l t => h.mono fun _ g => g a b l t

end WallRep

theorem MarkMap.ELex.of_eventually (h : ∀ᶠ i in F, (m i).Lex D P) :
    MarkMap.ELex F D P m :=
  fun _ _ _ _ a b l t => h.mono fun _ g => g a b l t

end OAI.NumberTheory.BSD.RADCOM
