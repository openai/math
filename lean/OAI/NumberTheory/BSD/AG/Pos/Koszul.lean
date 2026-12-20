module
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.VB.Twist
public import OAI.NumberTheory.BSD.AG.Marks.Square
import OAI.NumberTheory.BSD.AG.VB.Pi

/-!
# Pencil Koszul sequences and basic positivity

These are the sequences with maps a column (s,t) and a row (-t,s),
both defined by a pencil. We also transport them along isomorphisms
from the twist by the pencil's degree to another bundle.

Also see `Line.ses_square` (Marks.Square) for a version for lines with
unequal degrees.

We also give the basic formal API for positive bundles. In particular,
cokernel closure for the positive class means positivity extrapolates
along a pencil.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Line

variable {X : Space} {L : Line X}

theorem Section.act_bijective {s : Val X} (h : L.Section s)
    (V : VB X) {p : Point X} (hp : IsUnit (s p.x)) :
    Function.Bijective ((h.act V).fiber p) :=
  (MulAction.toPerm hp.unit : Equiv.Perm (V.Fiber p)).bijective

namespace Pencil

theorem ses (P : Pencil L) (V : VB X) :
    VB.SES ((P.hs.act V).prod (P.ht.act V))
      ((-P.ht.act _).coprod (P.hs.act _)) := by
  apply VB.ses_square
  · apply VB.Hom.ext_apply
    intro p v
    change -(P.t p.x • P.s p.x • v) + P.s p.x • P.t p.x • v = 0
    rw [smul_comm, neg_add_cancel]
  · intro p
    exact (P.gen p.x).imp (P.hs.act_bijective _) (P.ht.act_bijective _)
  · intro p
    rcases P.gen p.x with h|h
    · exact Or.inr (P.hs.act_bijective _ h)
    · exact Or.inl (neg_bijective.comp (P.ht.act_bijective _ h))
  · exact le_rfl

theorem ses_link (P : Pencil L) {V W Z : VB X}
    (a : V.twist L ≃ᵥ W) (b : W.twist L ≃ᵥ Z) :
    VB.SES ((a.hom.comp (P.hs.act V)).prod (a.hom.comp (P.ht.act V)))
      ((-b.hom.comp (P.ht.act W)).coprod (b.hom.comp (P.hs.act W))) := by
  apply (P.ses V).transfer (.refl _) (a.prod a) ((a.twist L).trans b)
  · rfl
  · apply VB.Hom.ext_apply
    intro p v
    let v₁ := (VB.prodFiber _ _ p v).1
    let v₂ := (VB.prodFiber _ _ p v).2
    let b' : W.Fiber p →ₗ[p.R] Z.Fiber p := b.hom.fiber p
    let a' := a.hom.fiber p
    change -b' (P.t p.x • a' v₁) + b' (P.s p.x • a' v₂) =
      b' (a' (-(P.t p.x • v₁) + P.s p.x • v₂))
    simp only [map_add, map_neg, map_smul]

end Pencil
end OAI.NumberTheory.BSD.AG.Line

namespace OAI.NumberTheory.BSD.AG
variable {X Y : Space}

namespace VB

def RetractClosed (P : VB X → Prop) : Prop :=
  ∀ ⦃A B : VB X⦄ (i : A ⟶ᵥ B) (r : B ⟶ᵥ A),
    r.comp i = A.id → P B → P A

def ExtensionClosed (P : VB X → Prop) : Prop :=
  ∀ ⦃A B C : VB X⦄ ⦃f : A ⟶ᵥ B⦄ ⦃g : B ⟶ᵥ C⦄,
    SES f g → P A → P C → P B

def CokernelClosed (P : VB X → Prop) : Prop :=
  ∀ ⦃A B C : VB X⦄ ⦃f : A ⟶ᵥ B⦄ ⦃g : B ⟶ᵥ C⦄,
    SES f g → P A → P B → P C

variable {A B : VB X} {P : VB X → Prop}

theorem RetractClosed.iso (h : RetractClosed P) (e : A ≃ᵥ B) (hA : P A) : P B :=
  h e.inv e.hom e.hom_inv hA

theorem RetractClosed.zero (h : RetractClosed P) (hne : ∃ B, P B) (hA : A.IsZero) : P A :=
  let ⟨_,hB⟩ := hne
  h 0 0 (by simp [isZero_iff.mp hA]) hB

theorem ExtensionClosed.prod (h : ExtensionClosed P) (hA : P A) (hB : P B) :
    P (A.prod B) :=
  h (ses_inl_snd A B) hA hB

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A nonempty object property closed under binary products and retracts
is also closed under finite products. -/
theorem pi_of_retract (hne : ∃ A, P A) (hretr : RetractClosed P)
    (hprod : ∀ {A B}, P A → P B → P (A.prod B)) {E : ι → VB X}
    (h : ∀ i, P (E i)) : P (pi E) := by
  let factors (f : pi E ⟶ᵥ pi E) :=
    ∃ (V : VB X) (_ : P V) (i : pi E ⟶ᵥ V) (r : V ⟶ᵥ pi E), r.comp i = f
  have fact : factors (pi E).id := by
    rw [← sum_single_comp_proj]
    apply Finset.sum_induction _ factors
    · rintro _ _ ⟨A,hA,i,r,rfl⟩ ⟨B,hB,j,s,rfl⟩
      exact ⟨A.prod B, hprod hA hB, i.prod j, r.coprod s, rfl⟩
    · obtain ⟨A,hA⟩ := hne
      exact ⟨A,hA,0,0,by simp⟩
    · exact fun i _ => ⟨_, h i, _, _, rfl⟩
  obtain ⟨_,hV,i,r,eq⟩ := fact
  exact hretr i r eq hV

namespace Positive

variable {I J : Type*} {L : I → Line X} {M : J → Line X}

theorem induction {V : VB X} (h : V.Positive L)
    (hr : RetractClosed P) (he : ExtensionClosed P) (hl : ∀ i, P (L i).vb) :
    P V := by
  induction h with
  | line i => exact hl i
  | extension ses _ _ ihA ihC => exact he ses ihA ihC
  | retract i r h _ ih => exact hr i r h ih

theorem nonempty (hne : Nonempty I) : ∃ A, Positive L A :=
  hne.elim fun i => ⟨_, .line i⟩

theorem retractClosed : RetractClosed (Positive L) :=
  fun _ _ => retract

theorem extensionClosed : ExtensionClosed (Positive L) :=
  fun _ _ _ _ _ => extension

theorem iso (h : A.Positive L) (e : A ≃ᵥ B) : B.Positive L :=
  retractClosed.iso e h

theorem zero (hne : Nonempty I) (h : A.IsZero) : A.Positive L :=
  retractClosed.zero (nonempty hne) h

theorem prod (h : A.Positive L) (k : B.Positive L) : (A.prod B).Positive L :=
  extensionClosed.prod h k

theorem pi (hne : Nonempty I) {E : ι → VB X}
    (h : ∀ i, (E i).Positive L) : (pi E).Positive L :=
  pi_of_retract (nonempty hne) retractClosed prod h

theorem of_line_iso {N : Line X} (i : I) (e : N.Iso (L i)) : N.vb.Positive L :=
  (line i).iso e.symm.vb

theorem of_exists_line_iso {N : Line X} (h : ∃ i, Nonempty (N.Iso (L i))) : N.vb.Positive L :=
  let ⟨i,⟨e⟩⟩ := h
  of_line_iso i e

theorem bind (h : A.Positive L) (create : ∀ i, (L i).vb.Positive M) : A.Positive M :=
  h.induction retractClosed extensionClosed create

theorem twist (h : A.Positive L) (S : Line X) (create : ∀ i, (L i + S).vb.Positive M) :
    (A.twist S).Positive M := by
  induction h with
  | line i => rw [line_twist]; exact create i
  | extension ses _ _ ihA ihC => exact extension (ses.twist S) ihA ihC
  | retract i r h _ ih =>
    exact retract (i.twist S) (r.twist S)
      (congrArg (fun f => f.twist S) h) ih

theorem pull {N : J → Line Y} (h : A.Positive L) (f : AG.Hom Y X)
    (create : ∀ i, ((L i).pull f).vb.Positive N) : (A.pull f).Positive N := by
  induction h with
  | line i => exact create i
  | extension ses _ _ ihA ihC => exact extension (ses.pull f) ihA ihC
  | retract i r h _ ih =>
    exact retract (i.pull f) (r.pull f)
      (congrArg (fun g => g.pull f) h) ih

variable {L₁ L₂ : Line X}

theorem add_right (h : L₁.vb.Positive L) (S : Line X)
    (create : ∀ i, (L i + S).vb.Positive M) : (L₁ + S).vb.Positive M :=
  (h.twist S create).iso (isoLineTwist L₁ S)

theorem add_left (h : L₂.vb.Positive L) (S : Line X)
    (create : ∀ i, (S + L i).vb.Positive M) : (S + L₂).vb.Positive M := by
  rw [add_comm]
  exact h.add_right S fun i => by rw [add_comm]; exact create i

theorem add {K : Type*} {N : K → Line X} (h : L₁.vb.Positive L) (k : L₂.vb.Positive M)
    (create : ∀ i j, (L i + M j).vb.Positive N) : (L₁ + L₂).vb.Positive N :=
  h.add_right _ fun i => k.add_left _ (create i)

end Positive

/-- A pencil defines an arithmetic progression for any extension- and
cokernel-closed predicate. If the first two terms satisfy the predicate,
all forward terms do. -/
theorem CokernelClosed.progression (hc : CokernelClosed P) (he : ExtensionClosed P)
    {L : Line X} (pen : L.Pencil) (h : P A) (h' : P (A.twist L))
    (n : ℕ) : P (A.twist (n • L)) := by
  suffices P (A.twist (n • L)) ∧ P ((A.twist (n • L)).twist L) from this.1
  induction n with
  | zero => rw [zero_smul, twist_zero]; exact ⟨h, h'⟩
  | succ n ih =>
    rw [succ_nsmul, ← twist_twist]
    exact ⟨ih.2, hc (pen.ses _) ih.1 (he.prod ih.2 ih.2)⟩

end VB

namespace Line.Setup

variable {P I : Type} {S : Setup X P} {L : I → Line X} {V : VB X}

theorem Stable.positive_twist (h : S.Stable L) (hV : V.Positive L) (p : P) :
    (V.twist (S.d p)).Positive L :=
  hV.twist _ fun i => .of_exists_line_iso (h.add i p)

namespace IsSite

variable {A B : Line X}

theorem cokernelClosed (h : S.IsSite L) : VB.CokernelClosed (VB.Positive L) :=
  fun _ _ _ _ _ => h.coker

theorem progression (h : S.IsSite L) (pen : B.Pencil)
    (h₀ : V.Positive L) (h₁ : (V.twist B).Positive L) (n : ℕ) :
    (V.twist (n • B)).Positive L :=
  h.cokernelClosed.progression VB.Positive.extensionClosed pen h₀ h₁ n

theorem progression_add (h : S.IsSite L) (pen : B.Pencil)
    (h₀ : A.vb.Positive L) (h₁ : (A + B).vb.Positive L) (n : ℕ) :
    (A + n • B).vb.Positive L := by
  rw [← VB.line_twist] at h₁ ⊢
  exact h.progression pen h₀ h₁ n

end IsSite
end Line.Setup
end OAI.NumberTheory.BSD.AG
