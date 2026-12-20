module
public import OAI.NumberTheory.BSD.Cat.Ultra.Compose
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear

/-!
# Linearity and composition of transports
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

variable {K : Type*} [Semiring K]

section

variable {C D : Stage} {F : AddFun C D} {S : C.Scalars K} {T : D.Scalars K}

theorem AddFun.Linear.transport (h : F.Linear S T) :
    F.transport.Linear (fun _ => S) T :=
  ⟨fun l r => h.rel_scalar l.desingle r⟩

theorem AddFun.linear_iff_transport :
    F.Linear S T ↔ F.transport.Linear (fun _ => S) T :=
  ⟨AddFun.Linear.transport, fun h X r => h.map_scalar (X := fun _ => X) trivial r⟩

end

namespace Transport

section

variable {ι : Type*} {κ : Type*} {τ : ι → Type*} {C : κ → Stage} {D : ι → Stage} {E : Stage}
variable {P : Transport D E} {ρ : ∀ i, τ i → κ}
  {Q : ∀ i, Transport (fun j => C (ρ i j)) (D i)}
  {R : Transport C E}
variable {S : ∀ k, (C k).Scalars K} {T : ∀ i, (D i).Scalars K} {U : E.Scalars K}

theorem Composes.Complete.linear {A : P.Composes ρ Q R} (hc : A.Complete)
    (h : P.Linear T U) (g : ∀ i, (Q i).Linear (fun j => S (ρ i j)) (T i)) :
    R.Linear S U where
  rel_scalar r a := by
    obtain ⟨_, l, b, rfl⟩ := hc r
    exact A.relHom (fun i => (g i).rel_scalar (l i) a) (h.rel_scalar b a)

theorem BindDomain.linear (B : P.BindDomain ρ Q)
    (h : P.Linear T U) (g : ∀ i, (Q i).Linear (fun j => S (ρ i j)) (T i)) :
    B.bind.Linear S U :=
  B.complete.linear h g

theorem Linear.bind (h : P.Linear T U) (g : ∀ i, (Q i).Linear (fun j => S (ρ i j)) (T i)) :
    (P.bind ρ Q).Linear S U :=
  (P.bindDomain ρ Q).linear h g

theorem Linear.pre (h : P.Linear T U)
    {ρ : ι → κ} {L : ∀ i, AddFun (C (ρ i)) (D i)}
    (g : ∀ i, (L i).Linear (S (ρ i)) (T i)) :
    (P.pre ρ L).Linear S U :=
  (P.preDomain ρ L).linear h fun i => (g i).transport

theorem Linear.post (h : P.Linear T U)
    {H : Stage} {V : H.Scalars K} {F : AddFun E H} (g : F.Linear U V) :
    (P.post F).Linear T V :=
  (P.postDomain F).linear g.transport fun _ => h

variable [∀ k, (C k).Tensor] [∀ i, (D i).Tensor] [E.Tensor]
variable [P.Monoidal] [∀ i, (Q i).Monoidal] [R.Monoidal]

/-- Test linearity of a composition on units only, as long as
scalars on the ends are the tensor-compatible ones. Thus
the composite may have additional inputs in its domain. -/
theorem Composes.linear (A : P.Composes ρ Q R)
    {S : ∀ k, (C k).KLin K} {U : E.KLin K} (h : P.Linear T U.toScalars)
    (g : ∀ i, (Q i).Linear (fun j => (S (ρ i j)).toScalars) (T i)) :
    R.Linear (fun k => (S k).toScalars) U.toScalars := by
  apply R.linear_of_unit S
  intro a
  apply R.unitLink.rel_scalar_of_iso
    (l := A.link (fun i => (Q i).unitLink) P.unitLink) _ (fun _ => .refl _)
  exact A.relHom (fun i => (g i).rel_scalar (Q i).unitLink a) (h.rel_scalar P.unitLink a)

omit [R.Monoidal] in
theorem Composes.outer_linear (A : P.Composes ρ Q R)
    {T : ∀ i, (D i).KLin K} {U : E.KLin K} (h : R.Linear S U.toScalars)
    (g : ∀ i, (Q i).Linear (fun j => S (ρ i j)) (T i).toScalars) :
    P.Linear (fun i => (T i).toScalars) U.toScalars := by
  apply P.linear_of_unit T
  intro a
  exact (A.relHom_iff
    (f := fun k => (S k).map (C k).unit a)
    (fun i => (g i).rel_scalar (Q i).unitLink a)).mp (h.rel_scalar _ a)

end

end Transport
end OAI.NumberTheory.ShaFiniteness.Stage
