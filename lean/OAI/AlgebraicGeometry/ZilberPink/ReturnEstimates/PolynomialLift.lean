module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.GraphDisk
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Testing
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnPoints

/-!
# Paying for the polynomial lifts
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Period MvPolynomial

abbrev LiftIndex [M : World] (i : Ix) (A : InternalSystem) : Ix :=
  i.sum ☆(A.X.n)

theorem std_deck :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {A : InternalSystem}, LimitedSize A →
      StdArity (LiftIndex i A) := by
  eventually M =>
  intro i hi A size
  apply (hi.add (‡LimitedSize.rank size)).of_le
  transfer
  exact Fintype.card_sum.le

theorem MPay.inl :
    ∀ᵂ M, ∀ {l} {i : Ix} {p : MP i}, MPay l p → ∀ k : Ix,
      MPay l (☆(MvPolynomial.rename Sum.inl p) : MP (i.sum k)) := by
  eventually M =>
  rintro l i p ⟨_,_,hd,hh,size⟩ k
  refine ⟨_,_,hd,hh,?_⟩
  transfer [size]; exact size.rename Sum.inl_injective

theorem hoist_pay :
    ∀ᵂ M, ∀ {l}, Strong l → ∀ {i : Ix}, StdArity i →
      ∀ {A : InternalSystem}, LimitedSize A → ∀ (π : ★ (A.i → i.α)), ☆(Function.Injective π) →
        ∀ (v : Cargo.Family i i), (∀ a, MPay l (Cargo.get v a)) →
          ∀ b : (LiftIndex i A).E, MPay l (☆(hoist A.X π v b) : MP (LiftIndex i A)) := by
  eventually M =>
  intro l gl i hi A size π inj v vv b
  have hd := ‡std_deck hi size
  have left a := ‡MPay.inl (vv a) ☆(A.X.n)
  obtain (⟨a,e⟩ | ⟨n,e⟩) :
      (∃ a : i.E, ☆(b = Sum.inl a)) ∨ ∃ n : Ix.E ☆(A.X.n), ☆(b = Sum.inr n) := by
    transfer; cases b <;> [exact .inl ⟨_,rfl⟩; exact .inr ⟨_,rfl⟩]
  · convert left a using 1
    transfer [e]; rw [e,hoist]
  · have hk : StdArity ☆(A.X.n) := by
      apply (‡LimitedSize.rank size).of_le; transfer; exact le_rfl
    have hj : StdArity ☆(A.i) := by
      apply (‡LimitedSize.index size).of_le; transfer; exact le_rfl
    let f : Cargo.Family ☆(A.X.n) (LiftIndex i A) :=
      ☆(fun c => (∑ a, rename Sum.inl (v (π a)) *
        rename (Sum.inl ∘ π) (A.X.ω a n c)) * X (Sum.inr c))
    have eq : (☆(hoist A.X π v b) : MP (LiftIndex i A)) =
        (Cargo.sum f ☆Finset.univ).neg := by
      transfer +zeta [e]; rw [e,hoist]
    rw [eq]
    refine ‡MPay.neg ((‡Cargo.both gl hk hd f (fun c => ?_) _).1)
    let g : Cargo.Family ☆(A.i) (LiftIndex i A) :=
      ☆(fun a => rename Sum.inl (v (π a)) *
        rename (Sum.inl ∘ π) (A.X.ω a n c))
    have pay (a) : MPay l (Cargo.get g a) := by
      have form : MPay l
          (☆(rename (Sum.inl ∘ π) (A.X.ω a n c)) : MP (LiftIndex i A)) := by
        obtain ⟨m,hm,sz⟩ := size
        apply ‡MPay.of_size hd gl hm
        transfer [sz,inj]; exact (sz.form ..).rename sz.zero (Sum.inl_injective.comp inj)
      obtain ⟨pa,pe⟩ : ∃ pa : i.E, ☆(π a = pa) := by transfer; exact ⟨_,rfl⟩
      convert ‡MPay.mul gl hd (left pa) form using 1
      transfer +zeta [pe]; rw [← pe]
    obtain ⟨vrc,ve⟩ : ∃ a : (LiftIndex i A).E, ☆(a = Sum.inr c) := by transfer; exact ⟨_,rfl⟩
    convert ‡MPay.mul gl hd ((‡Cargo.both gl hj hd g pay ☆Finset.univ).1)
      (‡MPay.var gl vrc) using 1
    transfer +zeta [ve]; rw [ve]

theorem graphLift_pay :
    ∀ᵂ M, ∀ {l}, Strong l → ∀ {i : Ix}, StdArity i →
      ∀ {A : InternalSystem}, LimitedSize A →
        ∀ {π : ★ (A.i → i.α)} {j : ★ A.X.patch} {v : ★ (A.X.n → ℂ)},
          ☆(Function.Injective π) →
        ∀ {r : Chart i}, RootPay l r →
        ∀ {x : Space i} {d : ★ ℝ} {g : ★ ((r.σ → ℂ) → i.α → ℂ)}
          {o : Flow (LiftIndex i A) ☆(r.σ)},
          ☆(o = r.graphLift A.X π j v x d g) →
            MPay l o.factor ∧ ∀ a b, MPay l (o.vector a b) := by
  eventually M =>
  intro l gl i hi A size π j v inj r pay x d g o oe
  obtain ⟨pf,w⟩ := ‡RootPay.winds gl hi pay
  constructor
  · convert ‡MPay.inl pf ☆(A.X.n) using 1
    transfer [oe]; rw [oe]; rfl
  · intro a b
    let f : Cargo.Family i i := ☆(r.wind a)
    have cost c : MPay l (Cargo.get f c) := by
      convert w a c using 1
      transfer +zeta; rfl
    convert ‡hoist_pay gl hi size π inj f cost b using 1
    transfer +zeta [oe]; rw [oe]; rfl

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
