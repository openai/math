module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Rep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player

set_option synthInstance.maxSize 4096

namespace Reel

open Equiv
variable {P Ω A : Type}

/-- A permutation set chart, with label positions and inert leftover. -/
def Display (act : Perm P → Perm Ω) (width bits : ℕ) : Prop :=
  ∃ (A N : Type) (_ : Finite A) (_ : Finite N) (b : ℕ)
    (e : Ω ≃ (A → P) × N),
    Nat.card A = width ∧ Nat.card N = 2^b ∧ b ≤ bits ∧
    ∀ g x, e (act g x) = (g ∘ (e x).1,(e x).2)

variable {act : Perm P → Perm Ω} {width bits : ℕ}

theorem Display.array (I : Type) [Finite I] (h : Display act width bits) :
    Display (fun g => arrowCongr (Equiv.refl I) (act g))
      (Nat.card I * width) (bits * Nat.card I) := by
  obtain ⟨A,N,f,n,b,e,rfl,c,l,m⟩ := h
  let i := (arrowCongr (Equiv.refl I) e).trans
    ((arrowProdEquivProdArrow I (fun _ => A → P) (fun _ => N)).trans
      (prodCongr (curry I A P).symm (Equiv.refl _)))
  refine ⟨_,_,inferInstance,inferInstance,b * Nat.card I,i,
    Nat.card_prod .., by rw [Nat.card_fun,c,pow_mul], by gcongr, ?_⟩
  intro g x
  refine Prod.ext (funext (fun r => ?_)) (funext (fun j => ?_))
  · exact congrFun (congrArg Prod.fst (m g (x r.1))) r.2
  · have y := congrArg Prod.snd (m g (x j)); exact y

theorem Display.noise (I : Type) [Finite I] (h : Display act width bits)
    (n : ℕ) (s : Nat.card I = 2^n) :
    Display (fun g => prodCongr (act g) (Equiv.refl I)) width (bits+n) := by
  obtain ⟨A,N,f,h,b,e,rfl,c,l,m⟩ := h
  refine ⟨A, N × I, f,inferInstance,b+n,
    ((prodCongr e (Equiv.refl I)).trans (prodAssoc ..)),
    rfl,by rw [Nat.card_prod,s,c,pow_add], by gcongr,?_⟩
  intro g x; simp [m]

/-- Elementary action by permuting packets (applying same permutation
of packet values on each). -/
theorem display_echo {I U : Type} [Finite U] {n : ℕ}
    (e : Fin n × I ↪ U) : Display (Local.echo e) n (Nat.card U) := by
  classical
  let B := {b // b ∉ Set.range e}
  let k : (Fin n × I) ⊕ B ≃ U :=
    (sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (sumCompl (· ∈ Set.range e))
  let g := ((arrowCongr k.symm (Equiv.refl Bool)).trans
    (sumArrowEquivProdArrow ..)).trans
      (prodCongr (curry ..) (Equiv.refl _))
  refine ⟨_,_,inferInstance,inferInstance,Nat.card B,g,Nat.card_fin _,
    by simp [Nat.card_fun,Nat.card_eq_fintype_card],
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective, ?_⟩
  intro p x
  refine Prod.ext (funext (fun j => funext (fun i => ?_))) (funext (fun b => ?_))
  · exact Local.echo_at e p x j i
  · exact Local.echo_off e p x b.val (fun j i h => b.property ⟨(j,i),h.symm⟩)

/-- Sampling with leftover (project the first component; it intertwines). -/
theorem Display.roll [Finite P] [Nonempty P] (h : Display act width bits) (n : ℕ)
    (w : width ≤ n) (b : bits ≤ n) :
    ∃ (S : Type), Finite S ∧ Nonempty S ∧ ∃ (i : (Fin n → P × Bool) ≃ Ω × S),
      ∀ (g : Perm P) (x : Fin n → P × Bool), (i (fun j => (g (x j).1,(x j).2))).1 = act g (i x).1 := by
  obtain ⟨A,N,f,F,r,e,rfl,c,l,m⟩ := h
  let := Fintype.ofFinite A; let := Fintype.ofFinite N
  let B := Fin (n - Nat.card A)
  let C := Fin (2^(n-r))
  let a : Fin n ≃ A ⊕ B := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,← Nat.card_eq_fintype_card]
    omega)
  let d : (Fin n → Bool) ≃ N × C := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin, ← Nat.card_eq_fintype_card (α:=N),c,← pow_add,
      show r + (n-r) = n by omega]; simp)
  let k := (arrowCongr a (Equiv.refl P)).trans (sumArrowEquivProdArrow ..)
  let v := ((arrowProdEquivProdArrow (Fin n) (fun _ => P) (fun _ => Bool)).trans
      (prodCongr k d)).trans (prodProdProdComm ..)
  let : Nonempty C := Fin.pos_iff_nonempty.mp (by positivity)
  refine ⟨_,inferInstance,inferInstance,v.trans (prodCongr e.symm (Equiv.refl _)),?_⟩
  intro g x
  change e.symm (v _).1 = act g (e.symm (v x).1)
  apply e.injective
  rw [m,e.apply_symm_apply,e.apply_symm_apply]; rfl
