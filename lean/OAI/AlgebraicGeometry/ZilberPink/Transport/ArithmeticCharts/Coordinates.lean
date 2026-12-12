module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.FieldData
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index

/-!
The scalar data from the grove, including coordinates available
on the routes, have externally finite range in K. The rational-cost
argument overlaps FlagGeneration.Meter.External re standard rationals; here we
bound by an actually finite leafBudget.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

open Nonstandard OAI.NumberTheory.Transcendence.Groups

theorem standard_terms :
    ∀ᵂ M, ∀ {d : ★ ℕ}, Standard d → Standard ☆(terms d) := by
  eventually M =>
  intro d h
  rw [show ☆(terms d) = (d+1)^(d+1) by transfer; rfl]
  exact ‡standard_pow (h.add standard_one) (h.add standard_one)

theorem standard_reach :
    ∀ᵂ M, ∀ {d : ★ ℕ}, Standard d →
      Standard ☆(reach d) ∧ Standard ☆(limitHoles d) := by
  eventually M =>
  intro d h
  rw [show ☆(limitHoles d) = 2^☆(reach d) by transfer; rfl]
  refine (fun a => ⟨a, ‡standard_pow (standard_ofNat 2) a⟩) ?_
  rw [show ☆(reach d) = 4+d+(d+1)+1 + ☆(terms d) + 1 + d + 4 by transfer; rfl]
  have f := standard_ofNat (M := M) 4
  have b := (((f.add h).add (h.add standard_one)).add standard_one).add (‡standard_terms h)
  exact ((b.add standard_one).add h).add f

private theorem pin_index {O E Φ d} (s : ArityBounds O E Φ d) :
    ∃ (i : FI) (f : i → ℂ), (∀ x, O.Pin x → ∃ y, x = f y) ∧
      Fintype.card i ≤ 1 + d*(d+d+(d+1)+terms d) := by
  classical

  let I (j : O.J) :=
    (((O.t j).ι ⊕ (O.t j).ι) ⊕ Option (O.t j).ι) ⊕ ↥(O.B j).poly.support
  let g (j : O.J) : I j → ℂ :=
    Sum.elim (Sum.elim (Sum.elim (O.a j).b (O.a j).slope) (cpAt O j))
      (fun e => ((O.B j).poly.coeff e : (O.t j).E))
  refine ⟨FI.of (Unit ⊕ Σ j, I j), Sum.elim (fun _ => 0) (fun p => g p.1 p.2), ?_, ?_⟩
  · rintro x ⟨j, ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨e,rfl⟩|⟨i,rfl⟩)⟩
    · exact ⟨.inr ⟨j,.inl (.inl (.inl i))⟩,rfl⟩
    · exact ⟨.inr ⟨j,.inl (.inl (.inr i))⟩,rfl⟩
    · by_cases h : (O.B j).poly.coeff e = 0
      · rw [h]; exact ⟨.inl (),rfl⟩
      · exact ⟨.inr ⟨j,.inr ⟨e,MvPolynomial.mem_support_iff.mpr h⟩⟩,rfl⟩
    · exact ⟨.inr ⟨j,.inl (.inr i)⟩,rfl⟩

  · change Fintype.card (Unit ⊕ Σ j, I j) ≤ _
    rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_unit]
    apply Nat.add_le_add_left
    refine (Finset.sum_le_card_nsmul _ _ (d+d+(d+1)+terms d) ?_).trans ?_
    · intro j _
      unfold I
      simp only [Fintype.card_sum,Fintype.card_option,Fintype.card_coe]
      have h := s.arity j
      exact Nat.add_le_add (by omega) (count_terms (by simpa) (s.degree j))
    · rw [smul_eq_mul,Finset.card_univ]
      exact Nat.mul_le_mul_right _ s.factors

private theorem finite_pins :
    ∀ᵂ M, ∀ {O : ★ VariationTuple} {E : ★(IntermediateField ℚ ℂ)} {Φ : ★(Set Move)}
        {d : ★ ℕ}, Standard d → ☆(ArityBounds O E Φ d) →
      {x : ★ ℂ | ☆(O.Pin x)}.Finite := by
  eventually M =>
  intro O E Φ d h s
  obtain ⟨i,f,a,b⟩ :
      ∃ (i : Ix) (f : ★(i → ℂ)),
        (∀ x : ★ ℂ, ☆(O.Pin x) → ∃ y : i.E, x = ☆(f y)) ∧
          i.card ≤ 1 + d*(d+d+(d+1)+☆(terms d)) := by transfer [s]; exact pin_index s
  have := ‡indexWorld
  have g := (((h.add h).add (h.add standard_one)).add (‡standard_terms h))
  have := (Ix.finite_iff i).mpr ((standard_one.add (h.mul g)).of_le b)
  refine (Set.finite_range (fun y : i.E => ☆(f y))).subset ?_
  intro x hx
  obtain ⟨y,rfl⟩ := a x hx
  exact ⟨y,rfl⟩

private theorem finite_gauss :
    ∀ᵂ M, ∀ {S : Scale}, S.Good → ∀ {d : ★ ℕ}, Standard d →
      {x : ★ ℂ | ☆(x ∈ gauss d)}.Finite ∧
      ∀ x : ★ ℂ, ☆(x ∈ gauss d) → x ∈ S.K := by
  eventually M =>
  intro S g d h
  let A : Set (★ ℂ) :=
    Set.image2 (· / ·)
      (Set.image2 (fun m n : ★ ℕ => (m : ★ ℂ) - n) (Set.Iic d) (Set.Iic d))
      ((fun k : ★ ℕ => (k : ★ ℂ)) '' Set.Iic d)
  have small {a : ★ ℚ} (ha : ☆(a.num.natAbs + a.den ≤ d)) : ☆((a : ℂ)) ∈ A := by
    refine ⟨_, ⟨☆(a.num.toNat),?_,☆((-a.num).toNat),?_,rfl⟩, _,⟨☆(a.den),?_,rfl⟩, ?_⟩
    · rw [Set.mem_Iic]; transfer [ha]; omega
    · rw [Set.mem_Iic]; transfer [ha]; omega
    · rw [Set.mem_Iic]; transfer [ha]; omega
    · transfer
      rw [Rat.cast_def]
      congr 1
      exact_mod_cast (show (a.num.toNat : ℤ) - (-a.num).toNat = a.num by omega)
  let B := Set.image2 (fun x y : ★ ℂ => x + y*cI) A A

  have sub (x : ★ ℂ) (hx : ☆(x ∈ gauss d)) : x ∈ B := by
    obtain ⟨a,b,c,e,f⟩ :
        ∃ a b : ★ ℚ,
          ☆(a.num.natAbs + a.den ≤ d) ∧ ☆(b.num.natAbs + b.den ≤ d) ∧
            x = ☆((a : ℂ)) + ☆((b : ℂ))*cI := by
      transfer [hx]
      obtain ⟨a,b,v,r⟩ := hx
      exact ⟨a,b,by omega,by omega,v⟩
    exact ⟨_,small c,_,small e,f.symm⟩
  constructor
  · have q := h.finite_Iic
    have fa : A.Finite := (q.image2 _ q).image2 _ (q.image _)
    exact (show B.Finite from fa.image2 _ fa).subset (fun _ => sub _)
  · have nn {m} (hm : m ∈ Set.Iic d) : (m : ★ ℂ) ∈ S.K := by
      obtain ⟨n,rfl⟩ := h.of_le hm
      rw [show (((n : ★ ℕ) : ★ ℂ)) = (n : ★ ℂ) by transfer; rfl]
      exact natCast_mem S.K _
    have ka : ∀ x ∈ A, x ∈ S.K := by
      rintro _ ⟨_,⟨_,hm,_,hn,rfl⟩,_,⟨_,hk,rfl⟩,rfl⟩
      exact S.K.div_mem (S.K.sub_mem (nn hm) (nn hn)) (nn hk)
    intro x hx
    obtain ⟨_,ha,_,hb,rfl⟩ := sub x hx
    exact S.K.add_mem (ka _ ha) (S.K.mul_mem (ka _ hb) g.i)

abbrev movesAt [M : World] [Arith M] (S : Scale) : ★(Set Move) :=
  ☆(moves ⬡(S.L))

theorem move_taken :
    ∀ᵂ M, ∀ {S : Scale} {φ : ★ Move}, ☆(φ ∈ ⬡(movesAt S)) →
      ∃ p : S.Pick, ☆((⬡(p.aut)).toRingHom = φ) := by
  eventually M =>
  intro S φ h
  obtain ⟨i,p,e⟩ :
      ∃ (i : S.Packet) (p : S.PacketPick i), ☆(p.aut.toRingHom = φ) := by transfer [h]; exact h
  refine ⟨⟨i,p⟩, ?_⟩
  transfer [e]
  exact e

theorem stock :
    ∀ᵂ M, ∀ {S : Scale}, S.Good →
      ∀ {n : ★ FI} {O : ★ VariationTuple} {V : ★(TensorPresentation O n.α)} {d : ★ ℕ},
        S.ParameterField O → Standard d → ☆(V.CenteredVariation d) →
          ☆(ArityBounds O ⬡(S.D) ⬡(movesAt S) d) ∧
          {x : ★ ℂ | ☆(x ∈ inventory O d)}.Finite ∧
          ∀ x : ★ ℂ, ☆(x ∈ inventory O d) → x ∈ S.K := by
  eventually M =>
  intro S g n O V d h dfin v
  obtain ⟨a,b⟩ := ‡finite_gauss g dfin
  have split (x : ★ ℂ) (hx : ☆(x ∈ inventory O d)) :
      ((x = 0 ∨ x = 1 ∨ x = -1 ∨ x = 20 ∨ x = 21) ∨ ☆(O.Pin x)) ∨
        ☆(x ∈ gauss d) := by transfer [hx]; exact hx
  have km (x : ★ ℂ) (hx : ☆(x ∈ inventory O d)) : x ∈ S.K := by
    rcases split x hx with ((rfl|rfl|rfl|rfl|rfl)|u)|u
    · exact S.K.zero_mem
    · exact S.K.one_mem
    · exact S.K.neg_mem S.K.one_mem
    · exact ofNat_mem _ _
    · exact ofNat_mem _ _
    · exact h.pin x u
    · exact b x u

  have home : ☆(∀ x ∈ inventory O d, x ∈ ⬡(S.D)) := by
    have i (x : ★ ℂ) (hx : ☆(x ∈ inventory O d)) := g.mem (km x hx)
    transfer [i]
    exact i
  have fixed (φ : ★ Move) (m : ☆(φ ∈ ⬡(movesAt S))) :
      ☆(O.Still φ ∧ φ Complex.I = Complex.I) := by
    obtain ⟨p,e⟩ := ‡move_taken m
    have i := h.still p
    have j := g.fix p
    transfer [e,i,j]
    rw [←e]
    exact ⟨i,j⟩
  have s : ☆(ArityBounds O ⬡(S.D) ⬡(movesAt S) d) := by
    have z := h.above
    transfer [v,home,fixed,z]
    refine ⟨v.factors,fun j => ?_,fun j => ?_,v.center,z,?_,?_,home _⟩
    · have q := v.geometry j
      rw [VariationBase.cost,Nat.card_eq_fintype_card] at q
      omega
    · have q := v.geometry j
      rw [VariationBase.cost] at q
      exact ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans q
    · rintro φ (rfl|m)
      · exact fun _ _ => rfl
      exact (fixed φ m).1
    · rintro φ (rfl|m)
      · rfl
      exact (fixed φ m).2
  refine ⟨s,?_,km⟩
  have e : ({0,1,-1,20,21} : Set (★ ℂ)).Finite := by simp
  exact ((e.union (‡finite_pins dfin s)).union a).subset (fun x => split x)

theorem stitch_domestic :
    ∀ᵂ M, ∀ {K : Subfield (★ ℂ)} {P : ★(Set ℂ)},
      {x : ★ ℂ | ☆(x ∈ P)}.Finite → (∀ x : ★ ℂ, ☆(x ∈ P) → x ∈ K) →
      ∀ {n : ★ ℕ}, Standard n →
        {x : ★ ℂ | ☆(ExpressionDepth P n x)}.Finite ∧
        ∀ x : ★ ℂ, ☆(ExpressionDepth P n x) → x ∈ K := by
  eventually M =>
  intro K P a b n h
  refine Standard.induction ?_ ?_ h
  · have e (x : ★ ℂ) : ☆(ExpressionDepth P ⬡((0 : ★ ℕ)) x) → ☆(x ∈ P) := by transfer; exact id
    exact ⟨a.subset (fun x => e x),fun x g => b x (e x g)⟩
  · intro n _ ih
    have e (x : ★ ℂ) : ☆(ExpressionDepth P ⬡(n+1) x) →
        ∃ y z w : ★ ℂ, ☆(ExpressionDepth P n y) ∧ ☆(ExpressionDepth P n z) ∧ ☆(ExpressionDepth P n w) ∧ x = y*z+w := by
      transfer; exact id
    constructor
    · apply ((ih.1.image2 (· * ·) ih.1).image2 (· + ·) ih.1).subset
      intro x g
      obtain ⟨_,_,_,u,v,t,rfl⟩ := e x g
      exact ⟨_,⟨_,u,_,v,rfl⟩,_,t,rfl⟩
    · intro x g
      obtain ⟨_,_,_,u,v,t,rfl⟩ := e x g
      exact K.add_mem (K.mul_mem (ih.2 _ u) (ih.2 _ v)) (ih.2 _ t)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
