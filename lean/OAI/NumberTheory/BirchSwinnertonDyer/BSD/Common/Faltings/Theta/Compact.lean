module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Neighbor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Marking
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-!
# Finiteness of neighbors and maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Set Metric ComplexConjugate Filter

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {B C : Type} [AddCommGroup B] [AddCommGroup C]

namespace Shift

variable {X : Base E B C} {p : Nat.Primes}

variable (s : Shift X p)

private def char (l : X.Λ) : AddChar s.Z ℂ where
  toFun z := χ (l:E) (s.t z)
  map_zero_eq_one' := X.int _ l.property _ (by rw [X.mem,s.lift,map_zero])
  map_add_eq_mul' := by
    intro z w
    have h := X.int _ l.property (s.t (z+w) - (s.t z + s.t w)) (by
      rw [X.mem,map_sub,map_add,s.lift,s.lift,s.lift,map_add,sub_self])
    rw [χ_sub_right, (div_eq_one_iff_eq (χ_nonzero _ _)), χ_add_right] at h
    exact h

private lemma char_eq (l m : X.Λ) (h : s.char l = s.char m) :
    (l:E) - (m:E) ∈ s.D := by
  refine s.mem_of (X.Λ.sub_mem l.property m.property) (fun z => ?_)
  rw [χ_sub_left,div_eq_one_iff_eq (χ_nonzero _ _)]
  change s.char l z = s.char m z
  rw [h]

private lemma ordered_collision {N : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (f : Fin N × α → β) (h : Fintype.card β < N * Fintype.card α) :
    ∃ i j, f i = f j ∧ i ≠ j ∧ j.1.val ≤ i.1.val := by
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa)
  rcases le_total j.1.val i.1.val with h' | h'
  · exact ⟨i,j,he,hn,h'⟩
  · exact ⟨j,i,he.symm,Ne.symm hn,h'⟩

private lemma pack {ε : ℝ} (sep : separated s.D ε) (v : Finset E)
    (net : ∀ x : E, ∃ l : X.Λ, ∃ a : v, ‖x-l-(a:E)‖ < ε/2) (x : E) :
    ∃ k : ℕ, 0 < k ∧ k ≤ v.card ∧ ∃ d ∈ s.D, ‖k • x - d‖ < ε := by
  let r (i : Fin (v.card+1) × s.Z) := i.1.val • x - s.t i.2
  choose l a h using fun i => net (r i)
  obtain ⟨i,j,he,hn,hle⟩ := ordered_collision (fun i => (a i,s.char (l i))) (by
    rw [Fintype.card_prod,Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (AddChar.card_addChar_le _ _))
      ((Nat.mul_lt_mul_right Fintype.card_pos).mpr (Nat.lt_succ_self _)))
  let k := i.1.val - j.1.val
  let d := s.t i.2 - s.t j.2 + ((l i:E) - (l j:E))
  have hd : d ∈ s.D := s.D.add_mem (s.D.sub_mem (s.t_mem _) (s.t_mem _))
    (s.char_eq _ _ (congrArg Prod.snd he))
  have hx : ‖k • x - d‖ < ε := by
    have ea : a i = a j := congrArg Prod.fst he
    have e : k • x - d = (r i-l i-(a i:E)) - (r j-l j-(a j:E)) := by
      unfold r d
      rw [ea, sub_nsmul _ hle]
      abel
    rw [e]
    exact (norm_sub_le ..).trans_lt (by linarith only [h i,h j])
  refine ⟨k,?_,by unfold k; omega,d,hd,hx⟩
  by_contra! h'
  have e : k = 0 := Nat.eq_zero_of_le_zero h'
  rw [e,zero_smul,zero_sub,norm_neg] at hx
  have ed : d = 0 := by_contra fun ne => hx.not_ge (sep d hd ne)
  have exp := congrArg X.exp ed
  unfold d at exp
  rw [map_add,map_sub,map_sub,s.lift,s.lift,X.mem.mp (l i).property,
    X.mem.mp (l j).property,sub_self,add_zero,map_zero,sub_eq_zero] at exp
  exact hn (Prod.ext (Fin.ext (by unfold k at e; omega)) (s.inj exp))

end Shift

namespace Base

variable (X : Base E B C) [FiniteDimensional ℂ E]

private lemma packing {ε : ℝ} (hε : 0 < ε) :
    ∃ c, 0 < c ∧ ∀ (p : Nat.Primes) (s : Shift X p), separated s.D ε → cover s.D c := by
  obtain ⟨r,-,hc⟩ := X.cov
  obtain ⟨v,hv⟩ := finite_net (E := E) r (half_pos hε)
  have net (x : E) : ∃ l : X.Λ, ∃ a : v, ‖x-l-(a:E)‖ < ε/2 := by
    obtain ⟨l,hl,hx⟩ := hc x
    obtain ⟨a,ha,h⟩ := hv _ hx
    exact ⟨⟨l,hl⟩,⟨a,ha⟩,h⟩
  let N := v.card.factorial
  have hp : 0 < (N:ℝ) := by exact_mod_cast Nat.factorial_pos v.card
  refine ⟨N*ε,by positivity,fun p s sep x => ?_⟩
  let y := (N:ℝ)⁻¹ • x
  obtain ⟨k,hk,hk',d,hd,h⟩ := s.pack sep v net y
  obtain ⟨m,hm⟩ : k ∣ N := Nat.dvd_factorial hk hk'
  rw [mul_comm] at hm
  have mle : (m:ℝ) ≤ N := by
    exact_mod_cast show m ≤ N from hm.symm ▸ Nat.le_mul_of_pos_right m hk
  refine ⟨_, s.D.nsmul_mem hd m, ?_⟩
  have e : x = m • k • y := by
    rw [← mul_smul, ← hm, ← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hp.ne']
  rw [e, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul mle h.le (norm_nonneg _) hp.le

private lemma uniform :
    ∃ a b c ε, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < ε ∧
      ∀ (p : Nat.Primes) (s : Shift X p), X.regular p → s.Arith →
        Admissible a b c ε s.D s.g := by
  obtain ⟨ε,hε,sep⟩ := X.shortest
  obtain ⟨c,hc,cov⟩ := X.packing hε
  obtain ⟨K,hK,sup⟩ := sup_estimate E c
  obtain ⟨a,b,ha,hb,h⟩ := X.mass_bounds
  refine ⟨a, Real.sqrt (K*b), c, ε, ha, by positivity, hc, hε, ?_⟩
  intro p s hr ar
  have hs := sep p s ar hr
  have hd := cov p s hs
  refine ⟨⟨s.theta, fun M => ?_, fun x => ?_⟩, hd, hs,
    fun _ hx _ hy => s.integral hx hy, fun _ h => s.period h⟩
  · rw [s.mass hr]
    exact (h M).1
  · let M : Mean E := Classical.ofNonempty
    have u := sup M s.D s.g hd s.theta (fun _ h => s.period h) x
    rw [s.mass hr] at u
    exact Real.le_sqrt_of_sq_le (u.trans (mul_le_mul_of_nonneg_left (h M).2 hK.le))

private structure Index (X : Base E B C) (q : ℕ) where
  p : Nat.Primes
  s : Shift X p
  large : q < (p:ℕ)
  regular : X.regular p
  arith : s.Arith

private lemma match_eventually :
    ∀ᶠ p in cofinite, ∀ s : Shift X p, s.Arith →
      ∃ p' : Nat.Primes, (p':ℕ) < (p:ℕ) ∧ ∃ (s' : Shift X p') (S : E ≃ₗ[ℂ] E),
        ∀ x, S x ∈ s.D ↔ x ∈ s'.D := by
  obtain ⟨a,b,c,ε,ha,hb,hc,he,h⟩ := X.uniform
  obtain ⟨q,hq,f⟩ := finite_classes.{1} E ha hb hc he
  have had (i : Index X q) : Admissible a b c ε i.s.D i.s.g :=
    h i.p i.s i.regular i.arith
  obtain ⟨v,hv,hval⟩ := X.grid_values hq b
  obtain ⟨r,hr,rrep⟩ := f (Index X q) (fun i => i.s.D) (fun i => i.s.g) had
    ⟨v,hv,fun i => hval _ i.large _ i.arith (had i).bound⟩
  obtain ⟨N,hN⟩ := (hr.image (fun i => (i.p:ℕ))).bddAbove
  filter_upwards [eventually_large q, X.regular_eventually, eventually_large N] with p hp reg hp'
  intro s ar
  obtain ⟨j,hj,S,hS⟩ := rrep ⟨p,s,hp,reg,ar⟩
  exact ⟨j.p, (hN ⟨j,hj,rfl⟩).trans_lt hp', j.s,S,hS⟩

/-- Map with prescribed torsion image. -/
theorem neighbor :
    ∀ᶠ p in cofinite, ∀ s : Shift X p, s.Arith →
      ∃ f : E →ₗ[ℂ] E, (∀ x ∈ X.Λ, f x ∈ X.Λ) ∧
        (fun x => X.exp (f x)) '' {x | (p:ℕ) • X.exp x = 0} = range s.δ := by
  filter_upwards [X.match_eventually] with p h
  intro s ar
  obtain ⟨p',hlt,s',S,hS⟩ := h s ar
  let f : E →ₗ[ℂ] E := (p:ℕ) • (p':ℕ) • S.toLinearMap
  have app (x) : f x = (p:ℕ) • S ((p':ℕ) • x) := by rw [map_nsmul]; rfl
  have app' (x) : f x = S ((p':ℕ) • (p:ℕ) • x) := by rw [app, ← map_nsmul, smul_comm]
  have send (x) (hx : x ∈ X.Λ) : S ((p':ℕ) • x) ∈ s.D :=
    (hS _).mpr (s'.in_mem hx)
  refine ⟨f, fun x hx => ?_, Subset.antisymm ?_ ?_⟩
  · rw [app]
    exact s.out_mem (send x hx)
  · rintro _ ⟨x,hx,rfl⟩
    have hf : f x ∈ s.D := by
      rw [app']
      exact send _ (by rw [X.mem,map_nsmul]; exact hx)
    exact hf.1
  · rintro _ ⟨z,rfl⟩
    have co := p.property.coprime_iff_not_dvd.mpr
      (show ¬(p:ℕ) ∣ (p':ℕ) from fun h => hlt.not_ge (Nat.le_of_dvd p'.property.pos h))
    obtain ⟨a,b,e⟩ := (co.pow_right 2).isCoprime
    let d := b • s.t z
    have hd : X.exp (((p':ℕ)^2) • d) = s.δ z := by
      have h := congrArg (· • s.δ z) e
      rw [add_smul,mul_smul,mul_comm b,mul_smul,one_smul,
        Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,s.kill,smul_zero,zero_add] at h
      rw [map_nsmul,map_zsmul,s.lift,h]
    obtain ⟨y,hy⟩ := S.surjective d
    have hy' := (hS y).mp (by rw [hy]; exact s.D.zsmul_mem (s.t_mem z) b)
    let x := (p.val:ℝ)⁻¹ • (p':ℕ) • y
    have hx : (p:ℕ) • x = (p':ℕ) • y := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by exact_mod_cast p.property.ne_zero)]
    refine ⟨x, ?_, ?_⟩
    · change (p:ℕ) • X.exp x = 0
      rw [← map_nsmul,hx]
      exact s'.out_mem hy'
    · change X.exp (f x) = s.δ z
      rw [app',hx, ← mul_smul, ← sq,map_nsmul S,hy,hd]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Base
