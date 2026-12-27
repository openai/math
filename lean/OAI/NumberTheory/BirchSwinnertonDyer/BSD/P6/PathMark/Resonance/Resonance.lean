module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Filtration
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.CategoryTheory.Category.Basic

/-!
# A two-variable recurrence criterion

In `Driven.stop`, the family vanishes on both coordinate axes and is linear on
the diagonal modulo B. The recurrence and the hypotheses on invariant scalars
force the diagonal coefficient to lie in B.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Resonance

open Finset Polynomial fwdDiff

abbrev Steps := ℕ × ℕ

variable {M : Type*} [AddCommGroup M] (v : Steps → M)

def left : Steps := (1,0)
def right : Steps := (0,1)

theorem diff_commute (a b : Steps) :
    Function.Commute (Δ_[a] : (Steps → M) → _) (Δ_[b]) := by
  intro f; funext p; simp only [fwdDiff, add_right_comm p b a]; abel

def jet (i j : ℕ) := Δ_[right]^[j] (Δ_[left]^[i] v) (0,0)

theorem diagonal (n : ℕ) :
    v (n,n) = ∑ i ∈ range (n+1), n.choose i •
      ∑ j ∈ range (n+1), n.choose j • jet v i j := by
  rw [show (n,n) = (0,0)+n • right+n • left by simp [left,right]]
  rw [shift_eq_sum_fwdDiff_iter left v]
  apply sum_congr rfl; intro i _; rw [shift_eq_sum_fwdDiff_iter right (Δ_[left]^[i] v)]
  rfl


def bin (i : ℕ) : ℚ[X] := descPochhammer ℚ i * C ((i.factorial : ℚ)⁻¹)

theorem eval_bin (i n : ℕ) : (bin i).eval (n : ℚ) = n.choose i := by
  simp [bin,Nat.cast_choose_eq_descPochhammer_div,div_eq_mul_inv]

theorem coeff_bin (i : ℕ) (hi : i ≠ 0) : (bin i).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simpa [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)] using eval_bin i 0

theorem polarize [Module ℚ M] (W : Submodule ℚ M) (z : M)
    (vl : ∀ a, v (a,0) = 0) (vr : ∀ b, v (0,b) = 0)
    (vd : ∀ n, v (n,n) - n • z ∈ W)
    (k : ℕ) (high : ∀ i j, k ≤ i+j → jet v i j ∈ W) : z ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W z).mp
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  let P (m) := ∑ i ∈ range m, ∑ j ∈ range m, bin i * bin j * C (φ (jet v i j))
  have vanish i j (h : k ≤ i+j) : φ (jet v i j) = 0 := hφ _ (high i j h)
  have stable m (hm : k ≤ m) : P k = P m := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [ih]; symm; unfold P
      have z1 j : φ (jet v m j) = 0 := vanish _ _ (by omega)
      have z2 i : φ (jet v i m) = 0 := vanish _ _ (by omega)
      simp [sum_range_succ, z1,z2]
  have e : P k = X * C (φ z) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun n : ℕ => (↑(k+n) : ℚ)) :=
      fun _ _ h => add_left_cancel (Nat.cast_injective h)
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨t,rfl⟩
    let n := k+t
    change eval (n:ℚ) (P k) = eval (n:ℚ) (X * C (φ z))
    rw [eval_mul, eval_C, eval_X]
    rw [stable (n+1) (by unfold n; omega)]
    have h := hφ _ (vd n)
    rw [diagonal v, map_sub, sub_eq_zero] at h
    simpa [P,eval_finsetSum,eval_bin,nsmul_eq_mul,Finset.mul_sum,mul_assoc] using h
  have : (P k).coeff 1 = 0 := by
    simp only [P, finsetSum_coeff]
    apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _
    rw [coeff_mul_C]
    by_cases hi : i = 0
    · subst i
      simp [jet, fwdDiff_iter_eq_sum_shift, right, vr]
    by_cases hj : j = 0
    · subst j
      simp [jet, fwdDiff_iter_eq_sum_shift, left, vl]
    suffices (bin i * bin j).coeff 1 = 0 by rw [this,zero_mul]
    rw [coeff_mul]
    apply sum_eq_zero; rintro ⟨a,b⟩ hab
    simp at hab
    rcases show a = 0 ∨ b = 0 by omega with rfl|rfl <;> simp [coeff_bin _ hi,coeff_bin _ hj]
  rw [e, coeff_mul_C] at this
  simpa using this

variable {R : Type*} [CommRing R] [Module R M]

/-- A common recurrence on the two axes. -/
def Recurs (k : ℕ) (c : ℕ → R) : Prop :=
  ∀ a, a = left ∨ a = right →
    Δ_[a]^[k] v = ∑ i ∈ range k, c i • Δ_[a]^[i] v

variable {v} {k : ℕ} {c : ℕ → R}

theorem Recurs.jet_left (h : Recurs v k c) (i j) :
    jet v (i+k) j = ∑ a ∈ range k, c a • jet v (i+a) j := by
  rw [jet, Function.iterate_add_apply, h left (.inl rfl)]
  simp [jet, Function.iterate_add_apply]

theorem jet' (v : Steps → M) (i j) :
    jet v i j = Δ_[left]^[i] (Δ_[right]^[j] v) (0,0) := by
  rw [jet, (diff_commute right left).iterate_iterate]

theorem Recurs.jet_right (h : Recurs v k c) (i j) :
    jet v i (j+k) = ∑ a ∈ range k, c a • jet v i (j+a) := by
  rw [jet', Function.iterate_add_apply, h right (.inr rfl)]
  simp [jet', Function.iterate_add_apply]

theorem Recurs.jet_mem (h : Recurs v k c) (U : Submodule R M)
    (hU : ∀ i < k, ∀ j < k, jet v i j ∈ U) (i j) : jet v i j ∈ U := by
  induction hq : i+j using Nat.strong_induction_on generalizing i j with
  | h q ih =>
    by_cases hi : i < k
    · by_cases hj : j < k
      · exact hU i hi j hj
      obtain ⟨t,rfl⟩ : ∃ t, j = t+k := ⟨j-k,by omega⟩
      rw [h.jet_right]
      exact U.sum_mem fun a ha => U.smul_mem _
        (ih _ (by have := mem_range.mp ha; omega) i (t+a) rfl)
    obtain ⟨t,rfl⟩ : ∃ t, i = t+k := ⟨i-k,by omega⟩
    rw [h.jet_left]
    exact U.sum_mem fun a ha => U.smul_mem _
      (ih _ (by have := mem_range.mp ha; omega) (t+a) j rfl)

theorem Recurs.jet_deep (h : Recurs v k c) (I : Ideal R)
    (hc : ∀ i < k, c i ∈ I) (U : Submodule R M)
    (hU : ∀ i < k, ∀ j < k, jet v i j ∈ U) (n i j)
    (hij : 2*k + k*n ≤ i+j) : jet v i j ∈ I^n • U := by
  induction n generalizing i j with
  | zero => rw [pow_zero,one_smul]; exact h.jet_mem U hU i j
  | succ n ih =>
    rw [pow_succ',mul_smul]
    rw [Nat.mul_succ] at hij
    rcases show k ≤ i ∨ k ≤ j by omega with hi|hj
    · obtain ⟨t,rfl⟩ : ∃ t, i = t+k := ⟨i-k,by omega⟩
      rw [h.jet_left]
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem_smul
        (hc a (mem_range.mp ha)) (ih _ _ (by omega))
    obtain ⟨t,rfl⟩ : ∃ t, j = t+k := ⟨j-k,by omega⟩
    rw [h.jet_right]
    exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem_smul
      (hc a (mem_range.mp ha)) (ih _ _ (by omega))

theorem meet_deep [IsNoetherianRing R] (I : Ideal R) (U Z : Submodule R M) (hU : U.FG) :
    ∃ n : ℕ, (I^n • U) ⊓ Z ≤ I • Z := by
  have := Module.Finite.iff_fg.mpr hU
  obtain ⟨n,hn⟩ := I.exists_pow_inf_eq_pow_smul (Z.comap U.subtype)
  refine ⟨n+1,?_⟩
  have e : I^(n+1) • U = (I^(n+1) • (⊤ : Submodule R U)).map U.subtype := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
  rw [e]
  rintro _ ⟨⟨x,hx,rfl⟩,hz⟩
  have g := hn (n+1) (by omega)
  rw [show n+1-n=1 by omega, pow_one] at g
  refine (show (I^(n+1) • ⊤ ⊓ Z.comap U.subtype) ≤ (I • Z).comap U.subtype from ?_)
    (show x ∈ _ from ⟨hx,hz⟩)
  rw [g, Submodule.smul_le]
  rintro r hr y ⟨-,hy⟩
  rw [Submodule.mem_comap, map_smul]
  exact Submodule.smul_mem_smul hr hy

theorem Recurs.stop [IsNoetherianRing R] [Algebra ℚ R] [Module ℚ M]
    [IsScalarTower ℚ R M]
    (h : Recurs v k c) (I : Ideal R) (hc : ∀ i < k, c i ∈ I)
    (Z : Submodule R M) (B : Submodule ℚ M)
    (bz : B ≤ Z.restrictScalars ℚ)
    (kill : ∀ r ∈ I, ∀ x ∈ Z, r • x ∈ B)
    (z : M) (hz : z ∈ Z)
    (vl : ∀ a, v (a,0) = 0) (vr : ∀ b, v (0,b) = 0)
    (vd : ∀ n, v (n,n) - n • z ∈ B) : z ∈ B := by
  let U := Submodule.span R (Set.range fun p : Fin k × Fin k => jet v p.1 p.2)
  have hU : ∀ i < k, ∀ j < k, jet v i j ∈ U :=
    fun i hi j hj => Submodule.subset_span ⟨(⟨i,hi⟩,⟨j,hj⟩), rfl⟩
  obtain ⟨n,hn⟩ := meet_deep I U Z (Submodule.fg_span (Set.finite_range _))
  have hm := polarize v (B ⊔ (I^n • U).restrictScalars ℚ) z vl vr
    (fun _ => Submodule.mem_sup_left (vd _)) _
    (fun i j hij => Submodule.mem_sup_right (h.jet_deep I hc U hU n i j hij))
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hm
  have hyz : y ∈ Z := by simpa using Z.sub_mem hz (bz hx)
  exact B.add_mem hx (Submodule.smul_induction_on (hn ⟨hy,hyz⟩) kill (fun _ _ => B.add_mem))

section
variable [Algebra ℚ R] [Module ℚ M]

theorem Recurs.local_stop
    (h : Recurs v k c) (I : Ideal R) (S : Subalgebra ℚ R)
    (hc : ∀ i < k, c i ∈ I) (good : ∀ i < k, c i ∈ S)
    (Z B : Submodule ℚ M) (bz : B ≤ Z)
    (stable : ∀ r ∈ S, ∀ x ∈ Z, r • x ∈ Z)
    (kill : ∀ r ∈ S, r ∈ I → ∀ x ∈ Z, r • x ∈ B)
    (z : M) (hz : z ∈ Z)
    (vl : ∀ a, v (a,0) = 0) (vr : ∀ b, v (0,b) = 0)
    (vd : ∀ n, v (n,n) - n • z ∈ B) : z ∈ B := by
  let T := Algebra.adjoin ℚ (Set.range fun i : Fin k => c i)
  have sub : T ≤ S := Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact good _ i.isLt)
  let N : Submodule T M := { Z with
    smul_mem' := fun r _ => stable _ (sub r.property) _
  }
  let f (i) : T := if h : i < k then
      ⟨c i, Algebra.subset_adjoin ⟨⟨i,h⟩,rfl⟩⟩
    else 0
  have hf : Recurs v k f := by
    intro a ha; rw [h a ha]
    exact sum_congr rfl fun i hi => by unfold f; rw [_root_.dite_eq_left (mem_range.mp hi)]; rfl
  have : Algebra.FiniteType ℚ T := .adjoin_of_finite (Set.finite_range _)
  have := Algebra.FiniteType.isNoetherianRing ℚ T
  refine hf.stop (I.comap T.val) ?_ N B bz
    (fun r => kill _ (sub r.property)) z hz vl vr vd
  intro i hi; unfold f; rw [_root_.dite_eq_left hi]; exact hc i hi

end

/-! ### Recurrence polynomials -/

def diffo (R : Type*) [CommRing R] [Module R M] (a : Steps) :
    Module.End R (Steps → M) where
  toFun := Δ_[a]
  map_add' := fwdDiff_add a
  map_smul' := fwdDiff_const_smul a

def beat (a : Steps) : R[X] →ₐ[R] Module.End R (Steps → M) :=
  aeval (diffo R a)

theorem beat_monic {P : R[X]} (hp : P.Monic) (a) (h : beat a P v = 0) :
    Δ_[a]^[P.natDegree] v =
    ∑ i ∈ range P.natDegree, (-P.coeff i) • Δ_[a]^[i] v := by
  rw [hp.as_sum] at h
  simpa [beat, LinearMap.sum_apply, Module.End.pow_apply, diffo, add_eq_zero_iff_eq_neg] using h

variable [Algebra ℚ R]

def Fade (ε : R →ₐ[ℚ] ℚ) (P : R[X]) : Prop :=
  P.Monic ∧ ∃ n : ℕ, P.map ε.toRingHom = X^n

variable {ε : R →ₐ[ℚ] ℚ} {P Q : R[X]}

theorem Fade.one : Fade ε 1 :=
  ⟨monic_one, 0, by simp⟩

theorem Fade.factor (r) (hr : ε r = 0) : Fade ε (X - C r) :=
  ⟨monic_X_sub_C r, 1, by simp [hr]⟩

theorem Fade.mul (h : Fade ε P) (g : Fade ε Q) : Fade ε (P*Q) := by
  obtain ⟨h,i,r⟩ := h; obtain ⟨g,j,s⟩ := g
  exact ⟨h.mul g, i+j, by rw [Polynomial.map_mul,r,s,pow_add]⟩

theorem Fade.pow (h : Fade ε P) (n : ℕ) : Fade ε (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Fade.map (h : Fade ε P) (f : R →ₐ[ℚ] R) (hf : ∀ x, ε (f x) = ε x) :
    Fade ε (P.map f.toRingHom) := by
  obtain ⟨h,i,r⟩ := h
  have : ε.toRingHom.comp f.toRingHom = ε.toRingHom := RingHom.ext hf
  exact ⟨h.map _, i, by rw [Polynomial.map_map, this, r]⟩

theorem Fade.low (h : Fade ε P) (i) (hi : i < P.natDegree) : ε (P.coeff i) = 0 := by
  obtain ⟨h,n,r⟩ := h
  have : i < n := by rwa [← h.natDegree_map ε.toRingHom, r, natDegree_X_pow] at hi
  change ε.toRingHom _ = _
  rw [← coeff_map, r, coeff_X_pow, _root_.ite_eq_right this.ne]

def Beats (P : R[X]) (v : Steps → M) : Prop :=
  ∀ a, a = left ∨ a = right → beat a P v = 0

omit [Algebra ℚ R] in
theorem beat_dvd {a} (h : beat a P v = 0) (d : P ∣ Q) : beat a Q v = 0 := by
  obtain ⟨q,rfl⟩ := d
  rw [mul_comm, map_mul, Module.End.mul_apply, h, map_zero]

def Driven (ε : R →ₐ[ℚ] ℚ) (v : Steps → M) : Prop :=
  ∃ P, Fade ε P ∧ Beats P v

theorem Driven.zero : Driven ε (0 : Steps → M) :=
  ⟨1, .one, fun _ _ => map_zero _⟩

theorem Driven.add {w : Steps → M} (h : Driven ε v) (g : Driven ε w) : Driven ε (v+w) := by
  obtain ⟨p,h,hb⟩ := h; obtain ⟨q,g,gb⟩ := g
  refine ⟨_, h.mul g, fun a ha => ?_⟩
  rw [map_add, beat_dvd (hb a ha) (dvd_mul_right p q),
    beat_dvd (gb a ha) (dvd_mul_left q p), add_zero]

theorem Driven.pair (h : Fade ε P) (g : Fade ε Q)
    (hv : beat left P v = 0) (gv : beat right Q v = 0) : Driven ε v := by
  refine ⟨_, h.mul g, ?_⟩
  rintro a (rfl | rfl)
  · exact beat_dvd hv (dvd_mul_right ..)
  · exact beat_dvd gv (dvd_mul_left ..)

variable {G : Type*}

/-- A finite set of symmetries. -/
structure Deck (G : Type*) (ε : R →ₐ[ℚ] ℚ) where
  turn : G → R →ₐ[ℚ] R
  aug (g x) : ε (turn g x) = ε x
  id : ∃ g, ∀ x, turn g x = x
  perm (g) : ∃ σ : Equiv.Perm G, ∀ h x, turn g (turn h x) = turn (σ h) x

namespace Deck

variable (D : Deck G ε)

def inv : Subalgebra ℚ R where
  carrier := { x | ∀ g, D.turn g x = x }
  add_mem' := fun hx hy g => by rw [map_add,hx g,hy g]
  mul_mem' := fun hx hy g => by rw [map_mul,hx g,hy g]
  algebraMap_mem' := fun _ g => (D.turn g).commutes _

variable [Fintype G]

theorem spread (h : Fade ε P) :
    ∃ Q, Fade ε Q ∧ P ∣ Q ∧ ∀ i, Q.coeff i ∈ D.inv := by
  let f := fun g => P.map (D.turn g).toRingHom
  let q := ∏ g, f g
  refine ⟨q, ?_, ?_, ?_⟩
  · exact prod_induction _ _ (fun _ _ => Fade.mul) Fade.one (fun g _ => h.map _ (D.aug g))
  · obtain ⟨g,hg⟩ := D.id
    have eq : f g = P := by
      ext i; unfold f; rw [coeff_map]; exact hg _
    exact eq ▸ dvd_prod_of_mem f (mem_univ g)
  · intro i g
    have e : q.map (D.turn g).toRingHom = q := by
      obtain ⟨σ,hσ⟩ := D.perm g
      unfold q; rw [Polynomial.map_prod]
      refine Fintype.prod_equiv σ _ _ fun k => ?_
      ext; unfold f; simp only [coeff_map]
      exact hσ k _
    change (D.turn g).toRingHom (q.coeff i) = _
    rw [← coeff_map,e]

end Deck

/-- Cancel a linear diagonal in homology. -/
theorem Driven.stop [Module ℚ M] [Fintype G]
    (h : Driven ε v) (D : Deck G ε)
    (Z B : Submodule ℚ M) (bz : B ≤ Z)
    (stable : ∀ r ∈ D.inv, ∀ x ∈ Z, r • x ∈ Z)
    (kill : ∀ r ∈ D.inv, ε r = 0 → ∀ x ∈ Z, r • x ∈ B)
    (z : M) (hz : z ∈ Z)
    (vl : ∀ a, v (a,0) = 0) (vr : ∀ b, v (0,b) = 0)
    (vd : ∀ n, v (n,n) - n • z ∈ B) : z ∈ B := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,d,g⟩ := D.spread hp
  have r : Recurs v q.natDegree (fun i => -q.coeff i) :=
    fun a ha => beat_monic hq.1 a (beat_dvd (h a ha) d)
  exact r.local_stop (RingHom.ker ε) D.inv
    (fun i hi => (RingHom.ker ε).neg_mem (hq.low i hi))
    (fun i _ => D.inv.neg_mem (g i))
    Z B bz stable kill z hz vl vr vd

end BSD.P6.PathMark.Resonance

end
end OAI.NumberTheory.BirchSwinnertonDyer
