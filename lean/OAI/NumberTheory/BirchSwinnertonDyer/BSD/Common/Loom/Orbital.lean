module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Transfer

/-! Filtration proof of the needed polynomial-module lemma. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Common.Loom

variable {R A B C : Type*} [CommRing R]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]
  {t : Module.End R A} {u : Module.End R B}
  {ι : Type*}

/-- R[t]-finitely generated, via the universal closure property. -/
def Orbital (t : Module.End R A) : Prop :=
  ∃ S : Submodule R A, S.FG ∧ ∀ P : Submodule R A,
    S ≤ P → (∀ x ∈ P, t x ∈ P) → ∀ x, x ∈ P

namespace Orbital

lemma family [Finite ι] (ht : Orbital t) (f : ι → A →ₗ[R] B)
    (hf : ∀ i x, f i (t x) = u (f i x))
    (h : ∀ P : Submodule R B, (∀ i x, f i x ∈ P) → ∀ y, y ∈ P) :
    Orbital u := by
  obtain ⟨S,hS,e⟩ := ht
  refine ⟨⨆ i, S.map (f i), Submodule.fg_iSup _ (fun i => hS.map _), fun P le hu =>
    h P fun i x => e (P.comap (f i)) (Submodule.map_le_iff_le_comap.mp (iSup_le_iff.mp le i))
      (fun x hx => by rw [Submodule.mem_comap, hf]; exact hu _ hx) x⟩

lemma quotient (ht : Orbital t) (f : A →ₗ[R] B)
    (hf : ∀ x, f (t x) = u (f x)) (hs : Function.Surjective f) :
    Orbital u :=
  ht.family (fun _ : Unit => f) (fun _ => hf)
    (fun _ h y => by obtain ⟨x,rfl⟩ := hs y; exact h () x)

end Orbital

variable (t)

/-- an exhaustive filtration with finite terms. -/
structure Ladder where
  S : Submodule R A
  F : ℕ → Submodule R A
  fg : S.FG
  zero : F 0 = ⊥
  succ n : F (n+1) = F n ⊔ S.map (t^n)
  exhaustive x : ∃ n, x ∈ F n

variable {t}

lemma Orbital.ladder (h : Orbital t) : Nonempty (Ladder t) := by
  obtain ⟨S,hS,e⟩ := h
  let F (n : ℕ) := (Finset.range n).sup fun i => S.map (t^i)
  have m : Monotone F := fun _ _ le => Finset.sup_mono (Finset.range_mono le)
  refine ⟨⟨S,F,hS,by simp [F],fun n => by simp [F,Finset.range_add_one,sup_comm],?_⟩⟩
  have L : S ≤ F 1 := by simp [Module.End.one_eq_id,F]
  have step (n : ℕ) : (F n).map t ≤ F (n+1) := by
    rw [Submodule.map_le_iff_le_comap]
    refine Finset.sup_le fun i hi => Submodule.map_le_iff_le_comap.mp ?_
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ']
    exact Finset.le_sup (f := fun i => S.map (t^i)) (b := i+1) (by simpa using hi)
  intro x
  rw [← Submodule.mem_iSup_of_directed F m.directed_le]
  refine e _ (L.trans (le_iSup _ _)) (fun y hy => ?_) x
  obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed F m.directed_le).mp hy
  exact (le_iSup F _) (step n ⟨y,hn,rfl⟩)

namespace Ladder

variable (L : Ladder t)

lemma mono : Monotone L.F := monotone_nat_of_le_succ fun n => by
  rw [L.succ]
  exact le_sup_left

lemma finite (n : ℕ) : (L.F n).FG := by
  induction n with
  | zero => rw [L.zero]; exact Submodule.fg_bot
  | succ n ih => rw [L.succ]; exact ih.sup (L.fg.map _)

lemma head {s : A} (hs : s ∈ L.S) (n : ℕ) : (t^n) s ∈ L.F (n+1) :=
  L.succ n ▸ Submodule.mem_sup_right ⟨_,hs,rfl⟩

lemma split {n : ℕ} {x : A} (h : x ∈ L.F (n+1)) :
    ∃ y ∈ L.F n, ∃ s ∈ L.S, y + (t^n) s = x := by
  rw [L.succ] at h
  obtain ⟨y,hy,_,⟨s,hs,rfl⟩,e⟩ := Submodule.mem_sup.mp h
  exact ⟨y,hy,s,hs,e⟩

lemma step {n : ℕ} {x : A} (h : x ∈ L.F n) : t x ∈ L.F (n+1) := by
  induction n generalizing x with
  | zero => rw [L.zero, Submodule.mem_bot] at h; simp [h]
  | succ n ih =>
    obtain ⟨y,hy,s,hs,rfl⟩ := L.split h
    rw [map_add, ← Module.End.mul_apply, ← pow_succ']
    exact Submodule.add_mem _ (L.mono (Nat.le_succ _) (ih hy)) (L.head hs _)

variable [IsNoetherianRing R]

/-- Stabilization of leading coefficients for the relation module modulo W. -/
lemma stable (W : Submodule R A) (hW : ∀ x ∈ W, t x ∈ W) :
    ∃ d : ℕ, ∀ n ≥ d, ∀ s ∈ L.S,
      (t^(n+1)) s ∈ L.F (n+1) ⊔ W → (t^n) s ∈ L.F n ⊔ W := by
  let B (n : ℕ) : Submodule R L.S := (L.F n ⊔ W).comap ((t^n).comp L.S.subtype)
  have bm : Monotone B := by
    refine monotone_nat_of_le_succ fun n s hs => ?_
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (show (t^n) (s:A) ∈ L.F n ⊔ W from hs)
    change (t^(n+1)) (s:A) ∈ L.F (n+1) ⊔ W
    exact Submodule.mem_sup.mpr ⟨_,L.step hx,_,hW y hy,
      by rw [← map_add, e, pow_succ', Module.End.mul_apply]⟩
  have := Module.Finite.iff_fg.mpr L.fg
  obtain ⟨d,hd : ∀ m, d ≤ m → B d = B m⟩ :=
    monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨B,bm⟩
  refine ⟨d,fun n hn s hs e => ?_⟩

  change (⟨s,hs⟩ : L.S) ∈ B n
  rw [← hd n hn, hd (n+1) (by omega)]
  exact e

lemma saturation :
    ∃ d, ∀ n ≥ d, ∀ x, t x ∈ L.F (n+1) → x ∈ L.F n := by
  obtain ⟨d,hd⟩ := L.stable ⊥ (by simp)
  simp only [sup_bot_eq] at hd
  refine ⟨d,fun n hn x h => ?_⟩
  obtain ⟨m,hm⟩ := L.exhaustive x
  induction m with
  | zero => exact L.mono (Nat.zero_le n) hm
  | succ m ih =>
    by_cases e : n ≤ m
    · apply ih
      obtain ⟨y,hy,s,hs,rfl⟩ := L.split hm
      refine Submodule.add_mem _ hy (hd m (hn.trans e) s hs ?_)
      rw [map_add, ← Module.End.mul_apply, ← pow_succ'] at h
      exact (Submodule.add_mem_iff_right _ (L.step hy)).mp
        (L.mono (Nat.succ_le_succ e) h)
    · exact L.mono (by omega) hm

end Ladder

variable [IsNoetherianRing R]

lemma Orbital.sub (ht : Orbital t) (W : Submodule R A) (hW : ∀ x ∈ W, t x ∈ W) :
    Orbital (t.restrict (fun x hx => hW x hx)) := by
  obtain ⟨L⟩ := ht.ladder
  obtain ⟨d,hd⟩ := L.stable W hW
  refine ⟨(L.F (d+1)).comap W.subtype, ?_, ?_⟩

  · have := Module.Finite.iff_fg.mpr (L.finite (d+1))
    rw [← Module.Finite.iff_fg]
    exact Module.Finite.of_injective
      (W.subtype.restrict (q := L.F (d+1)) (fun _ h => h))
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun a : L.F (d+1) => a.val) e)))
  intro P le cl x
  obtain ⟨m,hm⟩ := L.exhaustive x.val
  have gm : x.val ∈ L.F (m+1) := L.mono (Nat.le_succ m) hm
  clear hm
  induction m generalizing x with
  | zero => exact le (L.mono (by omega) gm)
  | succ n ih =>
    by_cases dn : d ≤ n
    · obtain ⟨y,hy,s,hs,e⟩ := L.split gm
      obtain ⟨a,ha,b,hb,e'⟩ := Submodule.mem_sup.mp (hd n dn s hs
        (Submodule.mem_sup.mpr ⟨-y,neg_mem hy,_,x.2,by rw [← e]; simp⟩))
      have bp : (⟨b,hb⟩ : W) ∈ P := ih _ (by
        change b ∈ _
        rw [← neg_add_cancel_left a b, e']
        exact add_mem (neg_mem (L.mono (Nat.le_succ _) ha)) (L.head hs _))
      let z : W := ⟨t b,hW b hb⟩
      rw [← sub_add_cancel x z]
      refine add_mem (ih _ ?_) (cl _ bp)
      change x.val - t b ∈ _
      rw [← e, pow_succ', Module.End.mul_apply, ← e', map_add,
        ← add_assoc, add_sub_cancel_right]
      exact add_mem hy (L.step ha)
    · exact le (L.mono (by omega) gm)

section
omit [IsNoetherianRing R]
open Polynomial

lemma orbital_polynomial : Orbital (LinearMap.mulLeft R (X : R[X])) := by
  refine ⟨Submodule.span R {1}, Submodule.fg_span_singleton _, fun P le cl p => ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    refine P.smul_mem _ ?_
    induction n with
    | zero => rw [pow_zero]; exact le (Submodule.subset_span (Set.mem_singleton _))
    | succ n ih => rw [pow_succ']; exact cl _ ih

/-- Finite algebra over R[t]. -/
lemma orbital_algebra {D : Type*} [CommRing D] [Algebra R D]
    (φ : R[X] →ₐ[R] D) (h : φ.toRingHom.Finite) :
    Orbital (LinearMap.mulLeft R (φ X)) := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite R[X] D := h
  obtain ⟨n,v,e⟩ := Module.Finite.exists_fin (R := R[X]) (M := D)
  refine orbital_polynomial.family
    (fun i => (LinearMap.mulRight R (v i)).comp φ.toLinearMap) ?_ ?_
  · intro i p
    change φ (X * p) * v i = φ X * _
    rw [map_mul,mul_assoc]; rfl
  · intro P hp y
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R[X]).mp (e.symm ▸ Submodule.mem_top (x := y))
    exact Submodule.sum_mem _ fun i _ => hp i _

end

section
omit [IsNoetherianRing R]

lemma compact_eventually (S : Submodule R A) (hs : S.FG)
    (P : ℕ → Submodule R A) (h : ∀ x ∈ S, ∀ᶠ n in atTop, x ∈ P n) :
    ∀ᶠ n in atTop, S ≤ P n := by
  obtain ⟨s,rfl⟩ := hs
  filter_upwards [eventually_all.mpr (fun i : s => h i.1 (Submodule.subset_span i.2))]
    with n hn
  exact Submodule.span_le.mpr (fun x hx => hn ⟨x,hx⟩)

/-- From pointwise exhaustion to a uniform bound. -/
lemma compact_exists (S : Submodule R A) (hs : S.FG)
    (P : ℕ → Submodule R A) (m : Monotone P)
    (h : ∀ x ∈ S, ∃ n, x ∈ P n) : ∃ n, S ≤ P n :=
  (compact_eventually S hs P (fun x hx => by
    obtain ⟨n,e⟩ := h x hx
    exact eventually_atTop.mpr ⟨n,fun _ hn => m hn e⟩)).exists

end

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
