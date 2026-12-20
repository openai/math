module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Codes

/-!
# Truncated free corners

A head (generators modulo the maximal ideal) provides box coordinates via synthesis by
monomials. We compute dimensions of staircase quotients and test membership in staircase
ideals via annihilating monomials.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function Module

variable {k : Type} [Field k]

section
variable {I : Type} [Fintype I] {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    {V : Type} [AddCommGroup V] [Module k V] (f : ∀ i, M i →ₗ[k] V)

def assemble : (∀ i, M i) →ₗ[k] V := ∑ i, f i ∘ₗ LinearMap.proj i

theorem assemble_apply (v) : assemble f v = ∑ i, f i (v i) := by simp [assemble]

theorem assemble_single [DecidableEq I] (i v) : assemble f (Pi.single i v) = f i v :=
  LinearMap.lsum_piSingle k _ k f i v

end

namespace Corner

variable {A : Corner k} {m B r : ℕ}

theorem Laws.vanish (H : A.Laws m B) {i j} (h : m ≤ i ∨ B ≤ j) : A.mon i j = 0 := by
  rcases h with h|h
  · rw [mon, pow_eq_zero_of_le h H.x_nil, zero_mul]
  · rw [mon, pow_eq_zero_of_le h H.t_nil, mul_zero]

theorem Laws.add (H : A.Laws m B) (i j a b v) :
    A.mon (i+a) (j+b) v = A.mon i j (A.mon a b v) := by
  unfold mon
  rw [pow_add, pow_add, mul_assoc, ← mul_assoc (A.x^a), (H.commute.pow_pow ..).eq]
  simp only [← End.mul_apply, mul_assoc]

abbrev Sq (A : Corner k) (n : ℕ) := A.J ⧸ (A.tail n)

def synth (A : Corner k) (m B : ℕ) {V : Type} [AddCommGroup V] [Module k V]
    (f : V →ₗ[k] A.J) : (Fin m × Fin B → V) →ₗ[k] A.J :=
  assemble fun p => A.mon p.1 p.2 ∘ₗ f

variable {V : Type} [AddCommGroup V] [Module k V] {f : V →ₗ[k] A.J}

theorem Laws.generate (H : A.Laws m B) (h : Surjective (A.square 1 ∘ₗ f)) :
    Surjective (A.synth m B f) := by
  have aux (n i j : ℕ) (hn : m+B ≤ n+i+j) (v) :
      A.mon i j v ∈ LinearMap.range (A.synth m B f) := by
    induction n generalizing i j v with
    | zero => rw [H.vanish (by omega)]; exact Submodule.zero_mem _
    | succ n ih =>
      by_cases o : m ≤ i ∨ B ≤ j
      · rw [H.vanish o]; exact Submodule.zero_mem _
      obtain ⟨y, hy⟩ := h (A.square 1 v)
      obtain ⟨_, ⟨x, rfl⟩, _, ⟨t, rfl⟩, e⟩ := Submodule.mem_sup.mp
        (show v - f y ∈ A.tail 1 from (Submodule.Quotient.eq _).mp hy.symm)
      rw [show v = A.mon 1 0 x + A.mon 0 1 t + f y by simpa [mon] using
        (eq_sub_iff_add_eq.mp e).symm, map_add, map_add, ← H.add, ← H.add]
      refine Submodule.add_mem _ (Submodule.add_mem _ (ih _ _ (by omega) x) (ih _ _ (by omega) t)) ?_
      exact ⟨_, assemble_single (fun p : Fin m × Fin B => A.mon p.1 p.2 ∘ₗ f)
        (⟨i, by omega⟩, ⟨j, by omega⟩) y⟩
  intro v
  simpa [mon] using aux (m+B) 0 0 (by omega) v

structure Full (A : Corner k) (m B r : ℕ) : Prop extends A.Laws m B, A.Size m B r where
  pos : 0 < m * B

theorem generators_iff : (finrank k (A.J ⧸ (LinearMap.range A.x ⊔ LinearMap.range A.t)) ≤ r) ↔
    finrank k (A.Sq 1) ≤ r := by unfold Sq tail; rw [pow_one, pow_one]

theorem Full.head (H : A.Full m B r) :
    finrank k (A.Sq 1) = r ∧ ∃ f : A.Sq 1 →ₗ[k] A.J, Bijective (A.synth m B f) := by
  have := H.finite
  obtain ⟨f, hf⟩ := (A.square 1).exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  have s := H.generate (f := f) (by rw [hf]; exact surjective_id)
  have d := LinearMap.finrank_le_finrank_of_surjective s
  rw [H.dim, finrank_pi_fintype] at d
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at d
  rw [mul_assoc, mul_comm r] at d
  have e := (generators_iff.mp H.generators).antisymm ((mul_le_mul_iff_right₀ H.pos).mp d)
  refine ⟨e, f, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr s, s⟩
  rw [H.dim, finrank_pi_fintype]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ac_rfl

def flipMon (A : Corner k) (p : Fin m × Fin B) : Module.End k A.J :=
  A.mon (m-1-p.1) (B-1-p.2)

theorem synth_single (p : Fin m × Fin B) (v : V) :
    A.synth m B f (Pi.single p v) = A.mon p.1 p.2 (f v) := by rw [synth, assemble_single]; rfl

/-- Reflection duality: to force a coefficient to vanish, test with the opposite monomial. -/
theorem Laws.zero_coeff (H : A.Laws m B) (hf : Bijective (A.synth m B f))
    (z : Fin m × Fin B → V) (p)
    (h : A.flipMon p (A.synth m B f z) = 0) : z p = 0 := by
  let e := LinearEquiv.ofBijective _ hf
  have := p.1.isLt; have := p.2.isLt
  let top : Fin m × Fin B := (⟨m-1, by omega⟩, ⟨B-1, by omega⟩)
  suffices key : LinearMap.proj top ∘ₗ e.symm.toLinearMap ∘ₗ A.flipMon p ∘ₗ
      A.synth m B f = LinearMap.proj p by
    simpa [h] using (LinearMap.congr_fun key z).symm
  apply LinearMap.pi_ext
  intro q x
  change e.symm (A.flipMon p (A.synth m B f _)) top = _
  rw [synth_single, flipMon, ← H.add, LinearMap.proj_apply, Pi.single_apply]
  by_cases hz : m ≤ m-1-p.1.val+q.1.val ∨ B ≤ B-1-p.2.val+q.2.val
  · rw [H.vanish hz, ite_eq_right (by rintro rfl; omega)]
    simp
  let u : Fin m × Fin B := (⟨m-1-p.1.val+q.1.val, by omega⟩, ⟨B-1-p.2.val+q.2.val, by omega⟩)
  rw [← synth_single (f := f) u]
  change e.symm (e _) top = _
  simp only [e.symm_apply_apply, Pi.single_apply, show top = u ↔ p = q by
    simp only [Prod.ext_iff, Fin.ext_iff, top, u]; omega]

private theorem Full.info (H : A.Full m B r) {I : Type} [Fintype I]
    (U : Submodule k A.J) (w : I → Fin m × Fin B) (inj : Injective w)
    (out : ∀ p, p ∉ Set.range w → LinearMap.range (A.mon p.1 p.2) ≤ U)
    (kill : ∀ i, U ≤ LinearMap.ker (A.flipMon (w i))) :
    finrank k (A.J ⧸ U) = r * Fintype.card I ∧
    ∀ v, v ∈ U ↔ ∀ i, A.flipMon (w i) v = 0 := by
  have := H.finite
  obtain ⟨dim, f, hf⟩ := H.head
  let e := LinearEquiv.ofBijective _ hf
  let coeff : A.J →ₗ[k] (I → A.Sq 1) :=
    LinearMap.pi (fun i => LinearMap.proj (w i)) ∘ₗ e.symm.toLinearMap
  have sur : Surjective coeff := by
    intro z
    refine ⟨e (Function.extend w z 0), funext fun i => ?_⟩
    change e.symm (e _) (w i) = _
    rw [e.symm_apply_apply, inj.extend_apply]
  have reverse v (h : ∀ i, A.flipMon (w i) v = 0) : coeff v = 0 :=
    funext fun i => H.zero_coeff hf (e.symm v) (w i) (by
      change A.flipMon _ (e (e.symm _)) = _
      rw [e.apply_symm_apply]; exact h i)
  have ker : U = LinearMap.ker coeff := by
    refine le_antisymm (fun v hv => reverse v fun i => kill i hv) ?_
    intro v hv
    rw [← e.apply_symm_apply v]
    change assemble _ _ ∈ _
    rw [assemble_apply]
    apply Submodule.sum_mem
    intro p _
    by_cases h : p ∈ Set.range w
    · obtain ⟨i, rfl⟩ := h
      rw [show e.symm v (w i) = 0 from congrFun (show coeff v = 0 from hv) i, map_zero]
      exact U.zero_mem
    exact out p h ⟨_, rfl⟩
  refine ⟨?_, fun v => ⟨fun h i => kill i h, fun h => ker.symm ▸ (show v ∈ LinearMap.ker coeff from reverse v h)⟩⟩
  rw [ker, (coeff.quotKerEquivOfSurjective sur).finrank_eq, finrank_pi_fintype]
  simp [dim, mul_comm]

theorem Laws.range_le (H : A.Laws m B) {i j a b : ℕ} (h : a ≤ i) (h' : b ≤ j) :
    LinearMap.range (A.mon i j) ≤ LinearMap.range (A.mon a b) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le h'
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (H.add ..).symm⟩

theorem stair_contains (l : Fin m → ℕ) (i) :
    LinearMap.range (A.mon i.val (l i)) ≤ A.stair l := le_iSup (fun j => LinearMap.range
      (A.mon j.val (l j))) i

private theorem Laws.kill (H : A.Laws m B) (p : Fin m × Fin B) {a b : ℕ}
    (h : p.1.val < a ∨ p.2.val < b) :
    LinearMap.range (A.mon a b) ≤ LinearMap.ker (A.flipMon p) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, flipMon, ← H.add, H.vanish (by omega)]
  rfl

theorem Full.stair (H : A.Full m B r) {l : Fin m → ℕ}
    (anti : Antitone l) (le : ∀ i, l i ≤ B) :
    finrank k (A.J ⧸ (A.stair l)) = r * ∑ i, l i ∧
    ∀ v, v ∈ A.stair l ↔ ∀ i (j : Fin (l i)), A.mon (m-1-i.val) (B-1-j.val) v = 0 := by
  let w : (Σ i, Fin (l i)) → Fin m × Fin B := fun p => (p.1, Fin.castLE (le p.1) p.2)
  have inj : Injective w := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    obtain rfl : i = i' := congrArg Prod.fst h
    obtain rfl : j = j' := Fin.ext (congrArg (fun p => p.2.val) h)
    rfl
  refine (H.info (A.stair l) w inj ?_ ?_).imp (by simp) (by simp [w, flipMon, Sigma.forall])
  · intro p h
    refine (H.range_le le_rfl ?_).trans (stair_contains l p.1)
    exact le_of_not_gt fun h' => h ⟨⟨p.1, ⟨_, h'⟩⟩, rfl⟩
  · refine fun p => iSup_le fun i => H.kill _ ?_
    exact or_iff_not_imp_left.mpr fun h => p.2.isLt.trans_le (anti (not_lt.mp h))

theorem tail_eq (n) :
    A.tail n = LinearMap.range (A.mon n 0) ⊔ LinearMap.range (A.mon 0 n) := by simp [tail, mon]

theorem Full.tail (H : A.Full m B r) {n} (hm : n ≤ m) (hB : n ≤ B) :
    finrank k (A.Sq n) = r * n^2 ∧
    ∀ v, v ∈ A.tail n ↔ ∀ i j : Fin n, A.mon (m-1-i.val) (B-1-j.val) v = 0 := by
  let w := Prod.map (Fin.castLE hm) (Fin.castLE hB)
  refine (H.info (A.tail n) w ?_ ?_ ?_).imp (by simp [Sq, pow_two]) (by simp [w, flipMon])
  · exact Injective.prodMap (Fin.castLE_injective _) (Fin.castLE_injective _)
  · intro p h
    rw [tail_eq]
    by_cases hi : n ≤ p.1.val
    · exact le_sup_of_le_left (H.range_le hi (Nat.zero_le _))
    refine le_sup_of_le_right (H.range_le (Nat.zero_le _) ?_)
    exact le_of_not_gt fun h' => h ⟨(⟨_, not_le.mp hi⟩, ⟨_, h'⟩), rfl⟩
  · intro p
    rw [tail_eq]
    exact sup_le (H.kill _ (.inl p.1.2)) (H.kill _ (.inr p.2.2))

theorem square_zero (n) (v : A.J) : A.square n v = 0 ↔ v ∈ A.tail n :=
  Submodule.Quotient.mk_eq_zero _

abbrev coarse (A : Corner k) (P : ℕ) : Corner k where
  J := A.J
  x := A.x^P
  t := A.t^P

theorem Laws.coarse {P a b} (H : A.Laws (a*P) (b*P)) : (A.coarse P).Laws a b where
  commute := H.commute.pow_pow ..
  x_nil := by change (A.x^P)^a = _; rw [← pow_mul, mul_comm]; exact H.x_nil
  t_nil := by change (A.t^P)^b = _; rw [← pow_mul, mul_comm]; exact H.t_nil

theorem coarse_mon (P i j : ℕ) : (A.coarse P).mon i j = A.mon (i*P) (j*P) := by
  rw [mon, mon, mul_comm i, mul_comm j, pow_mul, pow_mul]

theorem Laws.coarse_bij {P a b} [Module.Finite k A.J] [Module.Finite k V]
    (H : A.Laws (a*P) (b*P)) (h : Surjective (A.square P ∘ₗ f))
    (dim : finrank k A.J = a*b * finrank k V) :
    Bijective ((A.coarse P).synth a b f) := by
  have : Module.Finite k (A.coarse P).J := ‹Module.Finite k A.J›
  have tail : (A.coarse P).tail 1 = A.tail P := by unfold Corner.tail; rw [pow_one, pow_one]
  have s : Surjective ((A.coarse P).square 1 ∘ₗ f) := by
    unfold square
    rw [tail]
    exact h
  have t := H.coarse.generate s
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr t, t⟩
  rw [finrank_pi_fintype]; simp; exact dim.symm

variable {D : Corner k}

namespace Hom

variable (g : A.Hom D)

theorem mon_map (i j) :
    (LinearMap.range (A.mon i j)).map g.f ≤ LinearMap.range (D.mon i j) := by
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨_, (g.mon ..).symm⟩

theorem mon_map_eq (s : Surjective g.f) (i j) :
    (LinearMap.range (A.mon i j)).map g.f = LinearMap.range (D.mon i j) := by
  apply le_antisymm (g.mon_map ..)
  rintro _ ⟨v, rfl⟩
  obtain ⟨v, rfl⟩ := s v
  exact ⟨_, ⟨_, rfl⟩, g.mon i j v⟩

theorem stair (l : Fin m → ℕ) {v} (h : v ∈ A.stair l) : g.f v ∈ D.stair l := by
  have : (A.stair l).map g.f ≤ D.stair l := by
    rw [Corner.stair, Corner.stair, Submodule.map_iSup]
    exact iSup_mono fun _ => g.mon_map ..
  exact this ⟨v, h, rfl⟩

theorem stair_map_eq (s : Surjective g.f) (l : Fin m → ℕ) :
    (A.stair l).map g.f = D.stair l := by
  rw [Corner.stair, Corner.stair, Submodule.map_iSup]
  simp_rw [g.mon_map_eq s]

theorem tail_map_eq (s : Surjective g.f) (n) :
    (A.tail n).map g.f = D.tail n := by
  rw [tail_eq, tail_eq, Submodule.map_sup, g.mon_map_eq s, g.mon_map_eq s]

def sq (n) : A.Sq n →ₗ[k] D.Sq n :=
  Submodule.mapQ _ _ g.f (Submodule.map_le_iff_le_comap.mp (by
    rw [tail_eq, tail_eq, Submodule.map_sup]
    exact sup_le_sup (g.mon_map ..) (g.mon_map ..)))

theorem sq_mk (n v) : g.sq n (A.square n v) = D.square n (g.f v) := rfl

end Hom
end Corner
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
