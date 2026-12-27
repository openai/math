module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Century
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Correspond.Result

/-!
# Frobenius pairing
-/

@[expose] public section
noncomputable section

/-! ## Contractions between Hodge tensors with some legs moving -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Module Common Abelian
open scoped Kronecker Topology

namespace Stow

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]
  {V : Stack (Galois K) n} {ok : (standard K).V → Prop}
  {P : Matrix n n ℤ} {r : Rotor n} (s : Stow V ok P r)

variable {C : Type}

abbrev rationalColumn (y : n → ℂ) : Prop := ∀ i, y i ∈ qq

def roads (a b : ℕ) (x : Matrix n n ℂ) :=
  mpow a x ⊗ₖ mpow b x

def Test (V : Stack (Galois K) n) (F : C → Matrix n n ℂ) : Prop :=
  let χ := cyclo K little.ℓ
  ∀ (d a b : ℕ) (x y : Ix n a × Ix n b → ℂ), rationalColumn x → rationalColumn y →
    (∀ᶠ g in 𝓝 1, roads a b (V little g).val *ᵥ x = χ g ^ d • x) →
    (∀ᶠ g in 𝓝 1, (roads a b (V little g).val)ᵀ *ᵥ y = χ g ^ d • y) →
    ∃ q : ℚ, ∀ c, y ⬝ᵥ ((mpow a (F c) ⊗ₖ (1 : Matrix (Ix n b) (Ix n b) ℂ)) *ᵥ x) = q

variable {d k : ℕ}

def chosen (p : Fin k → Bool) (x : Matrix n n ℂ) : Loom n k :=
  of fun i j => ∏ l, (if p l then x else 1) (i l) (j l)

include s in
theorem draw {F : C → Matrix n n ℂ} (hf : Test V F)
    (x y : Ix n (2*d) → ℂ) (hx : rationalColumn x) (hy : rationalColumn y)
    (xr : ∀ z, mpow _ (r z) *ᵥ x = x) (yr : Ra r y) (p : Fin (2*d) → Bool) :
    ∃ q : ℚ, ∀ c, y ⬝ᵥ (chosen p (F c) *ᵥ x) = q := by
  obtain ⟨a, b, e, l, h⟩ :
      ∃ a b, ∃ e : Fin a ⊕ Fin b ≃ Fin (2*d),
        (∀ i, p (e (.inl i))) ∧ ∀ i, ¬p (e (.inr i)) :=
    ⟨_, _, (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans
      (Equiv.sumCompl fun i => p i), fun i => ((Fintype.equivFin _).symm i).prop,
      fun i => ((Fintype.equivFin _).symm i).prop⟩
  let u : Ix n (2*d) ≃ Ix n a × Ix n b :=
    (e.symm.arrowCongr (Equiv.refl n)).trans (Equiv.sumArrowEquivProdArrow ..)
  have road (R : Matrix n n ℂ) (i j) :
      roads a b R (u i) (u j) = mpow (2*d) R i j := by
    rw [mpow_apply, ← e.prod_comp, Fintype.prod_sum_type]
    rfl
  have ch c i j :
      (mpow a (F c) ⊗ₖ (1 : Matrix (Ix n b) (Ix n b) ℂ)) (u i) (u j) =
        chosen p (F c) i j := by
    rw [chosen, of_apply, ← e.prod_comp, Fintype.prod_sum_type]
    simp only [ite_eq_left (l _), ite_eq_right (h _)]
    rw [← mpow_one b]
    rfl
  obtain ⟨q, hq⟩ := hf d a b (x ∘ u.symm) (y ∘ u.symm)
    (fun i => hx _) (fun i => hy _) (by
      filter_upwards [s.eve_col hx xr little] with g hg
      funext v
      obtain ⟨i, rfl⟩ := u.surjective v
      rw [mulVec, dotProduct, ← u.sum_comp]
      simpa only [mulVec, dotProduct, Pi.smul_apply, Function.comp_apply,
        Equiv.symm_apply_apply, road] using congrFun hg i) (by
      filter_upwards [s.eve_row hy yr little] with g hg
      funext v
      obtain ⟨i, rfl⟩ := u.surjective v
      rw [mulVec, dotProduct, ← u.sum_comp]
      simpa only [transpose_apply, mulVec, dotProduct, Pi.smul_apply, Function.comp_apply,
        Equiv.symm_apply_apply, road] using congrFun hg i)
  refine ⟨q, fun c => ?_⟩
  rw [← hq c]
  simp only [dotProduct, mulVec]
  conv_rhs => rw [← u.sum_comp]; enter [2, i, 2]; rw [← u.sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, ch]

variable {m : Type} [Fintype m]
  {t : Type} [Fintype t] [DecidableEq t]

def blocksLike (e : t × n ≃ m) (A : Matrix m m ℂ) (b : t → Matrix n n ℂ) : Prop :=
  ∀ s i r j, A (e (s, i)) (e (r, j)) = if s = r then b s i j else 0

variable {e : t × n ≃ m} {A : Matrix m m ℂ} {b : t → Matrix n n ℂ}

omit [DecidableEq n] in
private theorem blocksLike.moves (h : blocksLike e A b) (x) (s i) :
    (A *ᵥ x) (e (s, i)) = (b s *ᵥ fun j => x (e (s, j))) i := by
  rw [mulVec, dotProduct, ← e.sum_comp, Fintype.sum_prod_type]
  unfold blocksLike at h
  simp [h, Finset.sum_ite_irrel, mulVec, dotProduct]

private abbrev tags (e : t × n ≃ m) (k : ℕ) : Ix t k × Ix n k ≃ Ix m k :=
  (Equiv.arrowProdEquivProdArrow ..).symm.trans ((Equiv.refl _).arrowCongr e)

omit [Fintype n] [DecidableEq n] [Fintype m] [Fintype t] in
private theorem blocksLike.power (h : blocksLike e A b) {d : Ix t k → Loom n k}
    (hk : ∀ s i j, ∏ l, b (s l) (i l) (j l) = d s i j) :
    blocksLike (tags e k) (mpow k A) d := by
  intro s i r j
  rw [mpow_apply]
  change (∏ l, A (e (s l, i l)) (e (r l, j l))) = _
  unfold blocksLike at h
  simp [h, Finset.prod_ite_zero, ← funext_iff, hk]

include s in
theorem pairing_blocks {F : C → Matrix n n ℂ} (hf : Test V F)
    {D : C → Matrix m m ℂ} {R : Rotor m}
    (e : t × n ≃ m) (p : t → Bool)
    (f : ∀ c, blocksLike e (D c) (fun i => if p i then F c else 1))
    (g : ∀ z, blocksLike e (R z) (fun _ => r z))
    (x y : Ix m (2*d) → ℂ) (hx : rationalColumn x) (hy : rationalColumn y)
    (xr : ∀ z, mpow _ (R z) *ᵥ x = x) (yr : Ra R y) :
    ∃ q : ℚ, ∀ c, y ⬝ᵥ (mpow _ (D c) *ᵥ x) = q := by
  let u := tags e (2*d)
  have hg z : blocksLike u (mpow _ (R z)) (fun _ => mpow _ (r z)) :=
    (g z).power (fun _ _ _ => rfl)
  have hh z : blocksLike u (mpow _ (R z))ᵀ (fun _ => (mpow _ (r z))ᵀ) :=
    fun _ _ _ _ => by rw [transpose_apply, hg z]; simp [eq_comm]
  have hd c : blocksLike u (mpow _ (D c)) (fun i => chosen (p ∘ i) (F c)) :=
    (f c).power (fun _ _ _ => rfl)
  let cut (v : Ix m (2*d) → ℂ) i j := v (u (i, j))
  choose q hq using fun i => s.draw hf (cut x i) (cut y i) (fun j => hx _) (fun j => hy _)
    (fun z => funext fun j => ((hg z).moves x i j).symm.trans (congrFun (xr z) _))
    (fun z => funext fun j => ((hh z).moves y i j).symm.trans (congrFun (yr z) _))
    (p ∘ i)
  refine ⟨∑ i, q i, fun c => ?_⟩
  rw [dotProduct, ← u.sum_comp, Fintype.sum_prod_type, Rat.cast_sum]
  simp only [(hd c).moves]
  exact Finset.sum_congr rfl fun i _ => hq i c

end Stow

end BSDSpec.Trace.Sato

/-! ## Using rational graph pairings across Frobenii -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Module Common Abelian
open scoped Kronecker Topology

namespace Stow

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]
  {V : Stack (Galois K) n} {ok : (standard K).V → Prop}
  {P : Matrix n n ℤ} {r : Rotor n} (s : Stow V ok P r)

def signal (V : Stack (Galois K) n) (v : FPlace K) (m : ℕ)
    (c : {c : View // c.ℓ ≠ v.p}) : Matrix n n ℂ := (V c.1 (v.arithFrob ^ m)).val

include s

private theorem signal_test {v : FPlace K} (hv : ok v) (m : ℕ) :
    Test V (signal V v m) := by
  intro d a b x y xq yq xe ye
  obtain ⟨q, hq⟩ := (s.shell.power a).pairing (s.shell.power b) s.route s.openMap v
    ((s.fan.toGlows.powers a).unram _ hv)
    (fun _ h => ⟨v, hv, h⟩) x y
    (fun i => let ⟨q, h⟩ := xq i; ⟨_, h.symm⟩)
    (fun i => let ⟨q, h⟩ := yq i; ⟨_, h.symm⟩) d
    (xe.mono fun g hg => by rw [s.cyc]; exact hg)
    (ye.mono fun g hg => by rw [s.cyc]; exact hg) m
  exact ⟨q, fun c => hq c.1 c.2⟩

open Correspond in
private theorem map_trace {C : Type} {F : C → Matrix n n ℂ} (h : Test V F)
    {d : ℕ} {t : Loom n d} (ht : Whole t) (hr : Rotates r t) :
    ∃ q : ℚ, ∀ c, (t * mpow d (F c)).trace = q := by
  have divisor : Divisor r (P.castInt ℂ) := by
    refine ⟨fun _ _ => qq.intCast_mem _, ?_, fun z => by simpa using s.pairing z⟩
    rw [← castInt_transpose, s.skew, castInt_neg]
  refine Correspond.goal r _ divisor s.fan.det_ne d F ?_ t ?_ (fun z => (hr z).symm)
  · intro k x y hx hy xr yr
    refine s.pairing_blocks h (Equiv.sumProdDistrib ..) Sum.isLeft ?_ ?_ x y hx hy xr
      (fun z => by rw [mulVec_transpose]; exact yr z)
    · intro c a i b j
      cases a <;> cases b <;> simp [Correspond.first, copies, Matrix.one_apply, ite_and]
    · intro z a i b j
      cases a <;> cases b <;> simp [Motion.twice, Motion.times, both, copies, Matrix.one_apply]
  · obtain ⟨_, rfl⟩ := ht
    exact fun _ _ => qq.intCast_mem _

theorem box : Box (standard K) V ok where
  group := ⟨_, s.full⟩
  power d := by
    intro c t ht
    refine Submodule.span_mono ?_ (s.full.1.span t ?_)
    · intro u ⟨hu, hu'⟩
      refine ⟨hu, fun c g => hu' (V c g) ?_, fun v hv m => ?_⟩
      · rw [s.full.2 c]
        exact le_zcl ⟨_, rfl⟩
      obtain ⟨q, hq⟩ := s.map_trace (s.signal_test hv m) hu
        (s.rotated (fun x hx => hu' _ (city_le V hx)))
      exact ⟨q, fun c hc => hq ⟨c, hc⟩⟩
    · rw [s.full.2 c]
      intro x hx
      refine zclosed_sends t t (zclosure_mono ?_ (mem_zcl.mp hx))
      rintro _ ⟨g, rfl⟩
      exact ht g

end Stow

end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer
