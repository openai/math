module

public import OAI.NumberTheory.Langlands.Duality.RationalApprox

/-!
# Counting the solutions of compactly-indexed equations

For the TP test: use the counting lemma from duality on systems with
possibly multiple scalar variables of different dimensions, continuously
parametrized by compact spaces. Connectivity of variables arbitrary
sparse per equation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Duality Function

structure Sheet (p : ℕ) [Fact p.Prime] (B : Type) where
  J : Type
  row : J → (B →₀ ℤ_[p])

namespace Sheet

variable {p : ℕ} [Fact p.Prime] {B : Type}

section
variable {R : Type} [CommRing R] (c : ℤ_[p] →+* R)

def ev (x : B → R) : (B →₀ ℤ_[p]) →+ R :=
  AddMonoidHom.mk' (fun f => f.sum fun b a => c a * x b) fun _ _ =>
    Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private lemma ev_def (x : B → R) (f) :
    ev c x f = f.sum (fun b a => c a * x b) := rfl

@[simp] lemma ev_single (x : B → R) (b) (a) :
    ev c x (Finsupp.single b a) = c a * x b := by
  rw [ev_def, Finsupp.sum_single_index]; simp

private lemma reduce_ev (x : B → ℤ_[p]) (f) :
    ev c (c ∘ x) f = c (ev (.id _) x f) := by
  simp [ev_def, Finsupp.sum]

private lemma ev_smul (x : B → R) (f) (a : R) :
    ev c (a • x) f = a * ev c x f := by
  simp [ev_def, Finsupp.sum, Finset.mul_sum, mul_left_comm _ a]

variable [TopologicalSpace B] [TopologicalSpace R] [IsTopologicalRing R]

def solutions (S : Sheet p B) : Submodule R (B → R) where
  carrier := {x | Continuous x ∧ ∀ j, ev c x (S.row j) = 0}
  zero_mem' := ⟨continuous_const, by simp [ev_def, Finsupp.sum]⟩
  add_mem' := by
    rintro x y ⟨hx,zero⟩ ⟨hy,zero'⟩
    refine ⟨hx.add hy, fun j => ?_⟩
    convert congrArg₂ (· + ·) (zero j) (zero' j) using 1
    · simp [ev_def, Finsupp.sum, mul_add, Finset.sum_add_distrib]
    · simp
  smul_mem' := by
    rintro a x ⟨hx,zero⟩
    exact ⟨continuous_const.mul hx, by simp [ev_smul, zero]⟩

lemma mem_solutions (S : Sheet p B) (x) :
    x ∈ S.solutions c ↔ Continuous x ∧ ∀ j, ev c x (S.row j) = 0 := Iff.rfl

end

variable [TopologicalSpace B] (S : Sheet p B)

private def shadow (n : ℕ) : AddSubgroup (B → Red p Unit n) :=
  (S.solutions (PadicInt.toZModPow n)).toAddSubgroup.comap
    (AddMonoidHom.mk' (fun x b => x b ()) fun _ _ => rfl)

private lemma mem_shadow (n) (x) :
    x ∈ S.shadow n ↔
      Continuous x ∧ ∀ j, ev (PadicInt.toZModPow n) (fun b => x b ()) (S.row j) = 0 :=
  and_congr_left' ⟨fun h => continuous_pi fun _ => h,
    fun h => (continuous_apply ()).comp h⟩

private abbrev val (x : B → Vec p Unit) (j) :=
  ev (.id _) (fun b => x b ()) (S.row j)

private lemma mem_shadow_reduce (n) (x : B → Vec p Unit) :
    post (reduce p Unit n) x ∈ S.shadow n ↔
      Continuous (post (reduce p Unit n) x) ∧
      ∀ j, reduce p Unit n (fun _ => S.val x j) = 0 := by
  rw [mem_shadow]
  refine and_congr_right' (forall_congr' fun j => ?_)
  change ev (PadicInt.toZModPow n) (PadicInt.toZModPow n ∘ (fun b => x b ())) _ = 0 ↔ _
  rw [reduce_ev]
  exact ⟨fun h => funext fun _ => h, fun h => congrFun h ()⟩

omit [TopologicalSpace B] in
private lemma val_mul (x : B → Vec p Unit) (j) :
    S.val (p • x) j = p • S.val x j := by
  simpa [val, nsmul_eq_mul, Pi.smul_def] using
    ev_smul (.id _) (fun b => x b ()) (S.row j) p

private def approx : Approx p Unit B where
  s := S.shadow
  down {m n} h x := by
    obtain ⟨x,rfl⟩ := Approx.post_reduce_surjective x
    have e : post (lower h) (post (reduce p Unit n) x) = post (reduce p Unit m) x :=
      funext fun _ => lower_reduce h _
    rw [e, mem_shadow_reduce, mem_shadow_reduce, ← e]
    rintro ⟨c,z⟩
    exact ⟨(continuous_of_discreteTopology (f := lower h)).comp c, fun j => reduce_of_le h (z j)⟩
  up {n} x := by
    obtain ⟨x,rfl⟩ := Approx.post_reduce_surjective x
    have e : post raise (post (reduce p Unit n) x) = post (reduce p Unit (n+1)) (p • x) :=
      funext fun _ => raise_reduce _
    rw [e, mem_shadow_reduce, mem_shadow_reduce, ← e]
    apply and_congr
    · exact (continuous_of_discreteTopology.isClosedEmbedding raise_injective)
        |>.isEmbedding.isInducing.continuous_iff.symm
    refine forall_congr' fun j => ?_
    rw [val_mul, show (fun _ : Unit => p • S.val x j) = p • (fun _ => S.val x j) from rfl,
      ← raise_reduce, map_eq_zero_iff _ raise_injective]

private def asVec : S.solutions PadicInt.Coe.ringHom →ₗ[ℚ_[p]] (B → RatVec p Unit) where
  toFun x b _ := x.val b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma limit :
    S.approx.limit = integral S.asVec := by
  ext x
  let z (b : B) := x b ()
  let c : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  rw [Approx.mem_limit]
  change (∀ n, post (reduce p Unit n) x ∈ S.shadow n) ↔
    (∃ y, S.asVec y = post (includeVec p Unit) x)
  simp_rw [mem_shadow_reduce]
  constructor
  · intro h
    refine ⟨⟨c ∘ z, ?_⟩, rfl⟩
    have hx : Continuous x := continuous_of_reduce fun n => (h n).1
    exact ⟨continuous_subtype_val.comp ((continuous_apply ()).comp hx), fun j => by
      have hj : S.val x j = 0 := by
        have v : (fun _ : Unit => S.val x j) = 0 := ext_reduce fun n => by rw [map_zero, (h n).2]
        exact congrFun v ()
      rw [reduce_ev, show ev (.id _) z _ = 0 from hj, map_zero]⟩
  · rintro ⟨⟨y,hy⟩,e⟩ n
    have ey : y = c ∘ z := funext fun b => congrFun (congrFun e b) ()
    subst y
    have hx : Continuous x := continuous_pi fun _ => Continuous.subtype_mk hy.1 _
    refine ⟨continuous_reduce.comp hx, fun j => ?_⟩
    have hj : S.val x j = 0 := by
      have h := hy.2 j
      rw [reduce_ev] at h
      exact Subtype.ext h
    rw [hj]
    exact map_zero _

private lemma bounded [CompactSpace B] : Bounded S.asVec := by
  rintro ⟨x,hx⟩
  obtain ⟨M,hM⟩ := (isCompact_range hx.1.norm).bddAbove
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M hp
  have h b : ‖p^n • x b‖ ≤ 1 := by
    rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p, inv_pow,
      inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans hp) _), mul_one]
    exact le_trans (hM ⟨b,rfl⟩) hn.le
  exact ⟨n, fun b _ => ⟨_, h b⟩, rfl⟩

private def shadowEquiv (n) : S.approx.s n ≃ S.solutions (PadicInt.toZModPow n) where
  toFun x := ⟨_, x.2⟩
  invFun y := ⟨fun b _ => y.val b, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem slope [CompactSpace B]
    (fin : ∀ n, Finite (S.solutions (PadicInt.toZModPow n))) :
    FiniteDimensional ℚ_[p] (S.solutions PadicInt.Coe.ringHom) ∧
      Growth p (fun n => Nat.card (S.solutions (PadicInt.toZModPow n)))
        (Module.finrank ℚ_[p] (S.solutions PadicInt.Coe.ringHom)) := by
  simp_rw [← Nat.card_congr (S.shadowEquiv _)]
  refine S.approx.slope (fun n => Finite.of_injective _ (S.shadowEquiv n).injective)
    S.asVec (fun _ _ h => Subtype.ext (funext fun b => congrFun (congrFun h b) ()))
    S.bounded S.limit

end Sheet
end OAI.NumberTheory.Langlands.BlochKato.TP
