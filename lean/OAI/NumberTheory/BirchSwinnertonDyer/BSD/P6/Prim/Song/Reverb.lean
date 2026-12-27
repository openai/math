module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Bells

/-! Reindexing the finite invariant; independence of roots. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped Nat LocalNorm

variable {K : Type} [NontriviallyNormedField K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}
    {L : ℕ} [NeZero L]
    {I : Type} {τ : GalAbs K → Equiv.Perm I}
    {a : I → AlgebraicClosure K}

local notation "G" => GalAbs K
local notation "Ka" => AlgebraicClosure K

variable (e) in
/-- Kummer x character invariant; a property required to hold for all choices of roots. -/
def Echoes (τ : G → Equiv.Perm I) (a : I → Ka)
    (d : G → I → ZMod L) (v : QModZ) : Prop :=
  ∀ (k : G → I → ZMod L), HasRoot e τ a k →
    Br.talk e L (fun g h => ∑ᶠ i, k g i * d h (τ g i)) = v

variable {d : GalAbs K → I → ZMod L} {v : QModZ}

lemma echoes_iff [Fintype I] :
    Echoes e τ a d v ↔ ∀ k, HasRoot e τ a k →
      Br.talk e L (fun g h => ∑ i, k g i * d h (τ g i)) = v := by
  simp only [Echoes, finsum_eq_sum_of_fintype]

open muRep

variable (e L) in
private lemma same_pow {x y : Ka} (h : x ^ L = y ^ L) (hy : y ≠ 0) :
    ∃ i : ZMod L, x = y * val (orient e L i) := by
  refine ⟨(orient e L).symm (muRep.mk (x / y)
    (by rw [div_pow, h, div_self (pow_ne_zero _ hy)])), ?_⟩
  rw [AddEquiv.apply_symm_apply, val_mk, mul_div_cancel₀ _ hy]

variable (e L) in
lemma hasRoot_exists (he : ∀ g : G, ∀ i, g (a (τ g i)) = a i) (ha : ∀ i, a i ≠ 0) :
    ∃ k : G → I → ZMod L, HasRoot e τ a k := by
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (a i) (NeZero.pos L)
  choose k hk using fun (g : G) i =>
    same_pow e L (x := g (r (τ g i))) (y := r i)
      (by rw [← map_pow, hr, hr, he])
      (fun hi => ha i (by rw [← hr, hi, zero_pow (NeZero.ne L)]))
  exact ⟨k, r, hr, fun g i => by rw [hk, val_orient]⟩

private lemma talk_unique [CharZero K] [Fintype I] (ha : ∀ i, a i ≠ 0)
    (lc : ∀ i, IsLocallyConstant (fun g => d g i))
    (add : ∀ g h i, d (g*h) i = d g i + d h (τ g i))
    {k j : G → I → ZMod L} (hk : HasRoot e τ a k) (hj : HasRoot e τ a j) :
    Br.talk e L (fun g h => ∑ i, k g i * d h (τ g i)) =
      Br.talk e L (fun g h => ∑ i, j g i * d h (τ g i)) := by
  obtain ⟨r,hr,hk⟩ := hk
  obtain ⟨s,hs,hj⟩ := hj
  have sn (i) : s i ≠ 0 := fun hi => ha i (by rw [← hs, hi, zero_pow (NeZero.ne L)])
  choose b hb using fun i => same_pow e L ((hr i).trans (hs i).symm) (sn i)
  have diff (g : G) (i) :
      b i + k g i = j g i + (cycMod K L g).val * b (τ g i) := by
    apply (orient e L).injective
    apply muRep.ext
    apply mul_left_cancel₀ (sn i)
    rw [map_add, map_add, val_add, val_add, ← ρ_orient, val_ρ,
        ← mul_assoc, ← hb, val_orient, ← hk,
        ← mul_assoc, val_orient, ← hj, ← map_mul, ← hb]

  refine Br.talk_congr _ _ _ _ (fun g => ∑ i, b i * d g i) ?_ (fun g h => ?_)
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [eventually_all.mpr fun i =>
      (IsLocallyConstant.iff_eventually_eq _).mp (lc i) g]
      with g' hg
    simp only [hg]
  · rw [← Equiv.sum_comp (τ g) (fun i => b i * d h i), Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add]
    linear_combination d h (τ g i) * diff g i

/-- Move gauge from units to character weights. -/
lemma echoes_gauge [CharZero K] [Finite I]
    (π : Equiv.Perm I) (hp : ∀ g i, π (τ g i) = τ g (π i))
    (he : ∀ g : G, ∀ i, g (a (τ g i)) = a i) (ha : ∀ i, a i ≠ 0)
    (lc : ∀ i, IsLocallyConstant (fun g => d g i))
    (add : ∀ g h i, d (g*h) i = d g i + d h (τ g i))
    (ans : Echoes e τ a (fun g i => 2*d g i - d g (π i) - d g (π.symm i)) v) :
    Echoes e τ (fun i => a i ^ 2 / (a (π i) * a (π.symm i))) d v := by
  let := Fintype.ofFinite I
  have hp' (g i) : π.symm (τ g i) = τ g (π.symm i) := by
    apply π.injective; simp [hp]
  obtain ⟨k,hk⟩ := hasRoot_exists e L he ha
  have hk' : HasRoot e τ (fun i => a i ^ 2 / (a (π i) * a (π.symm i)))
      (fun g i => k g i + k g i - (k g (π i) + k g (π.symm i))) := by
    obtain ⟨r,hr,hk⟩ := hk
    refine ⟨fun i => r i ^ 2 / (r (π i) * r (π.symm i)),
      fun i => by rw [div_pow, mul_pow, pow_right_comm, hr, hr, hr], fun g i => ?_⟩
    dsimp only
    rw [← val_orient, map_sub, val_sub, map_add, map_add, val_add, val_add,
      hp, hp', map_div₀, map_pow, map_mul, hk, hk, hk]
    simp only [val_orient, sq]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (r (π i)), mul_div_mul_comm]
  refine echoes_iff.mpr fun j hj => ?_
  rw [talk_unique (fun i => div_ne_zero (pow_ne_zero _ (ha _)) (mul_ne_zero (ha _) (ha _)))
        lc add hj hk', ← echoes_iff.mp ans k hk]
  congr 1
  funext g h
  simp only [sub_mul, add_mul, mul_sub, two_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp π.symm (fun i => k g (π i) * d h (τ g i)),
      ← Equiv.sum_comp π (fun i => k g (π.symm i) * d h (τ g i))]
  simp only [hp, hp', Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  abel

omit [NeZero L] in
private lemma val_sum {J : Type} (b : J → muRep K L) (s : Finset J) :
    val (∑ j ∈ s, b j) = ∏ j ∈ s, val (b j) := by
  classical
  induction s using Finset.induction_on <;> simp_all

/-- Trace first down a projection when the character is pulled back. -/
lemma echoes_trace [Finite I] {S J : Type} [Finite S] [Finite J]
    (τs : G → Equiv.Perm S) (τj : G → Equiv.Perm J)
    (π : S × J ≃ I) (hp : ∀ g s j, π (τs g s, τj g j) = τ g (π (s,j)))
    (d' : G → S → ZMod L) (hd : ∀ g s j, d g (π (s,j)) = d' g s)
    (ans : Echoes e τs (fun s => ∏ᶠ j, a (π (s,j))) d' v) :
    Echoes e τ a d v := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite S
  let := Fintype.ofFinite J
  refine echoes_iff.mpr ?_
  rintro k ⟨r,hr,hk⟩
  have root : HasRoot e τs (fun s => ∏ᶠ j, a (π (s,j)))
      (fun g s => ∑ j, k g (π (s,j))) := by
    refine ⟨fun s => ∏ j, r (π (s,j)), fun s => ?_, fun g s => ?_⟩
    · simp only [finprod_eq_prod_of_fintype, ← Finset.prod_pow, hr]
    · dsimp only
      rw [← Equiv.prod_comp (τj g), map_prod, ← val_orient, map_sum, val_sum,
          ← Finset.prod_mul_distrib]
      simp only [hp, hk, val_orient]
  rw [← echoes_iff.mp ans _ root]
  congr 1
  funext g h
  rw [← Equiv.sum_comp π, Fintype.sum_prod_type]
  simp only [← hp, hd, Finset.sum_mul]

/-- Regroup labels into invariant fibers. -/
lemma echoes_fiber [Finite I] {M : Type} [Finite M] (f : I → M)
    (T : ∀ m : M, G → Equiv.Perm {i // f i = m})
    (ht : ∀ m g i, (T m g i).val = τ g i.val)
    (w : M → QModZ)
    (ans : ∀ m, Echoes e (T m) (fun i => a i.val) (fun g i => d g i.val) (w m)) :
    Echoes e τ a d (∑ᶠ m, w m) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite M
  let := fun m => Fintype.ofFinite {i // f i = m}
  refine echoes_iff.mpr ?_
  rintro k ⟨r,hr,hk⟩
  have root (m) : HasRoot e (T m) (fun i => a i.val) (fun g i => k g i.val) :=
    ⟨fun i => r i.val, fun i => hr _, fun g i => by simp only [ht, hk]⟩
  simp_rw [← fun m => echoes_iff.mp (ans m) _ (root m)]
  rw [finsum_eq_sum_of_fintype, ← map_sum]
  congr 1
  funext g h
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv f), Fintype.sum_sigma]
  simp only [Finset.sum_apply, ht]
  rfl

lemma Echoes.scale [Finite I] {p : Nat.Primes} {h : ℕ} (c : ℤ_[p])
    {d : G → I → ZMod (p.val ^ h)} {x : ℚ_[p]}
    (ans : Echoes e τ a d (QModZ.ofPadic x)) :
    Echoes e τ a (fun g i => PadicInt.toZModPow h c * d g i)
      (QModZ.ofPadic ((c : ℚ_[p]) * x)) := by
  let := Fintype.ofFinite I
  refine echoes_iff.mpr fun k hk => ?_
  have hc : Isometry (fun z : ℤ_[p] => (z : ℚ_[p])) := fun _ _ => rfl
  have h1 := (IsLocallyConstant.iff_eventually_eq _).mp
    (QModZ.ofPadic_lc.comp_continuous
      (show Continuous (fun z : ℤ_[p] => (z : ℚ_[p])*x) from
        hc.continuous.mul continuous_const)) c
  have h2 := (IsLocallyConstant.iff_eventually_eq _).mp (QModZ.padicStep_lc h) c
  obtain ⟨_,⟨h1,h2⟩,m,rfl⟩ := mem_closure_iff_nhds.mp (PadicInt.denseRange_natCast c) _
    (show _ ∈ 𝓝 c from h1.and h2)
  change QModZ.ofPadic ((↑(m : ℤ_[p]) : ℚ_[p])*x) = QModZ.ofPadic ((c : ℚ_[p]) * x) at h1
  rw [← h1, ← (QModZ.padicStep_eq_iff ..).mp h2, map_natCast,
      PadicInt.coe_natCast, ← nsmul_eq_mul, map_nsmul,
      ← echoes_iff.mp ans k hk, ← map_nsmul]
  congr 1
  funext g g'
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
