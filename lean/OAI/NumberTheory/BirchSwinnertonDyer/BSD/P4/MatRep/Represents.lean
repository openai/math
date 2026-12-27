module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.PeriodRules
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Thick

/-!
# Integral representatives for crystalline periods

* `Represents.unique` uniqueness mod zⁿ.
* `IsFrame.exists_represents` existence after scaling.
* `IsEquivariant.represents` naturality (including transitions).
* `IsFrame.exists_represents_iso` isomorphism after clearing
  denominators in the crystalline case.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open BSD.Common BSD.Common.Hodge Disk
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : LocalRep p ι} {Y : LocalRep p κ}
  {B : MIso ι ι (Mer p)} {C : MIso κ κ (Mer p)}
  {j k : ℤ} {R S : Type} [CommRing R] [CommRing S] {f : AInf p →+* R}

variable {n : ℕ} {v v' : X.DC} {a a' : ι → AInf p}

private lemma exists_rq_aux (p : Nat.Primes) (n : ℕ) :
    ∃ (S : Type) (_ : CommRing S) (f : AInf p →+* S), IsRQ p (AInf.z p ^ n) f := by
  have hz : AInf.red (AInf.z p) ≠ 0 := by
    rw [AInf.red_z]
    intro e
    have h := v_pFlat p
    rw [e, ZeroMemClass.coe_zero, AddValuation.map_zero] at h
    simp at h
  have hp : (p : AInf p) ≠ 0 := by exact_mod_cast p.2.ne_zero
  refine exists_isRQ _ _ fun m b => ?_
  induction m with
  | zero => rw [pow_zero, one_mul]; exact id
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    rintro ⟨c, e⟩
    have d : (p : AInf p) ∣ AInf.z p ^ n * c := ⟨_, e.symm⟩
    rw [← AInf.red_eq_zero, map_mul, map_pow, mul_eq_zero, or_iff_right (pow_ne_zero _ hz),
      AInf.red_eq_zero] at d
    obtain ⟨c, rfl⟩ := d
    rw [mul_left_comm _ (p : AInf p)] at e
    exact ih ⟨_, mul_left_cancel₀ hp e⟩

namespace Represents

lemma unique (ha : X.Represents j B n v a) (ha' : X.Represents j B n v a') (i : ι) :
    AInf.z p ^ n ∣ a i - a' i := by
  obtain ⟨T, _, g, h⟩ := exists_rq_aux p n
  have hz : g (AInf.z p)^n = 0 := by rw [← map_pow]; exact h.zero
  exact (h.eq ..).mp (congrFun ((ha.eq g h.unit hz).trans (ha'.eq g h.unit hz).symm) i)

lemma congr (ha : X.Represents j B n v a) (d : ∀ i, AInf.z p ^ n ∣ a i - a' i) :
    X.Represents j B n v a' := by
  refine ⟨ha.isFrame, fun f hp hz => ?_⟩
  rw [← ha.eq f hp hz]
  exact funext fun i => (by simpa [hz, sub_eq_zero] using map_dvd f (d i) :
    f (a i) = f (a' i)).symm

lemma mono (ha : X.Represents j B n v a) {m : ℕ} (hm : m ≤ n) : X.Represents j B m v a :=
  ⟨ha.isFrame, fun f hp hz => ha.eq f hp (by
    simpa [hz] using pow_dvd_pow (f (AInf.z p)) hm)⟩

lemma zero (h : X.IsFrame j B) : X.Represents j B n 0 0 :=
  ⟨h, fun f _ _ => by rw [map_zero]; exact funext fun _ => map_zero f⟩

lemma add (ha : X.Represents j B n v a) (ha' : X.Represents j B n v' a') :
    X.Represents j B n (v+v') (a+a') :=
  ⟨ha.isFrame, fun f hp hz => by
    rw [map_add, ← ha.eq f hp hz, ← ha'.eq f hp hz]; exact funext fun _ => map_add f ..⟩

lemma neg (ha : X.Represents j B n v a) : X.Represents j B n (-v) (-a) :=
  ⟨ha.isFrame, fun f hp hz => by
    rw [map_neg, ← ha.eq f hp hz]; exact funext fun _ => map_neg f _⟩

lemma sub (ha : X.Represents j B n v a) (ha' : X.Represents j B n v' a') :
    X.Represents j B n (v-v') (a-a') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ha.add ha'.neg

lemma sum (h : X.IsFrame j B) {ι' : Type*} (s : Finset ι') {v : ι' → X.DC}
    {a : ι' → ι → AInf p} (ha : ∀ i ∈ s, X.Represents j B n (v i) (a i)) :
    X.Represents j B n (∑ i ∈ s, v i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (n := n) h
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self ..)).add
      (ih fun l hl => ha l (Finset.mem_insert_of_mem hl))

lemma smul (ha : X.Represents j B n v a) (c : ℤ_[p]) :
    X.Represents j B n ((c : ℚ_[p]) • v) (algebraMap _ (AInf p) c • a) :=
  ⟨ha.isFrame, fun f hp hz => by
    rw [ha.isFrame.period_smul hp ⟨_, hz⟩, ← ha.eq f hp hz]; exact funext fun _ => map_mul f ..⟩

lemma scale (ha : X.Represents j B n v a) (m : ℕ) :
    X.Represents j B n ((p : ℚ_[p])^m • v) ((p : AInf p)^m • a) := by
  simpa using ha.smul ((p : ℤ_[p])^m)

lemma of_rq (h : X.IsFrame j B) (q : IsRQ p (AInf.z p ^ n) f)
    (e : f ∘ a = X.period j B f v) : X.Represents j B n v a := by
  refine ⟨h, fun g hp hz => ?_⟩
  obtain ⟨k, rfl⟩ := q.exists_lift g hp (by rwa [map_pow])
  rw [← h.map_period q.unit ⟨n, by rw [← map_pow]; exact q.zero⟩, ← e]
  rfl

lemma of_pure (h : X.IsFrame j B) {x : ι → ℤ_[p]}
    (hv : v.val = Periods.pure p _ (algebraMap _ _ ∘ x))
    (ha : Mer.of p ∘ a = B.inv *ᵥ (algebraMap _ _ ∘ x)) :
    X.Represents j B n v a :=
  ⟨h, fun _ hp hz => (h.period_pure hp ⟨_, hz⟩ hv ha).symm⟩

end Represents

lemma IsEquivariant.represents {A : Matrix κ ι ℤ_[p]} (hA : X.IsEquivariant Y A)
    (hC : Y.IsFrame k C) {F : Matrix κ ι (AInf p)}
    (hF : F.map (Mer.of p) = C.inv * A.map (algebraMap _ (Mer p)) * B.val)
    (ha : X.Represents j B n v a) :
    Y.Represents k C n (Cris.map (base p) hA.Vhom v) (F *ᵥ a) := by
  refine ⟨hC, fun f hp hz => ?_⟩
  have e := hA.period ha.isFrame hC (w := 1) (F := F)
    (by rwa [map_one, one_smul]) hp ⟨_, hz⟩ v
  rw [map_one, one_smul, ← ha.eq f hp hz] at e
  rw [← e]
  exact funext (f.map_mulVec F a)

open CategoryTheory in
lemma Vhom_one : (IsEquivariant.one X).Vhom = 𝟙 X.V := by
  ext x : 1
  change (Matrix.map 1 (algebraMap ℤ_[p] ℚ_[p]) : Matrix ι ι ℚ_[p]) *ᵥ x = x
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

lemma Represents.transition (ha : X.Represents j B n v a) {C : MIso ι ι (Mer p)}
    (hC : X.IsFrame k C) {F : Matrix ι ι (AInf p)}
    (hF : F.map (Mer.of p) = C.inv * B.val) :
    X.Represents k C n v (F *ᵥ a) := by
  have h := (IsEquivariant.one X).represents hC (F := F)
    (by rwa [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]) ha
  rw [Vhom_one] at h
  exact h

lemma IsEquivariant.represents_mod {A : Matrix κ ι ℤ_[p]} (hA : X.IsEquivariant Y A)
    {F : Matrix κ ι (AInf p)} {w : AInf p}
    (hF : F.map (Mer.of p) =
      Mer.of p w • (C.inv * A.map (algebraMap _ (Mer p)) * B.val))
    (ha : X.Represents j B n v a) {b : κ → AInf p}
    (hb : Y.Represents k C n (Cris.map (base p) hA.Vhom v) b) (i : κ) :
    AInf.z p ^ n ∣ (F *ᵥ a) i - w * b i := by
  obtain ⟨T, _, g, q⟩ := exists_rq_aux p n
  have hz : g (AInf.z p)^n = 0 := by rw [← map_pow]; exact q.zero
  have e := hA.period ha.isFrame hb.isFrame hF q.unit ⟨_, hz⟩ v
  rw [← ha.eq g q.unit hz, ← hb.eq g q.unit hz] at e
  rw [← q.eq, g.map_mulVec, map_mul, e]
  rfl

lemma Represents.transition_mod (ha : X.Represents j B n v a) {C : MIso ι ι (Mer p)}
    (ha' : X.Represents k C n v a') {F : Matrix ι ι (AInf p)} {w : AInf p}
    (hF : F.map (Mer.of p) = Mer.of p w • (C.inv * B.val)) (i : ι) :
    AInf.z p ^ n ∣ (F *ᵥ a) i - w * a' i := by
  apply (IsEquivariant.one X).represents_mod (k := k) (C := C) _ ha
  · rw [Vhom_one]; exact ha'
  · rwa [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

namespace IsFrame

lemma period_scale (h : X.IsFrame j B)
    (hp : IsUnit (p : R)) (hz : IsNilpotent (f (AInf.z p))) (m : ℕ) (v : X.DC) :
    X.period j B f ((p : ℚ_[p])^m • v) = (p : R)^m • X.period j B f v := by
  simpa using h.period_smul hp hz ((p : ℤ_[p])^m) v

lemma exists_represents (h : X.IsFrame j B) (n : ℕ) (v : X.DC) :
    ∃ (m : ℕ) (a : ι → AInf p), X.Represents j B n ((p : ℚ_[p])^m • v) a := by
  obtain ⟨T, _, g, q⟩ := exists_rq_aux p n
  have hz : IsNilpotent (g (AInf.z p)) := ⟨n, by rw [← map_pow]; exact q.zero⟩
  obtain ⟨m, a, e⟩ := q.clears_many (X.period j B g v)
  refine ⟨m, a, .of_rq h q ?_⟩
  rw [h.period_scale q.unit hz]
  exact funext e

private lemma iso_mod (q : IsRQ p (AInf.z p ^ n) f) {e : MIso ι κ R} {m : ℕ}
    {M : Matrix ι κ (AInf p)} {N : Matrix κ ι (AInf p)}
    (hM : M.map f = (p : R)^m • e.val) (hN : N.map f = (p : R)^m • e.inv)
    (i l : ι) :
    AInf.z p ^ n ∣ (M * N - (p : AInf p)^(2*m) • (1 : Matrix ι ι (AInf p))) i l := by
  have t : (M * N).map f = (p : R)^(2*m) • (1 : Matrix ι ι R) := by
    rw [Matrix.map_mul, hM, hN, Matrix.smul_mul, Matrix.mul_smul, e.val_inv,
      smul_smul, ← pow_add, two_mul]
  rw [Matrix.sub_apply, ← q.eq, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
  change (M * N).map f i l = _ * (1 : Matrix ι ι (AInf p)).map f i l
  rw [t, Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

lemma exists_represents_iso (h : X.IsFrame j B) (hX : X.IsCris) (n : ℕ)
    (b : Module.Basis κ ℚ_[p] X.DC) :
    ∃ (m : ℕ) (M : Matrix ι κ (AInf p)) (N : Matrix κ ι (AInf p)),
      (∀ i, X.Represents j B n ((p : ℚ_[p])^m • b i) (M.col i)) ∧
      (∀ i l, AInf.z p ^ n ∣ (M * N - (p : AInf p)^(2*m) • (1 : Matrix ι ι (AInf p))) i l) ∧
      (∀ i l, AInf.z p ^ n ∣ (N * M - (p : AInf p)^(2*m) • (1 : Matrix κ κ (AInf p))) i l) := by
  obtain ⟨T, _, g, q⟩ := exists_rq_aux p n
  have hz : IsNilpotent (g (AInf.z p)) := ⟨n, by rw [← map_pow]; exact q.zero⟩
  obtain ⟨e, he⟩ := h.exists_periodIso q.unit hz hX b
  obtain ⟨m, a, ha⟩ := q.clears_many (Sum.elim (Function.uncurry e.val) (Function.uncurry e.inv))
  let M := Matrix.of fun l i => a (.inl (l, i))
  let N := Matrix.of fun i l => a (.inr (i, l))
  have hM : M.map g = (p:T)^m • e.val := Matrix.ext fun l i => ha (.inl (l, i))
  have hN : N.map g = (p:T)^m • e.inv := Matrix.ext fun i l => ha (.inr (i, l))
  refine ⟨m, M, N, fun i => .of_rq h q ?_, iso_mod q hM hN, iso_mod (e := e.symm) q hN hM⟩
  rw [h.period_scale q.unit hz]; funext l
  rw [Pi.smul_apply, ← he]; exact ha _

end IsFrame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
