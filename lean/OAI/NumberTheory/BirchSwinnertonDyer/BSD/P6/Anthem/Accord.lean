module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem.Invoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Note
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Job.Access
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave.Chamber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave.Carry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Pin.Response
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong

/-!
# Both realizations on the modular prescription

Interpolation from the bottom-level cups. Its critical
side uses the cleared Lyrics, and the level return gives
precise insertion of the Euler omission in powers.
As a consequence, all marks aligned with the
prescription give Notes. First twist variant at the end,
where we vary the prescription with p.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem

open Common Esis Param Spray P4
open Nat (Primes)

variable {E : EC ℚ} {y : ℤ → E.cofShape → ℤ}

open Garden Octave Polar _root_.Matrix Matrix

namespace Song

variable {t D L : ℕ} [Tall D] [Tall L] (hd : E.conductor ∣ D) (hl : E.conductor ∣ L)

include hd in
private lemma factor (p : Primes) (t : ℕ) :
    Lever.factor p.val D (E.ap p) ((p.val:ℚ)^t) =
      if p ∈ omitAt D then 1 else E.pFactor p (-↑(t+1:ℕ)) := by
  simp only [Lever.factor,mem_omitAt]
  split
  · rfl
  · next h =>
    have hg := (E.degree_two p).mpr (fun h' => h (h'.trans hd))
    simp [E.pFactor_eq,EC.eulerPoly,EC.detCoeff,hg]

variable (A : Song E y)

private lemma offer (ht : 0 < t) (p : Primes) (h : L = D*p.val) (i) :
    (A.ready hl).offer t i =
      Lever.factor p.val D (E.ap p) ((p.val:ℚ)^t) • (A.ready hd).offer t i := by
  let d : D ∣ L := h ▸ dvd_mul_right ..
  let e : p.val ∣ L := h ▸ dvd_mul_left ..
  have : Fact (1 < D) := ⟨lt_of_lt_of_le (by decide : 1 < 4) (Tall.min D)⟩
  unfold Tally.Ready.offer Tally.Ready.voice
  rw [carry h p.prop d e
    (A.tally.pin.falls _ (A.ready hd i).band _ d)
    (E.ap p) (A.tally.pin.eigen _ _ _) ht]
  · have f : redTile d ∘ (A.ready hl i).seed = (A.ready hd i).seed :=
      funext fun j => Split.seed_red _ _ d d j
    rw [f, redTile_pair,map_zero,map_one]
  · intro j; rw [Split.seed_one _ rfl,redTile_pair,map_one,map_zero]
  · rw [redTile_pair,map_zero,map_one]
  · intro j; rw [Split.seed_one _ rfl,redTile_pair,map_one,map_zero]
    exact fun h => one_ne_zero (congrFun h 0)
  · rw [redTile_pair,map_zero,map_one]
    exact fun h => one_ne_zero (congrFun h 1)

theorem step (ht : 0 < t) (p : Primes) (h : L = D*p.val) :
    A.zeta hl t =
      (if p ∈ omitAt D then 1 else E.pFactor p (-↑(t+1:ℕ))) • A.zeta hd t := by
  rw [← factor hd, zeta,zeta,Tally.Ready.grant,Tally.Ready.grant]
  rw [smul_comm, Finset.smul_sum (r := Lever.factor ..)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [A.offer hd hl ht p h i, smul_comm]

/-- Iterate the return from any raised level along p. -/
theorem returns (ht : 0 < t) (p : Primes) (j : ℕ) (h : L = D*p.val^j) (hp : p.val ∣ L) :
    A.zeta hl t =
      (if p ∈ omitAt D then 1 else E.pFactor p (-↑(t+1:ℕ))) • A.zeta hd t := by
  have : NeZero p.val := ⟨p.prop.ne_zero⟩
  induction j generalizing L with
  | zero =>
    simp only [pow_zero,mul_one] at h
    subst L
    rw [_root_.ite_eq_left (mem_omitAt.2 hp), one_smul]
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl|hj
    · exact A.step hd hl ht p (by simpa using h)
    have d : E.conductor ∣ D*p.val^j := hd.trans (dvd_mul_right ..)
    have := tall d
    have e : p.val ∣ D*p.val^j := (dvd_pow_self _ hj).trans (dvd_mul_left ..)
    rw [pow_succ,← mul_assoc] at h
    rw [A.step d hl ht p h, _root_.ite_eq_left (mem_omitAt.2 e), one_smul, ih d rfl e]

end Song

/-- Level at the bottom of the p-tower. -/
def shelf (D : ℕ) (p : Primes) : ℕ := D.lcm (p.val^6)

namespace shelf

variable {D : ℕ} {p : Primes}

lemma high (D : ℕ) (p : Primes) : p.val ∣ shelf D p :=
  (dvd_pow_self _ (by decide : 6 ≠ 0)).trans (Nat.dvd_lcm_right ..)

lemma base (D : ℕ) (p : Primes) : D ∣ shelf D p :=
  Nat.dvd_lcm_left ..

lemma fromLevel (hd : E.conductor ∣ D) (p : Primes) :
    E.conductor ∣ shelf D p := hd.trans (base ..)

local instance (p : Primes) : NeZero p.val := ⟨p.prop.ne_zero⟩

instance [Tall D] : Tall (shelf D p) :=
  letI : NeZero (shelf D p) := ⟨Nat.lcm_ne_zero (NeZero.ne D) (NeZero.ne _)⟩
  Tall.of_dvd (base ..)

lemma omitAt_eq (D : ℕ) (p : Primes) [NeZero D] :
    omitAt (shelf D p) = insert p (omitAt D) := by
  rw [shelf,omitAt_lcm, omitAt_pow _ (by decide), omitAt_prime,
      Finset.union_comm, Finset.singleton_union]

end shelf

open Common.EC Patch Brand
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {M D c d t : ℕ} [Tall D]

namespace Tally.Ink

variable {u : Tally E} {C : Comb E} {k : u.Ink p M D c d}
variable {z : Γ → E.cofShape → Λ p}

private lemma single {i : u.ι}
    (R : k.ready.Recital C t i)
    (h : (k.job i).Permits u.pin (wind ↑(t+1:ℕ)) z) :
    E.Refracts p (t+1) z
      ((sieve t c * sieve t d) • k.ready.offer t i) := by
  let j := k.job i
  obtain ⟨w,hw,rfl⟩ := (Job.permits_iff.mp h).tower
  let f : Λ p →ₐ[ℤ_[p]] ℤ_[p] := ⟨weight p ↑(t+1:ℕ), weight_base p (t+1)⟩
  let χ := pushC f.toRingHom (wind (↑(t+1:ℕ)))
  obtain ⟨L⟩ := R.link_exists
  have coin := Concert.por_flies (j.swan u.pin).pose j.kite R L
    (χ := χ) (weight_wind p (t+1)) k.l.level k.r.level
    (fun a => (hw a).map f (continuous_weight _ _) (fun _ => rfl))
  refine ⟨_,(k.ready.align_offer R L).smul _,?_⟩
  rw [← mul_smul, Symbol.z_smul, Pi.smul_apply, ← Rat.cast_smul_eq_qsmul ℚ_[p], mul_comm,
      Rat.cast_mul, Rat.cast_mul, ← mul_assoc, rinse_total]
  exact coin

/-- Power moment at the bottom level. -/
theorem Prints.refracts (hz : k.Prints ↑(t+1:ℕ) z)
    (h : u.Plays C) (he : (-1)^(t+1) = C.e) (hb : Bright M t) :
    E.Refracts p (t+1) z
      ((u.b * (sieve t c * sieve t d) : ℚ) • k.ready.grant t) := by
  obtain ⟨w,hw,rfl⟩ := hz
  rw [Ready.grant,mul_comm, mul_smul, smul_inv_smul₀ u.b_rat, Finset.smul_sum]
  refine Refracts.sum (by omega) _ (fun i => ?_)
  rw [smul_comm]
  obtain ⟨R⟩ := k.ready.recital h he hb i
  exact (single (k := k) R (hw i)).int _

end Tally.Ink

namespace Song

variable {A : Song E y}

theorem shelf_return (A : Song E y) (hd : E.conductor ∣ D) (ht : 0 < t) (p : Primes) :
    A.zeta (shelf.fromLevel hd p) t =
      (if p ∈ omitAt D then 1 else E.pFactor p (-↑(t+1:ℕ))) • A.zeta hd t := by
  obtain ⟨j,hj⟩ := exists_mul_pow_lcm D p 6
  exact A.returns hd _ ht p j hj (shelf.high ..)

lemma bottle (A : Song E y) (hd : E.conductor ∣ D)
    (hc : Smoother (shelf D p) c) (hd' : Smoother (shelf D p) d) :
    A.tally.Ink p (shelf D p) (shelf D p) c d :=
  ⟨A.ready (shelf.fromLevel hd p),shelf.high D p,shelf.high D p,hc,hd'⟩

variable {k : A.tally.Ink p (shelf D p) (shelf D p) c d}
    {τ : Branch p} {z : Γ → E.cofShape → Λ p}

theorem lyric (hz : k.Prints τ z) :
    E.Lyric (y (sign τ)) τ (insert p (omitAt D)) z (A.tally.cost c d τ) := by
  rw [← shelf.omitAt_eq]
  exact hz.lyric (A.plays _ (sign_cases _)) rfl

theorem quiet (hd : E.conductor ∣ D) (hz : k.Prints τ z) :
    Quiet (insert p (omitAt D)) z 0 :=
  (lyric hz).quiet ⟨Finset.mem_insert_self .., fun q hq => (E.degree_two q).mpr fun h =>
    hq (Finset.mem_insert_of_mem (mem_omitAt.2 (h.trans hd)))⟩

theorem positive (hd : E.conductor ∣ D) (ht : 0 < t)
    (hz : k.Prints ↑(t+1:ℕ) z) :
    E.Positive p (t+1) (omitAt D) z (A.tally.cost c d ↑(t+1:ℕ)) (A.zeta hd t) := by
  refine Refracts.positive ?_ (by omega) (k.cash_eq _)
  rw [← A.shelf_return hd ht]
  exact hz.refracts (A.plays _ (neg_one_pow_eq_or _ _)) rfl (.inl ht)

theorem note (hd : E.conductor ∣ D) (ht : 0 < t) {x : Symbol (E.cof.shift (t+1))}
    (hx : E.Align (t+1) (A.zeta hd t) x) :
    E.Note (y ((-1)^(t+1))) (t+1) (omitAt D) x := by
  have ha := A.delivers hd ht
  refine ⟨ha.signed hx, ha.bk hx, fun p => ?_⟩
  obtain ⟨_,hc⟩ := Smoother.exists (shelf D p)
  have k := A.bottle hd hc hc
  obtain ⟨_,hz⟩ := k.prints ↑(t+1:ℕ)
  have hl := lyric hz
  rw [sign_nat] at hl
  exact hl.taste (positive hd ht hz) (k.cash_ne _) hx

end Song

/-! ### API for simultaneous representation -/

def Singing (E : EC ℚ) (D : ℕ) (y : ℤ → E.cofShape → ℤ)
    (x : (n : ℕ) → 2 ≤ n → Symbol (E.cof.shift n)) : Prop :=
  ∃ A : Song E y, ∃ _inst : Tall D, ∃ hd : E.conductor ∣ D,
    ∀ t ht, E.Align (t+1) (A.zeta hd t) (x (t+1) ht)

namespace Singing

variable {d : ℕ} {x : (n : ℕ) → 2 ≤ n → Symbol (E.cof.shift n)}

lemma axes (h : Singing E d y x) : Axes E y :=
  let ⟨A,_⟩ := h
  A.axes

lemma note (h : Singing E d y x) (n : ℕ) (hn : 2 ≤ n) :
    E.Note (y ((-1)^n)) n (omitAt d) (x n hn) := by
  obtain ⟨A,_,hd,h⟩ := h
  obtain _|t := n
  · omega
  exact A.note hd (by omega) (h t hn)

private lemma pi {f : ℕ → Type} (p : (t : ℕ) → f (t+1) → Prop)
    (hp : ∀ t, 0 < t → ∃ x, p t x) :
    ∃ x : (n : ℕ) → 2 ≤ n → f n, ∀ t h, p t (x (t+1) h) := by
  choose x hx using hp
  exact ⟨fun | 0, h => by omega | t+1, h => x t (by omega), fun t h => hx _ _⟩

theorem supply (hy : Axes E y) (d : ℕ) [NeZero d] (hd : E.conductor ∣ d) :
    ∃ x, Singing E d y x := by
  obtain ⟨A⟩ := Song.nonempty hy
  have := tall hd
  obtain ⟨x,hx⟩ := pi (f := fun n => Symbol (E.cof.shift n))
    (fun t => E.Align (t+1) (A.zeta hd t)) (fun t ht =>
      let ⟨_,hx,_⟩ := (A.delivers hd ht).presents.2; ⟨_,hx⟩)
  exact ⟨x,A,inferInstance,hd,hx⟩

end Singing

/-! ### Single twist use -/

variable {v : E.cofShape → ℤ} {n : ℕ}

theorem high (hy : E.Vane ((-1)^n) v) (hn : 2 ≤ n) (S : Finset Primes) :
    ∃ x, E.Note v n S x := by
  obtain ⟨y,ha,rfl⟩ := axes_through hy
  have : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩
  obtain ⟨_,h⟩ := Singing.supply ha _ (dvd_refl E.conductor)
  have hp : 0 < n := by omega
  exact ⟨_, ((h.note n hn).restore hp (E.dues_ne _ (by omega))).scale hp S⟩

namespace Tally.Ink

variable {u : Tally E} {C : Comb E}

theorem peal [NeZero M] (k : u.Ink p M D c d)
    (h : u.Plays C) (he : (-1)^(t+1) = C.e) (hb : Bright M t)
    (hy : E.Vane ((-1)^(t+1)) C.y)
    {x} (hx : E.Align (t+1) (k.ready.grant t) x) :
    E.Peal p C.y (t+1) (omitAt M) x := by
  have ha := k.ready.delivers h he hb hy
  refine ⟨ha.signed hx,ha.bk hx,?_⟩
  have hp := mem_omitAt.2 k.base
  obtain ⟨z,hz⟩ := k.prints ↑(t+1:ℕ)
  refine Lyric.taste (z := z) ?_ (Refracts.positive ?_ (by omega) (k.cash_eq _)) (k.cash_ne _) hx
  · rw [Finset.insert_eq_of_mem hp]
    exact hz.lyric h (by rw [sign_nat]; exact he)
  rw [_root_.ite_eq_left hp, one_smul]
  exact hz.refracts h he hb

end Tally.Ink

theorem first_twist (hy : E.Vane ((-1)^(1:ℕ)) v) (p : Primes) :
    ∃ S : Finset Primes, p ∈ S ∧ E.dues (S.erase p) (-1) ≠ 0 ∧ ∃ x, E.Peal p v 1 S x := by
  obtain ⟨P⟩ := Pin.nonempty E
  obtain ⟨u,M,d,hM,hd,hd',h,hu,hb,hp,hp',hne⟩ := additive (comb P hy) p
  have : NeZero M := ⟨hM⟩
  have : NeZero d := ⟨hd⟩
  have := tall hd'
  obtain ⟨_,hx,-⟩ := (hu.presents h rfl hb).2
  obtain ⟨c,hc⟩ := Smoother.exists d
  have k : u.Ink p M d c c := ⟨hu,hp,hp',hc,hc⟩
  exact ⟨_,mem_omitAt.2 hp,hne,_,k.peal h rfl hb hy hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem
