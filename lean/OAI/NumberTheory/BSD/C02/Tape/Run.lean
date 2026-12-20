module

public import OAI.NumberTheory.BSD.C02.Tape.Price
public import OAI.NumberTheory.BSD.C02.Tape.ReadAPI
import OAI.NumberTheory.HeckeWeil.EN.Tiny
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Integer readings: error calculus

`Payload` is a label-dependent integer vector. The key observation is that
a payload of growth at most a modulus width has only tiny carry when going
through that modulus. In particular the reading operation is quasi-additive,
and integer tables with controlled growth can be composed modulo tiny errors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Filter Real HeckeWeil.Ent

variable {s : Scale}

abbrev Payload (A : Reg s.ent) (X : Coord s) :=
  ∀ n : ℕ+, A n → X n → ℤ

variable {X Y Z : Coord s} {A : Reg s.ent} {u v : ℝ}

def Tbl.Small (a : Tbl X Y ℤ) (u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in divF, ∀ i j, |(a n i j : ℝ)| ≤ exp ((u + ε) * n)

namespace Payload

variable {x y : Payload A X}

/-- Encode payload modulo a modulus. -/
def encode (x : Payload A X) (N : Modulus) : Value A (X.lab N) :=
  fun n a i => (x n a i : ZMod (N.val n))

lemma encode_sub (x y : Payload A X) (N : Modulus) :
    encode (x - y) N = x.encode N - y.encode N := by
  funext n a i; exact Int.cast_sub _ _

lemma encode_add (x y : Payload A X) (N : Modulus) :
    encode (x + y) N = x.encode N + y.encode N := by
  funext n a i; exact Int.cast_add _ _

def Growth (x : Payload A X) (u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in divF, ∀ a i, |(x n a i : ℝ)| ≤ exp ((u + ε) * n)

lemma Growth.mono (hx : x.Growth u) (h : u ≤ v) : x.Growth v :=
  fun ε hε => (hx ε hε).mono fun _ he a i => (he a i).trans (exp_le_exp.mpr (by gcongr))

lemma Growth.neg (hx : x.Growth u) : Growth (-x) u :=
  fun ε hε => (hx ε hε).mono fun _ he a i => by simpa using he a i

lemma Growth.add (hx : x.Growth u) (hy : y.Growth u) : Growth (x + y) u := by
  intro ε hε
  have he := half_pos hε
  filter_upwards [hx _ he, hy _ he, eventually_const_exp 2 he] with n hx hy h a i
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Int.cast_add]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hx a i) (hy a i)).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  cash

lemma Growth.sub (hx : x.Growth u) (hy : y.Growth u) : Growth (x - y) u := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

def mix (x : Payload A X) (b : Tbl Y X ℤ) : Payload A Y :=
  fun n a => (b n).mulVec (x n a)

lemma encode_mix (x : Payload A X) (b : Tbl Y X ℤ) (N : Modulus) :
    (x.mix b).encode N = b.dmap N ∘ₑ x.encode N := by
  funext n a i
  simp [encode, mix, Tbl.dmap_apply, Matrix.mulVec, dotProduct]

lemma Growth.mix (hx : x.Growth u) {b : Tbl Y X ℤ} (hb : b.Small v) :
    (x.mix b).Growth (v + u) := by
  intro ε hε
  have he : 0 < ε/3 := by positivity
  filter_upwards [hx _ he, hb _ he, X.eventually_card he] with n hx hb hc a i
  simp only [Payload.mix, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ _j : X n, exp ((v + ε/3) * n) * exp ((u + ε/3) * n) :=
      (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hb i j) (hx a j) (abs_nonneg _) (exp_pos _).le
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← exp_add]
      apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
      rw [← exp_add, exp_le_exp]
      cash

def repr {N : Modulus} (f : Value A (X.lab N)) : Payload A X :=
  fun n a i => ZMod.val (f n a i : ZMod (N.val n))

lemma encode_repr {N : Modulus} (f : Value A (X.lab N)) :
    (repr f).encode N = f := by
  funext n a i
  simp [encode, repr]

lemma encode_repr_read {N : Modulus} (f : Value A (X.lab N)) (M : Modulus) :
    (repr f).encode M = X.read N M ∘ₑ f := by
  funext n a i
  simp [encode, repr]

lemma growth_repr {N : Modulus} (f : Value A (X.lab N)) : (repr f).Growth N.w := by
  intro ε hε
  filter_upwards [N.eventually_upper hε] with n h a i
  apply le_trans _ h
  rw [repr, Int.cast_natCast, abs_of_nonneg (by positivity)]
  exact Nat.cast_le.mpr (ZMod.val_lt _).le

private lemma encode_inj (hx : x.Growth 0) (N : Modulus) (hN : 0 < N.w) :
    ∀ᶠ n in divF, ∀ a b, x.encode N n a = x.encode N n b → x n a = x n b := by
  have he : 0 < N.w / 3 := by positivity
  filter_upwards [hx _ he, eventually_const_exp 3 he, N.eventually_lower he] with n hx hc hn a b h
  funext i
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := N.val n)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  · rw [Int.natAbs_natCast, ← Nat.cast_lt (α := ℝ), Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    apply lt_of_lt_of_le _ hn
    rw [show N.w - N.w / 3 = N.w/3 + N.w/3 by ring, add_mul, exp_add]
    simp only [zero_add] at hx
    cash [hx a i, hx b i]

lemma Growth.tiny_factor (hx : x.Growth 0) {B : Reg s.ent} (f : Value A B)
    (hf : ∀ᶠ n in divF, ∀ a b, x n a = x n b → f n a = f n b) : Tiny f := by
  rw [Tiny, tendsto_order]
  refine ⟨fun b hb => .of_forall fun n => hb.trans_le (s.ent.cost_nonneg _ _), ?_⟩
  intro b hb
  let N := Modulus.standard (b / (X.mult + 1))
  have hd : 0 < b / (X.mult + 1) := by cash [X.mult_nonneg]
  have hw : N.w = b / (X.mult + 1) := max_eq_left hd.le
  have hr : (X.lab N).rate < b := by
    rw [Coord.lab_rate, hw]
    cash [X.mult_nonneg]
  filter_upwards [(X.lab N).tendsto_rate.eventually (gt_mem_nhds hr),
    hf, encode_inj hx N (hw.symm ▸ hd)] with n hn hf hi
  apply lt_of_le_of_lt (s.ent.cost_mono _) hn
  choose g hg using fun y : Set.range (f n) => y.2
  apply Nat.card_le_card_of_injective (fun y => x.encode N n (g y))
  intro y z hz
  apply Subtype.ext
  rw [← hg, ← hg]
  exact hf _ _ (hi _ _ hz)

lemma Growth.tiny (hx : x.Growth 0) (M : Modulus) : Tiny (x.encode M) :=
  hx.tiny_factor _ (.of_forall fun _ _ _ h => by funext i; simp only [encode, h])

lemma Growth.descent {N : Modulus}
    (hx : x.Growth u) (h : ∀ n a i, x n a i = (N.val n : ℤ) * y n a i) :
    y.Growth (u - N.w) := by
  intro ε hε
  have he := half_pos hε
  filter_upwards [hx _ he, N.eventually_lower he] with n hx hn a i
  apply le_of_mul_le_mul_left _ (exp_pos ((N.w - ε/2) * n))
  specialize hx a i
  rw [h, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hx
  apply (mul_le_mul_of_nonneg_right hn (abs_nonneg _)).trans
  rw [← exp_add]
  apply hx.trans
  rw [exp_le_exp]
  cash

lemma Growth.tiny_mod {N : Modulus}
    (hx : x.Growth N.w) (h : x.encode N = 0) (M : Modulus) :
    Tiny (x.encode M) := by
  have hd (n a i) : (N.val n : ℤ) ∣ x n a i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun (congrFun (congrFun h n) a) i)
  choose y hy using hd
  apply ((hx.descent hy).mono (sub_self _).le).tiny_factor
  exact .of_forall fun _ _ _ h => by
    funext i
    rw [encode, encode, hy, hy, h]

lemma Growth.carry {N : Modulus} (hx : x.Growth N.w) (M : Modulus) :
    Tiny (X.read N M ∘ₑ x.encode N - x.encode M) := by
  rw [← encode_repr_read, ← encode_sub]
  exact ((growth_repr _).sub hx).tiny_mod (by rw [encode_sub, encode_repr, sub_self]) _

end Payload

open Payload hiding repr

lemma Coord.read_self (X : Coord s) (N : Modulus) :
    X.read N N = Value.id _ := by
  funext n a i; exact ZMod.natCast_zmod_val _

lemma Coord.quasi_read (X : Coord s) (N M : Modulus) :
    Quasi (X.read N M) := by
  have h := ((growth_repr (Value.fst (X.lab N) (X.lab N))).add
    (growth_repr (Value.snd _ _))).carry M
  rw [encode_add, encode_repr, encode_repr, encode_add,
    encode_repr_read, encode_repr_read, ← sub_sub] at h
  exact h

namespace Tbl

variable (a : Tbl X Y ℤ) (b : Tbl Y Z ℤ) (M N L : Modulus)

lemma run_eq : a.run M N = a.dmap M ∘ₑ Y.read N M := rfl

lemma run_self : a.run M M = a.dmap M := by
  rw [run_eq, Coord.read_self, Value.comp_id]

lemma quasi_run : Quasi (a.run M N) :=
  (a.quasi_dmap M).comp (Y.quasi_read N M)

lemma run_encode (x : Payload A Y) (hx : x.Growth N.w) :
    Tiny (a.run M N ∘ₑ x.encode N - (x.mix a).encode M) := by
  rw [encode_mix, run_eq, Value.comp_assoc]
  exact (a.quasi_dmap M).post_tiny (hx.carry M)

lemma read_run (ha : a.Small u) (h : u + N.w ≤ M.w) :
    Tiny (X.read M L ∘ₑ a.run M N - a.run L N) := by
  have k := (((growth_repr (Value.id (Y.lab N))).mix ha).mono h).carry L
  rw [encode_mix, encode_mix, encode_repr_read, encode_repr_read] at k
  exact k

lemma run_run (hb : b.Small u) (h : u + L.w ≤ N.w) :
    Tiny (a.run M N ∘ₑ b.run N L - (a.mul b).run M L) := by
  rw [run_eq a, Value.comp_assoc, run_eq (a.mul b), dmap_mul, Value.comp_assoc]
  exact (a.quasi_dmap M).post_tiny (b.read_run _ _ _ hb h)

lemma dmap_congr {a b : Tbl X Y ℤ} (h : ∀ᶠ n in divF, a n = b n) :
    Tiny (a.dmap M - b.dmap M) :=
  Tiny.of_ae_zero (h.mono fun n he => by
    funext x; simp [dmap_apply, over, he])

lemma run_congr {a b : Tbl X Y ℤ} (h : ∀ᶠ n in divF, a n = b n) :
    Tiny (a.run M N - b.run M N) :=
  (dmap_congr M h).pre_sub (Y.read N M)

lemma run_ident (X : Coord s) : (ident X ℤ).run M N = X.read N M := by
  rw [run_eq, dmap_ident, Value.id_comp]

lemma run_add (c : Tbl X Y ℤ) :
    run M N (a + c) = a.run M N + c.run M N := by
  rw [run_eq, dmap_add]
  rfl

lemma dmap_scalar (X : Coord s) (c : ℕ+ → ℤ) (n : ℕ+) (x : X.lab M n) (i : X n) :
    (scalar X c).dmap M n x i = (c n : ZMod (M.val n)) * x i := by
  classical
  have h : (scalar X c).over (ZMod (M.val n)) n =
      Matrix.diagonal (fun _ => (c n : ZMod (M.val n))) := by
    ext
    rw [over_apply, scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split <;> simp
  rw [dmap_apply, h, Matrix.mulVec_diagonal]

lemma dmap_radix (X : Coord s) (p : Nat.Primes) (t : ℝ) (n : ℕ+) (x : X.lab M n) (i : X n) :
    (radix X ℤ p t).dmap M n x i =
      ((Modulus.radix p t).val n : ZMod (M.val n)) * x i := by
  rw [radix, dmap_scalar, Int.cast_natCast]

lemma small_radix (X : Coord s) (p : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) :
    (radix X ℤ p t).Small t := by
  classical
  intro ε hε
  filter_upwards [(Modulus.radix p t).eventually_upper hε] with n hn i j
  rw [radix_apply, Matrix.diagonal_apply]
  split
  · simpa [max_eq_left ht] using hn
  · rw [Int.cast_zero, abs_zero]
    positivity

end Tbl

lemma Modulus.eventually_le {M N : Modulus} (h : M.w < N.w) :
    ∀ᶠ n in divF, M.val n ≤ N.val n := by
  have he : 0 < (N.w - M.w) / 2 := by cash
  filter_upwards [M.eventually_upper he, N.eventually_lower he] with n hm hn
  exact Nat.cast_le (α := ℝ) |>.mp (hm.trans ((exp_le_exp.mpr (by cash)).trans hn))

theorem readAPI : ReadAPI where
  quasi_read := Coord.quasi_read
  onto_row_radix X N M p t ht := by
    apply ((X.quasi_read N M).row (Tbl.quasi_dmap _ M)).onto'
    have hle : ∀ᶠ n in divF, (Modulus.radix p t).val n ≤ N.val n := by
      rcases le_total t 0 with h|h
      · exact .of_forall fun n => by
          rw [Modulus.radix_val, hrnd_nonpos
            (div_nonpos_of_nonpos_of_nonneg h (logp_pos p).le), pow_zero]
          exact N.pos n
      · apply Modulus.eventually_le
        rwa [Modulus.radix_w, max_eq_left h]
    filter_upwards [hle] with n hn x
    let a := (Modulus.radix p t).val n
    let r (i : X n) := ZMod.val (x i : ZMod (M.val n))
    refine ⟨(fun i => ((r i % a : ℕ) : ZMod (N.val n)),
             fun i => ((r i / a : ℕ) : ZMod (M.val n))), ?_⟩
    funext i
    rw [Value.row_apply, Pi.add_apply, Coord.read_apply, Tbl.dmap_radix,
      ZMod.val_natCast_of_lt ((Nat.mod_lt _ ((Modulus.radix p t).pos n)).trans_le hn),
      ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    exact ZMod.natCast_zmod_val _
  width_read X N N' p h :=
    ⟨(Tbl.radix X ℤ p (N'.w - N.w)).run N' N, Tbl.quasi_run _ _ _,
      fun _ => Tbl.read_run _ _ _ _ (Tbl.small_radix X p (sub_nonneg.mpr h))
        (sub_add_cancel ..).le⟩


namespace Tbl

lemma dmap_radix_surjective (X : Coord s) (p : Nat.Primes) (t : ℝ) (M : Modulus) (n : ℕ+)
    (h : p.val.Coprime (M.val n)) :
    Function.Surjective ((radix X ℤ p t).dmap M n) := by
  have hc : ((Modulus.radix p t).val n).Coprime (M.val n) := by
    rw [Modulus.radix_val]; exact h.pow_left _
  let u := ZMod.unitOfCoprime _ hc
  intro x
  refine ⟨fun i => (↑u⁻¹ : ZMod (M.val n)) * x i, ?_⟩
  funext i
  rw [dmap_radix, ← ZMod.coe_unitOfCoprime _ hc]
  exact u.mul_inv_cancel_left _

end Tbl

lemma primes_coprime {p q : Nat.Primes} (h : p ≠ q) : p.val.Coprime q.val :=
  (Nat.coprime_primes p.property q.property).mpr fun e => h (Subtype.ext e)

namespace Payload

lemma mix_scalar (x : Payload A X) (c : ℕ+ → ℤ) (n : ℕ+) (a : A n) (i : X n) :
    x.mix (Tbl.scalar X c) n a i = c n * x n a i := by
  classical
  rw [mix, Tbl.scalar_apply, Matrix.mulVec_diagonal]

lemma crt_split (x : Payload A X) {p q : Nat.Primes} (hp : p ≠ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x.Growth (u + v)) :
    ∃ y z : Payload A X, y.Growth v ∧ z.Growth u ∧
      y.mix (Tbl.radix X ℤ p u) + z.mix (Tbl.radix X ℤ q v) = x := by
  let M := Modulus.radix q v
  let b := Tbl.radix X ℤ p u
  have surj n : Function.Surjective (b.dmap M n) :=
    Tbl.dmap_radix_surjective X p u M n ((primes_coprime hp).pow_right _)
  choose f hf using fun n a => surj n (x.encode M n a)
  let y : Payload A X := repr (N := M) f
  have h : (y.mix b).encode M = x.encode M := by
    rw [encode_mix, encode_repr]
    funext n a
    exact hf n a
  have hd (n a i) : (M.val n : ℤ) ∣ (x - y.mix b) n a i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    exact congrFun (congrFun (congrFun
      (show encode (x - y.mix b) M = 0 by rw [encode_sub, h, sub_self]) n) a) i
  choose z hz using hd
  have hw : M.w = v := max_eq_left hv
  have hy := (growth_repr (N := M) f).mono hw.le
  refine ⟨y,z,hy,?_,?_⟩
  · apply ((hx.sub (hy.mix (Tbl.small_radix X p hu))).descent hz).mono
    rw [hw, add_sub_cancel_right]
  · rw [← eq_sub_iff_add_eq']
    funext n a i
    rw [Tbl.radix, mix_scalar]
    exact (hz ..).symm

end Payload

lemma Tbl.onto_crt (X : Coord s) {p q : Nat.Primes} (hp : p ≠ q)
    {M N L : Modulus}
    (hu : N.w = u) (hv : L.w = v) (h : M.w ≤ u + v) :
    Onto (Value.row ((Tbl.radix X ℤ p v).run M N) ((Tbl.radix X ℤ q u).run M L)) := by
  subst u v
  obtain ⟨y,z,hy,hz,hx⟩ := crt_split _ hp L.w_nonneg N.w_nonneg
    ((growth_repr (Value.id (X.lab M))).mono (by cash))
  refine ⟨(Tbl.quasi_run _ _ _).row (Tbl.quasi_run _ _ _),
    (y.encode N).pair (z.encode L), ?_⟩
  have k := ((Tbl.radix X ℤ p L.w).run_encode M N _ hy).add
    ((Tbl.radix X ℤ q N.w).run_encode M L _ hz)
  rw [sub_add_sub_comm, ← encode_add, hx, encode_repr] at k
  exact k

lemma Tbl.onto_fixed (X : Coord s) (M : Modulus) {d : ℕ} (hd : 0 < d) :
    Onto ((Tbl.scalar X (fun _ => (d : ℤ))).dmap M) := by
  let x := Payload.repr (Value.id (X.lab M))
  let y : Payload (X.lab M) X := fun n a i => x n a i / d
  let r : Payload (X.lab M) X := fun n a i => x n a i % d
  refine ⟨Tbl.quasi_dmap _ _, y.encode M, Tiny.symm ?_⟩
  have hr : r.Growth 0 := by
    intro ε hε
    rw [zero_add]
    filter_upwards [eventually_const_exp (d : ℝ) hε] with n h a i
    apply le_trans _ h
    have h0 : (0 : ℤ) < d := by positivity
    have h1 : 0 ≤ r n a i := Int.emod_nonneg _ h0.ne'
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Int.emod_lt_of_pos (x n a i) h0).le
  have h : r = x - y.mix (Tbl.scalar X (fun _ => (d : ℤ))) := by
    rw [eq_sub_iff_add_eq]
    funext n a i
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, mix_scalar]
    exact Int.emod_add_mul_ediv _ _
  have ht := hr.tiny M
  rw [h, encode_sub, encode_mix, encode_repr] at ht
  exact ht

end OAI.NumberTheory.BSD.C02
