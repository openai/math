module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Coin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Fine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Controlled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Limit

/-!
# Seed by rapid approximations

Given approximations to q-adic precision 2^k with tame unit
denominators, produce a seed matching the whole q tower.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Log P3 P3.Vol Viewport

variable {R : Realization} {X Y : Raw R.A} {q : Nat.Primes}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Real

private lemma plus (i : ℕ) : (pace.comp (fun k => k+i)).Le pace := by
  exact ⟨((Poly.refl pace.v).add (.const _ (i:ℝ))).congr (fun k => (Nat.cast_add ..).symm),
    .const _ (scale 0 / scale 0), .const _ (scale 0 / scale 0)⟩


-- Vanishing reductions force small rank.
private lemma loss {f : ℕ → (X ⟶ Y)} (hf : Prom R.plot f)
    (z : ∀ k, (R.eye q (2^k)).map (f k) = 0) :
    ∀ᶠ k : ℕ in atTop, R.rankA.raw (f k) ≤ 3 * exp (-(2*k)) := by
  have lq : 0 < log q.val := log_pos (by exact_mod_cast q.prop.one_lt)
  have h := R.W.eventually_plotA_loss R.W_dim R.W_isControlled
    (X := fun _ => X) (Y := fun _ => Y) (f := f)
    (prom_const R.plot (𝟙 X)) (prom_const R.plot (𝟙 Y)) hf lq
    (show 0 < log 2 / 2 by positivity)
  have tend : Tendsto (fun k : ℕ => (2:ℝ)*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [tend.eventually h] with k hk
  have : NeZero (q.val ^ 2^k) := ⟨pow_ne_zero _ q.prop.ne_zero⟩
  refine (hk k (by simp; linarith [Nat.cast_nonneg (α := ℝ) k]) _
    (NeZero.pos (q.val ^ 2^k)) ?_).1.trans ?_
  · rw [show log 2 / 2 * (2 * k) = k * log 2 by ring, exp_nat_mul, exp_log (by norm_num),
      Nat.cast_pow, log_pow,
      Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  · rw [← R.erk_eval_denom, show (R.eval.obj _).map (f k) = 0 from z k]
    rw [SharedCat.erk,SharedCat.Len.rk_zero,ENNReal.toReal_zero,zero_add]


private lemma divide_loss (f : X ⟶ Y) {g} {d : ℕ} (hd : d ≠ 0)
    (e : (full R).map f = d • g) :
    R.rankΛ.raw g ≤ R.rankA.raw f := by
  refine le_trans ?_ (R.rankΛ_toΛ f.matrix).le
  have t := R.rankΛ.raw_comp_le_right ((d : ℚ)⁻¹ • 𝟙 _) ((full R).map f)
  rw [Linear.smul_comp,Category.id_comp] at t
  exact le_trans (by rw [e,← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd), one_smul]) t

lemma rank_audition_sub (a b : FullHom X Y) :
    R.rankΛ.raw (a-b) = (audition a - audition b).rank := by
  rw [R.rankΛ_raw,Functor.map_sub]; rfl

lemma audition_range (f : R.evalLat.obj X ⟶ R.evalLat.obj Y) (h : f.IsTame) :
    ∃ g, audition g = f :=
  (R.W.eval_range_iff (X := (full R).obj X) (Y := (full R).obj Y) f).mpr h

-- Feed an exponential rate of decay into the general rapid-series formalism.
private lemma rapid {v : ℕ → FullHom X Y}
    (hv : Prom R.W.plot v)
    (h : ∀ᶠ k : ℕ in atTop, R.rankΛ.raw (v (k+1) - v k) ≤ 3 * exp (-(2*k))) :
    Lat.Rapid 0 (fun _ : Unit => fun k => audition (v k)) where
  tame := by
    have h : Lat.Tame pace.v (fun k => audition (v k)) :=
      Lat.tame_evalRaw hv
    simpa using h.reindex (Prod.snd (α := Unit))
  diff := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 2))
    refine (Stretched.exp _ _).of_le_of_large (Growth.const N) fun p big => ?_
    obtain ⟨hk,h2⟩ := hN p.2 (by exact_mod_cast (le_abs_self (N:ℝ)).trans big)
    rw [rank_audition_sub] at hk
    refine ENNReal.ofReal_le_ofReal (hk.trans ?_)
    have hp : (3:ℝ) ≤ exp p.2 :=
      (show (3:ℝ) ≤ p.2 + 1 from by exact_mod_cast Nat.add_le_add_right h2 1).trans
        (add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact le_of_eq (congrArg _ (by ring))

variable {S : Set ℝ} {x : Signal R X Y}

-- Fill in rank; get the support by rank closedness, and the
-- q-adic chart by the fine-approximation criterion.
private lemma assemble_seed {v : ℕ → FullHom X Y}
    (c : Synced q (x q))
    (hv : Lat.Rapid 0 (fun _ : Unit => fun k => audition (v k)))
    (o : ∀ k, (v k).over (R.paletteΛ S))
    (e : ∀ n, ∀ᶠ k in atTop, FineAt (audition (v k)) c.tower n) :
    Seed S q x := by
  obtain ⟨f,hf,h⟩ := hv.exists_limit
  obtain ⟨g,eqn⟩ := audition_range (f ()) hf
  have lim : Lat.Converges (fun k => audition (v k)) (audition g) :=
    eqn.symm ▸ h ()
  have r : R.rankΛ.TendsRaw v atTop g :=
    lim.rank.congr (fun k => (rank_audition_sub ..).symm)
  exact ⟨g,(c.iff_chart standard _).mpr (fine hv lim e),r.over (R.paletteΛ_closed S) o⟩

private lemma all_eq (c : Synced q (x q)) {n m d : ℕ} {f : X ⟶ Y}
    (h : (red R q n).map f = d • x q n)
    (le : m ≤ n) :
    (R.eye q m).map f = d • sound _ (x q m) := by
  let lower := R.eval.map (CoeffMod.cast (pow_dvd_pow q.val le))
  have : Epi (lower.app X) := (R.eval.flip.obj X).map_epi _
  have e : (R.eye q n).map f = d • sound _ (x q n) :=
    (congrArg (Raw.evaluate _ |>.map) h).trans (Functor.map_nsmul ..)
  rw [← cancel_epi (lower.app X), ← NatTrans.naturality,e,
    Preadditive.nsmul_comp,c le,Preadditive.comp_nsmul]

public lemma seed_rapid (c : Synced q (x q))
    {s : ℕ → ℕ} (hs : Mint R s) (cop : ∀ k, q.val.Coprime (s k))
    {u : ℕ → (X ⟶ Y)} (hu : Prom R.plot u) (o : ∀ k, (u k).over (R.palette S))
    (z : ∀ k, (red R q (2^k)).map (u k) = s k • x q (2^k)) :
    Seed S q x := by
  let v (k : ℕ) := (s k : ℚ)⁻¹ • (full R).map (u k)
  have hv : Prom R.W.plot v :=
    ((hs.inv _).comp (show Prom R.W.plot (fun k => (full R).map (u k))
      from ⟨hu.row,hu.col,hu.tame⟩)).eq (fun _ => by rw [Linear.smul_comp,Category.id_comp])
  have uv k : (full R).map (u k) = s k • v k := by
    unfold v; rw [← Nat.cast_smul_eq_nsmul ℚ,← mul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hs.ne k)),one_smul]

  have eye k : (R.eye q (2^k)).map (u k) = s k • sound _ (x q (2^k)) :=
    (congrArg (Raw.evaluate _ |>.map) (z k)).trans (Functor.map_nsmul ..)

  -- Cross-cleared consecutive differences
  let d k := s k • u (k+1) - s (k+1) • u k
  have hs' : Mint R (fun k => s (k+1)) :=
    ⟨fun _ => hs.ne _, fun X => (hs.direct X).reindex _ (plus 1),
      fun X => (hs.inv X).reindex _ (plus 1)⟩

  have hd : Prom R.plot d :=
    (hs.scale (f := fun k => u (k+1)) (hu.reindex _ (plus 1))).sub (hs'.scale hu)
  have ed k : (R.eye q (2^k)).map (d k) = 0 := by
    have le : 2 ^ k ≤ 2 ^ (k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hp := all_eq c (z (k+1)) le
    unfold d; rw [Functor.map_sub,Functor.map_nsmul,Functor.map_nsmul,hp,eye,
      smul_comm,sub_self]

  have limdiff : ∀ᶠ k : ℕ in atTop, R.rankΛ.raw (v (k+1)-v k) ≤ 3 * exp (-(2*k)) := by
    filter_upwards [loss hd ed] with k hk
    apply le_trans (divide_loss _ (mul_ne_zero (hs.ne k) (hs.ne (k+1))) ?_) hk
    unfold d; rw [Functor.map_sub,Functor.map_nsmul,Functor.map_nsmul,uv,uv,← mul_smul,
      ← mul_smul,mul_comm (s (k+1)),smul_sub]

  refine assemble_seed c (rapid hv limdiff)
    (fun k => over_qsmul ((over_full (u k) S).mpr (o k)) _) ?_
  intro n
  filter_upwards [eventually_ge_atTop n] with k hk
  have le : n ≤ 2^k := hk.trans (Nat.lt_two_pow_self).le
  have a := all_eq c (z k) le
  refine fine_unit (cop k) (by rw [← audition_nsmul,← uv,audition_full])
    (R.integral_evalLat (u k)) ?_
  rw [← cancel_mono (R.redIso _ Y).hom, R.redIso_natural,a,
    c.level_tower,Preadditive.comp_nsmul,Preadditive.nsmul_comp]
  simp [render]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
