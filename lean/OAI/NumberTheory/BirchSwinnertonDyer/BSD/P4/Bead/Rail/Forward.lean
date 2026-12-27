module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail.Blot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail.Spillage

/-!
# Forwarding with spill

Per-column error measured on the mod-$p^{n²}$ slot arrow for the
whole prefix. Includes its compatibility with the (page) print
of the long prescription.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail

open _root_.CategoryTheory CategoryTheory P2 Log Hol P5.Lie
open scoped ENNReal

open Filter

variable {C : Context} {B : Bead C} {τ : ℕ} {r : B.Rail τ} {p : Nat.Primes}
  {I : Type} {n : I → ℕ} {d k : ℕ} {P : Width}

def invoice (C : Context) (p : Nat.Primes) (n : ℕ) :=
  ENNReal.ofReal (bill C p n * (((n ^ 2 : ℕ) : ℝ) * Real.log p.val))

lemma invoice_small (C : Context) (p : Nat.Primes) (n : I → ℕ) :
    Negligible n (fun i => invoice C p (n i)) := by
  let K := 2 * p.val * 2 * (3 / C.R.b) * Real.log p.val
  have h : Negligible n (fun i => ENNReal.ofReal (K / Hol.D (n i)^2)) :=
    thin K (.of_forall fun _ => le_rfl)
  refine (h.pow_mul 4).of_le fun i => le_of_eq ?_
  rw [invoice, show (n i : ℝ≥0∞)^4 = ENNReal.ofReal ((n i : ℝ)^4) by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [K, bill, depth, bitFee]
  push_cast
  ring

variable (ep : P infinity = r.height 0) (kd : k ≥ d)
include ep kd

lemma fwd_slot {n : ℕ} {f g : B.Blend}
    (sk : B.Skims (r.height k - r.height 0) (B.flow g))
    (sp : r.Spill p n d (bill C p n) (f-g)) {j} (h : j ≤ Hol.N n) :
    (C.R.lie p).len ((r.send P k f j - r.send P k g j).finite p).matrix (n ^ 2)
      ≤ invoice C p n := by
  have le : 0 + d ≤ k := by omega
  have eq := r.send_add (sp.paid.skims le) sk P j
  rw [sub_add_cancel] at eq
  rw [eq, add_sub_cancel_right]
  have hn := Real.log_pos (by exact_mod_cast p.prop.one_lt : 1 < (p.val : ℝ))
  refine (len_le ..).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  rw [← r.send_crop ep (sp.paid.skims le) h]
  exact (C.R.rankA.raw_comp_le_left ..).trans ((C.R.rankA.raw_comp_le_right ..).trans
    (sp.bound _ _ le))


lemma fwd_blot {f g : I → B.Blend}
    (sk : ∀ i, B.Skims (r.height k - r.height 0) (B.flow (g i)))
    (sp : ∀ i, r.Spill p (n i) d (bill C p (n i)) (f i - g i)) {j : I → ℕ}
    (hj : ∀ᶠ i in comap n atTop, j i ≤ Hol.N (n i))
    {Y : Raw C.R.A} {y : I → ((B.S τ).finite p ⟶ Y.finite p)}
    {e : ∀ i, Y ⟶ B.paneObj (r.height k) (j i)}
    (pr : ∀ i, Prints (n i ^ 2) (y i) (e i) (r.send P k (g i) (j i))) :
    Blot p n (fun i => (r.send P k (f i) (j i)).finite p - y i ≫ (e i).finite p) := by
  have h : Blot p n (fun i =>
      (r.send P k (f i) (j i) - r.send P k (g i) (j i)).finite p) := by
    refine Blot.length ((invoice_small C p n).mono ?_)
    filter_upwards [hj] with i hi using fwd_slot ep kd (sk i) (sp i) hi
  refine (h.add (.printed pr)).congr fun i => ?_
  rw [Proj.Hom.finite_sub, sub_add_sub_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
