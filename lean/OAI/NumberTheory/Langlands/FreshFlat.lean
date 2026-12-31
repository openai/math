module

public import OAI.NumberTheory.Langlands.WireSys.Orthogonal
public import OAI.NumberTheory.Langlands.Meter.LabelFresh
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Fresh labels give semiflat seeds

We polarize a cell event by repeatedly replacing with two copies
and taking AND and OR. At each step discrepancy is a submartingale,
and bounded above by wire mass times Bernoulli variance. Expected drop
of variance is squared variance. We package this in a simple induction.
-/

public section
namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac
variable {C : Ac} [Tensor C] (S : WireSys C) {X Y : C}

private def var (r : ℝ) : ℝ := r * (1-r)

private theorem step {r d dl dr M n : ℝ} (hn : 0 ≤ n)
    (hd : max d 0 ≤ M * var r) (hj : d+d ≤ dl+dr)
    (hl : n * max dl 0 ^ 2 ≤ M^2 * var (r*r))
    (hr : n * max dr 0 ^ 2 ≤ M^2 * var (r+r-r*r)) :
    (n+1) * max d 0 ^ 2 ≤ M^2 * var r := by
  have hm : max d 0 ≤ (max dl 0 + max dr 0)/2 := by
    refine max_le ?_ (by positivity)
    linarith [le_max_left dl 0, le_max_left dr 0]
  have hq : 2 * max d 0 ^ 2 ≤ max dl 0 ^ 2 + max dr 0 ^ 2 := by
    linarith [pow_le_pow_left₀ (le_max_right d 0) hm 2, sq_nonneg (max dl 0 - max dr 0)]
  have he : 2*(var r - var r ^ 2) = var (r*r) + var (r+r-r*r) := by unfold var; ring
  linarith [mul_le_mul_of_nonneg_left hq hn, congrArg (fun x => M^2 * x) he,
    pow_le_pow_left₀ (le_max_right d 0) hd 2]

private theorem variance_nonneg (q : S.pred Y) (h : S.mass Y = 1) :
    0 ≤ var (rk q) :=
  mul_nonneg (S.rk_nonneg _) (sub_nonneg.mpr (h ▸ S.rk_le_mass q))

private theorem budget (p : S.pred X) (q : S.pred Y) (h : S.mass Y = 1) :
    max (S.discrepancy p q) 0 ≤ S.mass X * var (rk q) := by
  refine max_le ?_ (mul_nonneg (S.mass_nonneg _) (variance_nonneg S q h))
  have a : rk (S.ten.rect p q) ≤ rk p := by
    calc
      _ ≤ rk (S.ten.cyl Y p) := rk_mono inf_le_left
      _ = _ := by rw [S.rk_cyl, h, mul_one]
  have b : rk (S.ten.rect p q) ≤ rk (S.ten.lcyl X q) := rk_mono inf_le_right
  rw [S.rk_lcyl] at b
  have hr : 0 ≤ 1 - rk q := sub_nonneg.mpr (h ▸ S.rk_le_mass q)
  unfold discrepancy var
  linarith [mul_le_mul_of_nonneg_left a (S.rk_nonneg q),
    mul_le_mul_of_nonneg_left b hr]

theorem semiflat_of_polar
    (P : ∀ Y, S.pred Y → Prop)
    (hp : ∀ Y q, P Y q → S.discrepancy q q = 0 ∧
      P (Y ⊗ₒ Y) (S.ten.cyl Y q ⊓ S.ten.lcyl Y q) ∧
      P (Y ⊗ₒ Y) (S.ten.cyl Y q ⊔ S.ten.lcyl Y q))
    {q} (hm : S.mass Y = 1) (hq : P Y q) : S.Semiflat q := by
  intro X p
  have hb (n : ℕ) : n * max (S.discrepancy p q) 0 ^ 2 ≤ S.mass X ^ 2 * var (rk q) := by
    induction n generalizing Y with
    | zero => simpa using mul_nonneg (sq_nonneg (S.mass X)) (variance_nonneg S q hm)
    | succ n ih =>
      obtain ⟨he,hl,hr⟩ := hp Y q hq
      have hm' : S.mass (Y ⊗ₒ Y) = 1 := by rw [mass_tensor,hm,mul_one]
      have hv := S.discrepancy_eq_zero_iff.mp he
      unfold TensorPP.rect at hv
      have ht := Ranked.rk_sup_add_rk_inf (S.ten.cyl Y q) (S.ten.lcyl Y q)
      rw [hv, rk_lcyl, rk_cyl, hm] at ht
      have hj := S.discrepancy_inf_sup p (S.ten.cyl Y q) (S.ten.lcyl Y q)
      rw [discrepancy_cyl, discrepancy_lcyl, hm, mul_one] at hj
      rw [Nat.cast_succ]
      refine step (by positivity) (budget S p q hm) hj ?_ ?_
      · rw [← hv]; exact ih hm' hl
      · have he' : rk q + rk q - rk q * rk q = rk (S.ten.cyl Y q ⊔ S.ten.lcyl Y q) := by
          linarith
        rw [he']; exact ih hm' hr
  by_contra! h
  have hd : 0 < max (S.discrepancy p q) 0 ^ 2 := pow_pos (lt_max_of_lt_left h) _
  obtain ⟨n,hn⟩ := exists_nat_gt (S.mass X ^ 2 * var (rk q) / max (S.discrepancy p q) 0 ^ 2)
  exact (hb n).not_gt ((div_lt_iff₀ hd).mp hn)

end OAI.NumberTheory.Langlands.WireSys
namespace OAI.NumberTheory.Langlands.Meter
open scoped Ac
variable {C : Ac} [Tensor C] {S : WireSys C} {Y : C} [S.Complete]

theorem Fresh.polar {A : Type} [MeasurableSpace A] [StandardBorelSpace A]
    {m : S.Label Y A} (fm : m.Fresh) (h : m.Sep m) (hy : 0 < S.mass Y)
    {s} (hs : MeasurableSet s) :
    ∃ P : ∀ X, S.pred X → Prop,
      (∀ X q, P X q → S.discrepancy q q = 0 ∧
        P (X ⊗ₒ X) (S.ten.cyl X q ⊓ S.ten.lcyl X q) ∧
        P (X ⊗ₒ X) (S.ten.cyl X q ⊔ S.ten.lcyl X q)) ∧
      P Y (m.cell s) := by
  let P (Y : C) (q : S.pred Y) : Prop :=
    0 < S.mass Y ∧
    ∃ (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B)
        (m : S.Label Y B) (s : Set B), MeasurableSet s ∧ m.Fresh ∧ m.Sep m ∧ q = m.cell s
  refine ⟨P, ?_, hy, A, _, inferInstance, m, s, hs, fm, h, rfl⟩
  rintro X _ ⟨hx, B, _, _, n, t, ht, fn, a, rfl⟩
  refine ⟨S.discrepancy_eq_zero_iff.mpr (fn.rk_rect a hx ht ht), ?_⟩
  have hq {d} (hd : MeasurableSet d) : P _ ((n.pair n).cell d) :=
    ⟨by rw [S.mass_tensor]; exact mul_pos hx hx, _, _, inferInstance, _, d, hd,
      fn.pair fn a hx hx, a.pair_self a a, rfl⟩
  constructor
  · have u := hq (ht.prod ht)
    rw [cell_pair_of_joint a.joint ht ht] at u
    exact u
  · have l := ht.prod (MeasurableSet.univ : MeasurableSet (Set.univ : Set B))
    have r := (MeasurableSet.univ : MeasurableSet (Set.univ : Set B)).prod ht
    have u := hq (l.union r)
    rw [cell_union _ l r, cell_pair_of_joint a.joint ht .univ,
      cell_pair_of_joint a.joint .univ ht, cell_univ] at u
    simpa [TensorPP.rect, S.ten.lcyl_top, S.ten.cyl_top] using u

theorem Fresh.semiflat {A : Type} [MeasurableSpace A] [StandardBorelSpace A]
    {m : S.Label Y A} (fm : m.Fresh) (h : m.Sep m) (hy : S.mass Y = 1)
    {s} (hs : MeasurableSet s) : S.Semiflat (m.cell s) := by
  obtain ⟨P, hp, hi⟩ := fm.polar h (by rw [hy]; norm_num) hs
  exact S.semiflat_of_polar P hp hy hi

end OAI.NumberTheory.Langlands.Meter
