module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Axial.Residual
import OAI.NumberTheory.Langlands.Concave.Moreau

/-!
# One-cell reserve with axial shifts

Apply reserve at translated points. Compare the joint test to the
constant point at the cell score, by the HN estimate of the augmented
degree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Axial

open scoped NNReal
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

lemma pair_shift (x y : Score2 L) (u : ℝ) :
    pairing x (y.addConst u) = pairing x y + pairing x (.constant u) := by
  simp only [Score2.pairing_eq, Score2.toScore_addConst, Score.addConst_eq_add]
  exact (x.realizes_fst y).pair_add (x.realizes_snd y) ((x.pairGrid y).realizes_constant u)
    x.l2 y.l2 (Score2.constant u).l2

lemma shift_dist (x p : Score2 L) (u : ℝ) :
    dist x (p.addConst u) ^ 2 = dist x p ^ 2 +
      2*u*(p.mean - x.mean) + u^2*rk (⊤ : L) := by
  rw [dist_sq_eq, dist_sq_eq x p, ← pairing_self (p.addConst u), pair_shift,
    pairing_comm (p.addConst u), pair_shift, pairing_comm (p.addConst u), pair_shift,
    pairing_self, pairing_self, const_sq, pair_shift,
    pairing_comm _ p, pair_const, pair_const]
  ring

variable [Degree.GridAPI.{0}]
variable {D E : Degree L} (x : Score2 L)

private def corr (x : Score2 L) (g u : ℝ) :=
  u * (g + x.mean) - u^2*rk (⊤ : L)/2


private lemma side (h : D.hn.L2) {a : ℝ} (ha : 0 < a) (t u : ℝ)
    {p} (hp : p ∈ D.potential.dom) :
    Guard.side D.potential a u x (.constant t) p + corr x (a*D.total) (a*u*t) ≤
      a * D.potential.M a x := by
  have h' := D.potential.le_M ha x (((D.pf h).addConst_mem p (a*u*t)).mpr hp)
  rw [(D.pf h).addConst_val hp, shift_dist] at h'
  field_simp at h'
  rw [Guard.side, pairing_comm, pair_const, corr]
  linarith only [h']

private def aim (D : Degree L) (x : Score2 L) (t τ : ℝ) (w : Score2 L) :=
  D.potential w - τ * pairing (.constant t) w - dist x w ^ 2 / 2

private lemma here (h : D.hn.L2) (t τ : ℝ) :
    ∃ w ∈ D.potential.dom,
      D.potential.M 1 x = aim D x t τ w + corr x D.total (τ*t) := by
  let w := (D.potential.prox 1 x).addConst (-(τ*t))
  have hw := ((D.pf h).addConst_mem _ (-(τ*t))).mpr (D.potential.prox_mem one_pos x)
  refine ⟨w,hw,?_⟩
  have e : D.potential.prox 1 x = w.addConst (τ*t) := by
    apply Score2.toScore_injective
    simp [w, Score.addConst_addConst]
  rw [D.potential.M_eq one_pos, e, shift_dist, (D.pf h).addConst_val hw,
    aim, pairing_comm, pair_const, corr]
  ring


private lemma residual (h : D.hn.L2) (t : ℝ) {w} (hw : w ∈ D.potential.dom) :
    D.potential w - D.potential (.constant t) -
        (pairing (.constant t) w - pairing (.constant t) (Score2.constant (L:=L) t)) ≤
      dist D.hn2 (.constant t) * dist w (.constant t) := by
  have e : D.potential (.constant t) = pairing D.hn2 (.constant t) := by
    rw [val h,pair_const,mean h,mul_comm]
  have m := (D.pf h).major hw
  rw [← Score2.pairing_eq] at m
  linarith only [m,e, (le_abs_self _).trans
    (pairing_quadrilateral D.hn2 (.constant t) w (.constant t))]

private lemma aim_cap (h : D.hn.L2) (y : Score2 L)
    (t τ : ℝ) (ρ k : ℝ≥0) (hk : 0 < k) (he : (k:ℝ) = 1 + τ + ρ)
    {w} (hw : w ∈ D.potential.dom) :
    aim D x t τ w ≤ aim D x t τ (.constant t) +
      (k * dist (Augment D x y ρ k).hn2 (.constant t) + ρ * dist y (.constant t))^2 / 2 := by
  let z : Score2 L := .constant t
  have wa := (Augment.dom D x y ρ k h hk).symm ▸ hw
  have u := residual (Augment.l2 D x y ρ k h) t wa
  have i := mul_le_mul_of_nonneg_left u k.coe_nonneg
  have j := mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (pairing_quadrilateral y z w z)) ρ.coe_nonneg
  unfold aim
  rw [dist_sq_eq, dist_sq_eq x (.constant t)]
  have e : dist w z ^ 2 = dist w 0 ^ 2 + dist z 0 ^ 2 - 2 * pairing z w := by
    rw [dist_sq_eq, pairing_comm]
  dsimp only [z] at j e
  linarith only [i,j,e, pairing_self (Score2.constant (L:=L) t),
    congrArg (fun s => s * (pairing (.constant t) w - pairing (.constant t)
      (Score2.constant (L:=L) t))) he,
    Augment.val D x y ρ k h hk hw, Augment.val D x y ρ k h hk (mem h t),
    sq_nonneg (k * dist (Augment D x y ρ k).hn2 (.constant t) + ρ * dist y (.constant t) -
      dist w (.constant t))]


omit [Degree.GridAPI] in
private lemma cross (a b g h t u v : ℝ) :
    corr x (a*g+b*h) ((a*u+b*v)*t) - corr x (a*g) (a*u*t) - corr x (b*h) (b*v*t) =
    (a:ℝ)*b*(v*(t*g)+u*(t*h)-u*v*dist (Score2.constant (L:=L) t) 0 ^ 2) := by
  rw [const_sq]
  unfold corr
  ring

lemma cell (hd : D.hn.L2) (he : E.hn.L2)
    {r} (hr : (D.pairWith E).HasReserve r)
    (y : Score2 L)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (u v t : ℝ)
    (ρ k : ℝ≥0) (hk : 0 < k) (ke : (k:ℝ) = 1 + (a*u+b*v) + ρ)
    {p q} (hp : p ∈ D.potential.dom) (hq : q ∈ E.potential.dom) :
    let z : Score2 L := .constant t
    (a:ℝ)*b*(r - v*D.potential z - u*E.potential z + u*v*dist z 0 ^ 2) ≤
      Guard.joint (D.pairWith E) a b (a*u+b*v) x z -
      Guard.side D.potential a u x z p - Guard.side E.potential b v x z q +
      (k * dist (Augment (a • D + b • E) x y ρ k).hn2 z + ρ * dist y z)^2 / 2 := by
  let M := a • D + b • E
  have h : M.hn.L2 :=
    (Degree.pf _ ((D.pf hd).smul_l2 a)).add_l2 ((E.pf he).smul_l2 b)
  have same := (D.pf hd).pair_mix he ha hb
  obtain ⟨w,hw,e⟩ := here x h t (a*u+b*v)
  have m := aim_cap x h y t _ ρ k hk ke hw
  have s := hr (a := a) (b := b) ha hb x
  dsimp only [M] at e m
  rw [DegreePair.surplus, same.M, e, Degree.total_add, Degree.total_smul,
    Degree.total_smul, Degree.pairWith_h, Degree.pairWith_v] at s
  have j : aim (a • D + b • E) x t (a*u+b*v) (.constant t) =
      Guard.joint (D.pairWith E) a b (a*u+b*v) x (.constant t) := by
    rw [Guard.joint, aim, pairing_self, same.2 ⟨mem hd t, mem he t⟩]
  rw [j] at m
  dsimp only
  rw [val hd,val he]
  linarith only [s,m,cross x a b D.total E.total t u v,
    side x hd (a := a) ha t u hp, side x he (a := b) hb t v hq]

