module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp.Estimate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Label

/-!
# The archimedean fit

Labelled endpoints in a chunk give bounded divisions. On pair patches,
after mapping through the sector, we have sufficiently short logarithms
to apply the archimedean displacement estimate, including its bound on
any function vanishing at zero displacement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp
open Common PathBand Ops

local notation "Ω" => AlgebraicClosure ℚ

variable {p : Nat.Primes} {O : Ops p} {G : GS ℚ} [G.IsSplitSemiAV] {a : Shape}
    (M : OneMotive G a) {B : PathBand O M.shape} {s : Set (G.pts Ω)}
    {I : Type} {n : I → ℕ} {P : I → Chunk B}
    {v : M.shape → ℤ} {d k : ℕ}

def q (l : Module.Dual ℚ G.Lie) (j : M.shape) :=
  G.lieDualOver ℂ l (M.perCol j)

/-- Spots for both tables, indexed by the chunk family. -/
structure Stops (s : Set (G.pts Ω)) (n : I → ℕ) (P : I → Chunk B) where
  a (i) : (P i).a.idx → Spot G s
  b (i) : (P i).b.idx → Spot G s
  a_eq (i j) : (a i j).1 = M.endpoint (mord p (n i)) ((P i).a.lam j)
  b_eq (i j) : (b i j).1 = M.endpoint (mord p (n i)) ((P i).b.lam j)

theorem stops (hp : OnChunk M.labelRules v d k n P)
    (hz : 0 ∈ s) (hv : G.extend ℚ Ω (M.points (M.proj v)) ∈ s) :
    Nonempty (Stops M s n P) := by
  refine ⟨⟨fun i j => ⟨M.endpoint (mord p (n i)) ((P i).a.lam j),mord p (n i),mord_pos ..,?_⟩,
           fun i j => ⟨M.endpoint (mord p (n i)) ((P i).b.lam j),mord p (n i),mord_pos ..,?_⟩,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  · rw [M.smul_endpoint (mord_pos ..).ne',
      show M.proj _ = 0 from hp.a_left i j,map_zero,map_zero]
    exact hz
  · rw [M.smul_endpoint (mord_pos ..).ne', show M.proj _ = M.proj v from hp.b_right i j]
    exact hv

theorem plin_eq (l : Module.Dual ℚ G.Lie) (u : Sect (M.shape → ℤ)) (γ) :
    plin (q M l) u γ = G.lieDualOver ℂ l (M.perZ (u γ)) := by
  rw [plin,sect_sum,M.perZ_eq,M.per_apply,map_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

/-- Data available for a pair within one patch. -/
structure Sample (s : Set (G.pts Ω)) where
  m : ℕ
  pos : 0 < m
  x : Spot G s
  y : Spot G s
  σ : Ω →ₐ[ℚ] ℂ
  u : M.shape → ℤ
  short : ∀ j, |u j| ^ 10 ≤ (m : ℤ)
  path : G.mapPts σ (y.1 - x.1) = G.expOver ℂ ((m : ℂ)⁻¹ • M.perZ u)

variable {M}

namespace Sample
variable (t : Sample M s)

private def arg := (t.m : ℂ)⁻¹ • M.perZ t.u

omit [G.IsSplitSemiAV] in
private theorem one : (1:ℝ) ≤ t.m := by exact_mod_cast t.pos

omit [G.IsSplitSemiAV] in
private theorem arg_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Sample M s,
      ‖t.arg‖ ≤ C ∧
      ‖t.arg‖ ≤ C / Real.sqrt t.m ∧
      t.m * ‖t.arg‖^2 ≤ C^2 / Real.sqrt t.m := by
  let C := (∑ j, ‖M.perCol j‖) + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun t => ?_⟩

  have hm : 0 < (t.m:ℝ) := by exact_mod_cast t.pos
  let r := Real.sqrt t.m
  have hr₁ : 1 ≤ r := Real.one_le_sqrt.mpr t.one
  have hr₂ : r^2 = t.m := Real.sq_sqrt hm.le
  have h : ‖M.perZ t.u‖ ≤ Real.sqrt r * C := by
    rw [M.perZ_eq,M.per_apply]
    apply (norm_sum_le ..).trans
    unfold C
    rw [mul_add,mul_one,Finset.mul_sum]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_) (by positivity)
    rw [norm_smul,Complex.norm_intCast]
    gcongr
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul]
    have hz : |t.u j|^4 ≤ (t.m:ℤ) := by
      by_cases hj : t.u j = 0
      · simp [hj]
      · exact (pow_le_pow_right₀ (Int.add_one_le_of_lt (abs_pos.mpr hj) : 1 ≤ |t.u j|) (by decide : 4 ≤ 10)).trans (t.short j)
    exact_mod_cast hz

  have hx : 0 < r := zero_lt_one.trans_le hr₁
  have he : ‖t.arg‖ ≤ Real.sqrt r * C / t.m := by
    rw [arg,norm_smul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
    gcongr
  have h₁ : ‖t.arg‖ ≤ C / r := calc
    _ ≤ Real.sqrt r * C / t.m := he
    _ ≤ r * C / t.m := by gcongr; exact Real.sqrt_le_left hx.le |>.mpr (le_self_pow₀ hr₁ (by decide))
    _ = C / r := by rw [←hr₂]; field_simp
  refine ⟨h₁.trans (div_le_self hC.le hr₁), h₁, ?_⟩
  calc
    _ ≤ t.m * (Real.sqrt r * C / t.m)^2 := by gcongr
    _ = C^2 / r := by
      rw [div_pow,mul_pow,Real.sq_sqrt hx.le,←hr₂]; field_simp

end Sample

namespace Stage
variable (D : Stage G s)

/-- Canonical algebraic reading at a pair of spots. -/
def pair (x y : Spot G s) := twin (D.y x) (D.y y)

open BoundedArray in
omit [G.IsSplitSemiAV] in
theorem pair_bounded (x y : I → Spot G s) (b : D.Duo) :
    IsBounded (fun i => D.pair (x i) (y i) b) := by
  have step (x : I → Spot G s) (c : D.Z) : IsBounded (fun i => D.y (x i) c) := by
    obtain ⟨⟨C,hC,h⟩,d,hd,h'⟩ := D.bounded c
    exact ⟨⟨C,hC,fun _ => h _⟩,d,hd,fun _ => h' _⟩
  induction b using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    simp only [pair,twin_pure]
    exact (step _ _).mul (step _ _)
  | add a b ia ib => simp only [map_add]; exact ia.add ib

variable [G.Separated]
variable (M) in
theorem estimate (l : Module.Dual ℚ G.Lie) :
    (∀ b ∈ D.van, ∃ C : ℝ, 0 < C ∧ ∀ t : Sample M s,
      ‖t.σ (D.pair t.x t.y b)‖ ≤ C / Real.sqrt t.m) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : Sample M s,
      ‖G.lieDualOver ℂ l (M.perZ t.u)
        - t.σ (t.m • D.pair t.x t.y (D.Q (diffLog l)))‖ ≤ C / Real.sqrt t.m := by
  obtain ⟨C,hC,h⟩ := Sample.arg_bound (M := M) (s := s)

  let e (t : Sample M s) := t.σ.comp (D.pair t.x t.y)
  obtain ⟨est,D',hD',h'⟩ := arch_estimate l D.diff e (by
    intro b
    obtain ⟨K,_,hK⟩ := (D.pair_bounded (fun t : Sample M s => t.x) (fun t => t.y) b).1
    exact ⟨K,fun _ => hK _ _⟩) Sample.arg ⟨C,fun t => (h t).1⟩ (by
      intro t
      rw [show e t = _ from rfl, ←GS.mapPts_mapPts, pair, twin_diff, point, point]
      exact t.path)
  constructor
  · intro b hb
    obtain ⟨K,hK,h₁⟩ := est b hb
    refine ⟨K * C, by positivity,fun t => ?_⟩
    rw [mul_div_assoc]
    exact (h₁ t).trans (mul_le_mul_of_nonneg_left (h t).2.1 hK.le)
  refine ⟨D' * C^2, by positivity,fun t => ?_⟩
  have r : (t.m : ℂ) • t.arg = M.perZ t.u :=
    smul_inv_smul₀ (by exact_mod_cast t.pos.ne') _
  rw [←r,map_smul, map_nsmul,←Nat.cast_smul_eq_nsmul ℂ,← smul_sub,norm_smul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (h' t) (by positivity)).trans ?_
  rw [mul_left_comm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h t).2.2 hD'.le

end Stage

namespace Stops

variable (S : Stops M s n P) (D : Stage G s)

private def sample (hp : OnChunk M.labelRules v d k n P) (i j k' γ)
    (hs : (P i).a.tag j γ = (P i).b.tag k' γ) : Sample M s where
  m := mord p (n i)
  pos := mord_pos ..
  x := S.a i j
  y := S.b i k'
  σ := γ.emb
  u := (P i).u j k' γ
  short := hp.short i j k' γ
  path := by
    rw [S.b_eq, S.a_eq, ArchSector.emb, ←GS.mapPts_mapPts,
      ←M.map_endpoint]
    congr 1
    rw [← M.endpoint_sub]
    exact (hp.translate i j k' γ hs).2.symm

/-- Ordinary pair evaluation. -/
def val (b : D.Duo) : OnPairs P Ω :=
  fun i j k => D.pair (S.a i j) (S.b i k) b

omit [G.IsSplitSemiAV] in
private theorem low (b : D.Duo) (f : I → ℕ) (hf : ∀ i, f i ≤ mord p (n i)) :
    Low n P (fun i j k => ArchSector.eval (f i • S.val D b i j k)) := by
  induction b using _root_.TensorProduct.inductionOn with
  | add x y ix iy =>
    simp only [val, map_add, smul_add]
    exact ix.add iy
  | tmul a b =>
    obtain ⟨C,hC,ha⟩ := (D.bounded a).1
    obtain ⟨C',hC',hb⟩ := (D.bounded b).1
    simp only [val,Stage.pair,twin_pure,←smul_mul_assoc,map_mul]
    refine Low.product _ _ C C' (fun i j γ => ?_) (fun i j γ => ?_)
    · rw [ArchSector.eval_apply,map_nsmul, nsmul_eq_mul, norm_mul, Complex.norm_natCast,mul_comm]
      apply mul_le_mul (ha ..) _ (by positivity) hC
      exact_mod_cast (hf i).trans (le_self_pow₀ (mord_pos ..) (by decide : (2:ℕ) ≠ 0))
    · refine (hb _ γ.emb).trans (le_mul_of_one_le_right hC' (one_le_pow₀ ?_))
      exact_mod_cast mord_pos ..

variable [G.Separated]

theorem shortVanishing (hp : OnChunk M.labelRules v d k n P)
    (b : D.Duo) (hb : b ∈ D.van) :
    ShortVanishing n P (S.val D b) where
  bd := D.pair_bounded (fun r => S.a _ _) (fun r => S.b _ _) b
  low := by simpa only [one_smul] using S.low D b (fun _ => 1) (fun _ => mord_pos ..)

  patch := by
    obtain ⟨C,hC,h⟩ := (D.estimate M 0).1 b hb
    exact ⟨C,hC,fun i j k γ hs => h (S.sample hp i j k γ hs)⟩

theorem fits (hp : OnChunk M.labelRules v d k n P) (l : Module.Dual ℚ G.Lie) :
    Fits n P (q M l)
      (fun i j k => mord p (n i) • S.val D (D.Q (diffLog l)) i j k) where
  low := S.low D _ _ (fun _ => le_rfl)
  patch := by
    obtain ⟨C,hC,h⟩ := (D.estimate M l).2
    refine ⟨C,hC,fun i j k γ hs => ?_⟩
    rw [plin_eq]
    exact h (S.sample hp i j k γ hs)

end Stops

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp
