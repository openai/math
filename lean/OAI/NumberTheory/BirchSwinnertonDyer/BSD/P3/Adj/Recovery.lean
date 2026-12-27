module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Engine

/-!
# Recovery by affine grid

Given two lists of labels and impulse columns, first change columns by
binomial relations. Reading the k² columns then uses two Vandermonde
recoveries and yields a δ^k gain. Combined with pressure this gives the
exponential contraction.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits


namespace BSD.P3.Adj
open SharedCat P2 Marker
open scoped NNReal

attribute [-simp] End.one_def End.mul_def

section Vandermonde
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {k : ℕ}

private def substPoly (u : Fin k → M) (a : R) : M :=
  ∑ i, a ^ i.val • u i

private lemma substPoly_succ (u : Fin (k+1) → M) (a : R) :
    substPoly u a = u 0 + a • substPoly (fun i => u i.succ) a := by
  simp [substPoly, Fin.sum_univ_succ, pow_succ', mul_smul, Finset.smul_sum]

private lemma synthetic (b : R) (u : Fin (k+1) → M) :
    ∃ y : Fin k → M,
      (∀ a : R, Commute a b →
        substPoly u a = substPoly u b + (a-b) • substPoly y a) ∧
      (substPoly u b = 0 → (∀ i, y i = 0) → ∀ i, u i = 0) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [substPoly]
    · intro h _ i; fin_cases i; simpa [substPoly] using h
  | succ k ih =>
    let v (i : Fin (k+1)) := u i.succ
    have step (a : R) : substPoly u a = u 0 + a • substPoly v a := substPoly_succ ..
    obtain ⟨z,hz,recover⟩ := ih v
    refine ⟨Fin.cons (substPoly v b) z, fun a h => ?_, fun h hy i => ?_⟩
    · rw [step,step, hz _ h, substPoly_succ (Fin.cons (substPoly v b) z)]
      simp only [Fin.cons_zero,Fin.cons_succ,smul_add,sub_smul,smul_sub,← mul_smul,sub_mul,h.eq]
      abel
    · have e : substPoly v b = 0 := by simpa using hy 0
      cases i using Fin.cases with
      | zero => rwa [step,e,smul_zero,add_zero] at h
      | succ i => exact recover e (fun j => by simpa using hy j.succ) i

/-- Unit-spaced nodes in a not necessarily commutative ring. -/
structure Nodes (x : Fin k → R) : Prop where
  comm (i j) : Commute (x i) (x j)
  gap : Pairwise fun i j => IsUnit (x i - x j)

lemma Nodes.recover {x : Fin k → R} (h : Nodes x) (u : Fin k → M)
    (hu : ∀ i, ∑ j, x i ^ j.val • u j = 0) :
    ∀ j, u j = 0 := by
  change ∀ i, substPoly u (x i) = 0 at hu
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    obtain ⟨y,hy,recall⟩ := synthetic (x 0) u
    have hs : Nodes (fun i : Fin k => x i.succ) :=
      ⟨fun i j => h.comm .., fun _ _ ne => h.gap (by simpa)⟩
    refine recall (hu 0) (ih hs y (fun i => ?_))
    have e := hu i.succ
    rw [hy _ (h.comm ..), hu, zero_add] at e
    exact (h.gap i.succ_ne_zero).smul_eq_zero.mp e

lemma Nodes.shift {x : Fin k → R} (h : Nodes x) (r : R) (c : ∀ i, Commute (x i) r) :
    Nodes (fun i => x i + r) :=
  ⟨fun i j =>
    ((h.comm ..).add_right (c i)).add_left ((c j).symm.add_right (Commute.refl _)),
   fun _ _ ne => by simpa using h.gap ne⟩

/-- Compatible row labels. The application has x = u + vX and y = u + vY,
with δ = Y − X. -/
structure Grid (k : ℕ) (δ : R) where
  x : Fin k × Fin k → R
  y : Fin k × Fin k → R
  v : Fin k → R
  nodes_v : Nodes v
  nodes_x (j) : Nodes (fun i => x (i,j))
  factor (t) : y t - x t = v t.2 * δ
  comm (t) : Commute (x t) (y t)
  comm_v (j) : Commute (v j) δ

variable {δ : R} (G : Grid k δ)

private def coeff (t : Fin k × Fin k) (a b : ℕ) : R :=
  G.x t ^ a * (G.y t - G.x t) ^ b

private lemma decode (u : Fin k × Fin k → M)
    (h : ∀ t, ∑ s, coeff G t s.1.val s.2.val • u s = 0) (s) : δ ^ k • u s = 0 := by
  let w (i j : Fin k) := δ ^ j.val • u (i,j)
  have step (j : Fin k) : ∀ a : Fin k, ∑ b, G.v j ^ b.val • w a b = 0 := by
    apply (G.nodes_x j).recover
    intro i
    simpa only [Fintype.sum_prod_type,coeff,G.factor,(G.comm_v j).mul_pow,w,
      mul_smul,Finset.smul_sum] using h (i,j)
  have e : δ ^ s.2.val • u s = 0 := G.nodes_v.recover (w s.1) (fun j => step j s.1) s.2
  rw [← pow_sub_mul_pow δ s.2.isLt.le, mul_smul,e,smul_zero]

end Vandermonde

section Columns
variable {p : Nat.Primes} {R S : Type*} [Ring R] [Ring S]
variable {L H : WindowActions p R} {F : Profile} {o : Ori}

variable {k : ℕ} {δ e : R} {G : Grid k δ}
variable {u : Fin k × Fin k → Pair F} {d : ℝ}

/-- Initial tile. -/
def tile (L H : WindowActions p R) (o : Ori) (d : ℝ) : R :=
  H.marker.tay o 0 (d/2) * L.marker.tay o 0 (d/2)

/-- Raw impulse columns, reading monomials x^i y^j. -/
def Impulses (L H : WindowActions p R) (o : Ori) (d : ℝ)
    (u : Fin k × Fin k → Pair F) (G : Grid k δ) (e : R) : Prop :=
  ∀ i j : ℕ, i+j ≤ 2*k →
    ∃ c, (∀ b, Fresh L H o b → Commute b c) ∧
      ∀ t, row L H o d (u t) * c * e =
        (G.x t ^ i * G.y t ^ j) * tile L H o d * e

private lemma binomial (h : Impulses L H o d u G e) (i j l : ℕ) (hs : i+j+l ≤ 2*k) :
    ∃ c, (∀ b, Fresh L H o b → Commute b c) ∧
      ∀ t, row L H o d (u t) * c * e =
        (G.x t ^ i * G.y t ^ j * (G.y t - G.x t)^l) * tile L H o d * e := by
  induction l generalizing i j with
  | zero => simpa using h i j hs
  | succ l ih =>
    obtain ⟨c,hc,eq⟩ := ih i (j+1) (by omega)
    obtain ⟨c',hc',eq'⟩ := ih (i+1) j (by omega)
    refine ⟨c-c',fun _ hb => (hc _ hb).sub_right (hc' _ hb), fun t => ?_⟩
    rw [mul_sub,sub_mul,eq,eq', ← sub_mul, ← sub_mul, ← sub_mul,
      pow_succ' (_ - _), ← mul_assoc _ (_ - _), mul_sub,
      pow_succ,pow_succ]
    simp only [mul_assoc, ((G.comm t).pow_right j).eq]

private lemma Impulses.changed (h : Impulses L H o d u G e) (s : Fin k × Fin k) :
    ∃ c, (∀ b, Fresh L H o b → Commute b c) ∧
      ∀ t, row L H o d (u t) * c * e =
        coeff G t s.1.val s.2.val * tile L H o d * e := by
  simpa [coeff] using binomial h s.1.val 0 s.2.val (by omega)

end Columns

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] {V : C}
variable {L H : WindowActions p (End V)} {F : Profile} {o : Ori}

variable {B d : ℝ} {k : ℕ} {δ e : End V} {G : Grid k δ}
  {u : Fin k × Fin k → Pair F} {κ : Type} [Fintype κ]

private lemma recover_tile (h : Impulses L H o d u G e)
    (b : κ → End V) (hb : ∀ i, Fresh L H o (b i)) (he : ∀ i, e * b i = b i) :
    (k : ℝ)^2 * wt (fun i => δ^k * (tile L H o d * b i)) ≤
      wt (fun t : κ × (Fin k × Fin k) => row L H o d (u t.2) * b t.1) := by
  choose c hc read using h.changed
  let f (_s : Fin k × Fin k) (i : κ) := δ^k * (tile L H o d * b i)
  rw [show (k : ℝ)^2 * wt (fun i => δ^k * (tile L H o d * b i)) =
    ∑ s, wt (f s) by simp [f,pow_two]]
  refine wt_recover _ _ c (fun z hz s i => ?_)
  have label (t r) :
      row L H o d (u t) * b i * c r =
      coeff G t r.1.val r.2.val * (tile L H o d * b i) := by
    rw [mul_assoc,(hc r _ (hb i)).eq,← he i,← mul_assoc,← mul_assoc,read]
    simp only [mul_assoc]
  rw [show f s i = _ from (rfl : f s i = δ^k * _),mul_smul]
  refine decode G (fun r => (tile L H o d * b i) • z r) (fun t => ?_) s
  simpa only [Finset.smul_sum,← mul_smul,label] using hz (i,t)

namespace Pressure
variable (P : Pressure L H F B e) (pl : Plan B k) (hd : Inert L H δ)

include P hd in
private lemma recover_all (ha : o.aperture = pl.width) (h : Impulses L H o pl.d u G e)
    (b : κ → End V) (hb : ∀ i, Fresh L H o (b i)) (he : ∀ i, e * b i = b i) :
    (k : ℝ)^2 * wt (fun i => δ^k * b i) ≤
      (8*pl.m : ℝ)^2 * wt (fun t : κ × (Fin k × Fin k) =>
        row L H o pl.d (u t.2) * b t.1) := by
  have hn : ((8*pl.m : ℕ) : ℝ) * (pl.d/2) = o.aperture := by
    rw [ha, ← pl.tiles]; push_cast; ring
  let z := Pair.diag F 0
  have hr : row L H o (pl.d/2) z = tile L H o pl.d := by simp [row,z,Pair.diag,tile]
  rw [wt_row P.joint _ (fun i => ((hd.pow k).fresh o).mul (hb i))
    (half_pos pl.d_pos).le hn z, mul_left_comm]
  push_cast
  simp only [← ((hd.pow k).row_comm o _ z).left_comm]; rw [hr]
  exact mul_le_mul_of_nonneg_left (recover_tile h b hb he) (by positivity)

variable (comm : Commute e δ)
  (imp : ∀ o : Ori, o.aperture = pl.width → Impulses L H o pl.d u G e)
include P hd comm imp

private lemma iter (n : ℕ) {b : κ → End V} {r} (hb : P.ok b r) (he : ∀ i, e * b i = b i) :
    wt (fun i => δ ^ (n*k) * b i) ≤ (1/2 : ℝ)^n * r := by
  induction n generalizing κ r with
  | zero => simpa using P.bound hb
  | succ n ih =>
    obtain ⟨o,ha,fresh,h'⟩ := P.next hb pl u
    have hstep := P.recover_all pl hd ha (imp o ha) (fun i => δ ^ (n*k) * b i)
      (fun i => ((hd.pow _).fresh o).mul (fresh i))
      (fun i => by rw [(comm.pow_right _).left_comm, he])
    simp only [← ((hd.pow (n*k)).row_comm o pl.d _).left_comm] at hstep
    have hrec := ih h' (fun _ => by rw [(P.inert.row_comm ..).left_comm, he])
    have := (wt_nonneg _).trans (P.bound hb)
    have := pl.k_pos; have := pl.m_pos
    rw [add_comm n,add_mul,one_mul,pow_add,pow_add,pow_one]
    simp only [mul_assoc]
    apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)^2 by positivity)
    apply hstep.trans
    apply (mul_le_mul_of_nonneg_left hrec (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right pl.ratio (by positivity))
    apply le_of_eq
    field_simp
    ring

/-- Exponential contraction from an impulse grid. -/
lemma contraction (N : ℕ) :
    rk (δ^N * e).coeHom ≤ (1/2 : ℝ)^(N/k) * rk e.coeHom := by
  apply le_trans _ (P.iter pl hd comm imp _ P.start (fun _ => P.idem.eq))
  rw [wt_const]
  conv_lhs => rw [← pow_sub_mul_pow δ (Nat.div_mul_le_self N k),mul_assoc]
  exact rk_comp_le_left ..

end Pressure
end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
