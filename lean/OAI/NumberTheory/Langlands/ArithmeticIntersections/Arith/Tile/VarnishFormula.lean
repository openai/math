module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile.Varnish
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PFAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BaseFormula
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope

/-!
# Tile proof of the static colored product formula
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile

open Probability.Langlands

open Filter Place
open scoped Ac _root_.Topology
variable {R : Arith} {X Y Z W : R.Bundle}

open _root_.MeasureTheory

variable [Compatible R]
  {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]

lemma back {F : V → Score X.Cut} {s z d} (hz : z ∈ s) {r : ℝ} (hr : 0 ≤ r)
    (p a) (hp : Tag F s z d p a) :
    Mark (F z + X.hn.scale r) (X.hn.scale r) p a d := by
  refine (hp.mark hz).add_back ?_
  have h : (R.gen.map p).ScoreCost X.hn X.hn 0 := by
    intro t; rw [sub_zero]; exact X.map_hn X p t
  simpa using! h.scale hr

variable [LocalSingAPI R]
    {F : V → Score X.Cut} {G : V → Score Y.Cut}
    (hx : Varnish X F) (hy : Varnish Y G)
    {f : Mor X.gen Y.gen} {D} (budget : X.Budget Y f D)
    {v : ι → R.Place} [∀ i, (v i).Central]
    (cop : Pairwise fun i j => (v i).Coprime (v j))
    {a : ι → ℝ} (split : ∀ i, D.Split (v i) (a i))
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {eval : ∀ i, Ω i → (v i).Eval}
    (mp : ∀ i, MeasurePreserving (eval i) (μ i) (v i).law)
    {t : ∀ i, Ω i → ℝ} (hint : ∀ i, Integrable (t i) (μ i))
    {r g : ℝ} (hr : 0 < r) (hg : 0 ≤ g)
    {z₀ : V} {z : ι → V} {t₀ : ℝ}
    (gen : 0 < g → f.ScoreCost (F z₀) (G z₀) t₀)
    (loc : ∀ i, ∀ᵐ ω ∂μ i,
      (v i).cellCall (eval i ω) X Y (F (z i)) (G (z i))
        (rend (v i) X Y f) (t i ω) = 0)

local notation "zi" => (∑ i, Place.weight (v i) • z i)
local notation "zs" => (g • z₀ + r • zi)
local notation "funds" => ((D.deg - ∑ i, Place.weight (v i) * a i) +
  ∑ i, Place.weight (v i) * ∫ ω, t i ω ∂μ i)
local notation "ts" => (g*t₀ + r*funds)
local notation "vol" => (∑ i, Place.weight (v i))

include hx hy budget cop split mp hint loc

lemma local_rectangle
    {p : Endo X} {q : Endo Y} {d : ℝ} {b c : V →ₗ[ℝ] ℝ}
    (hp : ∀ i, Mark (F (z i)) 0 p (b (z i)) d)
    (hq : ∀ i, Mark (G (z i)) 0 q (c (z i)) d) :
    (R.gen.map p ≫ₐ f ≫ₐ R.gen.map q).ScoreCost X.hn Y.hn
      (funds - b zi + c zi + vol*(2*d)) := by
  have prob (i) := BaseFormula.prob_of_mp (mp i)
  let L i := b (z i) - c (z i) - 2*d
  let t' i ω := t i ω - L i
  have ti (i) : Integrable (t' i) (μ i) := (hint i).sub (integrable_const _)
  have eq : funds - b zi + c zi + vol*(2*d) =
      (D.deg - ∑ i, Place.weight (v i) * a i) + ∑ i, Place.weight (v i) * ∫ ω, t' i ω ∂μ i := by
    dsimp only [t']
    rw [BaseFormula.total_sub hint]
    simp only [L, mul_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    ring
  have pb : X.Budget X (R.gen.map p) 0 := Bundle.budget_zero.mpr ⟨p,rfl⟩
  have qb : Y.Budget Y (R.gen.map q) 0 := Bundle.budget_zero.mpr ⟨q,rfl⟩
  rw [eq]
  refine BaseFormula.product (A := X) (B := Y) cop mp ti (by simpa using! pb.seq (budget.seq qb)) split ?_
  intro i
  filter_upwards [loc i] with ω hw
  change (v i).singCall _ (rend (v i) X Y (R.gen.map p ≫ₐ f ≫ₐ R.gen.map q)) (t' i ω) = 0
  have hcan := (v i).visible_of_split budget (split i)
  rw [rend_rect hcan, show t' i ω = t i ω-b (z i)+c (z i)+2*d by unfold t' L; ring]
  refine le_antisymm ?_ (callPayoff_nonneg ..)
  have u := hx.calib (v i) (z i)
  have v' := hy.calib (v i) (z i)
  exact ((hp i).tint u.colored).forward ((hq i).tint v'.colored)
    ⟨u.valid,v'.valid,hw.le⟩

include hr hg gen

lemma formula :
    f.ScoreCost (F zs + X.hn.scale r) (G zs + Y.hn.scale r) ts := by
  apply score_closure
  intro ε he
  obtain ⟨d,hd,k⟩ := Paint.small ((g+r*vol)*2) 2 _ he
  let t' := ts + (g+r*vol)*(2*d)
  have le : t'+2*d ≤ ts+ε := by dsimp [t']; linarith only [k]
  let s : Set V := insert zs (insert z₀ (Set.range z))
  have hs : s.Finite := ((Set.finite_range _).insert _).insert _
  have hz : zs ∈ s := Set.mem_insert ..
  have hz₀ : z₀ ∈ s := Set.mem_insert_of_mem _ (Set.mem_insert ..)
  have hzi i : z i ∈ s := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨_,rfl⟩)
  refine (Mark.backward (hx.stock hs zs hd) (hy.stock hs zs hd)
    (back hz hr.le) (back hz hr.le) ?_).mono le
  rintro p _ ⟨b,rfl,hp⟩ q _ ⟨c,rfl,hq⟩
  by_cases hzero : R.gen.map p ≫ₐ f ≫ₐ R.gen.map q = 0
  · rw [hzero]
    exact Mor.zero_scoreCost _ _ _
  have hl := local_rectangle hx hy budget cop split mp hint loc
    (fun i => hp _ (hzi i)) (fun i => hq _ (hzi i))
  have k₀ : 0 ≤ g * (t₀-b z₀+c z₀+2*d) := by
    rcases eq_or_lt_of_le hg with e|gt
    · rw [← e,zero_mul]
    · have h := (hp _ hz₀).forward (hq _ hz₀) (gen gt)
      exact mul_nonneg hg ((flat_cost_iff.mp h).resolve_left hzero)
  refine (hl.scale hr.le).mono ?_
  simp only [t', map_add, map_smul, smul_eq_mul]
  linarith only [k₀]


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile

open CategoryTheory.Langlands

variable {R : Arith} [Compatible R] [LocalSingAPI R] [SingAPI R.G] [SlopeTensor R]

public lemma pfAPI (h : Basis R) : PFAPI R := by
  constructor
  intro _ _ _ _ _ _ _ hF hG _ _ budget _ _ _ _ cop _ split
    _ _ _ _ mp _ hint _ _ hr hg _ _ _ gen loc
  exact formula (h.varnish hF) (h.varnish hG) budget cop split mp hint hr hg gen loc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile
