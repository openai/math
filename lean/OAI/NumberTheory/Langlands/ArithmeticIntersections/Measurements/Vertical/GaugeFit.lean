module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Wind
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rails
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Poly

/-!
# Uniform rail fits on rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Assembly Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable {D : Stage p N (.fixed L)} {w : World D}
variable {X Y : FixedRaw p L}

def Stage.row (D : Stage p N (.fixed L)) (i : ℕ) : Stage p N (.fixed L) :=
  { D with U := Wind.inner i, rank := id, tail := tendsto_id.mono_left (Wind.tail_inner i) }

lemma route_rule (hU : D.U = Wind.mix) {P : ℕ → Prop} :
    (∀ᶠ k in D.U, P k) ↔ ∀ᶠ i in Wind.top, ∀ᶠ k in (D.row i).U, P k := by
  rw [hU]; rfl

namespace World

lemma row_exists (w : World D) (hU : D.U = Wind.mix) :
    ∀ᶠ i in Wind.top, ∃ v : World (D.row i), v.k = w.k :=
  ((route_rule hU).mp w.good).mono fun _ h => ⟨⟨_,h⟩,rfl⟩

def Fit (w : World D) (X : FixedRaw p L) : Prop :=
  ∃ l u d, ∀ᶠ i in Wind.top, ∀ v : World (D.row i), v.k = w.k → v.Rails X l u d

variable [Engine] [Nontrivial N]

lemma Fit.add (hx : w.Fit X) (hy : w.Fit Y) : w.Fit (X+Y) := by
  obtain ⟨l,u,d,hx⟩ := hx
  obtain ⟨r,v,c,hy⟩ := hy
  refine ⟨min l r,max u v,min d c,?_⟩
  filter_upwards [hx,hy] with i hx hy z hz
  exact ((hx z hz).mono (min_le_left ..) (le_max_left ..) (min_le_left ..)).add
    ((hy z hz).mono (min_le_right ..) (le_max_right ..) (min_le_right ..))

lemma Fit.mul (hx : w.Fit X) (hy : w.Fit Y) : w.Fit (X*Y) := by
  obtain ⟨l,u,d,hx⟩ := hx
  obtain ⟨r,v,c,hy⟩ := hy
  refine ⟨l+r,u+v,d+c,?_⟩
  filter_upwards [hx,hy] with i hx hy z hz
  exact ⟨(hx z hz).left.mul (hy z hz).left,(hx z hz).right.mul (hy z hz).right⟩

lemma fit_const (c : QpBar p) : w.Fit (algebraMap _ _ c) := by
  rw [Raw.algebraMap_eq id]
  obtain ⟨b,hb⟩ := exists_grade (algebraMap _ (Cp p) c)
  refine ⟨0,0,b,.of_forall fun _ _ _ => ⟨fun _ _ => ?_,fun _ _ => ?_⟩⟩
  all_goals rw [mul_zero,sub_zero]; exact Data.Val.sc hb

lemma fit_poly {ι : Type*} {f : ι → FixedRaw p L} (P : MvPolynomial ι (QpBar p))
    (h : ∀ i, w.Fit (f i)) : w.Fit (MvPolynomial.aeval f P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact fit_const _
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | mul_X _ i ih => rw [map_mul,MvPolynomial.aeval_X]; exact ih.mul (h i)

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
