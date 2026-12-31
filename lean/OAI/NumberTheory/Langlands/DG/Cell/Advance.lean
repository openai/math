module

public import OAI.NumberTheory.Langlands.DG.Shape.Edge
public import OAI.NumberTheory.Langlands.DG.PreShape.Conil
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open Filter

/-! Convergence criterion for edgewise iterations.

If the error vanishes at units, and advances one cell at a time (a
cell being ready when its differential and reduced diagonal are good),
then every edge is eventually error-free. Good sets need not be increasing.
-/

abbrev Zone (K : Shape) := ∀ i j, Submodule ℚ (K.edge i j)

structure Ready (S : Zone K) (t : ℤ) {i j} (a : K.edge i j) : Prop where
  deg : Deg t a
  eps : K.eps a = 0
  pt (k) : K.point k ∈ S k k
  low : (K.edge i j).d a ∈ S i j
  red : K.reduced a ∈ K.reducedSpan S i j

def Advance (S T : Zone K) : Prop :=
  ∀ ⦃t i j⦄ ⦃a : K.edge i j⦄, Ready S t a → a ∈ T i j

private def limD {A : Ch} (S : ℕ → Submodule ℚ A) : Submodule ℚ A where
  carrier := {x | ∀ᶠ n in atTop, x ∈ S n ∧ A.d x ∈ S n}
  zero_mem' := .of_forall fun n => ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩

  add_mem' h k := (h.and k).mono fun n ⟨h,k⟩ =>
    ⟨add_mem h.1 k.1, by rw [map_add]; exact add_mem h.2 k.2⟩
  smul_mem' _ _ h := h.mono fun n h =>
    ⟨Submodule.smul_mem _ _ h.1, by rw [map_smul]; exact Submodule.smul_mem _ _ h.2⟩

private def zone (S : ℕ → Zone K) : Zone K :=
  fun i j => limD (fun n => S n i j)

theorem d_join {i j k} {x : K.edge j k} (y : K.edge i j) {t} (hx : Deg t x) :
    (K.duo i k).d (K.join x y) =
      K.join ((K.edge _ _).d x) y + sign t • K.join x ((K.edge _ _).d y) :=
  Ch.d_joinDuo (fun j => K.edge j k) (K.edge i) j hx y

theorem d_reduced {i j} {a : K.edge i j} {t} (ha : Deg t a) :
    (K.duo i j).d (K.reduced a) = K.reduced ((K.edge i j).d a) := by
  rw [K.reduced_eq,K.reduced_eq,map_sub,map_sub,K.delta.d,d_join _ (K.deg_point j),d_join _ ha,
      K.d_point,K.d_point,map_zero,map_zero,LinearMap.zero_apply,zero_add,sign_zero,one_smul,
      smul_zero,add_zero]

variable (S : ℕ → Zone K)

private theorem lspan (i k) :
    K.reducedSpan (zone S) i k ≤ limD (fun n => K.reducedSpan (S n) i k) := by
  apply PreShape.reducedSpan_le
  intro j x y _ _ hx ex sx hy ey sy
  refine ((Filter.Eventually.and sx sy)).mono ?_
  rintro n ⟨⟨p,q⟩,⟨r,s⟩⟩

  refine ⟨PreShape.join_mem hx ex p hy ey r, ?_⟩
  rw [d_join _ hx]
  exact add_mem (PreShape.join_mem hx.d (K.eps_d _) q hy ey r)
    (Submodule.smul_mem _ _ (PreShape.join_mem hx ex p hy.d (K.eps_d _) s))

theorem eventually_mem (pt : ∀ n i, K.point i ∈ S n i i)
    (step : ∀ n, Advance (S n) (S (n+1))) {i j} (a : K.edge i j) :
    ∀ᶠ n in atTop, a ∈ S n i j := by
  induction a using K.edge_induction with
  | point => exact .of_forall fun _ => Submodule.smul_mem _ _ (pt ..)
  | add _ _ _ _ h k => exact (h.and k).mono fun _ ⟨x,y⟩ => add_mem x y
  | ker _ _ _ a _ e =>
    suffices a ∈ zone S _ _ from Filter.Eventually.mono this fun _ h => h.1
    refine K.conil (zone S) ?_ _ _ a e
    intro i j t b hb eb hr
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lspan S i j hr)
    have d (n) (l : N ≤ n) : (K.edge i j).d b ∈ S (n+1) i j := by
      refine step n ⟨hb.d,K.eps_d _,pt _,?_,?_⟩
      · rw [Ch.dd]; exact zero_mem _
      · rw [← d_reduced hb]
        exact (hN n l).2
    apply eventually_atTop.mpr
    use N+2
    rintro (_|_|n) l
    · omega
    · omega
    refine ⟨step (n+1) ⟨hb,eb,pt _,d n (by omega),(hN (n+1) (by omega)).1⟩,
      d _ (by omega)⟩

end Cell
end OAI.NumberTheory.Langlands.DG
