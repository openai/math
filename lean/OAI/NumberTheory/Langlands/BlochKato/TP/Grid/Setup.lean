module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Fresh
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Screen
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Negligible

/-!
# Obtaining exact viewing screens by fresh substitution
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}

namespace Space

def mesh (s : Space P S) (w : RowsOf I ℝ) (r : Air P S) : Mesh I P :=
  fun n i ↦ s.grid (r n) (w n i)

def widths (s : Space P S) (x : ℕ) (d : Plan P S I) : RowsOf I ℝ :=
  fun n i ↦ s.bed.w (d n i) x

namespace OK

variable [IsOrderedAddMonoid P] {s : Space P S}
variable (ok : s.OK)
include ok

variable {w : RowsOf I ℝ} {r : Air P S}

theorem mesh_ready {n : ℕ} (j : Expand (s.mesh w r) n) : s.Ready (r n) j.m :=
  (ok.venue ..).ready j.mem

theorem mesh_price (n : ℕ) (i : I n) : s.price (s.mesh w r n i) = max (w n i) 0 :=
  (ok.venue ..).price

theorem mesh_exact (x : ℕ) {d : Plan P S I} (hd : s.Tall d) (r : Air P S) :
    s.Exact x d (s.mesh (s.widths x d) r) :=
  hd.mono fun n h i ↦ (ok.mesh_price n i).trans (max_eq_left ((h i).2 x))

theorem mesh_nets : Nets (s.mesh w r) :=
  Eventually.of_forall fun _ _ ↦ (ok.venue ..).apart

end OK
end Space

namespace System.OK

variable {X : World P S} {A : System X}
variable [IsOrderedAddMonoid P]
variable (ok : A.OK)
include ok

/-- Freshly: any two-step substitution producing slim targets gives a screen.
`d` is fixed before taking the fresh limit. The proof sums leak bounds;
the cell count is not a factor because the horizontal prices sum to a
quantity specified before taking that limit. -/
theorem setup (hI : ∀ n, Finite (I n)) (x y : ℕ) (w : RowsOf I ℝ)
    {d : Plan P S I} (hd : X.s.Tall d) :
    ∀ᶠ r in fresh P S, ∀ c : Plan P S (Expand (X.s.mesh w r)),
      (∀ᶠ n in Scale.uf.f, ∀ j : Expand (X.s.mesh w r) n,
        (A.stage n).Bridge x y j.m (d n j.i) (c n j) ((r n).ε + (r n).ε) ∧
        X.s.slim x j.m (c n j) = c n j) →
      A.Screen x d c := by
  let f (n : ℕ) (i : I n) := (A.stage n).rate x y (d n i)
  let b (n : ℕ) := ∑ᶠ i, max (w n i) 0 * f n i
  choose δ hδ tiny using fun n ↦ X.tiny_throttle (ok.finite n) (b n + b n)
  filter_upwards [fresh_precision δ hδ,
    fresh_avoid S hI (fun n i ↦ (d n i).1 x)] with r hr hav c hc
  have ht : ∀ᶠ n in Scale.uf.f, ∀ j, X.s.Thin x j.m (c n j) := by
    filter_upwards [hd, hc] with n hd hc j
    rw [← (hc j).2]
    exact ok.space.slim_thin ((hc j).1.shape.broad (hd _).broad)
      (ok.space.mesh_ready j).nonneg
  refine ⟨⟨hd, ok.space.mesh_nets, Eventually.of_forall fun n j ↦
    (ok.space.mesh_ready j).fresh (hav n j.i), ht, ?_⟩, X.tiny_eq ?_⟩
  · filter_upwards [ht, hc] with n ht hc j
    exact ⟨(ht j).high, (ht j).width, (hc j).1.shape.symm.width⟩
  filter_upwards [hd, hc] with n hd hc
  have hb : b n = ∑ᶠ j : Expand (X.s.mesh w r) n, X.s.bed.pole j.m * f n j.i := by
    rw [Space.spot_finsum]
    exact finsum_congr fun i ↦ by rw [ok.space.mesh_price]
  refine ⟨_, ?_, tiny n _ (r n).pos.le (hr n)⟩
  rw [add_mul, ← mul_add, hb, finsum_mul]
  exact Near.pi fun j ↦ (hc j).1.near (hd _).broad

end System.OK

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
