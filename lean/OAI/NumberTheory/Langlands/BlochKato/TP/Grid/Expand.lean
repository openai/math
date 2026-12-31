module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Kernel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Space.Volume
import Mathlib.Data.Fintype.BigOperators

/-!
# Cell expansion
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal


/-- A cell of an expansion. -/
@[ext]
structure Spot {I P : Type} (g : I → Finset P) where
  i : I
  m : P
  mem : m ∈ g i

namespace Spot

variable {I P : Type} (g : I → Finset P)

def sigmaEquiv : (Σ i, ↥(g i)) ≃ Spot g where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun j := ⟨j.i, j.m, j.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite I] : Finite (Spot g) := Finite.of_equiv _ (sigmaEquiv g)

theorem finsum [Finite I] {V : Type} [AddCommMonoid V] (f : Spot g → V) :
    ∑ᶠ j, f j = ∑ᶠ i, ∑ m : g i, f ⟨i, m, m.2⟩ := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (Spot g)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← (sigmaEquiv g).sum_comp,
    Fintype.sum_sigma]
  rfl

end Spot

abbrev RowsOf (I : ℕ → Type) (Z : Type) := ∀ n, I n → Z
abbrev Mesh (I : ℕ → Type) (P : Type) := RowsOf I (Finset P)

variable {I : ℕ → Type}

abbrev Expand {P : Type} (g : Mesh I P) (n : ℕ) := Spot (g n)

def onSpots {P Z : Type} (g : Mesh I P) (d : RowsOf I Z) : RowsOf (Expand g) Z :=
  fun n j ↦ d n j.i

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]
variable {s : Space P S}

namespace Space

theorem spot_finsum {I : Type} [Finite I] (g : I → Finset P) (f : I → ℝ) :
    (∑ᶠ j : Spot g, s.bed.pole j.m * f j.i) = ∑ᶠ i, s.price (g i) * f i := by
  rw [Spot.finsum]
  apply finsum_congr
  intro i
  rw [price, Finset.sum_mul]
  exact Finset.sum_attach (g i) (fun m ↦ s.bed.pole m * f i)

theorem sum_le {I : Type} [Finite I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    ∑ᶠ i, f i ≤ ∑ᶠ i, g i := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum (fun _ _ ↦ h _)

abbrev Focused (d : Plan P S I) :=
  ∃ a : Finset ℕ, ∀ᶠ n in Scale.uf.f, ∀ i, (d n i).axes ⊆ a

variable [PartialOrder S] [Turn S]

/-- A high cell agrees in widths off one axis. -/
structure Slice (s : Space P S) (x : ℕ) (d : Twist P S) (m : P) (c : Twist P S) : Prop where
  high : s.High c
  width : s.bed.w c x = s.bed.pole m
  rest (i : ℕ) : i ≠ x → s.bed.w c i = s.bed.w d i

abbrev Slices (s : Space P S) (x : ℕ) (d : Plan P S I) {g : Mesh I P}
    (c : Plan P S (Expand g)) :=
  ∀ᶠ n in Scale.uf.f, ∀ j, s.Slice x (d n j.i) j.m (c n j)

abbrev Cheap (s : Space P S) (x : ℕ) (d : Plan P S I) (g : Mesh I P) :=
  ∀ᶠ n in Scale.uf.f, ∀ i, s.price (g n i) ≤ s.bed.w (d n i) x

abbrev Exact (s : Space P S) (x : ℕ) (d : Plan P S I) (g : Mesh I P) :=
  ∀ᶠ n in Scale.uf.f, ∀ i, s.price (g n i) = s.bed.w (d n i) x

variable {x : ℕ} {d : Plan P S I} {g : Mesh I P} {c : Plan P S (Expand g)}

theorem Exact.cheap (h : s.Exact x d g) : s.Cheap x d g :=
  h.mono fun _ h i ↦ (h i).le

theorem Slices.tall (h : s.Slices x d c) : s.Tall c :=
  h.mono fun _ h i ↦ (h i).high

namespace OK

variable [Lattice P]
variable (ok : s.OK)
include ok

theorem qp_of_le {v : ℕ → ℝ} (hv : Scale.QP' v) (hle : s.total d ≤ᶠ[Scale.uf.f] v) :
    Scale.QP' (s.total d) :=
  Scale.QP.mono hv ((Scale.uf.cls_le (fun _ ↦ 0) _).mpr
    (Eventually.of_forall fun _ ↦ finsum_nonneg fun _ ↦ ok.vol_nonneg _))
    ((Scale.uf.cls_le ..).mpr hle)

theorem good_narrow {e : Plan P S I} (hd : s.Good d) (he : s.Tall e) (hf : Focused e)
    (hw : ∀ᶠ n in Scale.uf.f, ∀ i j, s.bed.w (e n i) j ≤ s.bed.w (d n i) j) :
    s.Good e := by
  refine ⟨hd.finite, he, hf, ok.qp_of_le hd.qp (hw.mono fun n h ↦ ?_)⟩
  have := hd.finite n
  exact sum_le fun i ↦ ok.vol_le (h i)

theorem slices_cost (n : ℕ) [Finite (I n)]
    (hc : ∀ j : Expand g n, s.Slice x (d n j.i) j.m (c n j)) :
    s.total c n = ∑ᶠ i, s.price (g n i) * s.frame (d n i) {x} := by
  rw [← spot_finsum (f := fun i ↦ s.frame (d n i) {x})]
  refine finsum_congr fun j ↦ ?_
  rw [ok.peel_vol (hc j).high x, (hc j).width]
  exact congrArg _ (frame_eq fun i hi ↦ (hc j).rest i (by simpa using hi))

theorem slices_total (hd : s.Good d) (hc : s.Slices x d c) (hp : s.Exact x d g) :
    s.total c =ᶠ[Scale.uf.f] s.total d := by
  filter_upwards [hd.high, hc, hp] with n high hc hp
  have := hd.finite n
  rw [ok.slices_cost n hc]
  exact finsum_congr fun i ↦ by rw [ok.peel_vol (high i) x, hp i]

theorem slices_good (hd : s.Good d) (hc : s.Slices x d c) (hf : Focused c)
    (hp : s.Cheap x d g) : s.Good c := by
  have := hd.finite
  refine ⟨fun n ↦ inferInstance, hc.tall, hf, ok.qp_of_le hd.qp ?_⟩
  filter_upwards [hd.high, hc, hp] with n high hc hp
  rw [ok.slices_cost n hc]
  refine sum_le fun i ↦ ?_
  rw [ok.peel_vol (high i) x]
  exact mul_le_mul_of_nonneg_right (hp i) (ok.frame_nonneg ..)

end OK
end Space

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
