module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent

/-!
# Hot wire blocks and label matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type}

/-! ## Models -/

namespace Block

abbrev shape (u : I → ℕ) (e : I → ℝ) : Block I :=
  ⟨fun i => (Box.model (Fin (u i))).box,e⟩

lemma card_shape (u : I → ℕ) (e) (i) :
    Nat.card ((shape u e).box i).Ix = u i := by
  change Nat.card (Box.model (Fin (u i))).box.Ix = _
  rw [Nat.card_congr (Box.model (Fin (u i))).index, Nat.card_fin]

end Block

/-! ## Sized wires with known duration -/

/-- Duration and mass between 1 and exp c. -/
structure Hot (t : Timer I) (X : Block I) (τ c : ℝ) : Prop where
  size : ∀ᶠ i in t.fl, Nat.card (X.box i).Ix * exp (-X.energy i) ∈ Set.Icc 1 (exp c)
  tendsto : Tendsto (fun i => X.energy i / t.N i ^ 2) t.fl (𝓝 τ)

namespace Hot

variable {τ c : ℝ}

lemma shape {t : Timer I} {u : I → ℕ} {e : I → ℝ}
    (s : ∀ᶠ i in t.fl, 0 < u i ∧ log (u i) ∈ Set.Icc (e i) (e i + c))
    (l : Tendsto (fun i => e i / t.N i ^ 2) t.fl (𝓝 τ)) :
    Hot t (.shape u e) τ c := by
  refine ⟨?_,l⟩
  filter_upwards [s] with i hi
  rw [Block.card_shape u e]
  obtain ⟨hp,h,g⟩ := hi
  rw [← exp_log (Nat.cast_pos.mpr hp), ← exp_add]
  exact ⟨one_le_exp (by linarith), exp_le_exp.mpr (by linarith)⟩

variable {t : Timer I} {X : Block I}

lemma valid (h : Hot t X τ c) : X.Valid t := by
  refine ⟨size_iff.mpr ⟨_,_,one_pos,h.size⟩,τ+1,?_⟩
  filter_upwards [h.tendsto.eventually (gt_mem_nhds (lt_add_one τ))] with i hi
  exact (div_le_iff₀ (pow_pos (t.N_pos i) 2)).mp (le_of_lt hi)

lemma duration (h : Hot t X τ c) : t.duration X.energy = τ :=
  h.tendsto.limUnder_eq

lemma mass {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
    (w : World I C H) (h : Hot w.t X τ c) (x : H) :
    w.mass (X.rack x) ∈ Set.Icc 1 (exp c) := by
  have v : w.Valid (X.rack x) := h.valid
  apply isClosed_Icc.mem_of_tendsto v.size_limit
  filter_upwards [h.size] with i hi
  change w.k.rank ((X.box i).obj C) * _ ∈ _
  rw [w.k.rank_box]
  exact hi

end Hot

/-! ## Families of matrices -/

abbrev Masks (U V : Block I) (L : Label I) :=
  ∀ i, L i → Matrix (V.box i).Ix (U.box i).Ix ℚ

namespace Masks

abbrev map (C : Ac.{0}) [Tensor C] [QLinear C]
    {U V} {L : Label I} (m : Masks U V L) (i) (l : L i) :=
  (U.box i).mat C (V.box i) (m i l)

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} {U V : Block I} {L : Label I}

abbrev offer (m : Masks U V L) (x : H × ℝ) (r : ℝ) : Offer C H L where
  src := U.rack x.1
  tgt := V.rack x.1
  rate := r
  bill := x.2 * r
  run := m.map C

lemma legal (m : Masks U V L) (x : H × ℝ) {r} {t : Timer I} (k : Kit C)
    (a : U.Valid t) (b : V.Valid t) (h : Rate t (V.energy - U.energy) r) :
    (m.offer x r).Legal t k :=
  Offer.legal_free ⟨a,b,h⟩ (.of_forall fun _ _ => k.free_mat ..)

end Masks

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
