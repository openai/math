module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.Mosaic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
public import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPSupport

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary

open Langlands

open Set Filter _root_.MeasureTheory Langlands.TimeGroup Multiplicative
open scoped Topology NNReal

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-! ## Generating multi-profiles by sufficiently narrow strips and closure. -/

section

theorem strip_cell (c : Cell G) (a : ℝ) :
    c.strip a = strip (arc c) (patch c) a.toNNReal := by
  unfold Cell.strip strip
  congr 1
  exact (rect_eq c).symm

theorem narrow_fine {δ : ℝ} (hd : 0 < δ) : Cell.Fine (fun c : Cell G => Narrow δ (arc c)) := by
  intro z
  let t := z.1.toAdd
  refine ⟨_, (continuous_fst.toAdd.continuousAt (x := z))
    (Ioo_mem_nhds (show t - δ/2 < t by linarith) (show t < t + δ/2 by linarith)), ?_⟩
  intro c hc
  obtain ⟨⟨u, g⟩, hm⟩ := c.nonempty
  rw [← rect_eq c] at hm hc
  have h (x) (hx : x ∈ (arc c).set) : x ∈ Ioo (t-δ/2) (t+δ/2) :=
    hc (a := (ofAdd x, g)) (subset_closure ⟨hx, hm.2⟩)
  intro x hx y hy
  linarith [(h x hx).1, (h y hy).2]

section

variable [T2Space G] [SecondCountableTopology G]

theorem generate_single {P : MP G ι → Prop}
    (zero : P 0) (sup : ∀ u v, P u → P v → P (u ⊔ v))
    (closed : IsClosed {u | P u}) (i : ι)
    (narrow : ∀ A : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ c : Cell G, Narrow δ (arc c) →
      ∀ a ≤ A, P (.single i (strip (arc c) (patch c) a)))
    (f : Profile G) : P (.single i f) := by
  apply closed.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨A, hA⟩ := f.bdd
  obtain ⟨δ, hd, n⟩ := narrow A.toNNReal
  obtain ⟨p, hp, e⟩ := StripPack.exists_sample f (narrow_fine hd) he
  refine ⟨.single i p.profile, ?_, by rwa [MP.dist_single, dist_comm]⟩
  rw [p.profile_eq_sup]
  change P (.single i _)
  refine Finset.sup_induction (p := fun v => P (.single i v)) ?_ ?_ ?_
  · change P (.single i 0)
    rwa [Finsupp.single_zero]
  · intro u hu v hv
    have : Finsupp.single i (u ⊔ v) = Finsupp.single i u ⊔ Finsupp.single i v :=
      eq_of_forall_ge_iff fun _ => by simp only [sup_le_iff, Finsupp.single_le_iff]
    rw [this]
    exact sup _ _ hu hv
  · intro j _
    obtain ⟨hc, x, _, hx⟩ := hp j
    rw [Strip.profile, strip_cell, hx]
    exact n _ hc _ (Real.toNNReal_le_toNNReal ((le_abs_self _).trans (hA x)))

theorem generate {P : MP G ι → Prop}
    (zero : P 0) (sup : ∀ u v, P u → P v → P (u ⊔ v))
    (closed : IsClosed {u | P u})
    (narrow : ∀ i : ι, ∀ A : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ c : Cell G, Narrow δ (arc c) →
      ∀ a ≤ A, P (.single i (strip (arc c) (patch c) a)))
    (u : MP G ι) : P u :=
  MP.support_induction u zero sup (fun i _ => generate_single zero sup closed i (narrow i) _)

end

/-- Singleton group cells have full label patch. -/
theorem patch_unit (c : Cell Unit) : patch c = ⊤ := by
  obtain ⟨x, hx⟩ := c.nonempty
  rw [← rect_eq c] at hx
  exact Patch.ext (Subset.antisymm (subset_univ _) (fun _ _ => hx.2))

variable (G)

theorem inflate_zero : inflate G (0 : MP Unit ι) = 0 := by ext; rfl

theorem inflate_sup (f g : MP Unit ι) : inflate G (f ⊔ g) = inflate G f ⊔ inflate G g := by
  ext; rfl

theorem inflate_mass (f : MP Unit ι) : (inflate G f).mass = f.mass := by
  rw [MP.mass_eq_sum (s := f.support) (by unfold inflate; exact Finsupp.support_mapRange),
    MP.mass_eq_sum (f := f) subset_rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Profile.mass_pull (f i) (H := G) 1 (fun _ => ⟨1, rfl⟩)

theorem inflate_isometry : Isometry (inflate G (ι := ι)) := by
  refine Isometry.of_dist_eq fun f g => ?_
  have inf_eq : inflate G f ⊓ inflate G g = inflate G (f ⊓ g) := by ext; rfl
  rw [MP.dist_eq_mass_sup_sub_inf, ← inflate_sup, inf_eq, inflate_mass, inflate_mass,
    MP.dist_eq_mass_sup_sub_inf]

theorem inflate_strip (i : ι) (J : Arc) (a : ℝ≥0) :
    inflate G (.single i (strip J ⊤ a)) = .single i (strip J ⊤ a) := by
  erw [inflate, Finsupp.mapRange_single]
  rfl

/-- Multi-profiles independent of label are inflations. -/
theorem exists_inflate (f : MP G ι) (h : ∀ i x y z, f i (x, y) = f i (x, z)) :
    ∃ g, inflate G g = f := by
  refine ⟨f.mapRange (fun p => p.pull 1) rfl, ?_⟩
  ext i ⟨x, y⟩
  exact h i x 1 y

theorem inflate_pulse : ∃ c : Cell G, ∀ f : MP G ι, (∀ i, ∃ a, f i = c.strip a) →
    ∃ g, inflate G g = f := by
  let c : Cell G :=
    ⟨(toAdd ⁻¹' Ioo (-1) 1) ×ˢ univ, ⟨_, _, _, isOpen_univ, .univ, rfl⟩,
      ⟨(ofAdd 0, 1), by show ((-1 : ℝ) < 0 ∧ (0:ℝ)<1) ∧ True; norm_num⟩⟩
  refine ⟨c, fun f h => exists_inflate G f ?_⟩
  intro i x y z
  obtain ⟨a, e⟩ := h i
  rw [e]; rfl

end

/-! ## Closure and extension. -/


variable {S : RankPP Mat} {d : ℝ}

namespace Wire

variable (W : Wire G ι S d)

/-- Closed graph. -/
def Holds (x : Duo G ι S) : Prop := x ∈ closure {x | W.Safe x}

variable {W} {x y : Duo G ι S}

theorem Safe.holds (f : W.Safe x) : W.Holds x := subset_closure f

private theorem extend₂ (P : Duo G ι S → Duo G ι S → Prop)
    (f : W.Holds x) (g : W.Holds y) (cl : IsClosed {p : Duo G ι S × Duo G ι S | P p.1 p.2})
    (h : ∀ x y, W.Safe x → W.Safe y → P x y) : P x y := by
  have hp : (x, y) ∈ closure ({x | W.Safe x} ×ˢ {x | W.Safe x}) :=
    by rw [closure_prod_eq]; exact ⟨f, g⟩
  refine closure_minimal ?_ cl hp
  exact fun _ hxy => h _ _ hxy.1 hxy.2

theorem Holds.pass (f : W.Holds x) (g : W.Holds y) : Pass d x y := by
  refine extend₂ (Pass d) f g ?_ (fun _ _ => Safe.pass)
  exact isClosed_le (continuous_const.mul (continuous_gap.comp
      (continuous_fst.snd.prodMk continuous_snd.snd)))
    (MP.continuous_mass.comp (continuous_fst.fst.sub continuous_snd.fst))

theorem Holds.sup (f : W.Holds x) (g : W.Holds y) : W.Holds (x ⊔ y) := by
  let := RankMetric.topologicalLattice (S.pred Mat.one)
  have : ContinuousSup (Duo G ι S) :=
    ⟨(continuous_fst.fst.sup continuous_snd.fst).prodMk (continuous_fst.snd.sup continuous_snd.snd)⟩
  exact extend₂ (fun x y => W.Holds (x ⊔ y)) f g (isClosed_closure.preimage continuous_sup)
    (fun _ _ a b => (a.sup b).holds)

theorem dist_bound (hd : 0 < d) (f : Pass d x y) (g : Pass d y x) :
    dist x.2 y.2 ≤ d⁻¹ * dist x.1 y.1 := by
  rw [le_inv_mul_iff₀ hd, dist_eq_rdist, rdist, mul_add, MP.dist_eq_mass_sub_add]
  exact add_le_add f g

theorem Holds.unique (hd : 0 < d) {u} {p q}
    (f : W.Holds (u, p)) (g : W.Holds (u, q)) : p = q := by
  have h : dist p q ≤ d⁻¹ * dist u u := dist_bound hd (f.pass g) (g.pass f)
  simpa using h

theorem continuous_of_pass (hd : 0 < d) {p : MP G ι → S.pred Mat.one}
    (h : ∀ u v, Pass d (u, p u) (v, p v)) : Continuous p := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨d⁻¹, by positivity⟩) ?_).continuous
  exact fun u v => dist_bound hd (h u v) (h v u)

variable (W)

theorem holds_closed [CompleteSpace (S.pred Mat.one)] (hd : 0 < d) :
    IsClosed {u | ∃ p, W.Holds (u, p)} := by
  apply IsSeqClosed.isClosed
  intro u v h huv
  choose p hp using h
  have lim : CauchySeq p := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have k := (cauchySeq_iff_tendsto_dist_atTop_0.mp huv.cauchySeq).const_mul d⁻¹
    rw [mul_zero] at k
    refine squeeze_zero (fun _ => dist_nonneg) ?_ k
    intro n
    exact dist_bound hd ((hp _).pass (hp _)) ((hp _).pass (hp _))
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete lim
  exact ⟨q, isClosed_closure.mem_of_tendsto (huv.prodMk_nhds hq) (.of_forall hp)⟩

theorem holds_total [CompleteSpace (S.pred Mat.one)] [T2Space G] [SecondCountableTopology G]
    (hd : 0 < d) (u : MP G ι) : ∃ p, W.Holds (u, p) := by
  refine generate ⟨_, W.safe_empty.holds⟩ ?_ (W.holds_closed hd) ?_ u
  · rintro v w ⟨_, f⟩ ⟨_, g⟩
    exact ⟨_, f.sup g⟩
  · intro i A
    obtain ⟨δ, pos, h⟩ := W.narrow A
    exact ⟨δ, pos, fun c hc a ha => ⟨_, (W.safe_tag hd (h i _ hc a ha) _).holds⟩⟩

theorem scalar_cont (hd : 0 < d) : Continuous W.scalar := by
  refine continuous_of_pass hd (fun u v => ?_)
  change d * gap (W.scalar u) (W.scalar v) ≤ (u-v).mass
  rw [gap_eq, ← W.scalar_sup, mul_sub, RankPP.rk_eq, RankPP.rk_eq,
    W.scalar_len, W.scalar_len, MP.mass_sup]
  rcases le_total d v.mass with h | h
  · rw [min_eq_left h]
    linarith [min_le_left d ((u-v).mass + v.mass), MP.mass_nonneg (u-v)]
  · rw [min_eq_right h]
    exact sub_le_iff_le_add.mpr (min_le_right ..)

theorem scalar_zero (hd : 0 < d) : W.scalar 0 = ⊥ := by
  by_contra ne
  have lt := mul_lt_mul_of_pos_left (rk_strictMono (bot_le.lt_of_ne (Ne.symm ne))) hd
  rw [S.rk_bot, mul_zero, S.rk_eq, W.scalar_len, MP.mass_zero, min_eq_right hd.le] at lt
  exact lt.false

theorem holds_scalar (hd : 0 < d) (f : MP Unit ι) :
    W.Holds (inflate G f, W.scalar f) := by
  refine generate (P := fun v => W.Holds (inflate G v, W.scalar v)) ?_ ?_ ?_ ?_ f
  · rw [inflate_zero, W.scalar_zero hd]
    exact W.safe_empty.holds
  · intro v w hv hw
    rw [inflate_sup, W.scalar_sup]
    exact hv.sup hw
  · exact isClosed_closure.preimage ((inflate_isometry G).continuous.prodMk (W.scalar_cont hd))
  · intro i A
    obtain ⟨δ, pos, h⟩ := W.narrow A
    refine ⟨δ, pos, fun c hc a ha => ?_⟩
    rw [patch_unit, inflate_strip, ← W.full (h i _ hc a ha)]
    exact (W.safe_tag hd (h i _ hc a ha) _).holds

/-- Any total section has the partial interpolation laws. -/
theorem prep (hd : 0 < d) (p : MP G ι → S.pred Mat.one) (h : ∀ u, W.Holds (u, p u)) :
    UnitPrep S d p where
  sup u v := (h _).unique hd ((h u).sup (h v))
  zero := (h _).unique hd W.safe_empty.holds
  short u v := (h u).pass (h v)
  pulse := by
    obtain ⟨c, hc⟩ := inflate_pulse (ι := ι) G
    refine ⟨c, fun u hu le => ?_⟩
    obtain ⟨f, rfl⟩ := hc u hu
    rw [(h _).unique hd (W.holds_scalar hd f), W.scalar_len, ← inflate_mass G, min_eq_right le]

end Wire

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary
