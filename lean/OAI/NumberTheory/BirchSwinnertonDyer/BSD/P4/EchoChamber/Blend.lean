module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Listen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Pi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.BoxPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank

/-!
# Ringing finite products and boxes

The same argument covers both, using grading degree zero for pi.
Here is why damping works even though we only assumed the entry
extensions to have weight zero:

* On each component we can use rank shrinkage for the cost.
* At high degree the component dimension has stretched decay.
* Thus we get weight gain linear in the degree.
* After sandwiching between projections and inclusions, can sum
  and get outer weight zero by graded summation.

This sum constructs the required extension on the box. No continuity
in the external factor itself is needed.
-/

public section
noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.P3.Vol

namespace BSD.P4.EchoChamber

open Probe Probe.RAb SharedCat

attribute [local irreducible] Adic.Hat Frac.functor

variable {P : Probe.{0}} [P.Saturated]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Common properties of pi and boxes. -/
structure Blend {K : Type} (F : K → Lat P) (X : Lat P) where
  ι (j : K) : F j ⟶ X
  π (j : K) : X ⟶ F j
  ι_int (j) : (ι j).Integral
  π_int (j) : (π j).Integral
  ι_cost (j) : ocost (ι j).arch 0 = 0
  π_cost (j) : ocost (π j).arch 0 = 0
  unit (j) : ι j ≫ π j = 𝟙 _
  off {j k} : j ≠ k → ι j ≫ π k = 0
  src {D : P.RAb} {f g : X.disc ⟶ D} :
    (∀ j, (ι j).disc (ι_int j) ≫ f = (ι j).disc (ι_int j) ≫ g) → f = g
  tgt {D : P.RAb} {v} {f g : D ⟶ X.realize v} :
    (∀ j, f ≫ (π j).realize v = g ≫ (π j).realize v) → f = g

variable {K : Type} {F : K → Lat P} {W X Y : Lat P}

namespace Blend

omit [P.Saturated] in
private lemma disc_id {f : X ⟶ X} (hf : f.Integral) (h : f = 𝟙 X) :
    f.disc hf = 𝟙 _ := by subst f; simp

private def pi (F : K → Lat P) [Fintype K] : Blend F (Lat.pi F) where
  ι := Lat.ι F
  π := Lat.π F
  ι_int := Lat.integral_ι F
  π_int := Lat.integral_π F
  ι_cost j := Ban.ocost_ι _ j
  π_cost j := Ban.ocost_π _ j
  unit := Lat.ι_π_self F
  off := Lat.ι_π_ne F
  src {_ f g} h := by
    have e := Lat.sum_disc Finset.univ (fun j => Lat.π F j ≫ Lat.ι F j)
      (fun _ => (Lat.integral_π ..).comp (Lat.integral_ι ..))
    rw [disc_id _ (Lat.pi_total F)] at e
    rw [← Category.id_comp f, ← Category.id_comp g, e, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Lat.comp_disc (Lat.integral_π ..) (Lat.integral_ι ..), Category.assoc, Category.assoc, h]
  tgt {_ v f g} h := by
    rw [← Category.comp_id f, ← Category.comp_id g, ← Lat.id_realize, ← Lat.pi_total,
      Lat.sum_realize, Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Lat.comp_realize, ← Category.assoc, ← Category.assoc, h]

private def box (b : Lat.HasBox F) : Blend F (Lat.box F b) where
  ι := Lat.boxι F b
  π := Lat.boxπ F b
  ι_int := Lat.integral_boxι F b
  π_int := Lat.integral_boxπ F b
  ι_cost := Lat.ocost_boxι F b
  π_cost := Lat.ocost_boxπ F b
  unit := Lat.boxι_boxπ_self F b
  off := Lat.boxι_boxπ_ne F b
  src h := by
    simp only [Lat.boxι_disc] at h
    exact Sigma.hom_ext _ _ h
  tgt {_ v} _ _ h := by
    cases v with
    | finite p => exact Lat.boxπ_adic_ext F b p h
    | infinite w => exact Bounded.ext _ h

private def console [Countable K] (b : Blend F X) (c : ∀ j, Console W (F j)) :
    Console W X where
  ports := (j : K) × (c j).ports
  col p := (c p.1).col p.2 ≫ b.ι p.1
  ci p := ((c p.1).ci p.2).comp (b.ι_int _)
  disc_ext h := by
    refine b.src (fun j => (c j).disc_ext (fun k => ?_))
    rw [← Category.assoc, ← Category.assoc, ← Lat.comp_disc]
    exact h ⟨j, k⟩
  taps := (j : K) × (c j).taps
  row p := b.π p.1 ≫ (c p.1).row p.2
  ri p := (b.π_int _).comp ((c p.1).ri p.2)
  row_ext h := by
    refine b.tgt (fun j => (c j).row_ext (fun k => ?_))
    rw [Category.assoc, Category.assoc, ← Lat.comp_realize]
    exact h ⟨j, k⟩

private def signal (b : Blend F X) (y : ∀ j, (F j).arch ⟶ (F j).arch)
    (j : K) : X.arch ⟶ X.arch :=
  (b.π j).arch ≫ y j ≫ (b.ι j).arch

private lemma response (b : Blend F X) (y : ∀ j, (F j).arch ⟶ (F j).arch)
    (hy : Summable (b.signal y)) (j : K) :
    (b.ι j).arch ≫ (∑' k, b.signal y k) = y j ≫ (b.ι j).arch := by
  have hs := hy.hasSum.map (Preadditive.leftComp X.arch (b.ι j).arch)
    (show Continuous (fun f : X.arch ⟶ X.arch => (b.ι j).arch ≫ f) from
      continuous_cost_comp continuous_const continuous_id)
  change HasSum (fun k => (b.ι j).arch ≫ b.signal y k) ((b.ι j).arch ≫ _) at hs
  rw [← hs.tsum_eq, tsum_eq_single j]
  · rw [signal, ← Category.assoc, ← Lat.comp_arch, b.unit, Lat.id_arch, Category.id_comp]
  · intro k h
    rw [signal, ← Category.assoc, ← Lat.comp_arch, b.off h.symm, Lat.zero_arch, zero_comp]

private lemma hears [Countable K] (b : Blend F X) (c : ∀ j, Console W (F j))
    (y : ∀ j, (F j).arch ⟶ (F j).arch) (hy : Summable (b.signal y))
    (x : W.arch.obj ⟶ W.arch.obj)
    (h : ∀ j, (c j).Hears (.infinite default) x (y j).hom) :
    (b.console c).Hears (.infinite default) x (∑' j, b.signal y j).hom := by
  let v := Place.infinite (K := ℚ) default
  rintro ⟨j, k⟩
  change ((c j).col k ≫ b.ι j).realize v ≫ _ = x ≫ ((c j).col k ≫ b.ι j).realize v
  have e : (b.ι j).realize v ≫ (∑' j, b.signal y j).hom = (y j).hom ≫ (b.ι j).realize v :=
    congrArg Ban.Hom.hom (b.response y hy j)
  rw [Lat.comp_realize, Category.assoc, e, ← Category.assoc, h j k, Category.assoc]

variable {I : Type} {u : I → ℝ} {J : I → Type} {G : Grading u J}

private lemma gain {A : Sigma J → Lat P}
    (d : G.Decays (fun p => ENNReal.ofReal (A p).dim))
    {y : ∀ p, (A p).arch ⟶ (A p).arch} (hy : Weight G.cost (fun _ => 0) y) :
    Weight G.param (G.decay (fun _ => 0)) y := by
  let δ (p : Sigma J) : ℝ := G.deg p.1 p.2
  have aδ (p) : |δ p| = δ p := abs_of_nonneg (Nat.cast_nonneg _)
  have hy' : Weight (fun p => |u p.1| + |δ p|) (fun _ => 0) y := by simpa only [aδ]
  obtain ⟨q, hq⟩ := d
  suffices Weight (fun p => u p.1) (fun p => 0 - |δ p|) y by
    simpa only [aδ] using this.mono G.poly_base
  refine Weight.rank_gain (r := fun p => Ban.rk (y p)) hy'
    (fun p t r _ => Ban.ocost_shrink (y p) t r) q ?_
  intro p k hk h
  rw [aδ] at h
  apply (Ban.rk_le _).trans
  rw [← (A p).finite.ofReal_dim]
  have le : k ≤ |u p.1| + k := le_add_of_nonneg_left (abs_nonneg _)
  exact (hq p _ (hk.trans le) (le_add_of_nonneg_right (zero_le_one.trans hk)) h.le).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg le)))

private lemma resonates {A : ∀ i, J i → Lat P} {B : I → Lat P}
    (b : ∀ i, Blend (A i) (B i))
    (d : G.Decays (fun p => ENNReal.ofReal (A p.1 p.2).dim))
    (h : Resonates W G.cost (fun p => A p.1 p.2)) : Resonates W u B := by
  obtain ⟨c, hc⟩ := h
  have := G.countable
  refine ⟨fun i => (b i).console (fun j => c ⟨i, j⟩), ?_⟩
  filter_upwards [hc] with s hs x hx
  obtain ⟨y, wy, hy⟩ := hs x hx
  have wι : Weight G.param (fun _ => 0) (fun p => ((b p.1).ι p.2).arch) :=
    ScaledWeight.of_ocost_zero (fun p => (b p.1).ι_cost p.2)
  have wπ : Weight G.param (fun _ => 0) (fun p => ((b p.1).π p.2).arch) :=
    ScaledWeight.of_ocost_zero (fun p => (b p.1).π_cost p.2)
  let z (i) := (b i).signal (fun j => y ⟨i, j⟩)
  have wz : Weight G.param (G.decay (fun _ => 0)) (fun p => z p.1 p.2) :=
    (wπ.comp ((gain d wy).comp wι)).of_le (fun _ => by simp)
  exact ⟨_, Weight.tsum (F := z) G wz, fun i =>
    (b i).hears _ _ (Weight.summable (F := z) G wz i) x (fun j => hy ⟨i, j⟩)⟩

end Blend

variable {I : Type} {u : I → ℝ}

lemma Resonates.pi {J : I → Type} [∀ i, Fintype (J i)] {A : ∀ i, J i → Lat P}
    (hc : Moderate u (fun i => Fintype.card (J i)))
    (ha : Resonates W (fun p : Sigma J => u p.1) (fun p => A p.1 p.2)) :
    Resonates W u (fun i => Lat.pi (A i)) := by
  let G : Grading u J := {
    deg := fun _ _ => 0
    finite := fun _ _ => inferInstance
    moderate := by
      refine ((hc.comp Prod.fst).mono ((Poly.refl _).of_le'
        (fun p => le_add_of_nonneg_right (ell_nonneg _)))).of_le' (fun p => ?_)
      rw [abs_of_nonneg (Nat.cast_nonneg _), ← Nat.card_eq_fintype_card]
      exact Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective)
  }
  refine Blend.resonates (G := G) (fun i => Blend.pi (A i)) ?_ (ha.mono ?_)
  · refine ⟨Growth.const 1, fun p t _ _ h => ?_⟩
    change |(1:ℝ)| ≤ ((0 : ℕ) : ℝ) at h
    rw [abs_one, Nat.cast_zero] at h
    exact (not_le_of_gt zero_lt_one h).elim
  · exact (Poly.refl _).of_le' (fun p => le_add_of_nonneg_right (Nat.cast_nonneg _))

lemma Resonates.box {J : I → Type} {G : Grading u J} {A : ∀ i, J i → Lat P}
    (b : Lat.GoodBox G A)
    (ha : Resonates W G.cost (fun p => A p.1 p.2)) : Resonates W u b.box :=
  Blend.resonates (fun i => Blend.box (b.single i)) b.decay ha

lemma Natural.target_box {b : Lat.HasBox F} {f : X ⟶ Lat.box F b}
    (hp : ∀ i, Natural W (Lat.boxπ F b i))
    (hf : ∀ i, Natural W (f ≫ Lat.boxπ F b i)) : Natural W f := by
  have := b.countable
  exact target _ (fun _ => (Blend.box b).tgt) hp hf

lemma Natural.source_box {b : Lat.HasBox F} {f : Lat.box F b ⟶ Y}
    (hp : ∀ i, Natural W (Lat.boxι F b i))
    (hf : ∀ i, Natural W (Lat.boxι F b i ≫ f)) : Natural W f := by
  have := b.countable
  exact source _ (fun _ => detect _ (Blend.box b).ι_int (Blend.box b).src) hp hf

end BSD.P4.EchoChamber

end OAI.NumberTheory.BirchSwinnertonDyer
