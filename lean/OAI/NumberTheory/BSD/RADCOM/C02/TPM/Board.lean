module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Lists
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Quote
import OAI.NumberTheory.HeckeWeil.T.Width.Basic

/-!
# Assembling a board

Combine five internal tasks of TPM to obtain BoardTheorem.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open WithLp
open OAI.NumberTheory.EllipticRank.Star (Tripod)

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {K : Type} [Field K]

section Induction

variable {E F : Type}
  [MetricSpace E] [Zero E] [SMul ℝ E]
  [MetricSpace F] [Zero F] [SMul ℝ F]

lemma baseEmb : ConeMap (fun x : Duet E (Brush (Fin 0)) => x.fst) where
  isom := Isometry.of_dist_eq fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq, Brush.dist_sq]
    simp
  zero := rfl
  smul _ _ _ := rfl

lemma succEmb {n : ℕ} :
    ConeMap (fun x : Duet E (Brush (Fin (n+1))) =>
      (toLp _ (toLp _ (x.fst, toLp _ fun i => x.snd i.succ), x.snd 0) :
        Duet (Duet E (Brush (Fin n))) Tripod)) where
  isom := Isometry.of_dist_eq fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq, Duet.dist_sq, Duet.dist_sq x,
      Brush.dist_sq, Brush.dist_sq, Fin.sum_univ_succ]
    simp only [toLp_fst, toLp_snd, ofLp_toLp]
    ac_rfl
  zero := rfl
  smul _ _ _ := rfl

lemma bulkEmb {S : Type} [MetricSpace S] [Zero S] [SMul ℝ S] :
    ConeMap (fun x : Duet (Duet E S) F =>
      (toLp _ (toLp _ (x.fst.fst, x.snd), x.fst.snd) : Duet (Duet E F) S)) where
  isom := Isometry.of_dist_eq fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
    simp only [Duet.dist_sq, toLp_fst, toLp_snd]
    ac_rfl
  zero := rfl
  smul _ _ _ := rfl

end Induction

lemma ready (seed : Seed) (grow : Grow)
    [NumberField K] [NumberField.IsTotallyComplex K] (n : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Ready (Duet E (Brush (Fin n))) K := by
  induction n with
  | zero =>
    intro E _ _ _
    exact (seed K E).pull baseEmb
  | succ n ih =>
    intro E _ _ _
    refine (grow K _ (.prod .euclidean .brush) ?_).pull succEmb
    intro F _ _ _
    exact (ih (Duet E F)).pull bulkEmb

namespace Sky

open Grove

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {σ₀ : Arch K} (A : Sky (Grove (FloorSpace E)) σ₀)

def primer : Primer (deck E) K where
  σ₀ := σ₀
  cold := A.frost.ice.pull pack
  hom L T r hr := by
    rw [QPrice.pull_real, QPrice.pull_real, ← Layout.map_comp,
      show pack ∘ (r • ·) = (r • ·) ∘ (pack (E := E)) from rfl,
      Layout.map_comp, A.frost.hom _ _ hr]
  step h := by rw [QPrice.pull_dist, A.frost.exact_dist, pack_step h]

def panel (hs : A.Symmetric) (ht : A.Tight) (v : Flavor K) (t : ℕ+)
    (ω : (A.law v t).Ω) : Panel A.primer v t where
  price := ((A.law v t).q ω).price.pull pack
  base := (((A.law v t).q ω).pull base base_map.isom).toHW fun s h => by
    rw [v.c]; exact ht v t ω s h
  rest L T := by rw [QPrice.pull_real, ← Layout.map_comp, pack_site]; rfl
  inv L T f hf := by
    have h := hs v t ω (L.map base) T f hf
    rw [← Layout.map_comp, show over f ∘ base = base ∘ f from rfl, Layout.map_comp] at h
    exact h
  shift L T r := by
    obtain ⟨f,hf,g⟩ := shift_over (E := E) r
    rw [QPrice.pull_real, QPrice.pull_real, ← Layout.map_comp, g, Layout.map_comp]
    exact hs v t ω _ _ f hf
  move L T x y d h := by
    simp only [QPrice.pull_real, Layout.map_prod, Layout.map_atom]
    rw [← pack_step h]
    exact ((A.law v t).q ω).move ..
  dist x y := by
    classical
    rw [QPrice.pull_dist]
    change ((A.law v t).q ω).price.dist (base x) (base y) = _
    rw [← QPrice.pull_dist, QPrice.dist_eq, ht v t ω _ (by simp), OAI.NumberTheory.HeckeWeil.T.Width.pair]
  dom L T := (A.law v t).dom ω (L.map pack) T
  cold e := by
    subst v
    intro X _ L T
    exact A.cold t ω (L.map pack) T

def board [NumberField K] (hs : A.Symmetric) (ht : A.Tight) : Board (deck E) K where
  toPrimer := A.primer
  μ v t := (A.law v t).μ.map (A.panel hs ht v t)
  bounded _ _ := Panel.bounded
  pf t s X _ L T hT := by
    simp_rw [Mean.map_avg]
    obtain ⟨u,hu,eq⟩ := team_sum s
    have h := A.pf t (L.map pack) T hT u hu
    rw [eq, ← neg_le_iff_add_nonneg, ← Finset.sum_neg_distrib] at h
    simp only [Law.excess, neg_sub] at h
    exact h

end Sky

public theorem board_done (seed : Seed) (grow : Grow) (warm : Warmup)
    (sym : Symmetrize) (par : Parity) : BoardTheorem := by
  intro E _ _ _
  refine ⟨Grove.deck E, ?_⟩
  intro K _ _ _
  let σ₀ : Arch K := Classical.ofNonempty
  obtain ⟨A,hs,ht⟩ := par K σ₀ (FloorSpace E) (sym K σ₀
    (fun F _ _ _ => warm K _ .grove (ready seed grow _ F) σ₀) _)
  exact ⟨A.board hs ht⟩

end OAI.NumberTheory.BSD.RADCOM.TPM
