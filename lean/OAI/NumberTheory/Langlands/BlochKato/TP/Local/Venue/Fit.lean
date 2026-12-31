module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Friends
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.TestCap

/-!
# Venue hypotheses on a seam

Package the assumptions for using two clocks on a seam. All layers;
regularity, cofinality; restrictions jointly detect on the cap;
alignment support. `Fit` includes the aligned BKF tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}

namespace Venue

variable (V : Venue p W)

abbrev pc (F : GField) (σ : F.G) : Paint K := seam V.x V.y (V.e.piece F σ)

abbrev cap (n : ℕ) (d : Paint K) : DC R :=
  (W.F n).cap [V.tx] {V.cut} d

abbrev capL (n : ℕ) (d : Paint K) : Light p →+* End (V.cap n d) :=
  (V.lx n).capOne {V.cut} d

abbrev capR {n : ℕ} {d : Paint K} (s : (W.F n).CapSeen V.ty [V.tx] {V.cut} d) :
    Light p →+* End (V.cap n d) :=
  (V.ly n).capAct s

lemma piece_cover (nn : 0 ≤ V.e) (F : GField) (σ : F.G) (n) :
    (W.F n).Covers {V.cut} {V.pc F σ} := by
  intro d
  rw [Fabric.den_singleton _ (seam_nonneg nn),
    Fabric.den_singleton _ (seam_nonneg (Seam.piece_nonneg nn F σ))]
  exact (W.F n).mono (sub_le_sub_left (seam_mono _ _ (Seam.piece_le nn F σ)) _)

lemma piece_capTo (nn : 0 ≤ V.e) (F : GField) (σ : F.G) (n d) :
    (W.F n).CapTo [V.tx] {V.cut} d [V.tx] {V.pc F σ} d :=
  (V.piece_cover nn F σ n).capTo [V.tx] d

abbrev pieceMap (nn : 0 ≤ V.e) (F : GField) (σ : F.G) (n d) :
    V.cap n d ⟶d (W.F n).cap [V.tx] {V.pc F σ} d :=
  (V.piece_capTo nn F σ n d).map

structure PairGood : Prop where
  ne : V.x ≠ V.y
  lxReg (n) : (W.F n).RadReg V.tx {V.cut}
  lyReg (n) : (W.F n).RadReg V.ty {V.cut}
  xy (n) : (W.F n).CoTimer V.tx V.ty {V.cut}
  yx (n) : (W.F n).CoTimer V.ty V.tx {V.cut}
  lxSpeed (n) : (V.lx n).Speed
  lySpeed (n) : (V.ly n).Speed
  comm (n) : (V.lx n).Comm (V.ly n)
  cap_kill (n d) : (p : End (V.cap n d))^n = 0

structure Tuned (l h b : ℝ) : Prop extends V.PairGood where
  sash : V.e.Sash l h b
  pos : 0 < b
  gap_slot {n K d} (g : V.Over n K d) (I J : Gap p) :
    (∀ i, ¬ Could l h I J i) →
      (V.lx n).act g.left I.zone.ind * (V.ly n).act g.right J.zone.ind = 0
  badge_slot {n K d} (g : V.Over n K d) (F : GField) (σ r s : F.G) :
    V.Tagged n K F σ → (∀ v, label p F r s v ≠ σ) →
      (V.lx n).act g.left (badge p F r).ind * (V.ly n).act g.right (badge p F s).ind = 0
  detect (F : GField) {n d} {z w : V.cap n d} :
    (∀ σ, (V.pieceMap sash.nonneg F σ n d).f z =
      (V.pieceMap sash.nonneg F σ n d).f w) → z = w

structure Fit (l h b : ℝ) : Prop extends V.Tuned l h b where
  testable : V.Testable l h b

variable {V} {l h b : ℝ}

namespace PairGood

variable (g : V.PairGood)

include g

lemma seenR (n d) : (W.F n).CapSeen V.ty [V.tx] {V.cut} d :=
  (g.xy n).cap_seen d

abbrev Ract (n d) : Light p →+* End (V.cap n d) :=
  V.capR (g.seenR n d)

lemma cap_comm (n d a b) : Commute (V.capL n d a) (g.Ract n d b) :=
  Lit.Comm.cap (g.comm n) _ _ _ _

lemma to_y (n d) : (W.F n).CapTo [V.tx] {V.cut} d [V.ty] {V.cut} d :=
  (g.yx n).capTo d

lemma to_x (n d) : (W.F n).CapTo [V.ty] {V.cut} d [V.tx] {V.cut} d :=
  (g.xy n).capTo d

end PairGood

namespace Tuned

variable (g : V.Tuned l h b)

include g

lemma overCap (n d) : V.OverCap n [V.tx] {V.cut} d :=
  ⟨(W.F n).guard_mem (Set.mem_singleton _) (seam_nonneg g.sash.nonneg),
    (W.F n).capSeen_of_mem (by simp), g.seenR n d⟩

lemma gap_zero {n S K d} (k : V.OverCap n S K d) (I J : Gap p)
    (hc : ∀ i, ¬ Could l h I J i) :
    (V.lx n).capAct k.left I.zone.ind * (V.ly n).capAct k.right J.zone.ind = 0 := by
  ext z t ht
  simp only [Hom.mul_f, Hom.zero_f, LinearMap.comp_apply, LinearMap.zero_apply,
    Lit.capAct_eval, map_zero]
  exact DFunLike.congr_fun (congrArg Hom.f
    (g.gap_slot (k.panes t ht) I J hc)) _

lemma gap (n d) (I J : Gap p) (hc : ∀ i, ¬ Could l h I J i) :
    V.capL n d I.zone.ind * g.Ract n d J.zone.ind = 0 :=
  g.gap_zero (g.overCap n d) I J hc

lemma badge_zero {n S K d} (k : V.OverCap n S K d) (F : GField) (σ r s : F.G)
    (tag : V.Tagged n K F σ) (hc : ∀ v, label p F r s v ≠ σ) :
    (V.lx n).capAct k.left (badge p F r).ind *
      (V.ly n).capAct k.right (badge p F s).ind = 0 := by
  ext z t ht
  simp only [Hom.mul_f, Hom.zero_f, LinearMap.comp_apply, LinearMap.zero_apply,
    Lit.capAct_eval, map_zero]
  exact DFunLike.congr_fun (congrArg Hom.f
    (g.badge_slot (k.panes t ht) F σ r s
      (((W.F n).covers_subset (subset_panes ..)).guard tag) hc)) _

lemma over_cap_piece (F : GField) (σ : F.G) (n d) :
    V.OverCap n [V.tx] {V.pc F σ} d := by
  have cov := V.piece_cover g.sash.nonneg F σ n
  exact ⟨cov.guard (g.overCap n d).guard,
    (W.F n).capSeen_of_mem (by simp), ((g.xy n).restrict cov).cap_seen _⟩

lemma piece_badge_zero (F : GField) (σ r s : F.G)
    (hc : ∀ v, label p F r s v ≠ σ) (n d) (z : V.cap n d) :
    (V.pieceMap g.sash.nonneg F σ n d).f
      ((V.capL n d (badge p F r).ind * g.Ract n d (badge p F s).ind).f z) = 0 := by
  let i := V.piece_capTo g.sash.nonneg F σ n d
  let k := g.over_cap_piece F σ n d
  change i.map.f (((V.lx n).capAct _ _).f (((V.ly n).capAct _ _).f z)) = _
  rw [(V.lx n).cap_nat _ k.left i, (V.ly n).cap_nat _ k.right i]
  exact DFunLike.congr_fun (congrArg Hom.f
    (g.badge_zero k F σ r s
      ((W.F n).guard_mem (Set.mem_singleton _)
        (seam_nonneg (g.sash.piece F σ).nonneg)) hc)) _

end Tuned

end Venue

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
