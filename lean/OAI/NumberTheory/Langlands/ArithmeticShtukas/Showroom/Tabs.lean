module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Generic
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Tiling
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.GenericCylinder

/-! Frame arithmetic for receipts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open CategoryTheory.Langlands

open Filter Low
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {D : Cloud} [D.Central] (S : Stage D) {X Y : D.N}

namespace Stage

abbrev runIso (g : IsoA X Y) (p : S.Gen X) : S.Gen Y :=
  ((gen _).map (S.F.map g.hom)).push p

abbrev mesh (p : S.Gen X) (q : S.Gen Y) : S.Gen (X ⊗ₒ Y) :=
  ((gen _).map (S.F.mul X Y).hom).push (p.tensor q)

abbrev move (d) (g : IsoA X Y) (p : S.Cut d X) : S.Cut d Y :=
  ((eval S.F d).map g.hom).push p

lemma red_runIso (g : IsoA X Y) (p : S.Gen X) (d) :
    genRed d (S.runIso g p) = S.move d g (genRed d p) :=
  genRed_push (S.F.toAF.iso g).hom_isIso.strictMono ..

lemma red_mesh (p : S.Gen X) (q : S.Gen Y) {d} (hd : 0 < d) :
    genRed d (S.mesh p q) = (gadget S.F hd).rectangle (genRed d p) (genRed d q) := by
  rw [mesh, genRed_push (S.F.mul X Y).hom_isIso.strictMono,
    genRed_tensor]
  rfl

lemma rank_iso (g : IsoA X Y) (p : S.Gen X) : rk (S.runIso g p) = rk p :=
  (len _).sb_push_monic ((gen _).iso (S.F.toAF.iso g)).hom_isIso.monic _

lemma rank_mesh (p : S.Gen X) (q : S.Gen Y) : rk (S.mesh p q) = rk p * rk q :=
  ((len _).sb_push_monic ((gen _).iso (S.F.mul X Y)).hom_isIso.monic _).trans
    (Sb.rk_tensor ..)

end Stage

namespace Frame

open LatticeModifications

variable {S} {B : Cloud} [B.Central] {R : Stage B} {I : Type} {U : UFrame I}
variable {f : I → TFun D.N B.N} (G : Frame S R U f)
variable (p : GenRaw R f X) (q : GenRaw R f Y) {d : ℝ}

abbrev snap (d) (p : GenRaw R f X) : S.Cut d X :=
  G.stitch (fun i => genRed d (p i))

lemma snap_congr (p' : GenRaw R f X) (h : ∀ᶠ i in U.f, p i = p' i) (d) :
    G.snap d p = G.snap d p' := by
  unfold snap
  rw [← G.genRed_genStitch p, ← G.genRed_genStitch p']
  exact congrArg _ <| le_antisymm
    (G.mono_genStitch (h.mono fun _ => Eq.le))
    (G.mono_genStitch (h.mono fun _ => Eq.ge))

lemma snap_iso (g : IsoA X Y) (hq : ∀ᶠ i in U.f, q i = R.runIso ((f i).iso g) (p i)) (d) :
    G.snap d q = S.move d g (G.snap d p) := by
  refine (G.snap_congr _ (fun i => R.runIso ((f i).iso g) (p i)) hq d).trans ?_
  unfold snap
  simp_rw [R.red_runIso]
  exact G.push g.hom _

lemma gap_mesh (hd : 0 < d) {r s u v : ℝ}
    (hp : ∀ᶠ i in U.f, rk (p i) = r) (hq : ∀ᶠ i in U.f, rk (q i) = s)
    (z : GenRaw R f (X ⊗ₒ Y))
    (hz : ∀ᶠ i in U.f, z i = R.runIso ((f i).mul X Y) (R.mesh (p i) (q i)))
    {a : S.Cut d X} {b : S.Cut d Y}
    (ha : gap (G.snap d p) a ≤ d * u) (hb : gap (G.snap d q) b ≤ d * v)
    {c} (le : (gadget S.F hd).rectangle a b ≤ c) :
    gap (G.snap d z) c ≤ d * (s*u + r*v) := by
  have ep := tendsto_nhds_unique (G.tendsto_rank_genStitch p)
    ((tendsto_const_nhds (x := r)).congr' (hp.mono fun _ => Eq.symm))
  have eq := tendsto_nhds_unique (G.tendsto_rank_genStitch q)
    ((tendsto_const_nhds (x := s)).congr' (hq.mono fun _ => Eq.symm))
  subst r s
  have he : G.snap d z = genRed d (S.mesh (G.genStitch p) (G.genStitch q)) :=
    (G.snap_congr z (fun i => R.runIso ((f i).mul X Y) _) hz d).trans <|
      (G.genRed_genStitch _ d).symm.trans (congrArg _ (G.genStitch_tensor p q))
  rw [he, S.red_mesh _ _ hd]
  refine (gap_anti_right le _).trans ?_
  refine (Mor.gap_push ..).trans ((Epic.gap_pair hd.le ..).trans ?_)
  rw [G.genRed_genStitch,G.genRed_genStitch]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (rk_nonneg _))
    (mul_le_mul_of_nonneg_left hb (rk_nonneg _))).trans (le_of_eq (by ring))

lemma gap_iso (g : IsoA X Y) (hq : ∀ᶠ i in U.f, q i = R.runIso ((f i).iso g) (p i))
    {a : S.Cut d X} {b : S.Cut d Y} {r : ℝ} (ha : gap (G.snap d p) a ≤ r)
    (le : S.move d g a ≤ b) : gap (G.snap d q) b ≤ r := by
  rw [G.snap_iso p q g hq]
  exact (gap_anti_right le _).trans ((Mor.gap_push ..).trans ha)

end Frame
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
