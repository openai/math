module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Residue
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Lens
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerSpan
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Fibers
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.SpaceResidue

/-! # Projective bundle basis and diagonal excision for étale theories -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {K R : Type} [Field K] [Field R]
variable {X Y : Over (spec K)} {i n : ℕ}

lemma proper_map (hx : Proper X.hom) (hy : Proper Y.hom) (f : X ⟶ Y) : Proper f.left :=
  Proper.of_comp (by rwa [Over.w]) hy.separated

lemma SP.proper_map (hx : SP X) (hy : SP Y) (f : X ⟶ Y) : Proper f.left :=
  HTheory.proper_map hx.proper hy.proper f

lemma image_defines {X Y : Space ℤ} {f : X ⟶ Y} {I : QIdeal Y} (h : I.Defines f) :
    Set.range (ptMap f) = I.vanishing := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using Pt.inductionField with
    | point _ y =>
      rw [ptMap_point, QIdeal.mem_vanishing, (h.mem _).mp ⟨y, rfl⟩]
      exact bot_le
  · intro x
    induction x using Pt.inductionField with
    | point _ y =>
      rw [QIdeal.mem_vanishing]
      intro h0
      obtain ⟨z, rfl⟩ := (h.mem y).mpr (le_bot_iff.mp h0)
      exact ⟨point z ⊥, rfl⟩

variable (T : HTheory K R) {d : ℕ}

abbrev ProjTower (d : ℕ) := GAlg.Tower d (T.c _ (projO K d))

lemma Cone.ideal (A : Cone K d) : A.stamp.ideal = A.I.pull A.π.left :=
  A.defines_s.unique (A.defines_v.pull A.sq.flip)

variable {T}

namespace EtaleLaws

variable (h : T.EtaleLaws)
include h

lemma mv_ideal {B E : Over (spec K)} (hB : SP B) (hE : SP E) (hx : SP X) (hy : SP Y)
    {π : B ⟶ Y} {i : X ⟶ Y} {j : E ⟶ B} {p : E ⟶ X}
    (sq : IsPullback j.left p.left π.left i.left)
    {I : QIdeal Y.left} (hi : I.Defines i.left) (ho : IsoOver π.left I.good)
    (hs : ∀ n, Function.Surjective (T.pull j n))
    (inj : ∀ n, Function.Injective (T.pull p n)) :
    T.Descent π j p := by
  refine h.mv hB hE hx hy sq (hB.proper_map hy _) hi.closedImm ?_ hs inj
  rw [image_defines hi]
  exact ho

lemma tower_two : T.ProjTower 2 := h.lyn.tower h.basic.point

variable (g : Forms K)
include g

lemma fiber_basis (hd : 0 < d) (ht : T.ProjTower d)
    (hx : SP X) (hy : SP Y) {f : X ⟶ Y} {m} (hf : HasFibers d f m) :
    GAlg.PowerBasis (T.pull f) d (T.c X m) := by
  refine h.leray hx hy (hx.proper_map hy f) ?_
  intro W a y sq
  obtain ⟨e, k, rfl, hek⟩ := hf.factor sq
  rw [pull_comp_apply, h.basic.pull_c (g.projCSP d hd).toSP hx, hek]
  exact (ht.iso (T.pull e.hom) (T.pull_bijective _)).powerBasis h.basic.point _

lemma lens_basis (hx : SP X) {l} (L : Lens X l) :
    GAlg.PowerBasis (T.pull L.p) 2 (T.c _ L.m) :=
  h.fiber_basis g (by decide) h.tower_two L.sp hx L.fibers

lemma cone_descent (A : Cone K d) (ht : T.ProjTower d) : T.Descent A.π A.s (toBase _) := by
  refine h.mv_ideal A.sp (g.projCSP d A.pos).toSP g.spPoint
    (g.projCSP _ (Nat.zero_lt_succ d)).toSP A.sq A.defines_v A.isoOver ?_
    ((ht.powerBasis h.basic.point _).injective A.pos)
  intro n x
  exact ⟨T.pull A.p n x, by rw [← pull_comp_apply, A.full, pull_id_apply]⟩

lemma cone_s (A : Cone K d) : T.pull A.s _ (T.c _ A.m) = 0 := by
  rw [h.basic.pull_c (g.projCSP d A.pos).toSP A.sp, A.pull_s, map_zero]

lemma cone_π (A : Cone K d) :
    T.pull A.π _ (T.c _ (projO K (d+1))) = T.c _ A.m := by
  rw [h.basic.pull_c A.sp (g.projCSP _ (Nat.zero_lt_succ d)).toSP, A.pull]

lemma cone_stamp (A : Cone K d) :
    T.c _ A.stamp.L.cls = T.pull A.p _ (T.c _ (projO K d)) - T.c _ A.m := by
  rw [A.stamp_line, map_sub, h.basic.pull_c A.sp (g.projCSP d A.pos).toSP]

lemma cone_cup (A : Cone K d) :
    (T.H _).cup rfl (T.pull A.p _ (T.c _ (projO K d)) - T.c _ A.m) (T.c _ A.m) = 0 := by
  rw [← h.cone_stamp g A, GAlg.comm_divisor]
  exact h.support A.sp.proper (g.projCSP d A.pos).proper A.defines_s _ _ (h.cone_s g A)

lemma cone_tower (A : Cone K d) (ht : T.ProjTower d) : T.ProjTower (d+1) := by
  have b := h.lens_basis g (g.projCSP d A.pos).toSP A.toLens
  have hc := g.projCSP _ (Nat.zero_lt_succ d)
  refine b.cone (T.pull A.s) ?_ (h.cone_s g A) ht (h.cone_cup g A) (T.pull A.π)
    (h.cone_descent g A ht).injective ?_ (h.basic.connected hc.toSP hc.conn) (h.cone_π g A)
  · intro i x
    rw [← pull_comp_apply, A.full, pull_id_apply]
  · intro i hi z
    have w : A.s ≫ A.π = toBase _ ≫ A.v := Over.OverMorphism.ext A.sq.w
    rw [← pull_comp_apply, w, pull_comp_apply, (h.basic.point.2 i hi).allEq (T.pull A.v i z) 0,
      map_zero]

lemma proj_one : T.ProjTower 1 := by
  have := g.iso_proj
  obtain ⟨x, hx⟩ := (T.pull_bijective (toBase (proj K 1)) _).2 (T.c _ (projO K 1))
  unfold ProjTower
  rw [← hx]
  exact (GAlg.Tower.point h.basic.point x).iso _ (T.pull_bijective _)

variable (c : Cones K)
include c

lemma proj_tower (hd : 0 < d) : T.ProjTower d := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    rcases d.eq_zero_or_pos with rfl | pos
    · exact h.proj_one g
    exact h.cone_tower g (c.cone d pos).some (ih pos)

lemma bundles : T.Bundles :=
  fun _ _ _ _ _ hd hx hy hf => h.fiber_basis g hd (h.proj_tower g c hd) hx hy hf.fibers

lemma cone_pow (A : Cone K d) :
    T.pull A.π _ (- (T.H _).pow (T.c _ (projO K (d+1))) d) =
      (T.H _).pow (T.c _ A.stamp.L.cls) d := by
  rw [map_neg, GAlg.Hom.map_pow, h.cone_π g A, h.cone_stamp g A]
  symm
  rw [eq_neg_iff_add_eq_zero, ← (T.H _).pow_add (h.cone_cup g A) A.pos, sub_add_cancel,
    ← GAlg.Hom.map_pow, (h.proj_tower g c A.pos).pow_top, map_zero]

lemma residue {S : Square X d} (hd : 0 < d) (ρ : Resolution d S.diag) :
    T.Residue ρ := by
  have b := ρ.basis h.basic (h.bundles g c) hd
  refine ⟨⟨h.mv_ideal ρ.spB ρ.spE S.spX S.spY ρ.sq ρ.defines ρ.isoOver
    (ρ.surjective b) (b.injective hd),
    h.support ρ.spB.proper ρ.spE.proper ?_⟩, hd, b⟩
  rw [ρ.ideal]
  exact ρ.defines.pull ρ.sq.flip

end EtaleLaws
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
