module

public import OAI.NumberTheory.Langlands.Cloud.SpreeSeq
public import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeClean
public import OAI.NumberTheory.Langlands.Cloud.EmbOver

/-!
An exact spree over a tensor functor gives an embedding.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

open Wires
namespace Spree

variable [ExtensionKit.{0,0}]
variable {A B : Cloud} (F : TFun A.N B.N)

structure Whole (s : A.Spree B F.toAF) : Prop where
  scale : s.scale = 1
  whisk (Z : A.N) : s.Whisk Z (F Z) (fun X => F.mul X Z)
  clean {d X} (p q : Sb (A.W.eval d X)) : s.Clean p q

namespace Whole

variable {F} {s : A.Spree B F.toAF} (h : s.Whole F)
variable {d : ℝ} {X Y : A.N}

include h in
lemma covers (a : Mor (A.W.eval d X) (A.W.eval d Y)) : s.Covers d a :=
  covers_iff_clean.mpr ⟨print_iff_clean.mpr (h.clean ..), h.clean ..⟩

private def arr (a : Mor (A.W.eval d X) (A.W.eval d Y)) :
    Mor (B.W.eval d (F X)) (B.W.eval d (F Y)) :=
  Classical.choose (h.covers a).print

private lemma rel (a : Mor (A.W.eval d X) (A.W.eval d Y)) :
    s.Rel d a (h.arr a) :=
  Classical.choose_spec (h.covers a).print

private def mat (a : A.W.Mat X Y) : B.W.Mat (F X) (F Y) :=
  B.W.mkMat (fun d => h.arr (A.W.coeff a d)) (by
    intro d e k
    rw [← res_eq_iff]
    have h' := (h.rel (A.W.coeff a d)).res k
    rw [res_coeff] at h'
    exact h'.unique (h.rel _))

private lemma rel_mat (a : A.W.Mat X Y) (d : ℝ) :
    s.Rel d (A.W.coeff a d) (B.W.coeff (h.mat a) d) :=
  h.rel _

private lemma wr (a : Mor (A.W.eval d X) (A.W.eval d Y)) (Z : A.N) :
    (B.R.activeAt d).wr (h.arr a) (F Z) ≫ₐ (B.W.eval d).map (F.mul Y Z).hom =
      (B.W.eval d).map (F.mul X Z).hom ≫ₐ h.arr ((A.R.activeAt d).wr a Z) := by
  let e : AI (F.toAF.seq (tRight (F Z))) ((tRight Z).seq F.toAF) :=
    ⟨fun X => F.mul X Z, fun f => F.mul_nat_right f Z⟩
  have w := (h.rel a).wr (e := e) (h.whisk Z)
  rw [(h.rel _).unique w]
  change _ = (B.W.eval d).map (e.app X).hom ≫ₐ _
  rw [← Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq]

def over : EmbOver A B F where
  mat := h.mat
  mat_wire f := B.W.coeff_ext fun d => by
    refine (h.rel_mat _ _).unique ?_
    rw [coeff_wire, coeff_wire]
    exact s.rel_map d f
  mat_seq f g := B.W.coeff_ext fun d => by
    refine (h.rel_mat _ _).unique ?_
    rw [coeff_seq, coeff_seq]
    exact (h.rel_mat _ d).seq (h.rel_mat _ d)
  mat_add f g := B.W.coeff_ext fun d => by
    refine (h.rel_mat _ _).unique ?_
    rw [coeff_add, coeff_add]
    exact (h.rel_mat _ d).add (h.rel_mat _ d)
  wr_square f Z := B.W.coeff_ext fun d => by
    simp only [coeff_seq, Running.coeff_wr, coeff_wire, mat, coeff_mkMat]
    exact h.wr _ _
  mat_rk f d := by
    rw [(h.rel_mat _ _).covers_iff_rk.mp (h.covers _), h.scale, one_mul]

lemma rel_arr (a : Mor (A.W.eval d X) (A.W.eval d Y)) :
    s.Rel d a (h.over.emb.arr a) := by
  obtain ⟨f, rfl⟩ := A.W.X_coeff_surj a
  rw [Emb.arr_coeff]
  exact h.rel_mat ..

lemma sub (p : Sb (A.W.eval d X)) :
    h.over.emb.sub p = s.sp p := by
  obtain ⟨Y, a, rfl⟩ := A.W.X_range_surj p
  rw [Emb.sub_range]
  exact (h.rel_arr _).covers_iff_range.mp (h.covers _)

lemma central [A.Central] [B.Central] (hs : s.Scalar) :
    h.over.emb.Central := by
  intro r X
  apply B.W.coeff_ext
  intro d
  rw [← Emb.arr_coeff, coeff_scalar, coeff_scalar]
  exact (h.rel_arr _).unique (hs ..)

lemma move {a b} (hs : s.Move a b) :
    h.over.emb.Move a b := by
  intro X Y f
  apply B.W.coeff_ext
  intro d
  rw [← Emb.arr_coeff, Running.coeff_move, Running.coeff_move, ← Emb.arr_coeff]
  exact (h.rel_arr _).unique ((h.rel_arr _).move hs)

end Whole
end Spree
end OAI.NumberTheory.Langlands.Cloud
