module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Tray

/-! # Padding a battery in a tray -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open scoped Ac

open Row

variable {C : Ac.{0}} [Tensor C] [Rows C]

namespace Tray

variable {A X Y Z : Row C} {I J K : Type}
    (T : Tray X I) (U : Tray Y J) (V : Tray Z K)

@[instance_reducible] def push (e : X.Iso Y) : Tray Y I where
  cell := T.cell
  leg i := T.leg i ≫ₐ e.hom
  proj i := e.inv ≫ₐ T.proj i
  diag i := by rw [Mor.seq_assoc, IsoA.hom_inv_seq, T.diag]
  off h := by rw [Mor.seq_assoc, IsoA.hom_inv_seq, T.off h]
  ext_out {Z f g} h := by
    have k : e.hom ≫ₐ f = e.hom ≫ₐ g :=
      T.ext_out fun i => by simpa only [Mor.seq_assoc] using h i
    rw [← e.toIsoA.inv_hom_seq f, k, IsoA.inv_hom_seq]

variable [Finite I] [Finite J]

@[instance_reducible] def pair (d : (X * Y).Iso Z) : Tray Z (I × J) :=
  (ofData (T.cell * U.cell) (T.data.tensor U.data) (X * Y).active).push d

lemma pair_leg (d : (X * Y).Iso Z) (i j) :
    (T.pair U d).leg (i,j) = T.leg i ⊗ₐ U.leg j ≫ₐ d.hom := rfl

variable [Rows.Regular C] [Nonempty I] [Nonempty J] (R : Row C) {S : LMS C}

def wrap (x : S (A.reps I)) : S ((A * R) * X) :=
  S.act (Iso.mulAssoc A R X).symm ((T.pad R).put x)

lemma dist_wrap (x y : S (A.reps I)) : dist (T.wrap R x) (T.wrap R y) = dist x y := by
  simp [wrap, put]

lemma gap_wrap (x y : S (A.reps I)) (t : ℝ) :
    gap (T.wrap R x) (shift (T.wrap R y) t) = gap x (shift y t) := by
  simp only [wrap, put, ← S.act_shift, ← S.shift_mul, S.gap_act, S.gap_mul_left]

lemma wrap_rep (x : S A) :
    T.wrap R (S.rep I x) = S.mul (S.mul x 0) 0 := by
  rw [wrap, put_rep, ← S.mul_zero_zero R X, ← S.act_mulAssoc, S.act_symm_act]

variable [QLinear C]

lemma wrap_gate (x : S (A.reps I)) (g : MatIso I J) (d : X.Iso Y)
    (e : T.cell.Iso U.cell)
    (h : ∀ i, T.leg i ≫ₐ d.hom = e.hom ≫ₐ ∑ᶠ j, g.mat j i • U.leg j) :
    U.wrap R (S.gate g x) = S.act (.mul (.refl _) d) (T.wrap R x) := by
  have eq := (T.pad R).put_gate (U.pad R) x g (.mul (.refl R) d) (.mul (.refl R) e) (by
    intro i
    change R.obj ◁ₐ T.leg i ≫ₐ R.obj ◁ₐ d.hom =
      R.obj ◁ₐ e.hom ≫ₐ ∑ᶠ j, g.mat j i • (R.obj ◁ₐ U.leg j)
    rw [← wl_seq, h, wl_seq, wsum])
  rw [wrap, wrap, eq, ← S.act_trans, ← S.act_trans]
  congr 1
  refine Iso.ext ?_
  change A.obj ◁ₐ R.obj ◁ₐ d.hom ≫ₐ (tAssoc ..).inv =
    (tAssoc ..).inv ≫ₐ (A.obj ⊗ₒ R.obj) ◁ₐ d.hom
  rw [tAssoc_inv_nat, tMap_aid]

lemma wrap_perm (x : S (A.reps I)) (σ : I ≃ J) (d : X.Iso Y)
    (e : T.cell.Iso U.cell)
    (h : ∀ i, T.leg i ≫ₐ d.hom = e.hom ≫ₐ U.leg (σ i)) :
    U.wrap R (S.gate (.ofEquiv σ) x) = S.act (.mul (.refl _) d) (T.wrap R x) := by
  classical
  let := Fintype.ofFinite J
  refine T.wrap_gate U R x _ d e fun i => ?_
  simp [h, MatIso.mat_ofEquiv_apply, finsum_eq_sum_of_fintype, ite_smul]

omit [Rows.Regular C] [QLinear C] in
lemma arch_arch (A : Row C) (d : (X * Y).Iso Z) :
    ((Iso.mulAssoc A R X).mul (.refl Y)).trans (arch A (arch R d)) =
      (arch (A * R) d).trans (.mulAssoc ..) := by
  apply Iso.ext
  change (tAssoc A.obj R.obj X.obj).hom ▷ₐ Y.obj ≫ₐ (tAssoc ..).hom ≫ₐ
      A.obj ◁ₐ ((tAssoc ..).hom ≫ₐ R.obj ◁ₐ d.hom) =
    ((tAssoc ..).hom ≫ₐ (A.obj ⊗ₒ R.obj) ◁ₐ d.hom) ≫ₐ (tAssoc ..).hom
  rw [wl_seq, raₐ% tPentagon, ← tAssoc_nat, tMap_aid, Mor.seq_assoc]

omit [QLinear C] in
lemma unwrap (x : S (A.reps I)) :
    S.act (.mulAssoc ..) (T.wrap R x) = (T.pad R).put x :=
  S.act_act_symm _ _

lemma wrap_tile [Finite K] [Nonempty K] (x : S (A.reps I)) (σ : J × I ≃ K) (d : (X * Y).Iso Z)
    (e : (T.cell * U.cell).Iso V.cell)
    (h : ∀ i j, T.leg i ⊗ₐ U.leg j ≫ₐ d.hom = e.hom ≫ₐ V.leg (σ (j,i))) :
    V.wrap R (S.gate (.ofEquiv σ) (S.tile J x)) =
      S.act (arch (A * R) d) (S.mul (T.wrap R x) 0) := by
  apply (S.isometry_act (.mulAssoc A R Z)).injective
  rw [V.unwrap, ← S.act_trans, ← arch_arch, S.act_trans, S.act_mul, T.unwrap, S.act_zero]
  refine (T.pad R).put_tile U (V.pad R) x σ _ (arch R e) ?_
  intro i j
  change (R.obj ◁ₐ T.leg i) ⊗ₐ U.leg j ≫ₐ (tAssoc ..).hom ≫ₐ R.obj ◁ₐ d.hom =
    ((tAssoc ..).hom ≫ₐ R.obj ◁ₐ e.hom) ≫ₐ R.obj ◁ₐ V.leg (σ (j,i))
  rw [raₐ% tAssoc_nat, ← wl_seq, h, wl_seq, Mor.seq_assoc]

lemma pair_left (x : S (A.reps I)) (d : (X * Y).Iso Z) :
    (T.pair U d).wrap R (S.gate (.ofEquiv (Equiv.prodComm ..)) (S.tile J x)) =
      S.act (arch (A * R) d) (S.mul (T.wrap R x) 0) :=
  T.wrap_tile U _ R x _ d (.refl _) fun _ _ => (Mor.aid_seq _).symm

lemma pair_right (y : S (A.reps J)) (d : (X * Y).Iso Z) :
    (T.pair U d).wrap R (S.tile I y) =
      S.act (arch (A * R) ((Iso.mulComm Y X).trans d)) (S.mul (U.wrap R y) 0) := by
  have eq := U.wrap_tile T (T.pair U d) R y (.refl _) ((Iso.mulComm Y X).trans d)
    (.mulComm ..) (fun j i => (raₐ% tBraid_nat (U.leg j) (T.leg i)) d.hom)
  simpa using eq

end Tray
end OAI.ArithmeticGeometry.Langlands.LAND.Local
