module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.RankHeat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Indicators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Hereditary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rational

/-!
# Gaussianity of the indicator category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assembly

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite MonoidalCategory
open H2 P2.Gauss Approx SharedCat

variable {P : H2.Places} {R : Rig} {S : HSystem P R} (a : Assembly S) {l : Set Law}
  (h : Warm l) (g : ∀ L ∈ l, S.gen.Obeys L)


namespace HeatProof

variable {A B C D : R}

open MeasureTheory

/-- Read the thermal left side between two-end-scored cuts,
using only their second moment. -/
private theorem ind_gap (x y : Inds (S.gen.pt A)) {k : ℝ} (hk : 0 ≤ k) :
    (1-k) * gap x.val y.val ≤ gap (shift (-k) x.val) y.val := by
  have hle := le_shift_self hk y.val
  rw [gap_shift_left, neg_neg]
  let u := x.val ⊔ y.val
  have hu := x.isInd.sup y.isInd
  have hy : y.val ≤ u := le_sup_right
  have hd : dist y.val u ^ 2 = vol u - vol y.val := by
    rw [y.isInd.dist_sq_eq hu, inf_eq_left.mpr hy, sup_eq_right.mpr hy]
  have hub : u ≤ shift 1 y.val :=
    hu.le.trans (shift_mono le_rfl y.nonneg)
  have e : gap x.val (shift k y.val) = gap u (shift k y.val) := by
    simp [gap, u, sup_assoc,hle]
  change (1-k) * (vol u - vol y.val) ≤ _
  rw [e, sub_mul, one_mul]
  nth_rw 1 [← hd]

  rw [← (H2.near _ _).disp_sq, ← disp_mean, ← disp_call,
      ← integral_const_mul, ← integral_sub (disp_integrable_sq ..)
        ((disp_integrable ..).const_mul _)]
  refine integral_mono_ae ((disp_integrable_sq ..).sub ((disp_integrable ..).const_mul _))
    (P2.integrable_call (disp_integrable ..) k) ?_
  filter_upwards [disp_ae_nonneg hy, disp_ae_upper hub] with z hz h1
  change z^2 - k * z ≤ (z-k)⁺
  nlinarith [le_posPart (z-k), posPart_nonneg (z-k)]

/-- Homogeneous realization in covariance with predicates. -/
abbrev F := a.E.rightOp

private def cut : Inds (S.gen.pt A) ≃o Subobject ((F a).obj A) where
  toFun x := (a.cut x).opp
  invFun u := a.cut.symm u.unopp
  left_inv x := by change a.cut.symm (a.cut x).opp.unopp = x; simp
  right_inv u := by
    change Subobject (op (a.F.obj (a.ι.obj (op A)))) at u
    change (a.cut (a.cut.symm u.unopp)).opp = u
    simp
  map_rel_iff' := by
    intro x y
    exact Subobject.opp_le_opp.trans (a.cut_le_cut ..)

private theorem size (x : Inds (S.gen.pt A)) :
    SharedCat.size (cut a x) = wt A * vol x.val := by
  have k := size_add_size_opp (a.cut x)
  rw [a.size_cut, a.len_F] at k
  change SharedCat.size (a.cut x).opp = _
  linarith only [k]

private theorem carry (x : Inds (S.gen.pt A)) (y : Inds (S.gen.pt B)) (f : A ⟶ B) :
    S.gen.pred.carry x.val f y.val ↔ (cut a x).push ((F a).map f) ≤ cut a y := by
  change Raw.Carry .. ↔ ((a.cut x).opp.push (a.F.map (a.ι.map f.op)).op ≤ (a.cut y).opp)
  rw [a.carry_iff, ← Subobject.opp_pull, Subobject.opp_le_opp,
    ← Subobject.push_le_iff_le_pull]; rfl

section

variable {m n : ℕ} (p : Copies A m B) (q : Copies A n C) (s : SumFrame B C D)
  (x : Inds (S.gen.pt B)) (M : Matrix (Fin n) (Fin m) ℤ)

private def push : Inds (S.gen.pt C) :=
  ⟨Law.img p q s 0 x.val M, by
    rw [Law.img,q.rep_zero]
    apply (Raw.isInd_grade s.swap _).1
    simp [x.isInd,isInd_zero]⟩


private theorem cut_push :
    cut a (push p q s x M) =
      (cut a x).push ((p.image (F a)).mat (q.image (F a)) M) := by
  refine eq_of_forall_ge_iff (fun v => ?_)
  obtain ⟨y,rfl⟩ := (cut a).surjective v
  rw [OrderIso.le_iff_le, ← Copies.map_mat, ← carry]
  change Law.img .. ≤ y.val ↔ _
  rw [Law.img,q.rep_zero, (Raw.shear_sorts s x.val (p.mat q M) 0).im_le,
    and_iff_right y.nonneg]

end

include g in
private theorem gap_bound (L : Law) (hl : L ∈ l) (hk : 0 ≤ L.k)
    (p : Copies A L.a B) (q : Copies A L.b C) (s : SumFrame B C D)
    (x : Inds (S.gen.pt B)) (y : Inds (S.gen.pt C))
    (M : ∀ j, push p q s x (L.M j) ≤ y) :
    (1-L.k) * gap (push p q s x L.W).val y.val * L.b ≤ L.c := by
  have dy := (L.den_le p q s 0 x.val y.val).mpr
    ⟨by rw [q.rep_zero]; exact y.nonneg, M⟩
  have c := g L hl p q s 0 x.val zero_lt_one (by rw [p.rep_zero]; exact x.nonneg)
    (by rw [p.rep_zero]; exact x.le)
  rw [mul_one, Law.num, mul_one, sup_comm, ← gap] at c
  exact le_trans (mul_le_mul_of_nonneg_right ((ind_gap _ _ hk).trans (gap_mono le_rfl dy))
    (Nat.cast_nonneg ..)) c



private theorem dir (x y : Inds (S.gen.pt C)) :
    dirDist (cut a x) (cut a y) = wt C * gap x.val y.val := by
  rw [dirDist_eq_size_sup_sub, ← map_sup, size, size, gap, mul_sub]; rfl

include g

theorem temperate (A : R) : Temperate l ((F a).obj A) := by
  apply Temperate.of_cuts
  intro L hl ha hb hk
  obtain ⟨B,⟨p⟩⟩ := Copies.exists_of_pos A ha
  obtain ⟨C,⟨q⟩⟩ := Copies.exists_of_pos A hb
  obtain ⟨D,⟨s⟩⟩ := (p.gd.symm.trans q.gd).sum
  refine ⟨_,_,p.image (F a),q.image (F a),fun u v h => ?_⟩
  obtain ⟨x,rfl⟩ := (cut a).surjective u
  obtain ⟨y,rfl⟩ := (cut a).surjective v
  have z := gap_bound g L hl hk.1 p q s x y
    (fun j => by rw [← (cut a).le_iff_le, cut_push]; exact h j)
  rw [← cut_push a p q s, dir, q.wt_eq,
    show len ((F a).obj A) = wt A from (len_op _).trans (a.len_F A)]
  convert! mul_le_mul_of_nonneg_right z (wt_pos A).le using 1
  ring


include h

theorem charZero (n : ℕ) (hn : 0 < n) (X : a.G) : IsIso (n • 𝟙 X) := by
  have k : IsIso (n • 𝟙 (a.E.obj (𝟙_ _))) := by
    have v := (temperate a g (𝟙_ R)).division h hn
    have : IsIso (n • 𝟙 ((F a).obj (𝟙_ R))).unop := by infer_instance
    simpa using! this
  let f := Functor.Monoidal.εIso a.E
  have e : IsIso (n • 𝟙 (𝟙_ a.G)) := by
    simpa using (inferInstance : IsIso (f.hom ≫ (n • 𝟙 _) ≫ f.inv))
  have e' : IsIso (n • 𝟙 (𝟙_ a.G ⊗ X)) := by
    simpa [Functor.map_nsmul] using!
      (inferInstance : IsIso ((tensorRight X).map (n • 𝟙 (𝟙_ _))))
  simpa using (inferInstance : IsIso ((λ_ X).inv ≫ (n • 𝟙 _) ≫ (λ_ X).hom))

theorem hasLinear : Nonempty (Linear ℚ a.G) :=
  ⟨ratLinear (fun n hn X => charZero a h g n (Nat.pos_of_ne_zero hn) X)⟩


/-- The opposite realization of each generator is safe by heat.
Reverse the scalar functional to get generator safety here.
Then amplification gives hereditary safety on each one.
Use split-generation to finish. -/
theorem gaussian [Linear ℚ a.G] : Gaussian a.G := by
  intro d _ _
  obtain ⟨p,hp,hr,hl⟩ := h.choice d
  refine ⟨reversed p,hr,by rw [reversed_involutive]; exact hp, ?_⟩
  intro X
  apply Hereditary.safe
  refine a.generates _ ?_ (Hereditary.sum hr.toScalar)
    (fun i q _ _ hx => hx.subquot i q) X
  intro A T U i q _ _
  refine Safe.safe_subquot hr.toScalar i q (fun k hk => ?_)
  clear hk
  have j : Nonempty (stroke (a.E.obj (op A)) k ≅ a.E.obj (stroke (op A) k)) := by
    induction k with
    | zero => exact ⟨Functor.Monoidal.εIso a.E⟩
    | succ k ih =>
      exact ⟨(ih.some ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso a.E _ (op A)⟩
  have v := (temperate a g (stroke (op A) k).unop).safe hp.toScalar hl
  exact Safe.iso (v.unop hp.toScalar) j.some.symm

end HeatProof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assembly
