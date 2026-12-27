module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CodimOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CrossChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.LeafRegular

/-!
# Incidence divisors

On `vine D t` we cut out the torsion incidences as divisors by
pulling back the origin divisor. These are regular except in
the degenerate case (zero row).

On `vine D 1` this gives us a cut for each marking, simply a
translate of the origin cut. For the W divisor calculation we
record the ribbon coordinates at such a section.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden

open CategoryTheory BSD.Common BSD.Plate Edge Polar
open scoped BSD.Common.Analytic

variable {D t : ℕ} [Tall D]

section submersion

open Filter _root_.Topology Topology

private def winch (v : Fin t → ℤ) : Plane t →L[ℝ] Plane 1 :=
  LinearMap.toContinuousLinearMap {
    toFun p := (p.1, mkF fun _ => ∑ i, v i • row p.2 i)
    map_add' _ _ := Prod.ext rfl (row_ext fun _ => by simp [Finset.sum_add_distrib])
    map_smul' _ _ := Prod.ext rfl (row_ext fun _ => by simp [Finset.smul_sum, smul_comm])
  }

private lemma winch_onto {v : Fin t → ℤ} (hv : v ≠ 0) :
    Function.Surjective (winch v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hi' : (v i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  intro p
  refine ⟨(p.1,mkF (fun j => if i=j then (v i : ℝ)⁻¹ • row p.2 0 else 0)),
    Prod.ext rfl (row_ext fun j => ?_)⟩
  obtain rfl : j = 0 := Subsingleton.elim ..
  change row (mkF _) _ = _
  simp only [row_mkF, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true]
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_inv_smul₀ hi']

lemma rowOp_tangent {v : Fin t → ℤ} (hv : v ≠ 0) (P : Tile D)
    (r : ℚ →+* ℂ) (x : (vine D t).space.pt r) :
    Function.Surjective ((rowOp v P).hom.tangent x) := by
  obtain ⟨M,p,hp,rfl⟩ := (book D t r).onto x
  obtain ⟨a,ha⟩ := positions_surjective (fun _ : Fin 1 => spot M P)
  let f (q) := winch v q + (0,a)
  have fst (q) : (f q).1 = q.1 := add_zero _
  have e : ((rowOp v P).pt r) ∘ (book D t r).ch M
      =ᶠ[𝓝 p] (book D 1 r).ch M ∘ f := by
    filter_upwards [near_high hp] with q hq
    rw [Function.comp_apply, Function.comp_apply, book_ch, book_ch, fst]
    change (rowOp v P).hom.app r _ = _
    rw [rowOp_ch _ _ _ _ hq]
    refine congrArg _ (funext fun i => ?_)
    change _ = positions (mkF _ + a) i
    rw [map_add,ha,Pi.add_apply]
    simp only [positions_apply,row_mkF,map_sum,map_zsmul]
  let B := ((vine D 1).scene r).toStage
  have h : Function.Surjective ((flat t).D B ((book D 1 r).ch M ∘ f) p) := by
    have hf : (flat t).SmoothAt (flat 1) f p :=
      Stage.smooth_room_iff.mpr ((winch v).contDiff.add contDiff_const) p
    obtain ⟨_,hg⟩ := (book D 1 r).local_ch M (f p) (by rw [fst]; exact hp)
    rw [Function.comp_def,hf.D_trans hg.smooth]
    refine hg.bijective.2.comp ?_
    change Function.Surjective (fderiv ℝ f p)
    rw [show fderiv ℝ f p = winch v from ((winch v).hasFDerivAt.add_const _).fderiv]
    exact winch_onto hv
  rw [← Stage.DTo_eq_D, ← e.eq_of_nhds, ← Stage.DTo_congr _ _ e,
    Stage.DTo_eq_D, Function.comp_def, ((book D t r).smoothAt M hp).D_trans
      (((rowOp v P).hol_pt r _).smooth), QP.Hom.D_pt] at h
  exact Function.Surjective.of_comp h

end submersion

section marks

/-- The section given by a marking. -/
def mark (P : Tile D) : vine D 0 ⟶ vine D 1 := sectionOf (fun _ => P)

lemma mark_ch (P : Tile D) (r M) {z : ℂ} (hz : 0 < z.im) :
    (mark P).hom.app r (rootPt r M z) = ch r M z (fun _ => spot M P) :=
  sectionOf_rootPt _ _ _ hz

lemma pr₀_ch (r M) {z : ℂ} (hz : 0 < z.im) (w) :
    (pr D 0).hom.app r (ch r M z w) = rootPt r M z := by rw [pr_ch _ _ hz,ch_root]

lemma mark_pr (P : Tile D) : mark P ≫ pr D 0 = 𝟙 _ :=
  ext_rootPt here fun M z hz => by
    rw [QP.comp_hom,Sch.comp_app,mark_ch _ _ _ hz,pr₀_ch _ _ hz]
    rfl

lemma pr_mark (P : Tile D) {R : Type} [CommRing R] {a : ℚ →+* R} (x) :
    (pr D 0).hom.app a ((mark P).hom.app a x) = x := by
  rw [← Sch.comp_app, ← QP.comp_hom, mark_pr]
  rfl

open AlgebraicGeometry in
lemma codim_mark (P : Tile D) : QP.ClosedCodim (mark P) 1 := by
  have : IsClosedImmersion ((mark P).hom.scheme.left ≫ (pr D 0).hom.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, ← QP.comp_hom, mark_pr, QP.id_hom,
      Sch.scheme_id, Over.id_left]
    infer_instance
  have := IsClosedImmersion.of_comp (mark P).hom.scheme.left (pr D 0).hom.scheme.left
  exact QP.ClosedCodim.of_dim (dim_vine D 0) (dim_vine D 1) rfl

def shift (P : Tile D) : vine D 1 ⟶ vine D 1 := rowOp 1 P

lemma shift_ch (P : Tile D) (r M) {z : ℂ} (hz : 0 < z.im) (w) :
    (shift P).hom.app r (ch r M z w) = ch r M z (fun _ => w 0 + spot M P) := by
  simp [shift,rowOp_ch _ _ _ _ hz]

lemma shift_zero (D) [Tall D] : shift (D := D) 0 = 𝟙 _ :=
  ext_ch here fun M z hz w => by
    rw [shift_ch _ _ _ hz, map_zero]
    exact congrArg _ (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim ..
      simp)

lemma shift_pr (P : Tile D) : shift P ≫ pr D 0 = pr D 0 :=
  ext_ch here fun M z hz w => by
    rw [QP.comp_hom,Sch.comp_app,shift_ch _ _ _ hz,pr₀_ch _ _ hz,pr₀_ch _ _ hz]

lemma rowOp_shift (v : Fin t → ℤ) (P Q : Tile D) :
    rowOp v P ≫ shift Q = rowOp v (P+Q) :=
  ext_ch here fun M z hz w => by
    rw [QP.comp_hom,Sch.comp_app,rowOp_ch _ _ _ _ hz,shift_ch _ _ _ hz,rowOp_ch _ _ _ _ hz]
    simp [add_assoc]

lemma shift_shift (P Q : Tile D) : shift P ≫ shift Q = shift (P+Q) :=
  rowOp_shift ..

lemma mark_shift (P Q : Tile D) : mark P ≫ shift Q = mark (P+Q) :=
  ext_rootPt here fun M z hz => by
    rw [QP.comp_hom,Sch.comp_app,mark_ch _ _ _ hz,shift_ch _ _ _ hz,mark_ch _ _ _ hz]
    simp

end marks

section incidence

variable {R : Type} [CommRing R] {a : ℚ →+* R}

/-- The origin divisor. -/
def peg (D) [Tall D] : Cut (vine D 1).space :=
  (codim_mark 0).exists_cut.choose

lemma peg_regular (D) [Tall D] : (peg D).Regular :=
  (codim_mark 0).exists_cut.choose_spec.1

lemma peg_zero (x) :
    (peg D).Zero x ↔ (mark 0).hom.app a ((pr D 0).hom.app a x) = x := by
  rw [show (peg D).Zero x ↔ ∀ i, ((peg D).single i).Zero x from
    ⟨fun h _ => h, fun h => h ()⟩, peg,
    ← (codim_mark 0).exists_cut.choose_spec.2.range]
  constructor
  · rintro ⟨y,rfl⟩
    rw [pr_mark]
  · exact fun h => ⟨_,h⟩

/-- The locus v(raw)+P=0. -/
def incidence (v : Fin t → ℤ) (P : Tile D) : Cut (vine D t).space :=
  (peg D).pull (rowOp v P).hom

lemma incidence_regular {v : Fin t → ℤ} (P : Tile D) (hv : v ≠ 0) :
    (incidence v P).Regular := by
  rw [← Cut.single_cross, Cross.iff_ac here]
  intro x
  exact CrossAt.pull _ x ((Cut.single_cross.mpr (peg_regular D)).atPt _) (rowOp_tangent hv P _ x)

lemma incidence_zero (v : Fin t → ℤ) (P : Tile D) (r M) (q : Plane t) (hq : 0 < q.1.im) :
    (incidence v P).Zero ((book D t r).ch M q) ↔ tracePt v P M q = 0 := by
  rw [incidence,Cut.pull_zero,rowOp_book _ _ _ _ hq,peg_zero,
    pr₀_ch _ _ hq,mark_ch _ _ _ hq,(inj_ch _ _ hq).eq_iff,map_zero]
  exact ⟨fun e => congrFun e.symm 0, fun e => by rw [e]⟩

/-- The marked section as divisor. -/
def twig (P : Tile D) : Cut (vine D 1).space :=
  (peg D).pull (shift (-P)).hom

lemma twig_regular (P : Tile D) : (twig P).Regular :=
  incidence_regular _ one_ne_zero

lemma twig_translate (v : Fin t → ℤ) (P Q : Tile D) :
    (twig Q).pull (rowOp v P).hom = incidence v (P-Q) := by
  rw [incidence,sub_eq_add_neg,← rowOp_shift]
  rfl

lemma twig_zero (P : Tile D) (x) :
    (twig P).Zero x ↔ (mark P).hom.app a ((pr D 0).hom.app a x) = x := by
  rw [twig,Cut.pull_zero,peg_zero,← Sch.comp_app (shift (-P)).hom,← QP.comp_hom,shift_pr]
  constructor
  · intro e
    have e := congrArg ((shift P).hom.app a) e
    rw [← Sch.comp_app (mark 0).hom, ← Sch.comp_app (shift (-P)).hom,
      ← QP.comp_hom, ← QP.comp_hom, mark_shift, shift_shift, neg_add_cancel,
      shift_zero,zero_add] at e
    exact e
  · intro e
    have e := congrArg ((shift (-P)).hom.app a) e
    rw [← Sch.comp_app (mark P).hom, ← QP.comp_hom,mark_shift,add_neg_cancel] at e
    exact e

end incidence

section chart

variable {R : Type} [CommRing R] {a : ℚ →+* R}
open BSD.Common.Cubic Y

private def portrait (D) [Tall D] : vine D 1 ⟶ QP.ps ℚ (Fin 3) :=
  ⟨⟨fun _ x => ((ribbon D 0).pt x).proj,(ribbon D 0).pt_map⟩⟩

theorem at_mark_zero (x) :
    (ribbon D 0).At ((mark 0).hom.app a x) true 0 0 := by
  let hol : vine D 1 ⟶ QP.ps ℚ (Fin 3) :=
    ⟨⟨fun _ x => (Point.origin ((ribbon D 0).W ((pr D 0).hom.app _ x))).proj,
      fun i w x => congrArg Point.proj (Point.map_origin _
        (by rw [(ribbon D 0).W_map i w,(pr D 0).hom.naturality])).symm⟩⟩
  have e : mark 0 ≫ portrait D = mark 0 ≫ hol := by
    apply ext_rootPt here
    intro M z hz
    rw [QP.comp_hom,QP.comp_hom,Sch.comp_app,Sch.comp_app,mark_ch _ _ _ hz,map_zero]
    apply congrArg Point.proj
    apply Pew.At.point (ribbon_zero _ _ hz (fun _ => 0) rfl)
    rw [Pew.At, _root_.ite_eq_left rfl]
    exact .inl ⟨0,by simp,by simp, by simpa using Point.coords_origin _⟩
  apply (ribbon D 0).origin
  exact Point.ext (congrArg (fun f => f.hom.app a x) e)

local notation "V" => QP.space (vine D 0)

private lemma func_ext {t u : (V).Func}
    (h : ∀ M (z : ℂ), 0 < z.im → (V).eval (rootPt here M z) t = (V).eval (rootPt here M z) u) :
    t=u := by
  let mk (t) : vine D 0 ⟶ QP.ga ℚ :=
    ⟨⟨fun _ x => (V).eval x t, fun i w x => Sch.eval_map_apply i w x t⟩⟩
  have e : mk t = mk u := ext_rootPt here h
  exact Sch.func_ext (fun x => congrArg (fun f => f.hom.app _ x) e)

/-- Coordinates at the marked point. -/
structure Signs (P : Tile D) (t e : (V).Func) : Prop where
  atMark {R : Type} [CommRing R] {a : ℚ →+* R} (x : (V).pt a) :
    (ribbon D 0).At ((mark P).hom.app a x) false ((V).eval x t) ((V).eval x e)
  ne : P ≠ 0

lemma exists_signs {P : Tile D} (hP : P ≠ 0) : ∃ t e, Signs P t e := by
  have h := contains_test here (PS.aff ℚ 2) (mark P ≫ portrait D).hom (fun x => by
    obtain ⟨M,z,hz,rfl⟩ := onto_rootPt here x
    rw [QP.comp_hom,Sch.comp_app,mark_ch _ _ _ hz,PS.aff_contains]
    have g := ribbon_affine (t := 0) here M hz (fun _ => spot M P)
      ((map_ne_zero_iff _ (spot_injective M)).mpr hP)
    exact (Point.inChart_iff _).mpr ⟨_,_,g⟩) (V).gpt
  rw [PS.aff_contains,QP.comp_hom,Sch.comp_app] at h
  obtain ⟨t,e,g⟩ := (Point.inChart_iff _).mp h
  change (ribbon D 0).At ((mark P).hom.app _ (V).gpt) false t e at g
  refine ⟨t,e,fun x => ?_,hP⟩
  have k := g.map ((V).eval x) (Sch.eval_over x)
  rwa [← (mark P).hom.naturality,Sch.map_eval_gpt] at k

namespace Signs

variable {P : Tile D} {s f : (vine D 0).space.Func} (h : Signs P s f)
include h

lemma not_zero (M) : spot M P ≠ 0 :=
  (map_ne_zero_iff _ (spot_injective M)).mpr h.ne

lemma eval (M) {z : ℂ} (hz : 0 < z.im) :
    (V).eval (rootPt here M z) s = (voucher D 0).x M z (spot M P) ∧
    (V).eval (rootPt here M z) f = (voucher D 0).y M z (spot M P) := by
  have g := h.atMark (rootPt here M z)
  rw [mark_ch _ _ _ hz] at g
  exact g.unique (ribbon_affine _ _ hz _ (h.not_zero M))

lemma neg : Signs (-P) s (-f) := by
  obtain ⟨u,g,k⟩ := exists_signs (neg_ne_zero.mpr h.ne)
  obtain rfl : s = u := func_ext (fun M z hz => by
    rw [(h.eval _ hz).1,(k.eval _ hz).1,map_neg,((voucher D 0).parity _ _ hz _ (h.not_zero M)).1])
  obtain rfl : -f = g := func_ext (fun M z hz => by
    rw [map_neg,(h.eval _ hz).2,(k.eval _ hz).2,map_neg,
      ((voucher D 0).parity _ _ hz _ (h.not_zero M)).2])
  exact k

lemma unit (hP : P+P ≠ 0) (x : (V).pt a) : IsUnit ((V).eval x f) := by
  apply unit_test here
  intro y hy
  have g := h.atMark y
  have k := h.neg.atMark y
  rw [map_neg,hy,neg_zero] at k
  rw [hy] at g
  have e := g.point k (by rw [pr_mark,pr_mark])
  obtain ⟨M,z,hz,rfl⟩ := onto_rootPt here y
  rw [mark_ch _ _ _ hz,mark_ch _ _ _ hz] at e
  exact hP (eq_neg_iff_add_eq_zero.mp (spot_injective M (congrFun (inj_ch _ _ hz e) 0)))

end Signs

end chart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden
