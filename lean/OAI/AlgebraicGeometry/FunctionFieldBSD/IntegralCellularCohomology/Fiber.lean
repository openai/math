module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Kummer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.FixEquiv
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.API
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Division
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.TameExact
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Fixed fiber trace

Match the torsion trace in the finite-level formula with the
geometric Frobenius trace in the moments.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Elle La Sel

variable {p ℓ : ℕ} [Fact p.Prime]
variable [Fact ℓ.Prime]

private lemma ztr_torsion {S : Site} {F : AbSh S} (f : F.Arrow F)
    {P : Type*} [AddCommGroup P] (e : P ≃+ F.H 0)
    (g : P →+ P) (sq : ∀ x, e (g x) = f.H 0 (e x))
    (lat : (Tate.tower P ℓ).IsLattice)
    (n : ℕ) (ses : AbSh.ShortExact (F.torsionι (ℓ^n)) (ℓ^n • AbSh.Hom.id F)) :
    ztr (ℓ^n) ((f.torsion (ℓ^n)).H 0) =
      PadicInt.toZModPow n (LinearMap.trace ℤ_[ℓ] _ (Tate.towerMap ℓ g).lim) := by
  rw [← lat.ztr_eq]
  let i := (F.torsionι (ℓ^n)).H 0
  have inj : Function.Injective i :=
    Cx.inj_of_exact_zero (ses.les.left (sub_add_cancel 0 1)) (F.H_neg (by decide))
  have mul : (ℓ^n • AbSh.Hom.id F).H 0 = ℓ^n • AddMonoidHom.id _ := by
    rw [← AbSh.Hom.id_H]; exact map_nsmul (AbSh.Hom.HAdd 0) _ _
  have ex (x : P) : ℓ^n • x = 0 ↔ e x ∈ Set.range i := by
    rw [← e.injective.eq_iff, map_nsmul, map_zero]
    simpa only [mul, AddMonoidHom.smul_apply, AddMonoidHom.id_apply] using ses.les.mid 0 (e x)
  let j : _ →+ Tate.tower P ℓ n :=
    (e.symm.toAddMonoidHom.comp i).codRestrict _ fun y =>
      (ex _).mpr ⟨y, (e.apply_symm_apply _).symm⟩
  have eq (x) : e (j x).1 = i x := e.apply_symm_apply _
  have bij : Function.Bijective j := by
    refine ⟨fun x y h => inj (by rw [← eq, ← eq, h]), fun x => ?_⟩
    obtain ⟨y, hy⟩ := (ex x.1).mp x.2
    exact ⟨y, Subtype.ext (e.injective ((eq y).trans hy))⟩
  refine ztr_conj ((lat.zfree n).of_equiv (AddEquiv.ofBijective j bij).symm) bij ?_
  intro x
  refine Subtype.ext (e.injective ?_)
  rw [eq, Tate.towerMap_f_val, sq, eq]
  have h := congrArg (fun a => a.H 0) (f.torsion_square (ℓ^n))
  simp only [AbSh.Arrow.comp_H, AbSh.Hom.arrow_H] at h
  exact DFunLike.congr_fun h.symm x

theorem Ready.trace_fiber [FFPoly.Available]
    {A : AGp (Sp (G p))} (h : Ready A ℓ) (hA : A.Good)
    {r : ℕ} {K : Type} [Field K] [Finite K] (i : K →+* k p) (card : Nat.card K = p^r)
    (hℓ : (ℓ : K) ≠ 0) (x : (Sp (G p)).pt K) :
    ∃ t : ℤ_[ℓ], (t : ℚ_[ℓ]) = FFPoly.tr (A.baseChange x.hom) ∧
      ∀ n, ztr (ℓ^n) ((h.fiber n (fixEquiv i card x)).F.H 0) = PadicInt.toZModPow n t := by
  let B := A.baseChange x.hom
  have hB : B.Good := hA.baseChange _
  let s := Sp.pt i
  have lat : (Tate.tower (B.pt s) ℓ).IsLattice :=
    let fin := FFPoly.finite_torsion hB s hℓ
    let surj := FFPoly.surj_smul hB s hℓ
    ⟨Tate.finiteT _ _ fin, Tate.freeT _ _ fin, Tate.strict _ _, Tate.proj_surjective _ _ surj⟩
  have gpow (a) : (geo p r a)^Nat.card K = a := card.symm ▸ pow_geo r a
  have fix : s.map (geo p r) = s := FFPoly.fixes_geo i _ gpow
  let g := B.map _ fix
  refine ⟨LinearMap.trace ℤ_[ℓ] _ (Tate.towerMap ℓ g).lim, ?_, fun n => ?_⟩
  · rw [← lat.trace_rat]
    exact ((FFPoly.result hB).trace i ℓ hℓ _ gpow fix).symm
  · let y := fixEquiv i card x
    have hx : x.hom.pt s = y.val := rfl
    let c := A.cart x.hom
    let e := (c.pt hx).trans (A.etH0Pt y.val)
    let f := A.etPull (Sp.map (geo p r)) (congrArg Scheme.pt.hom y.property)
    refine ztr_torsion f e g (fun a => ?_) lat n ((h n).exact_et _)
    dsimp only [e, AddEquiv.trans_apply, g, f]
    rw [c.pt_map hx hx _ fix y.property a, A.etPull_H0Pt]

end OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell
