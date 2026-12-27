module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.LeafRegular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.LeafScene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along

/-!
# Producing the Garden API from the uniformized cubic
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y

open AlgebraicGeometry CategoryTheory BSD.Common BSD.Plate
open Edge Polar Garden Cubic
open scoped BSD.Common.Analytic

variable {A : Type} [CommRing A]

private lemma piCurve {T : QP A} (h : T.Dim 1) (t : ℕ) :
    (QP.pi (fun _ : Fin t => T)).Dim t := by
  let U n := QP.pi (fun _ : Fin n => T)
  induction t with
  | zero =>
    have : IsIso (U 0).toTrivial.hom := (Sch.isIso_iff_app _).mpr fun _ =>
      ⟨fun _ _ _ => funext fun i => Fin.elim0 i, fun _ => ⟨Fin.elim0, rfl⟩⟩
    have := (Sch.isIso_scheme_iff _).mpr this
    exact (QP.trivial_dim A).of_etale (U 0).toTrivial
  | succ t ih =>
    let f : U (t+1) ⟶ (U t).prod T :=
      QP.prodLift (QP.piLift (fun i => QP.piπ _ i.castSucc)) (QP.piπ _ (Fin.last _))
    have : IsIso f.hom := (Sch.isIso_iff_app _).mpr fun a =>
      ((Fin.snocEquiv (fun _ => T.space.pt a)).symm.trans (Equiv.prodComm ..)).bijective
    have := (Sch.isIso_scheme_iff _).mpr this
    exact (ih.prod h).of_etale f

variable [Algebra ℚ A] {W : WeierstrassCurve A} [W.IsElliptic]
variable {D : ℕ} [Tall D] (L : Leaf D W)

namespace Leaf

include L in
lemma quality (t : ℕ) :
    SmoothOfRelativeDimension (t+1) (X W t).scheme.hom ∧
    Smooth (X W t).scheme.hom ∧
    QuasiCompact (X W t).scheme.hom ∧ QProj (X W t) := by
  have := L.base_dim
  have := (space_good W).1
  let T : QP A := {
    space := space W
    smooth := SmoothOfRelativeDimension.smooth 1 _
    qc := inferInstance
    qp := ⟨_,inferInstance,embed W,inferInstance⟩
  }
  let B := QP.ofAffine (base A) (GeoOps.spec_isAffine _) (SmoothOfRelativeDimension.smooth 1 _)
  let p : B.space.PointMap A := Sch.PointMap.spec _
  let U := (QP.pi (fun _ : Fin t => T)).along p
  exact ⟨(piCurve (T := T) this t).along L.base_dim p, U.smooth,U.qc,U.qp⟩

/-- Our t-th power. -/
def vine (t : ℕ) : QP ℚ where
  space := X W t
  smooth := (L.quality t).2.1
  qc := (L.quality t).2.2.1
  qp := (L.quality t).2.2.2

lemma dim (t) : (L.vine t).Dim (t+1) := (L.quality t).1

end Leaf

omit [W.IsElliptic] in
instance : IsIso (π W 0) :=
  (Sch.isIso_iff_app _).mpr fun _ =>
    ⟨fun _ _ e => Xeq e (fun i => Fin.elim0 i), fun x => ⟨⟨x,Fin.elim0⟩,rfl⟩⟩

section
omit [W.IsElliptic]
variable (W)

/-- Identify functions on the 0-th power with the base ring. -/
def x0val : (X W 0).Func →+* A :=
  (X W 0).eval ⟨Sch.specId _,Fin.elim0⟩

lemma x0val_eval {R : Type} [CommRing R] {s : ℚ →+* R} (x : (X W 0).pt s) (f) :
    (X W 0).eval x f = x.1.val (x0val W f) :=
  Eq.trans (congrArg (fun z => (X W 0).eval z f) (Xeq rfl (fun i => Fin.elim0 i)))
    (DFunLike.congr_fun (Sch.eval_map (X := X W 0) x.1.val x.1.property ⟨Sch.specId _,Fin.elim0⟩) f)

lemma x0val_bijective : Function.Bijective (x0val W) := by
  refine ⟨fun f g e => Sch.func_ext fun x => by rw [x0val_eval,x0val_eval,e], ?_⟩
  intro a
  exact ⟨_, (X W 0).eval_mkFunc (fun x => x.1.val a) (fun _ _ _ => rfl)
    ⟨Sch.specId _,Fin.elim0⟩⟩

def x0equiv : (X W 0).Func ≃+* A :=
  RingEquiv.ofBijective _ (x0val_bijective W)

instance : (X W 0).Aff :=
  Sch.Aff.of_iso (asIso (π W 0))

instance [IsDedekindDomain A] : IsDedekindDomain (X W 0).Func where
  toIsDomain := (x0equiv W).injective.isDomain _
  toIsNoetherian := isNoetherianRing_of_ringEquiv A (x0equiv W).symm
  toIsIntegralClosure := IsIntegrallyClosed.of_equiv (x0equiv W).symm
  toDimensionLEOne := Ring.DimensionLEOne.of_ringEquiv (x0equiv W)

end

namespace Leaf

variable {t : ℕ}

/-- Uniformization in flat coordinates. -/
def entry (r : ℚ →+* ℂ) (M : Label D) (z : ℂ) (x : Fin t → Tor) :
    (X W t).pt r :=
  ⟨⟨(L.pt M z).val,Subsingleton.elim _ _⟩,fun i => L.fib M z (x i)⟩

def book (t) (r : ℚ →+* ℂ) : Book D t ((L.vine t).scene r) where
  ch M q := L.entry r M q.1 (positions q.2)
  iso := by
    obtain rfl : r = algebraMap ℚ ℂ := Subsingleton.elim ..
    have := (L.quality t).2.1
    have := (L.quality t).2.2.1
    have : IsSeparated (X W t).scheme.hom :=
      inferInstanceAs (IsSeparated (L.vine t).space.scheme.hom)
    exact fun M q hq => L.iso_ch (L.dim t) M hq
  onto := by
    obtain rfl : r = algebraMap ℚ ℂ := Subsingleton.elim ..
    exact L.ch_onto
  periodic := by
    obtain rfl : r = algebraMap ℚ ℂ := Subsingleton.elim ..
    exact fun M n q _ => L.ch_add M n q
  switch := by
    obtain rfl : r = algebraMap ℚ ℂ := Subsingleton.elim ..
    exact fun γ M q hq => L.ch_switch γ M hq
  trans := by
    obtain rfl : r = algebraMap ℚ ℂ := Subsingleton.elim ..
    intro M N x y hx hy e
    obtain ⟨γ,n,rfl,rfl⟩ := L.ch_match hy hx e.symm
    exact ⟨γ⁻¹,-n,by simp [← tag_mul], by rw [← addL_add]; simp [← move_mul _ _ hy]⟩

section
variable {L} {D' : ℕ} [Tall D'] {A' : Type} [CommRing A'] [Algebra ℚ A']
  {V : WeierstrassCurve A'} [V.IsElliptic]
  {L' : Leaf D' V} {d : Label D → Label D'}

lemma Turn.entry (u : L.Turn L' d) (r) (M) {z : ℂ} (hz : 0 < z.im) (x) :
    (u.hom t).app r (L.entry r M z x) = L'.entry r (d M) z x := by
  obtain rfl : r = algebraMap ℚ ℂ := Subsingleton.elim ..
  exact Xeq (u.down_pt M hz) (fun i => u.rel_eq M hz (x i))

end

/-- Geometry data from a leaf. -/
def seed [IsDedekindDomain A] (u : ∀ g : Label D, L.Turn L (g * ·)) :
    Seed D where
  vine := L.vine
  dim := L.dim
  aff := inferInstanceAs ((X W 0).Aff)
  dedekind := inferInstanceAs (IsDedekindDomain (X W 0).Func)
  book := L.book
  ch := L.entry
  book_ch _ _ _ := rfl
  linear a P := ⟨L.matrixMap a P⟩
  linear_ch a P r M z hz x :=
    congrArg (Sigma.mk _) (funext fun i => L.rowRel_fib (a i) (P i) M hz x)
  deck g t := ⟨(u g).hom t⟩
  deck_ch g r M _ hz x := (u g).entry r M hz x
  W := L.Wfn
  frame_W := L.frame_Wfn
  alg_W {h} hh r {U} f hf := by
    obtain rfl : r = algebraMap ℚ ℂ := Subsingleton.elim ..
    let p : X W 1 ⟶ C W := (Sch.piπ _ 0).restrict _
    obtain ⟨v,hv⟩ := L.gm_Wfn hh (f.hom ≫ p) (fun y => by
      obtain ⟨M,z,x,hz,hx,e⟩ := hf y
      exact ⟨M,z,x,hz,hx,congrArg (p.app _) e⟩)
    exact ⟨⟨v⟩,fun y M z x hz hx e => hv y M z x hz hx (congrArg (p.app _) e)⟩

end Leaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y
