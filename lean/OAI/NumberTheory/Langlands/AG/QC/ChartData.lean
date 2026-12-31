module

public import OAI.NumberTheory.Langlands.AG.ChartHom
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# QC on schemes via affine charts

Modules given on all affine charts with compatible base change extend to QC.
We glue the modules on charts using effective descent. Transition maps on
pairwise intersections are given via the criterion for morphisms by testing
on charts.
-/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC

open Space
variable {k : Type} [CommRing k] {X : Space k}

@[expose] public section

/-- Module data on affine charts -/
structure ChartData (X : Space k) where
  obj {A} (x : X A) (hx : IsChart x) : ModuleCat.{0} A
  map {A B} {x : X A} {y : X B} (hx hy) (φ : A ⟶ B) (e : X.map φ x = y) :
    obj x hx →ₛₗ[φ.hom.toRingHom] obj y hy
  map_map {A B C} {x : X A} {y : X B} {z : X C}
    (hx hy hz) (φ : A ⟶ B) (ψ : B ⟶ C)
    (e : X.map φ x = y) (e' : X.map ψ y = z) (m) :
    map hy hz ψ e' (map hx hy φ e m) =
      map hx hz (φ ≫ ψ) (by rw [X.map_comp, e, e']) m
  isBC {A B} {x : X A} {y : X B} (hx hy) (φ : A ⟶ B) (e : X.map φ x = y) :
    IsBC (map hx hy φ e)

end

namespace ChartData

variable (D : ChartData X)
variable {A B : CommAlgCat.{0} k}

def piece (i : Chart X) : QC (Spec i.A) :=
  tilde (D.obj i.x i.isChart)

def cmp (i : Chart X) (u : i.A ⟶ A) {x : X A}
    (hx : IsChart x) (e : i.ι.app u = x) :
    (D.piece i).obj u ≃ₗ[A] D.obj x hx :=
  (toTilde_isBC _ u).compare (D.isBC i.isChart hx u e)

set_option backward.isDefEq.respectTransparency.types false in
lemma cmp_map (i : Chart X) (u : i.A ⟶ A) (v : i.A ⟶ B)
    {x : X A} {y : X B} (hx : IsChart x) (hy : IsChart y)
    (ex : i.ι.app u = x) (ey : i.ι.app v = y)
    (φ : A ⟶ B) (h : u ≫ φ = v) (e : X.map φ x = y)
    (m : (D.piece i).obj u) :
    D.cmp i v hy ey ((D.piece i).map φ h m) =
      D.map hx hy φ e (D.cmp i u hx ex m) := by
  subst v
  unfold piece cmp
  induction m using (toTilde_isBC _ u).inductionOn with
  | mem m =>
    rw [map_toTilde, IsBC.compare_apply, IsBC.compare_apply]
    exact (D.map_map ..).symm
  | add _ _ a b => simp only [map_add', _root_.map_add, a, b]
  | smul _ _ a => simp only [map_smul', _root_.map_smul, a, LinearMap.map_smulₛₗ]; rfl

abbrev Arrow (i j : Chart X) :=
  (pull (pb.fst i.ι j.ι)).obj (D.piece i) ⟶
  (pull (pb.snd i.ι j.ι)).obj (D.piece j)

def Good {i j : Chart X} (g : D.Arrow i j) : Prop :=
  ∀ ⦃A⦄ (q : (pb i.ι j.ι) A) (x : X A) (hx : IsChart x)
    (a : i.ι.app q.val.1 = x) (b : j.ι.app q.val.2 = x) (m),
    D.cmp j _ hx b (g.app q m) = D.cmp i _ hx a m

lemma exists_arrow (i j : Chart X) : ∃ g : D.Arrow i j, D.Good g := by
  let P := pb i.ι j.ι
  let p := pb.fst i.ι j.ι
  have op : OpenImm p := j.openImm.base (pb.isPullback ..).flip
  have := op.scheme
  let h := p ≫ i.ι
  have oh : OpenImm h := op.comp i.openImm
  let t {A} (q : P A) (hq : IsChart q) :
      (D.piece i).obj q.val.1 ≃ₗ[A] (D.piece j).obj q.val.2 :=
    (D.cmp i _ (oh.isChart_iff.mpr hq) rfl).trans
      (D.cmp j _ _ q.property.symm).symm
  have spec {A} (q : P A) hq m :
      D.cmp j _ (oh.isChart_iff.mpr hq) q.property.symm (t q hq m) =
        D.cmp i _ (oh.isChart_iff.mpr hq) rfl m :=
    LinearEquiv.apply_symm_apply _ _
  refine Exists.imp ?_ (exists_chart_hom (fun _ q hq => (t q hq).toLinearMap) ?_)
  · intro g hg A q x hx a b m
    subst x
    have hq : IsChart q := oh.isChart_iff.mp hx
    rw [hg q hq]
    exact spec q hq m
  · intro A B q q' hq hq' φ e m
    subst q'
    let q' := P.map φ q
    have w : X.map φ (h.app q) = h.app q' := (h.naturality ..).symm
    apply (D.cmp j _ (oh.isChart_iff.mpr hq') q'.property.symm).injective
    refine (spec _ hq' _).trans ((D.cmp_map i _ _ (oh.isChart_iff.mpr hq) _ rfl _
      φ rfl w m).trans ?_)
    erw [← spec _ hq]
    exact (D.cmp_map j _ _ _ _ _ _ φ rfl w _).symm

variable {D} {i j l : Chart X}

lemma Good.refl {g : D.Arrow i i} (h : D.Good g)
    (u : (Spec i.A) A) (m : (D.piece i).obj u) :
    g.app ⟨(u, u), rfl⟩ m = m := by
  let d : Spec i.A ⟶ pb i.ι i.ι := pb.lift (𝟙 _) (𝟙 _) rfl
  let a : D.piece i ⟶ D.piece i := (pull d).map g
  have eq : a = 𝟙 _ := chart_hom_ext fun _ x hx n =>
    (D.cmp i x (i.openImm.isChart_iff.mpr hx) rfl).injective
      (h (d.app x) _ _ rfl rfl n)
  exact congrArg (·.app u m) eq

lemma Good.trans {a : D.Arrow i j} {b : D.Arrow j l} {c : D.Arrow i l}
    (ha : D.Good a) (hb : D.Good b) (hc : D.Good c)
    (u : (Spec i.A) A) (v : (Spec j.A) A) (w : (Spec l.A) A)
    (e : i.ι.app u = j.ι.app v) (e' : j.ι.app v = l.ι.app w)
    (m) :
    b.app ⟨(v, w), e'⟩ (a.app ⟨(u, v), e⟩ m) =
      c.app ⟨(u, w), e.trans e'⟩ m := by
  let r := pb.snd i.ι j.ι ≫ j.ι
  let W := pb r l.ι
  let ij := pb.fst r l.ι
  let p := ij ≫ pb.fst _ _
  let q := ij ≫ pb.snd _ _
  let s := pb.snd r l.ι
  have eq : p ≫ i.ι = q ≫ j.ι := by simp only [p, q, Category.assoc, pb.condition]
  have eq' : q ≫ j.ι = s ≫ l.ι := pb.condition ..
  let jl := pb.lift q s eq'
  let il := pb.lift p s (eq.trans eq')
  have oq : OpenImm q :=
    (l.openImm.base (pb.isPullback ..).flip).comp (i.openImm.base (pb.isPullback ..))
  have : IsScheme W := oq.scheme

  let a' : (pull p).obj (D.piece i) ⟶ (pull q).obj (D.piece j) := (pull ij).map a
  let b' : (pull q).obj (D.piece j) ⟶ (pull s).obj (D.piece l) := (pull jl).map b
  let c' : (pull p).obj (D.piece i) ⟶ (pull s).obj (D.piece l) := (pull il).map c
  have H : a' ≫ b' = c' := by
    refine chart_hom_ext fun B t ht n => ?_
    let x := j.ι.app (q.app t)
    have hx : IsChart x := j.openImm.isChart_iff.mpr (oq.isChart_iff.mpr ht)
    exact (D.cmp l (s.app t) hx t.property.symm).injective
      (((hb (jl.app t) x hx rfl t.property.symm (a'.app t n)).trans
        (ha (ij.app t) x hx t.val.1.property rfl n)).trans
        (hc (il.app t) x hx t.val.1.property t.property.symm n).symm)
  exact congrArg (·.app ⟨(⟨(u, v), e⟩, w), e'⟩ m) H

/-- Every chart datum extends to QC. -/
public theorem exists_qc [IsScheme X] (D : ChartData X) :
    ∃ (M : QC X) (e : ∀ ⦃A⦄ (x : X A) (hx), M.obj x ≃ₗ[A] D.obj x hx),
      ∀ ⦃A B⦄ (x : X A) (y : X B) (hx hy) (φ : A ⟶ B)
        (p : X.map φ x = y) (m), e y hy (M.map φ p m) = D.map hx hy φ p (e x hx m) := by
  choose g hg using D.exists_arrow
  let c : Cocycle Chart.ι D.piece :=
    Cocycle.ofOverlap g (fun i _ => (hg i i).refl)
      (fun i j l _ => (hg i j).trans (hg j l) (hg i l))
  obtain ⟨M, a, w⟩ := c.exists_glue Chart.joint.fpqc
  let E {A} (x : X A) hx (i : Chart X) (u : i.A ⟶ A) (p : i.ι.app u = x) :
      M.obj x ≃ₗ[A] D.obj x hx :=
    let L : M.obj (i.ι.app u) ≃ₗ[A] (D.piece i).obj u :=
      appEquiv (a i) u
    (M.moveEquiv p.symm).trans (L.trans (D.cmp i u hx p))
  have ind {A} (x : X A) hx (i j : Chart X) (u : i.A ⟶ A) (v : j.A ⟶ A)
      (p : i.ι.app u = x) (q : j.ι.app v = x) (m) :
      E x hx i u p m = E x hx j v q m := by
    subst x
    refine (hg i j ⟨(u, v), q.symm⟩ _ hx rfl q ((a i).hom.app u m)).symm.trans ?_
    exact congrArg (D.cmp j v hx q) (w i j u v q.symm m)
  refine ⟨M, fun A x hx => E x hx ⟨A, x, hx⟩ (𝟙 _) (X.map_id _), ?_⟩
  intro A B x y hx hy φ p m
  let i : Chart X := ⟨A, x, hx⟩
  have px : i.ι.app (𝟙 A) = x := X.map_id _
  refine (ind y hy _ i _ φ _ p _).trans ?_
  change D.cmp i φ hy p ((a i).hom.app φ (M.move p.symm (M.map φ p m))) =
    D.map hx hy φ p (D.cmp i (𝟙 _) hx px ((a i).hom.app _ (M.move px.symm m)))
  rw [← D.cmp_map i _ φ _ _ _ p φ rfl p]
  apply congrArg (D.cmp i φ hy p)
  erw [← (a i).hom.naturality]
  refine congrArg ((a i).hom.app φ) ?_
  erw [move_map, pull_obj_map, map_move]

end ChartData
end OAI.NumberTheory.Langlands.AG.QC
