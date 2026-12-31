module

public import OAI.NumberTheory.Langlands.AG.WP.Aff
public import OAI.NumberTheory.Langlands.AG.Ample
public import OAI.NumberTheory.Langlands.AG.QC.QSumRank

import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Linear slices

Slicing a cone by a linear coordinate equal to one is precisely
one projective chart.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.WP
open QC Space

variable {k : Type} [CommRing k] {X : Space k} {A B : CommAlgCat.{0} k}

namespace Row

variable {M : QC X}

def sectionOf (s : M.Sec) : (ProjB.O1 M).sheaf.Sec :=
  (s.pull (Grass.π M 1)).map (Grass.q M 1)

abbrev openOf (s : M.Sec) := (sectionOf s).away

lemma openImm (s : M.Sec) : OpenImm (openOf s).ι :=
  openImm_onSet ((sectionOf s).isOpen_nonvanishing (ProjB.O1 M).isLine.isBundle)

variable {s : M.Sec}

lemma isFrame (p : (openOf s).space A) :
    (ProjB.O1 M).IsFrame ((sectionOf s).eval p.val) :=
  (Sec.away_mem_line ..).mp p.property

lemma surj {x : X A} (r : M.obj x →ₗ[A] A) (h : r (s.eval x) = 1) :
    Function.Surjective r :=
  fun a => ⟨a • s.eval x, by rw [map_smul,h,smul_eq_mul,mul_one]⟩

def pt {x : X A} (r : M.obj x →ₗ[A] A) (h : r (s.eval x) = 1) :
    (openOf s).space A := by
  let e := r.quotKerEquivOfSurjective (surj r h)
  refine ⟨⟨x,r.ker,(HasRank.self A).equiv e.symm⟩, ?_⟩
  apply (Sec.away_mem_line ..).mpr
  exact Line.IsFrame.of_pair e.toLinearMap h

lemma map_pt (φ : A ⟶ B) {x : X A} {r : M.obj x →ₗ[A] A} {h : r (s.eval x) = 1}
    {r' : M.obj (X.map φ x) →ₗ[B] B} {h' : r' (s.eval _) = 1}
    (hr : ∀ a, r' (M.map φ rfl a) = φ (r a)) :
    (openOf s).space.map φ (pt r h) = pt r' h' := by
  apply Subtype.ext
  exact Grass.map_eq_iff.mpr ⟨rfl, QuotientPoint.ext
    ((M.isBC φ (x := x) rfl).spanMap_ker (unit_isBC_aux φ) hr (surj r h))⟩

lemma exists_pt (p : (openOf s).space A) :
    ∃ r : M.obj p.val.base →ₗ[A] A, ∃ h : r (s.eval _) = 1, pt r h = p := by
  let e := (isFrame p).frame
  refine ⟨e.coeffL.toLinearMap.comp p.val.pt.kernel.mkQ,
    congrArg e.coeff (isFrame p).vec_frame.symm |>.trans e.coeff_vec, ?_⟩
  refine Subtype.ext (congrArg (Grass.Point.mk _) (QuotientPoint.ext ?_))
  ext a
  exact (map_eq_zero_iff e.coeffL e.coeffL.injective).trans (Submodule.Quotient.mk_eq_zero _)

lemma inj_pt {x : X A} {r r' : M.obj x →ₗ[A] A} {h : r (s.eval x) = 1}
    {h' : r' (s.eval _) = 1} (e : pt r h = pt r' h') : r = r' := by
  have e' : r.ker = r'.ker := by
    rw [pt,pt] at e
    injection e with f
    injection f with _ g
    exact congrArg QuotientPoint.kernel g
  ext a
  have : a - r a • s.eval x ∈ r'.ker := by
    rw [← e', LinearMap.mem_ker, map_sub, map_smul,h,smul_eq_mul,mul_one,sub_self]
  rw [LinearMap.mem_ker,map_sub,map_smul,h',smul_eq_mul,mul_one,sub_eq_zero] at this
  exact this.symm

lemma affine [Grass.API] [AmpleAPI] (s : M.Sec) (h : M.IsFinite) :
    Affine ((openOf s).ι ≫ Grass.π M 1) :=
  (ProjB.relAmple_O1 h).affine_away (Grass.proper_π h 1).universallyClosed _

lemma smooth [Grass.API] (s : M.Sec) (h : M.IsBundle) :
    Smooth ((openOf s).ι ≫ Grass.π M 1) :=
  (openImm s).etale.smooth.comp (Grass.smooth_π h _)

end Row

lemma bundle_block {M : QC X} (h : M.IsBundle) : (block M).IsBundle :=
  fun _ x => ((unit_isLine X).isBundle x).prod (h x)

variable {I : Type} [Finite I] {E : I → QC X}

@[instance_reducible] def linearForms (E : I → QC X) := block (qsum E)

lemma bundle_linearForms (h : ∀ i, (E i).IsBundle) : (linearForms E).IsBundle :=
  bundle_block (IsBundle.qsum h)

lemma rank_linearForms [Fintype I] {n : I → ℕ} (h : ∀ i, (E i).HasRank (n i)) :
    (linearForms E).HasRank (1 + ∑ i, n i) :=
  fun _ x => (unit_isLine X x).prod (QC.HasRank.qsum h x)


namespace Vec
variable {x : X A} {y : X B}

def asRow (z : Vec E x) : (linearForms E).obj x →ₗ[A] A :=
  letI := Fintype.ofFinite I
  (LinearMap.lsmul A A z.u).coprod (∑ i, (z.v i).comp (LinearMap.proj i))

lemma asRow_mk [fi : Fintype I] (z : Vec E x) (a : A) (b : ∀ i, (E i).obj x) :
    z.asRow (a,b) = z.u * a + ∑ i, z.v i (b i) := by
  unfold asRow
  rw [Subsingleton.elim fi (Fintype.ofFinite I)]
  dsimp only
  erw [LinearMap.coprod_apply,LinearMap.sum_apply]
  rfl

lemma asRow_u (z : Vec E x) :
    z.asRow ((1 : A),(0 : ∀ i, (E i).obj x)) = z.u := by
  let := Fintype.ofFinite I
  rw [asRow_mk]
  simp

lemma asRow_v [DecidableEq I] (z : Vec E x) (i : I) (a : (E i).obj x) :
    z.asRow ((0 : A),(Pi.single i a : ∀ i, (E i).obj x)) = z.v i a := by
  let := Fintype.ofFinite I
  rw [asRow_mk,mul_zero,zero_add,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intros; rw [Pi.single_eq_of_ne ‹_›,map_zero]
  · simp


lemma asRow_inj : Function.Injective (@asRow _ _ _ A I _ E x) := by
  classical
  intro z z' h
  refine Vec.ext ?_ (funext fun i => LinearMap.ext fun a => ?_)
  · rw [← asRow_u,← asRow_u,h]
  · rw [← asRow_v,← asRow_v,h]

lemma asRow_surj (r : (linearForms E).obj x →ₗ[A] A) : ∃ z : Vec E x, z.asRow = r := by
  classical
  let := Fintype.ofFinite I
  let z : Vec E x := ⟨r (1,0), fun i =>
    (r.comp (LinearMap.inr A A _)).comp (LinearMap.single A (fun i => (E i).obj x) i)⟩
  have u : z.asRow _ = r (1,0) := z.asRow_u
  refine ⟨z, LinearMap.ext ?_⟩
  rintro ⟨a,b⟩
  have v (i : I) : z.asRow (0,Pi.single i (b i)) = r (0,Pi.single i (b i)) :=
    z.asRow_v _ _
  have e : (a,b) = a • ((1,0) : (linearForms E).obj x) + ∑ i, ((0,Pi.single i (b i)) : _) := by
    ext <;> simp
    · erw [Prod.fst_sum]; exact Finset.sum_const_zero
    · erw [Prod.snd_sum]; exact (Finset.univ_sum_single b).symm
  rw [e,map_add,map_smul,u,map_sum,map_add,map_smul,map_sum]
  simp_rw [v]

lemma asRow_map (z : Vec E x) (φ : A ⟶ B) (h : X.map φ x = y) (c) :
    (z.map φ h).asRow ((linearForms E).map φ h c) = φ (z.asRow c) := by
  let := Fintype.ofFinite I
  rcases c with ⟨a,b⟩
  erw [asRow_mk,asRow_mk]
  rw [map_add,map_mul,map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => map_v ..)

end Vec


namespace Pivot

def pivot : Pivot E → (linearForms E).Sec
  | .u => Sec.ofHom (inl ..)
  | .v i s => s.map (incl E i ≫ inr ..)

variable (d : Pivot E)

lemma asRow_pivot {x : X A} (z : Vec E x) :
    z.asRow (d.pivot.eval x) = d.coord z := by
  classical
  cases d with
  | u => exact z.asRow_u
  | v i s =>
    change z.asRow (0, (incl E i).app x (s.eval x)) = _
    rw [incl_app]
    exact z.asRow_v _ _

def row : d.slice.space ⟶ (Row.openOf d.pivot).space where
  app p := Row.pt p.val.2.asRow ((d.asRow_pivot _).trans p.property)
  naturality φ p := (Row.map_pt φ (p.val.2.asRow_map φ rfl)).symm

instance : IsIso d.row := by
  refine (Space.isIso_iff_bijective _).mpr fun A => ⟨?_,?_⟩
  · rintro ⟨⟨x,z⟩,hz⟩ ⟨⟨y,z'⟩,hz'⟩ e
    have : x = y := congrArg (·.val.base) e
    subst y
    dsimp only [row] at e
    have : z = z' := Vec.asRow_inj (Row.inj_pt e)
    subst z'
    rfl
  · intro p
    obtain ⟨r,h,e⟩ := Row.exists_pt p
    obtain ⟨z,rfl⟩ := Vec.asRow_surj r
    exact ⟨⟨⟨_,z⟩,(d.asRow_pivot z).symm.trans h⟩,e⟩


lemma slice_affine [Grass.API] [AmpleAPI] (h : ∀ i, (E i).IsBundle) :
    Affine (d.slice.ι ≫ coneProj E) :=
  (Affine.of_isIso d.row).comp (Row.affine _ (bundle_linearForms h).isFinite)

lemma slice_smooth [Grass.API] (h : ∀ i, (E i).IsBundle) :
    Smooth (d.slice.ι ≫ coneProj E) :=
  (OpenImm.of_isIso d.row).etale.smooth.comp (Row.smooth _ (bundle_linearForms h))

end Pivot

def infinity (E : I → QC X) : (block (linearForms E)).Sec :=
  Sec.ofHom (inl ..)

def coneRow (E : I → QC X) : cone E ⟶ (Row.openOf (infinity E)).space where
  app p :=
    Row.pt ((LinearMap.id : _ →ₗ[_] _).coprod p.2.asRow) (by
      change 1 + p.2.asRow 0 = _
      rw [map_zero,add_zero])
  naturality φ p := by
    symm
    apply Row.map_pt
    rintro ⟨a,b⟩
    exact (congrArg (φ a + ·) (p.2.asRow_map φ rfl b)).trans (map_add φ.hom a _).symm

instance : IsIso (coneRow E) := by
  refine (Space.isIso_iff_bijective _).mpr fun A => ⟨?_,?_⟩
  · rintro ⟨x,z⟩ ⟨y,z'⟩ e
    have : x = y := congrArg (·.val.base) e
    subst y
    dsimp only [coneRow] at e
    have h := Row.inj_pt e
    have hz : z = z' := by
      refine Vec.asRow_inj (LinearMap.ext fun a => ?_)
      have h' : (0 : A) + z.asRow a = 0 + z'.asRow a := DFunLike.congr_fun h (0,a)
      exact add_left_cancel h'
    subst z'
    rfl
  · intro p
    obtain ⟨r,h,e⟩ := Row.exists_pt p
    obtain ⟨z,hz⟩ := Vec.asRow_surj (E := E) (x := p.val.base) (r.comp (LinearMap.inr A A _))
    have eq : r = (LinearMap.id : A →ₗ[A] A).coprod z.asRow := by
      refine LinearMap.ext ?_
      rintro ⟨a,b⟩
      change r (a,b) = a + z.asRow b
      rw [hz]
      have eq : (a,b) = (a : A) • ((infinity E).eval p.val.base) + (0,b) := by
        change (a,b) = (a : A) • (1,0) + (0,b)
        refine Prod.ext ?_ ?_
        · exact ((add_zero _).trans (mul_one _)).symm
        · exact (by change b = (a : A) • 0 + b; rw [smul_zero,zero_add])
      rw [eq,map_add,map_smul,h,smul_eq_mul,mul_one]
      rfl
    subst r
    exact ⟨⟨_,z⟩,e⟩

lemma cone_affine [Grass.API] [AmpleAPI] (h : ∀ i, (E i).IsBundle) :
    Affine (coneProj E) :=
  (Affine.of_isIso (coneRow E)).comp
    (Row.affine _ (bundle_block (bundle_linearForms h)).isFinite)

lemma cone_smooth [Grass.API] (h : ∀ i, (E i).IsBundle) :
    Smooth (coneProj E) :=
  (OpenImm.of_isIso (coneRow E)).etale.smooth.comp
    (Row.smooth _ (bundle_block (bundle_linearForms h)))

end OAI.NumberTheory.Langlands.AG.WP

