module

public import OAI.NumberTheory.Langlands.AG.Tensor
public import OAI.NumberTheory.Langlands.AG.Mesh.Resolve
public import OAI.NumberTheory.Langlands.AG.BundTensor
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Bundles and section complexes in weak K
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Mesh BComplex

variable {k : Type} [CommRing k]

namespace Mesh.MD

variable {X : Mesh k} {M N : MD X}

structure Bun (M : MD X) : Prop where
  cart : Cart M
  fp : ∀ ⦃A⦄ (x : X.pt A), FiniteProjective A (M.obj x)

lemma Bun.single_perf (h : Bun M) (n) : (M.single n).Perf :=
  fun _ x => h.fp x
lemma Bun.single_cart (h : Bun M) (n) : (M.single n).Cart :=
  fun _ _ _ _ _ a => isCart_of_isBC (h.cart a)

/-- Two-term complex of modules, target in degree zero. -/
def pair (f : M ⟶ N) : CD X where
  obj x := cone ((f.single 0).app x)
  map a := coneMap (a := (M.single 0).map a) (b := (N.single 0).map a)
    (map_ext (f.nat a))
  comp a b := rel_ext fun _ => Prod.ext (N.comp a b _) (M.comp a b _)

lemma pair_perf (f : M ⟶ N) (p : Bun M) (q : Bun N) : (pair f).Perf :=
  fun _ x => perf_cone _ (p.fp x) (q.fp x)
lemma pair_cart (f : M ⟶ N) (p : Bun M) (q : Bun N) : (pair f).Cart :=
  by
    intro A B φ x y a
    apply isCart_of_isBC
    refine bc_coneMap ?_ (p.cart a) (q.cart a)
    exact map_ext (f.nat a)

lemma pair_triangle (f : M ⟶ N) : CD.Triangle (M.single 0) (N.single 0) (pair f) := by
  refine ⟨f.single 0,⟨fun _ => inCone _,fun a => ?_⟩,⟨fun _ => outCone _,fun _ => Rel.refl _⟩,
    fun _ _ => ⟨_,isEqv_id _,Rel.refl _,Rel.refl _⟩⟩
  exact rel_ext (fun _ => Prod.ext rfl (map_zero (M.map a)))

end Mesh.MD

variable {X Y : Space k} {F : Arrows X}

/-- Diagram shape of all points. -/
def Arrows.mesh (F : Arrows X) : Mesh k where
  pt := X.obj
  arr := F.arr
  comp := F.comp

/-- Diagram of modules attached to a QC module. -/
def QC.md (M : QC X) : MD (Arrows.plain X).mesh where
  obj := M.obj
  map a := M.mapL _ a.down
  comp a b := M.map_map _ _ a.down b.down

def QC.mdHom {M N : QC X} (f : M ⟶ N) : M.md ⟶ N.md :=
  ⟨f.appL, fun a v => (f.naturality _ a.down v).symm⟩

lemma QC.cart (M : QC X) : M.md.Cart := fun _ _ _ _ _ a => M.isBC _ a.down

lemma Bund.bun (M : Bund X) : M.obj.md.Bun := ⟨M.obj.cart,M.property⟩

/-- Cart-perfect diagram. -/
def Mesh.CD.wp (P : CD F.mesh) (p : P.Perf) (c : P.Cart) : WPerf X F where
  obj := P.obj
  map := P.map
  comp := P.comp
  cart a := c a
  perf x := p x

def WPerf.cd (P : WPerf X F) : CD F.mesh where
  obj := P.obj
  map := P.map
  comp := P.comp

namespace WPerf

lemma perf_cd (P : WPerf X F) : P.cd.Perf := fun _ x => P.perf x
lemma cart_cd (P : WPerf X F) : P.cd.Cart := fun _ _ _ _ _ a => P.cart a

lemma triangle_iff_cd {P Q R : WPerf X F} :
    WPerf.Triangle P Q R ↔ CD.Triangle P.cd Q.cd R.cd :=
  ⟨fun ⟨⟨f,a⟩,⟨g,b⟩,h,c,d⟩ => ⟨⟨f,a⟩,⟨g,b⟩,⟨h,c⟩,(fun _ x => d x)⟩,
    fun ⟨⟨f,a⟩,⟨g,b⟩,⟨h,c⟩,d⟩ => ⟨⟨f,a⟩,⟨g,b⟩,h,c,(fun x => d x)⟩⟩

lemma iso_iff_cd {P Q : WPerf X F} :
    WPerf.Iso P Q ↔ ∃ f : P.cd ⟶ Q.cd, CD.Eqv f :=
  ⟨fun ⟨⟨f,a⟩,d⟩ => ⟨⟨f,a⟩,fun _ x => d x⟩,
   fun ⟨⟨f,a⟩,d⟩ => ⟨⟨f,a⟩,fun x => d x⟩⟩

variable {M N : MD F.mesh}

def moduleObj (m : M.Bun) : WPerf X F :=
  (M.single 0).wp (m.single_perf 0) (m.single_cart 0)

def pair (f : M ⟶ N) (m : M.Bun) (n : N.Bun) : WPerf X F :=
  (MD.pair f).wp (MD.pair_perf _ m n) (MD.pair_cart _ m n)

lemma pair_triangle (f : M ⟶ N) (m : M.Bun) (n : N.Bun) :
    WPerf.Triangle (moduleObj m) (moduleObj n) (pair f m n) :=
  triangle_iff_cd.mpr (MD.pair_triangle f)


lemma isZero_pair (f : M ⟶ N) (m : M.Bun) (n : N.Bun) {A} (x : X A)
    (e : Function.Bijective (f.app x)) : ((pair f m n).obj x).IsZero := by
  refine null ((pair f m n).perf x).projective (qi_iff.mp ?_) _
  exact (isEqv_of_bijective e).qi

def bundle (E : Bund X) : WPerf X := moduleObj E.bun

def kosz (L : QC.Line X) (s : L.sheaf.Sec) : WPerf X :=
  pair (QC.mdHom s.hom) (Bund.unit X).bun L.bund.bun

lemma sec_bijective (L : QC.Line X) (s : L.sheaf.Sec) {A} (x : X A) (h : IsField A)
    (hx : s.eval x ≠ 0) : Function.Bijective (s.hom.app x) := by
  let := h.toField
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L x
  have e0 : e.coeffL (s.eval x) ≠ 0 := (map_ne_zero_iff e.coeffL e.coeffL.injective).mpr hx
  refine Function.Bijective.of_comp_iff' e.coeffL.bijective _ |>.mp ?_
  have : (e.coeffL ∘ s.hom.app x : A → A) = (· * e.coeffL (s.eval x)) := by
    ext a
    rw [Function.comp_apply, QC.Sec.hom_app, map_smul]
    rfl
  rw [this]
  exact mulRight_bijective₀ _ e0

lemma supp_kosz (L : QC.Line X) (s : L.sheaf.Sec) :
    (kosz L s).Supp s.zeroSet := fun _ h x p e =>
  isZero_pair _ _ _ _ (sec_bijective L s x h (fun i => e (s.mem_zeroSet i p)))


lemma pull_kosz (f : X ⟶ Y) (L : QC.Line Y) (s : L.sheaf.Sec) :
    (kosz L s).pull f = kosz (L.pull f) (s.pull f) := rfl

end WPerf

namespace WK

def bundle (E : Bund X) : WK (Set.univ : Set X.Pt) := of (WPerf.bundle E) (WPerf.supp_univ _)

def kosz (L : QC.Line X) (s : L.sheaf.Sec) {t : Set X.Pt} (h : s.zeroSet ⊆ t) : WK t :=
  of (WPerf.kosz L s) ((WPerf.supp_kosz L s).mono h)

lemma bundle_unit : bundle (Bund.unit X) = 1 := rfl

lemma kosz_univ (L : QC.Line X) (s : L.sheaf.Sec) :
    kosz L s (Set.subset_univ _) = bundle L.bund - 1 :=
  eq_sub_of_add_eq' (of_triangle _ _ _ (WPerf.pair_triangle (QC.mdHom s.hom)
    (Bund.unit X).bun L.bund.bun)).symm

lemma enlarge_kosz (L : QC.Line X) (s : L.sheaf.Sec) {t u : Set X.Pt}
    (h : s.zeroSet ⊆ t) (i : t ⊆ u) :
    enlarge i (kosz L s h) = kosz L s (h.trans i) := enlarge_of ..

lemma pull_bundle (f : X ⟶ Y) (E : Bund Y) :
    pull f (Set.subset_univ _) (bundle E) = bundle ((Bund.pull f).obj E) := pull_of ..

lemma pull_kosz (f : X ⟶ Y) (L : QC.Line Y) (s : L.sheaf.Sec)
    {t : Set Y.Pt} {u : Set X.Pt} (h : s.zeroSet ⊆ t) (i : Space.ptMap f ⁻¹' t ⊆ u) :
    pull f i (kosz L s h) = kosz (L.pull f) (s.pull f)
      ((s.zeroSet_pull f).subset.trans ((Set.preimage_mono h).trans i)) := pull_of ..

lemma bundle_iso {E F : Bund X} (i : E.obj ≅ F.obj) : bundle E = bundle F := by
  apply of_iso
  rw [WPerf.iso_iff_cd]
  change ∃ f : E.obj.md.single 0 ⟶ F.obj.md.single 0, CD.Eqv f
  refine ⟨(QC.mdHom i.hom).single 0, ?_⟩
  exact MD.Bij.single (fun _ x => i.hom.app_bijective x) _

end WK
end OAI.NumberTheory.Langlands.AG
