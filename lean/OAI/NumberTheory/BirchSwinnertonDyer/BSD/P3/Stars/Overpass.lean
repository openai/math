module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Stabilize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.Limits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe v u
variable {ι G : Type} [Group G]
variable {p : Aster ι G → Prop} {b : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat FM

/-! ## Regularity in a quotient -/

section

variable [Abelian C] {X Y Z : Subtype p ⥤ C} {f : X ⟶ Y} {g : Y ⟶ Z}

private lemma nat {A B} (r : A ⟶ B) (h : X ⟶ Y) x :
    ap (h.app B) (ap (X.map r) x) = ap (Y.map r) (ap (h.app A) x) := by
  rw [← ap_comp,h.naturality,ap_comp]

private lemma pb (h : IsSES f g) {A L R D} {l : A ⟶ L} {r : A ⟶ R}
    {u : L ⟶ D} {w : R ⟶ D}
    (px : IsPullback (X.map l) (X.map r) (X.map u) (X.map w))
    (py : IsPullback (Y.map l) (Y.map r) (Y.map u) (Y.map w))
    (ep : Epi (X.map u)) :
    IsPullback (Z.map l) (Z.map r) (Z.map u) (Z.map w) := by
  have := fun j => (h.app j).epi
  have := fun j => (h.app j).mono
  have lift (j) := (exact_mk_iff ..).mp (h.app j).exact
  rw [isPullback_iff]
  refine ⟨by rw [← Z.map_comp,← Z.map_comp]; rfl, ?_, ?_⟩
  · rintro a b ⟨k,m⟩
    obtain ⟨y,hy⟩ := surjective_ap (g.app A) (a-b)
    obtain ⟨s,hs⟩ := lift L (ap (Y.map l) y) (by rw [nat,hy,map_sub,k,sub_self])
    obtain ⟨t,ht⟩ := lift R (ap (Y.map r) y) (by rw [nat,hy,map_sub,m,sub_self])
    obtain ⟨x,xl,xr⟩ := px.ex_el s t (injective_ap (f.app D) (by
      rw [nat,nat,hs,ht,← ap_comp,py.w,ap_comp]))
    have hz : ap (f.app A) x = y :=
      py.el_ext (by rw [← nat,xl,hs]) (by rw [← nat,xr,ht])
    rw [← sub_eq_zero,← hy,← hz,← ap_comp,(h.app A).zero,ap_zero]
  · intro a b e
    obtain ⟨s,rfl⟩ := surjective_ap (g.app L) a
    obtain ⟨t,rfl⟩ := surjective_ap (g.app R) b
    obtain ⟨x,hx⟩ := lift D (ap (Y.map u) s - ap (Y.map w) t) (by rw [map_sub,nat,nat,e,sub_self])
    obtain ⟨z,rfl⟩ := surjective_ap (X.map u) x
    obtain ⟨y,yl,yr⟩ := py.ex_el (s-ap (f.app L) z) t (by rw [map_sub,← nat,hx]; abel)
    exact ⟨ap (g.app A) y, by rw [← nat,yl,map_sub,← ap_comp,(h.app L).zero,ap_zero,sub_zero],
      by rw [← nat,yr]⟩

variable [LinearOrder ι] {ℓ : ℝ} {bw : ι → ℝ}

theorem Stable.right (d : Stage b ℓ p) (hX : Tests12 X ℓ bw) (hY : Tests12 Y ℓ bw)
    (h : IsSES f g) (ins : AcyclicInsert Z ℓ bw) :
    Stable Z b ℓ bw := by
  refine Tests12.stable ⟨⟨?_,?_⟩,?_,ins⟩ d
  · intro A e
    have := (h.app A).epi
    exact IsZero.of_epi (g.app A) (hY.empty A e)
  · intro c hc
    exact pb h (hX.pullback c hc) (hY.pullback c hc)
      ((hX.stable d).regular.epic _ rfl rfl)
  · intro J e n hn
    have k : IsSES (Functor.whiskerLeft e.stars f) (Functor.whiskerLeft e.stars g) :=
      .of_app fun s => h.app _
    exact (k.map (cubeFr J).cochainFunctor).les.exactAt₃ n
      (hY.shrink e n hn) (hX.shrink e (n+1) (by omega))

end

/-! ## Extension -/

open HomologicalComplex

namespace FaceLimit
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable [LinearOrder ι] [Abelian C] {X : Subtype p ⥤ C} (F : FaceLimit X)

variable (A : Sample p)

omit [LinearOrder ι] in
private lemma le_tip {a : Aster ι G} {i : ι} (h : a.face = {i}) : a ≤ .single i := by
  have r : a.root = i := Finset.mem_singleton.mp (h ▸ a.root_mem)
  exact Aster.le_root h.le r fun j hj => (hj.2 (by simpa [r,h] using hj.1)).elim

variable (v : ∀ i : A.block, p (.single i.val))

include v in
private lemma inject_zero :
    Function.Injective (ap ((F.eval (-1) A).f 0)) := by
  intro x y h
  apply F.singleVert_ext v
  intro i
  let l : A.stars.obj (tip i) ⟶ ⟨_,v i⟩ :=
    homOfLE (le_tip (A.test.val.face (tip i)))
  have k := congrArg (ap (X.map l)) (congrArg (ap (A.π (-1) X 0 (tip i))) h)
  simp only [← ap_comp, Sample.eval_π, Category.assoc, proj_map] at k
  exact k

private lemma boundary_zero {x} (hx : IsBoundary ((A.cochain (-1)).obj X) 0 x) :
    x = 0 := by
  have hb : IsZero (((A.cochain (-1)).obj X).X (-1)) := by
    rw [IsZero.iff_id_eq_zero]
    apply A.π_ext
    intro s hs
    have := Finset.card_pos.mpr s.prop.2
    omega
  obtain ⟨w,rfl⟩ := (isBoundary_iff _ (-1) _ (by simp) _).mp hx
  rw [hb.eq_of_src (((A.cochain (-1)).obj X).d _ 0) 0]
  simp

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C] {ℓ : ℝ} {bw : ι → ℝ}

theorem extend_pairwise (hX : Stable X b ℓ bw) (firm : A.test.val.Firm ℓ bw)
    (size : 3 ≤ A.block.card) {U : C} (x : ∀ i : A.block, U ⟶ X.obj ⟨_,v i⟩)
    (sample : ∀ (i j : A.block), j < i → let a := A.stars.obj (pair i j)
      ∀ (r : ⟨_,v i⟩ ⟶ a) (s : ⟨_,v j⟩ ⟶ a), x i ≫ X.map r = x j ≫ X.map s) :
    ∀ (i j : A.block) (a : Subtype p) (r : ⟨_,v i⟩ ⟶ a) (s : ⟨_,v j⟩ ⟶ a),
      x i ≫ X.map r = x j ≫ X.map s := by
  intro i j a r s
  refine ap_ext fun u => ?_
  obtain ⟨F⟩ := nonempty hX.regular.domain hX.regular.subdiv
  obtain ⟨y,hy⟩ := F.exists_singleVert v (fun k => ap (x k) u)
  have leg (k : A.block) (c : Subtype p) hk :
      ap (F.vert c k hk) y = ap (x k ≫ X.map (homOfLE (single_le hk))) u := by
    rw [vert_eq F c k hk (v k), ap_comp, hy, ap_comp]

  -- A cycle at the sample.
  have he : IsCycle _ 0 (ap ((F.eval (-1) A).f 0) y) := by
    rw [isCycle_iff _ _ 1 (by simp), ap_comm]
    apply eval_edge_zero
    intro t w lt ht hw
    rw [← ap_comp, d_side, ap_sub, leg, leg, sample t w lt, sub_self]

  -- Hence a cycle before evaluation.
  have iso : IsIso (homologyMap (F.eval (-1) A) 0) :=
    F.isIso_eval_bottom hX A firm size (-1)
  have hy' : IsCycle _ 0 y := by
    obtain ⟨z,hz,h⟩ := (epi_homologyMap_iff (F.eval (-1) A) 0).mp inferInstance _ he
    rwa [← inject_zero F A v (sub_eq_zero.mp (boundary_zero A h))]

  -- Read compatibility at any doubleton (or larger face).
  have e := F.vert_cycle hy' a i j (r.le.1 (by simp [Aster.single]))
    (s.le.1 (by simp [Aster.single]))
  rw [leg,leg] at e
  exact e

end FaceLimit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
