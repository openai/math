module

public import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.QC.PullComm
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Kernels on spaces admitting a flat atlas by a scheme
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC

open Space

variable {k : Type} [CommRing k] {X U : Space k} {A : CommAlgCat.{0} k}
variable {L M N : QC X} {i : L ⟶ M} {f : M ⟶ N} {p : U ⟶ X}

@[expose] public section

structure IsFlatKernel (i : L ⟶ M) (f : M ⟶ N) : Prop where
  injective ⦃A : _⦄ (x : X A) : Flat (ofPoint x) → Function.Injective (i.app x)
  exact ⦃A : _⦄ (x : X A) : Flat (ofPoint x) → Function.Exact (i.app x) (f.app x)

end

public lemma IsFlatKernel.pull (h : IsFlatKernel i f) (hp : Flat p) :
    IsFlatKernel ((QC.pull p).map i) ((QC.pull p).map f) where
  injective _ _ hx := h.injective _ (hp.ofPoint hx)
  exact _ _ hx := h.exact _ (hp.ofPoint hx)

public lemma IsFlatKernel.chart (h : IsFlatKernel i f) : IsChartKernel i f where
  injective _ _ hx := h.injective _ hx.flat
  exact _ _ hx := h.exact _ hx.flat

public lemma isFlatKernel_of_cover (h : ∀ t : X.Pt,
    ∃ (B : _) (x : X B), Flat (ofPoint x) ∧ t ∈ Set.range (point x) ∧
      Function.Injective (i.app x) ∧ Function.Exact (i.app x) (f.app x)) : IsFlatKernel i f := by
  refine ⟨fun _ _ => injective_of_flat_cover ?_, fun _ _ => exact_of_flat_cover ?_⟩
  · intro t; obtain ⟨B, x, hx, ht, hi, -⟩ := h t; exact ⟨_, _, hx, ht, hi⟩
  · intro t; obtain ⟨B, x, hx, ht, -, ex⟩ := h t; exact ⟨_, _, hx, ht, ex⟩

public lemma IsChartKernel.flat [IsScheme X] (h : IsChartKernel i f) : IsFlatKernel i f := by
  apply isFlatKernel_of_cover
  intro t
  obtain ⟨B, x, hx, ht⟩ := IsScheme.exists_chart t
  exact ⟨_, _, hx.flat, ht, h.injective _ hx, h.exact _ hx⟩

namespace FlatKernel

variable [IsScheme U] {K : QC U} {j : K ⟶ (pull p).obj M}
variable (hp : Flat p) (hj : IsFlatKernel j ((pull p).map f))

def Compatible (g : (pull (pb.fst p p)).obj K ⟶ (pull (pb.snd p p)).obj K)
    (j : K ⟶ (pull p).obj M) : Prop :=
  ∀ ⦃A : _⦄ (x y : U A) (e : p.app x = p.app y) (m : K.obj x),
    j.app y (g.app ⟨(x, y), e⟩ m) = M.move e (j.app x m)

include hp hj in
lemma transition : ∃ g, Compatible g j := by
  have h : Flat (pb.snd p p) := hp.pb_snd p
  have := h.representable.scheme
  let a : (pull (pb.fst p p)).obj K ⟶ (pull (pb.snd p p)).obj ((pull p).obj M) :=
    (pull (pb.fst p p)).map j ≫ (pullCongr (pb.condition p p)).hom.app M
  have ha {A} (x y : U A) (e : p.app x = p.app y) (m : K.obj x) :
      a.app ⟨(x, y), e⟩ m = M.move e (j.app x m) :=
    pullCongr_hom_app (pb.condition p p) M ⟨(x, y), e⟩ (j.app x m)
  obtain ⟨g, eg⟩ := (hj.pull h).chart.exists_lift a (by
    ext A xy m
    obtain ⟨⟨x, y⟩, e⟩ := xy
    change f.app (p.app y) (a.app ⟨(x, y), e⟩ m) = 0
    have : f.app (p.app x) (j.app x m) = 0 :=
      congrArg (fun b => b.app x m) hj.chart.condition
    erw [ha, Hom.app_move, this, move_zero])
  exact ⟨g, fun _ x y e m => Eq.trans (congrArg (fun b => b.app ⟨(x, y), e⟩ m) eg) (ha x y e m)⟩

variable {g : (pull (pb.fst p p)).obj K ⟶ (pull (pb.snd p p)).obj K} (hg : Compatible g j)

include hj hg

lemma refl (x : U A) (m : K.obj x) : g.app ⟨(x, x), rfl⟩ m = m := by
  let a : K ⟶ K := (pull (pb.lift (𝟙 _) (𝟙 _) rfl)).map g
  have ha : a = 𝟙 K := by
    have := hj.chart.mono
    apply (cancel_mono j).mp
    ext B y n
    exact hg y y rfl n
  exact congrArg (fun b => b.app x m) ha

include hp

lemma trans (x y z : U A) (e e') (m : K.obj x) :
    g.app ⟨(y, z), e'⟩ (g.app ⟨(x, y), e⟩ m) = g.app ⟨(x, z), e.trans e'⟩ m := by
  let q := pb.snd p p ≫ p
  let d := pb.fst q p
  let f₁ := d ≫ pb.fst p p
  let f₂ := d ≫ pb.snd p p
  let f₃ := pb.snd q p
  have e₂ : f₂ ≫ p = f₃ ≫ p := pb.condition q p
  have e₁ : f₁ ≫ p = f₃ ≫ p :=
    Eq.trans (congrArg (d ≫ ·) (pb.condition p p)) e₂
  have hf : Flat f₃ := ((hp.pb_snd p).comp hp).pb_snd p
  have := hf.representable.scheme
  have := (hj.pull hf).chart.mono
  let a : (pull f₁).obj K ⟶ (pull f₃).obj K :=
    (pull d).map g ≫ (pull (pb.lift f₂ f₃ e₂)).map g
  let b : (pull f₁).obj K ⟶ (pull f₃).obj K :=
    (pull (pb.lift f₁ f₃ e₁)).map g
  have hab : a = b := by
    apply (cancel_mono ((pull f₃).map j)).mp
    ext B t n
    obtain ⟨⟨⟨⟨u, v⟩, h⟩, w⟩, h'⟩ := t
    change j.app w (g.app ⟨(v, w), h'⟩ (g.app ⟨(u, v), h⟩ n)) =
      j.app w (g.app ⟨(u, w), h.trans h'⟩ n)
    erw [hg, hg, hg, move_move]
  exact congrArg (fun b => b.app ⟨(⟨(x, y), e⟩, z), e'⟩ m) hab

end FlatKernel

public lemma isFlatKernel_of_atlas [IsScheme U] (hp : Flat p) (surj : FpqcSurj p)
    (h : IsChartKernel ((pull p).map i) ((pull p).map f)) : IsFlatKernel i f := by
  apply isFlatKernel_of_cover
  intro t
  obtain ⟨s, rfl⟩ := surj.pt t
  obtain ⟨B, x, hx, q, rfl⟩ := IsScheme.exists_chart s
  exact ⟨_, _, hp.ofPoint hx.flat, ⟨q, (ptMap_point ..).symm⟩, h.injective _ hx, h.exact _ hx⟩

public lemma exists_flat_kernel [IsScheme U] (p : U ⟶ X) (hp : Flat p) (surj : FpqcSurj p)
    (f : M ⟶ N) : ∃ (L : QC X) (i : L ⟶ M), IsFlatKernel i f := by
  obtain ⟨K, j, hj⟩ := exists_chart_kernel ((pull p).map f)
  obtain ⟨g, hg⟩ := FlatKernel.transition hp hj.flat
  let c : Cocycle (fun _ : Unit => p) (fun _ => K) := Cocycle.ofOverlap (fun _ _ => g)
    (fun _ _ => FlatKernel.refl hj.flat hg) (fun _ _ _ _ => FlatKernel.trans hp hj.flat hg)
  obtain ⟨L, a, ha⟩ := c.exists_glue surj.joint
  obtain ⟨i, e⟩ := surj.joint.exists_qc_hom (fun t => (a t).hom ≫ j) (by
    intro t u A x y h m
    exact (hg x y h _).symm.trans (congrArg (j.app y) (ha t u x y h m)))
  refine ⟨_, i, isFlatKernel_of_atlas hp surj ?_⟩
  rw [e ()]
  constructor
  · intro A x hx
    exact (hj.injective _ hx).comp ((a ()).hom.app_bijective x).1
  · intro A x hx m
    rw [hj.exact _ hx]
    exact ⟨fun ⟨v, hv⟩ => by
      obtain ⟨w, rfl⟩ := ((a ()).hom.app_bijective x).2 v
      exact ⟨w, hv⟩, fun ⟨w, hw⟩ => ⟨_, hw⟩⟩

end OAI.NumberTheory.Langlands.AG.QC
