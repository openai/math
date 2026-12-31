module

public import OAI.AlgebraicGeometry.Langlands.Betti.L.Glow
public import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Projective embeddings

Assume smooth affines admit analytic retractions on any choice of
generators, as germs. Apply this to the affine charts with normalized
coordinate functions from a projective embedding.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
variable {X Y : Over (spec ℂ)}
open Filter Topology

def Retraction : Prop :=
  ∀ {d} (A : CommAlgCat.{0} ℂ), Smooth (An.ofAlg A).hom →
    ∀ (g : Fin d → A), Algebra.adjoin ℂ (Set.range g) = ⊤ →
    ∀ x, ∃ r, HoloAt r (An.vector g x) ∧ r ∘ An.vector g =ᶠ[𝓝 x] id

namespace Projection

variable {ι : Type}

abbrev P (ι : Type) := Over.mk (ProjSpace.π (spec ℂ) ι)

def lens (f : X ⟶ P ι) : Lantern X := ⟨(ProjSpace.O1 _ _).pull f.left⟩

def coordinate (f : X ⟶ P ι) (i : ι) : (lens f).Sec :=
  (ProjSpace.coord _ i).pull f.left

abbrev affine (i : ι) : Over (spec ℂ) :=
  Over.mk (AffSpace.π (spec ℂ) {j // j ≠ i})

def openChart (i : ι) : affine i ⟶ P ι :=
  Over.homMk (ProjSpace.chart _ i) rfl

lemma chart_open (i : ι) : OpenImm (openChart i).left :=
  ProjSpace.openImm_chart _ i

lemma hit (x : An (P ι)) : ∃ i : ι, x ∈ Set.range (An.map (openChart i)) := by
  obtain ⟨i, h⟩ := ProjSpace.cover_chart _ x.pt
  exact ⟨i, by rw [An.range_map_open (chart_open i)]; exact h⟩

variable {d : ℕ} (f : X ⟶ P ι)

def bulb (e : Fin d ≃ ι) : (lens f).Bulb d where
  s := coordinate f ∘ e
  ne x := by
    obtain ⟨i, y, h⟩ := hit (An.map f x)
    obtain ⟨k, rfl⟩ := e.surjective i
    suffices (ProjSpace.coord _ (e k)).eval (An.map f x).val ≠ 0 from ⟨k, this⟩
    rw [← h]
    intro w
    apply one_ne_zero (α := ℂ)
    exact (ProjSpace.Chart.coeff_frame_self y.val).symm.trans
      ((congrArg (ProjSpace.Chart.frame y.val).coeff w).trans (QC.Line.Frame.coeff_zero _))

lemma window {i : ι} (j : Y ⟶ X) (p : Y ⟶ affine i) (h : j ≫ f = p ≫ openChart i) :
    ∃ q : Y ⟶ (lens f).roof, q ≫ (lens f).π = j ∧ ∀ x k,
      (lens f).co (coordinate f k) (An.map q x) =
        (ProjSpace.Chart.coord _ i k).eval (p.left.app x.val) := by
  suffices ∃ q : Y ⟶ (lens (j ≫ f)).roof, q ≫ (lens (j ≫ f)).π = 𝟙 _ ∧ ∀ x k,
      (lens (j ≫ f)).co (coordinate (j ≫ f) k) (An.map q x) =
        (ProjSpace.Chart.coord _ i k).eval (p.left.app x.val) by
    obtain ⟨q, w, hq⟩ := this
    exact ⟨q ≫ (lens f).raise j, (congrArg (· ≫ j) w).trans (Category.id_comp j), hq⟩
  rw [h]
  let t := lens (p ≫ openChart i)
  have hg {A} (x : Y.left A) := ProjSpace.Chart.coeff_frame_self (p.left.app x)
  let fr {A} (x : Y.left A) : t.M.Frame x :=
    ⟨(ProjSpace.Chart.frame (p.left.app x)).coeffL⟩
  let eye : t.Eye :=
    ⟨coordinate _ i, fun x => ⟨fr x, (fr x).coeff_injective ((fr x).coeff_vec.trans (hg x).symm)⟩⟩
  refine ⟨eye.lift, rfl, fun x k => ?_⟩
  have w : (eye.gen x.val).frame = fr x.val :=
    QC.Line.Frame.ext _ _ ((fr x.val).coeff_injective
      (by rw [QC.Line.IsFrame.vec_frame, QC.Line.Frame.coeff_vec]; exact hg x.val))
  change (eye.gen x.val).frame.coeff _ = _
  rw [w]
  exact ProjSpace.Chart.coeff_frame _ k

lemma cover (hf : ClosedImm f.left) (x : An X) :
    ∃ (A : CommAlgCat.{0} ℂ) (i : ι) (j : An.ofAlg A ⟶ X) (p : An.ofAlg A ⟶ affine i),
      j ≫ f = p ≫ openChart i ∧ OpenImm j.left ∧ ClosedImm p.left ∧ x ∈ Set.range (An.map j) := by
  obtain ⟨i, hi⟩ := hit (An.map f x)
  obtain ⟨A, j, p, sq⟩ : ∃ (A : CommAlgCat.{0} ℂ) (j : An.ofAlg A ⟶ X) (p : An.ofAlg A ⟶ affine i),
      IsPullback j.left p.left f.left (openChart i).left := by
    obtain ⟨B, a, b, sq⟩ : ∃ (B : CommAlgCat.{0} ℤ), ∃ a b,
        IsPullback (P := Spec B) a b f.left (openChart i).left := by
      have h := pb.isPullback f.left (openChart i).left
      have u : IsAffine (affine i).left := by
        have e := asIso (AffSpace.ofSpec complexTest {j // j ≠ i})
        exact ⟨_, ⟨e⟩⟩
      obtain ⟨_, ⟨e⟩⟩ := (hf.affine.base h).isAffine u
      refine ⟨_, e.hom ≫ pb.fst _ _, e.hom ≫ pb.snd _ _, ?_⟩
      apply h.of_iso e.symm (.refl _) (.refl _) (.refl _) <;> simp
    have w : a ≫ X.hom = b ≫ (affine i).hom := by
      rw [← Over.w f, ← Category.assoc, sq.w, Category.assoc, Over.w]
    obtain ⟨A, e⟩ := An.exists_ofAlg (b ≫ (affine i).hom)
    exact ⟨A, e ▸ ⟨Over.homMk a w, Over.homMk b rfl, sq⟩⟩
  exact ⟨A, i, j, p, Over.OverMorphism.ext sq.w, (chart_open i).base sq.flip, hf.base sq,
    by rw [reach sq]; exact hi⟩

lemma desc {p : Y ⟶ X} (hp : ClosedImm p.left) {A B : CommAlgCat.{0} ℤ}
    {φ : A ⟶ B} (hf : Function.Injective φ)
    (x : X.left A) (y : Y.left B) (w : X.left.map φ x = p.left.app y) :
    ∃ z, Y.left.map φ z = y := by
  have hy := (hp.defines.mem _).mp ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := (hp.defines.mem x).mpr (bot_unique fun b hb =>
    hf (((show hp.ideal.val (X.left.map φ x) = ⊥ by rwa [w]) ▸ hp.ideal.mem_map φ hb).trans
      (map_zero φ.hom).symm))
  have := hp.defines.mono
  exact ⟨z, app_injective p.left (by rw [p.left.naturality, hz, w])⟩

variable {A : CommAlgCat.{0} ℂ} {i : ι}

def g (p : An.ofAlg A ⟶ affine i) (j : ι) : A :=
  (ProjSpace.Chart.coord _ i j).eval (p.left.app (𝟙 _))

lemma gen {p : An.ofAlg A ⟶ affine i} (hp : ClosedImm p.left) :
    Algebra.adjoin ℂ (Set.range (g p)) = ⊤ := by
  let R := Algebra.adjoin ℂ (Set.range (g p))
  let B := CommAlgCat.of ℤ R
  let φ : B ⟶ CommAlgCat.of ℤ A := CommAlgCat.ofHom R.val.toRingHom.toIntAlgHom
  let x : (affine i).left B := (CommAlgCat.ofHom (algebraMap ℂ R).toIntAlgHom,
    fun j => ⟨g p j, Algebra.subset_adjoin ⟨_, rfl⟩⟩)
  have w : (affine i).left.map φ x = p.left.app (𝟙 _) := by
    apply Prod.ext
    · exact congrArg (fun f => f.app (𝟙 _)) (Over.w p).symm
    · funext j
      change (ProjSpace.Chart.coord _ i j.val).eval _ = _
      rw [ProjSpace.Chart.coord_ne j.property]; rfl
  obtain ⟨z, hz⟩ := desc hp (φ := φ) Subtype.val_injective _ _ w
  refine top_unique fun a _ => ?_
  have e := congrArg (fun b : CommAlgCat.of ℤ A ⟶ CommAlgCat.of ℤ A => b.hom a) hz
  change φ (CommAlgCat.Hom.hom z a) = a at e
  exact e ▸ (CommAlgCat.Hom.hom z a).property

lemma immersive {T : Type} [TopologicalSpace T] [PlotSpace T] {n : ℕ}
    {z : T → V d} (hz : Holo z) (e : Patch T n) (x) (hx : x ∈ e.source)
    (h : ∃ r, HoloAt r (z (e x)) ∧ r ∘ z =ᶠ[𝓝 (e x)] id) :
    Function.Injective (fderiv ℂ (z ∘ e) x) := by
  obtain ⟨r, hr, er⟩ := h
  let l := e.symm ∘ r
  have hl : HoloAt l (z (e x)) :=
    (e.holoAt_symm (by rw [show r _ = e x from er.eq_of_nhds]; exact e.map_source hx)).comp hr
  have eq : l ∘ z ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [er.comp_tendsto (e.holoAt hx).continuousAt, e.open_source.mem_nhds hx]
      with _ h k
    exact (congrArg _ h).trans (e.left_inv k)
  have a : AnalyticAt ℂ (z ∘ e) x := hz.plot (e.plot hx)
  have b : AnalyticAt ℂ l ((z ∘ e) x) := plot_iff.mpr hl
  refine Function.LeftInverse.injective (g := fderiv ℂ l ((z ∘ e) x)) (fun y => ?_)
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x b.differentiableAt a.differentiableAt,
    eq.fderiv_eq, fderiv_id]
  rfl

lemma display (r : Retraction) (hf : ClosedImm f.left) (hx : Smooth X.hom) (e : Fin d ≃ ι) :
    Display (lens f).p (bulb f e).beam where
  chart x := by
    obtain ⟨A, i, j, p, w, hj, hp, y, hy⟩ := cover f hf x
    obtain ⟨q, hq, v⟩ := window f j p w
    have eq : (lens f).p ∘ An.map q = An.map j := congrArg An.map hq
    refine ⟨_, _, _, _, An.holo q, y, (congrFun eq y).trans hy, eq.symm ▸ (An.localIso_open hj).isoAt, ?_⟩
    let b := (bulb f e).beam.along (An.holo q)
    apply b.kaehler (i := e.symm i)
    · intro z
      exact (v z _).trans (by rw [e.apply_symm_apply, ProjSpace.Chart.eval_coord_self])
    · intro n c z hz
      apply immersive b.holo_z c z hz
      have ez : b.z = An.vector (g p ∘ e) := by
        funext u k
        refine (v u (e k)).trans ?_
        exact ((((ProjSpace.Chart.coord _ i (e k)).pull p.left).naturality u.val
          (x := 𝟙 _) rfl)).symm
      rw [ez]
      exact r A ((Over.w j) ▸ hj.etale.smooth.comp hx) _
        (by rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, gen hp]) _

theorem realizes [Finite ι] (r : Retraction) (hf : ClosedImm f.left) (hx : Smooth X.hom) :
    ∃ θ ω, Realizes (lens f).p (lens f).r θ ω ∧ Form.Kaehler ω := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have t := (lens f).gauge hx.representable.here
  obtain ⟨ω, h⟩ := (bulb f e.symm).potential.realizes t
  exact ⟨_, ω, h, Beam.positive t _ h (display f r hf hx e.symm)⟩

end Projection
end OAI.AlgebraicGeometry.Langlands.Betti.L
