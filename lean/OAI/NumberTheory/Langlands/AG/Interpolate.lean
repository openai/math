module

public import OAI.NumberTheory.Langlands.AG.ThinPatch.Divide
import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.AG.BundTensor

/-!
# Linear interpolation from overlap relations
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

open QC

lemma qc_eq_on_fields (hx : Reduced X) (M N : Line X) {f g : M.sheaf ⟶ N.sheaf}
    (h : ∀ A : CommAlgCat.{0} k, IsField A → ∀ x : X A, ∀ m, f.app x m = g.app x m) :
    f = g := by
  let s (u : M.sheaf ⟶ N.sheaf) : (homObj M.bund N.sheaf).Sec :=
    ⟨fun x => u.appL x, by
      intro A B x y φ e
      apply (M.sheaf.isBC φ e).ext
      intro m
      exact (happ_map φ e (E := M.bund) (N := N.sheaf) (u.appL x) m).trans
        (u.naturality φ e m).symm⟩
  have hz : Dense (s f - s g).zeroSet := by
    intro t
    induction t using Pt.inductionField with | point K x =>
      refine subset_closure (((s f - s g).zeroSet_field _).mpr ?_)
      exact sub_eq_zero.mpr (LinearMap.ext (h _ (Field.toIsField K) x))
  have e := (s f - s g).zero_of_dense_zero (.homObj _ N.bund.property) hx hz
  exact QC.hom_ext fun _ x m =>
    congrArg (fun (z : (homObj M.bund N.sheaf).Sec) => happ (QC.Sec.eval z x) m) (sub_eq_zero.mp e)

namespace ThinPatch

def EitherEnd (t : A) : Prop := IsUnit t ∨ t = 0

lemma EitherEnd.map {t : A} (h : EitherEnd t) (φ : A ⟶ B) : EitherEnd (φ.hom t) :=
  Or.imp (fun e => e.map φ.hom) (fun e => by rw [e, map_zero]) h

lemma EitherEnd.field (ha : IsField A) (t : A) : EitherEnd t := by
  let := ha.toField
  exact (em (t = 0)).elim Or.inr (fun h => Or.inl (isUnit_iff_ne_zero.mpr h))

structure Trace (t : Param X) (M N : Line X) where
  rel : ∀ {A} (x : X A), M.sheaf.obj x → N.sheaf.obj x → Prop
  map {A B : _} (φ : A ⟶ B) {x : X A} {y} (e : X.map φ x = y)
    {m n} : rel x m n → rel y (M.sheaf.map φ e m) (N.sheaf.map φ e n)
  smul {A : _} {x : X A} {m n} (a : A) : rel x m n → rel x (a • m) (a • n)
  uniq {A : _} {x : X A} {m n n'} : rel x m n → rel x m n' → n = n'
  endTotal {A : _} (x : X A) : EitherEnd (t.val x) → ∀ m, ∃ n, rel x m n
  cutTotal {A : _} (x : X A) : ∀ m, ∃ n, rel (X.map (cut (t.val x)) x) m n

namespace Trace

open Langlands

variable {t : Param X} {M N : Line X} (T : Trace t M N)

private def Good (f : Y ⟶ X) (g : (M.pull f).sheaf ⟶ (N.pull f).sheaf) : Prop :=
  ∀ ⦃A⦄ (y : Y A), EitherEnd (t.val (f.app y)) → ∀ m, T.rel (f.app y) m (g.app y m)

private def Tunes (f : Y ⟶ X) : Prop := ∃ g, T.Good f g

private lemma affine (f : Spec A ⟶ X)
    (e : (M.pull f).Frame (𝟙 A)) (d : (N.pull f).Frame (𝟙 A)) :
    T.Tunes f := by
  let x := f.app (𝟙 A)
  let a := t.val x
  have h {B} (φ : A ⟶ B) : f.app φ = X.map φ x :=
    ((congrArg f.app (Category.id_comp φ)).symm.trans (f.naturality ..))
  have v {B} (φ : A ⟶ B) : t.val (f.app φ) = φ.hom a := by
    rw [h]; exact (t.map φ x).symm
  obtain ⟨g, hg⟩ := patch_linear a _ _ e d
    (fun φ => T.rel (f.app φ))
    (fun φ ψ _ _ => T.map ψ (f.naturality ..).symm)
    (fun _ _ _ b => T.smul b) (fun _ _ _ _ => T.uniq)
    (T.endTotal _ (by rw [v]; exact Or.inl (isUnit_toAway _))) (by
      change ∀ m, ∃ n, T.rel (f.app (cut a)) m n
      rw [h]
      exact T.cutTotal x)
  exact ⟨g, fun _ φ l => hg φ (v φ ▸ l)⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma agree (hy : Reduced Y) {f f' : Y ⟶ X} (e : f = f')
    {g g'} (h : T.Good f g) (h' : T.Good f' g')
    (y : Y A) (d : f.app y = f'.app y) (m) :
    N.sheaf.move d (g.app y m) = g'.app y (M.sheaf.move d m) := by
  subst f'
  have : g = g' := qc_eq_on_fields hy _ _ fun _ ha z n =>
    T.uniq (h z (.field ha _) n) (h' z (.field ha _) n)
  rw [this]
  simp

private lemma goodBase {f : Y ⟶ X} {g} (h : T.Good f g) (i : Z ⟶ Y) :
    T.Good (i ≫ f) ((QC.pull i).map g) := fun _ z => h (i.app z)

private lemma glue {ι : Type*} {Z : ι → Space k} {a : ∀ i, Z i ⟶ X}
    (ha : FpqcJoint a) (red : ∀ i j, Reduced (pb (a i) (a j)))
    (h : ∀ i, T.Tunes (a i)) :
    ∃ f : M.sheaf ⟶ N.sheaf, ∀ ⦃A⦄ (x : X A), EitherEnd (t.val x) →
      ∀ m, T.rel x m (f.app x m) := by
  choose g hg using h
  obtain ⟨f, hf⟩ := ha.exists_qc_hom (M := M.sheaf) (N := N.sheaf) g fun i j _ y z e =>
    T.agree (red i j) (pb.condition ..) (T.goodBase (hg i) _) (T.goodBase (hg j) _)
      ⟨⟨y, z⟩, e⟩ e
  refine ⟨f, fun _ x hx m => ?_⟩
  obtain ⟨n, hn⟩ := T.endTotal x hx m
  suffices n = f.app x m by rwa [← this]
  refine QC.eq_of_fLocal ((ha x).mono ?_)
  rintro B φ ⟨i, z, e⟩
  rw [← f.naturality]
  apply T.uniq (T.map φ rfl hn)
  have p : EitherEnd (t.val (X.map φ x)) := by rw [← t.map]; exact hx.map φ
  suffices ∀ w, T.rel (X.map φ x) w (f.app (X.map φ x) w) from this _
  rw [← e] at p ⊢
  have b := hg i
  rw [← hf] at b
  exact b z p

private lemma chart [IsScheme Y] (f : Y ⟶ X) (q : Y.Pt) :
    ∃ (A : _) (g : Spec A ⟶ Y), OpenImm g ∧ q ∈ range (ptMap g) ∧ T.Tunes (g ≫ f) := by
  obtain ⟨A, y, hy, p, rfl⟩ := IsScheme.exists_chart q
  let x := f.app y
  obtain ⟨m, d, hm⟩ := M.exists_pair_notMem x p.asIdeal p.isPrime.ne_top
  obtain ⟨n, e, hn⟩ := N.exists_pair_notMem x p.asIdeal p.isPrime.ne_top
  let s := d m * e n
  obtain ⟨q, hq⟩ := exists_primeMap_toAway (p.isPrime.mul_notMem hm hn)
  let φ := toAway s
  let z := Y.map φ y
  let g := ofPoint z
  refine ⟨_, g, ?_, ?_, ?_⟩
  · have eq : g = Spec.map φ ≫ ofPoint y := by
      ext B ψ
      exact (Y.map_comp φ ψ y).symm
    rw [eq]; exact (openImm_toAway s).comp hy
  · rw [range_ptMap_ofPoint]
    exact ⟨q, by rw [point_map, hq]⟩
  · have h : IsUnit (φ.hom (d m) * φ.hom (e n)) := by
      rw [← map_mul]; exact isUnit_toAway s
    have l : X.map φ x = (g ≫ f).app (𝟙 _) := by
      change X.map φ (f.app y) = f.app (Y.map _ _)
      rw [Y.map_id, ← f.naturality]
    obtain ⟨a, -⟩ := M.isFrame_map_of_pair m d φ l (isUnit_of_mul_isUnit_left h)
    obtain ⟨b, -⟩ := N.isFrame_map_of_pair n e φ l (isUnit_of_mul_isUnit_right h)
    exact T.affine _ (a.pull _) (b.pull _)

lemma interpolate {l : ℕ} [Fact l.Prime] [ZeroCast k l] [PerfectRing k l]
    (hx : PlotPerfect l X) :
    ∃ f : M.sheaf ⟶ N.sheaf, ∀ ⦃A⦄ (x : X A), EitherEnd (t.val x) →
      ∀ m, T.rel x m (f.app x m) := by
  have := hx.perfect
  obtain ⟨ι, U, u, _, _, hu, j⟩ := hx.atlas
  choose A g op cov tune using fun i => T.chart (u i)
  have j' := j.comp fun i =>
    (ZarJoint.of_open (op i) (fun x => ⟨x, cov i x⟩)).fpqc
  refine T.glue j' ?_ (fun i => tune i.1 i.2)
  rintro ⟨i, x⟩ ⟨j, y⟩
  have sq := pb.isPullback (g i x ≫ u i) (g j y ≫ u j)
  have := (op i x).isPerfect l
  have := (op j y).isPerfect l
  have := sq.isPerfect l
  have rep := (((op i x).representable.comp (hu i)).base sq).comp
    ((op j y).representable.comp (hu j))
  exact (hx.of_rep rep).reduced

end Trace
end ThinPatch
end OAI.NumberTheory.Langlands.AG
