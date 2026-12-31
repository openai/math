module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Edge
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Cost of the exam
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

open Album Album.Library
open scoped ENNReal Classical

namespace Venue

variable {E : Point} {W : Nominal E.R} {B : Album W}
variable {S : Finset VPlace} {h : ℝ}
variable (V : Venue B) (c : Scene S h)

include V in
lemma exam_stone {M T : Coef} (S h) (a : Dye M) (v) (l : Lens T M) (J) :
    E.Stone (B.exam S h a v l J) := by
  have stone : E.Stone (B.Paper S M T J) :=
    (V.scale.stone T).prod (Point.Stone.pi (fun i => V.book.p_stone S M _))
  apply stone.submodule
  unfold exam
  repeat' apply stone.iInf; intro
  exact stone.ker (V.book.p_stone S M _) _

variable [SysAPI]
variable (A : Coat S) (v : ↥S) {T : Coef} (l : Lens T A.M) (hl : l.Good A.dye v)

abbrev obstacle : W.val T →ₗ[E.R] (V.geo c A).H 2 :=
  (V.reel c).obs V.exact A v l hl

lemma obstacle_apply (t) :
    V.obstacle c A v l hl t = (V.geo c A).cls 2 (V.shot c A v l hl t) :=
  (V.reel c).obs_apply V.exact A v l hl t

lemma red_ker {k} (c' : Scene S k) (le : h ≤ k) :
    (V.obstacle c A v l hl).ker = (V.obstacle c' A v l hl).ker := by
  ext t
  rw [LinearMap.mem_ker, LinearMap.mem_ker, obstacle_apply, obstacle_apply,
    ← map_eq_zero_iff _ (V.red_quasi c A c' le 2).1,
    Hom.H_cls _ _ (V.shot_d c' A v l hl t)]
  unfold shot
  rw [red_shoot]

lemma red_length {k} (c' : Scene S k) (le : h ≤ k) (i) :
    E.length ((V.geo c A).H i) = E.length ((V.geo c' A).H i) :=
  (E.length_equiv (LinearEquiv.ofBijective _ (V.red_quasi c A c' le i))).symm

variable (J : Finset ℕ)

lemma project_bij (i) (lt : i < (J.card : ℤ)) :
    Bijective ((V.project c A J).H i) :=
  SysAPI.omission _ (V.palm c A) J i lt

lemma exists_exam (many : 4 ≤ J.card) (t) :
    t ∈ (V.obstacle c A v l hl).ker ↔ ∃ y, (t,y) ∈ B.exam S h A.dye v l J := by
  let f := V.project c A J
  have p := V.shot_p c A v l hl t
  have d := V.shot_d c A v l hl t
  rw [LinearMap.mem_ker, obstacle_apply,
    ← map_eq_zero_iff _ (V.project_bij c A J 2 (by omega)).1,
    Hom.H_cls _ _ d]
  constructor
  · intro zero
    obtain ⟨x,hx,dx⟩ := (V.block c A J).exists_primitive 1 rfl (f.homog p) (f.cycle d) zero
    exact ⟨_, (V.mem_exam_iff c A v l hl J t x hx).mpr dx⟩
  · rintro ⟨y,mem⟩
    obtain ⟨x,hx,rfl⟩ : ∃ x, (V.block c A J).p 1 x = x ∧ V.tuple c A J x = y :=
      (V.core c A).exists_vertices y
    rw [← (V.mem_exam_iff c A v l hl J t x hx).mp mem, cls_d]

include hl in
lemma zero_exam (x) (hx : (V.block c A J).p 1 x = x) :
    (0, V.tuple c A J x) ∈ B.exam S h A.dye v l J ↔
      (V.block c A J).d x = 0 := by
  rw [V.mem_exam_iff c A v l hl J 0 x hx, shot]
  simp only [map_zero]

omit [SysAPI] in
private lemma abstract_count {Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    [Module E.R Y] [Module E.R Z]
    (D : Submodule E.R (Y × Z)) (X G : DC E.R) (U : Submodule E.R Y)
    (f : G ⟶d X) (vtx : X →ₗ[E.R] Z)
    (ex : ∀ t, t ∈ U ↔ ∃ z, (t,z) ∈ D)
    (ker0 : ∀ x, X.p 1 x = x → ((0, vtx x) ∈ D ↔ X.d x = 0))
    (vx : ∀ z, ∃ x, X.p 1 x = x ∧ vtx x = z)
    (uniq : ∀ x y, X.p 1 x = x → X.p 1 y = y → vtx x = vtx y → x = y)
    (van : ∀ y, X.p 0 y = 0)
    (bij : Bijective (f.H 1)) :
    E.length D = E.length (G.H 1) + E.length U := by
  let π : D →ₗ[E.R] Y := LinearMap.fst _ _ _ ∘ₗ D.subtype
  have ran : π.range = U := by
    ext t
    rw [ex]
    constructor
    · rintro ⟨⟨⟨t,y⟩,m⟩,rfl⟩; exact ⟨y,m⟩
    · rintro ⟨y,m⟩; exact ⟨⟨(t,y),m⟩,rfl⟩

  let ι : X.cycles 1 →ₗ[E.R] D :=
    (LinearMap.prod 0 (vtx ∘ₗ (X.cycles 1).subtype)).codRestrict D
      (fun x => (ker0 x x.property.1).mpr x.property.2)

  have inj : Injective ι := by
    intro x y eq
    apply Subtype.ext
    exact uniq x y x.property.1 y.property.1 (congrArg (fun z : D => z.val.2) eq)
  have ker : π.ker = ι.range := by
    refine le_antisymm ?_ ?_
    · rintro ⟨⟨t,y⟩,m⟩ z
      change t = 0 at z
      subst t
      obtain ⟨x,hx,rfl⟩ := vx y
      exact ⟨⟨x,hx,(ker0 x hx).mp m⟩,Subtype.ext rfl⟩
    · rintro _ ⟨x,rfl⟩; exact LinearMap.mem_ker.mpr rfl

  have bj : Bijective (X.mkH 1) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr (fun x z => ?_), X.mkH_surjective 1⟩
    obtain ⟨y,hy,dy⟩ := X.exists_primitive 0 rfl x.property.1 x.property.2
      ((X.cls_val 1 x).trans z)
    apply Subtype.ext
    rw [← dy, ← hy, van y, map_zero]
    rfl
  have len := E.length_equiv (LinearEquiv.ofBijective _ bj)
  have len' := E.length_equiv (LinearEquiv.ofBijective _ bij)
  calc
    _ = E.length π.range + E.length π.ker := (E.length_range_add_length_ker π).symm
    _ = E.length π.ker + E.length π.range := add_comm ..
    _ = _ := congrArg₂ (· + ·)
      ((congrArg (fun U : Submodule E.R D => E.length U) ker).trans
        ((E.length_range_of_injective ι inj).trans (len.trans len'.symm)))
      (congrArg (fun U : Submodule E.R Y => E.length U) ran)

lemma same_count (many : 4 ≤ J.card) :
    E.length (B.exam S h A.dye v l J) =
      E.length ((V.geo c A).H 1) + E.length (V.obstacle c A v l hl).ker := by
  apply abstract_count _ (V.block c A J) _ _ (V.project c A J)
    (V.tuple c A J) (V.exists_exam c A v l hl J many)
    (V.zero_exam c A v l hl J) ((V.core c A).exists_vertices)
    _ ((V.core c A).van_zero J) (V.project_bij c A J 1 (by omega))
  intro x y hx hy eq
  exact (V.core c A).vertices_ext hx hy (fun i hi => congrFun eq ⟨i,hi⟩)

lemma count {k} (c' : Scene S k) (many : 4 ≤ J.card) :
    E.length (B.exam S k A.dye v l J) =
      E.length ((V.geo c A).H 1) + E.length (V.obstacle c A v l hl).ker := by
  refine (V.same_count c' A v l hl J many).trans ?_
  rcases le_total h k with le|le
  · rw [V.red_ker c A v l hl c' le, V.red_length c A c' le]
  · rw [V.red_ker c' A v l hl c le, V.red_length c' A c le]

include V hl c in
lemma exam_finite [JoinAPI] (many : 4 ≤ J.card) :
    E.length (B.exam S h A.dye v l J) ≠ ⊤ := by
  rw [V.same_count c A v l hl J many]
  have fin : E.length (W.val T) ≠ ⊤ := by rw [V.scale.length]; exact ENNReal.ofReal_ne_top
  exact ENNReal.add_ne_top.mpr ⟨V.finite c A 1, ne_top_of_le_ne_top fin (E.length_submodule_le _)⟩

theorem checked [JoinAPI] : B.Checked V.b where
  toOperates := V.lib.toOperates
  scale := V.scale
  detects := V.detects
  p_stone := V.book.p_stone
  exam_stone := V.exam_stone
  exam_finite c g hl := V.exam_finite c ⟨_,_,g⟩ _ _ hl _

end Venue

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
