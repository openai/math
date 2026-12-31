module

public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Original
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Diagonal
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Raw
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Flat.Basic
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.BlochKato.GCC.LieWindow
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Compatible.Good
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Project
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Square
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Tabs
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.BridgeFactors
import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.TimeBound
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.ComplexOps

/-!
# Ordinary windows
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

/-! ### Ordinary windows -/

section
open WeilDegree _root_.NumberField

open Function FRep
open scoped RoomTopology


section
variable {B : Type} [Group B] [TopologicalSpace B] [WeilDegree B]

lemma wd_map_unramified {k l : Type} [Field k] [Field l] [CharZero k] [CharZero l]
    (f : k →+* l) (D : WD k B) :
    (D.map f).Unramified ↔ D.Unramified := by
  unfold WD.Unramified
  let := f.toAlgebra
  refine and_congr ?_ (by rw [WD.r_map,ker_map])
  exact map_eq_zero_iff (Module.End.baseChangeHom k l D.r) (LinearMap.baseChangeHom_injective k D.r l)

lemma wd_twist_unramified (D : WD ℂ B) (z : ℂ) :
    (D.twist z).Unramified ↔ D.Unramified := by
  unfold WD.Unramified
  refine and_congr Iff.rfl ?_
  rw [WD.r_twist]
  suffices h : ∀ g ∈ inertia B, g ∈ (D.r.normTwist z).ρ.ker ↔ g ∈ D.r.ρ.ker from
    ⟨fun H g hg => (h g hg).mp (H hg), fun H g hg => (h g hg).mpr (H hg)⟩
  intro g hg
  have he : deg g = 0 := hg
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,normTwist,unram,ρ_twist]
  simp [he]

end

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} [LocalWDData]
    {W : Type} [Group W] [TopologicalSpace W] [GalCompact W] {D : Wall ι W}
    {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp}
    {L : Source v →ₜ* W}

lemma Compatible.all_plays
    {A : Label p W} (h : Compatible ι A (.id W) l L)
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    (s : Extension l e)
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) (hs : X.Simple) :
    Plays (.id W) (L.comp s.map) (A.row e X) (localType ι X s.u).rep := by
  refine h.realization s X ?_ hX hs ?_
  · rintro z (hz : z = 1)
    rw [hz]; exact (KF W e).one_mem
  · intro z hz
    rw [show z = 1 from Subtype.ext hz,map_one]


variable {X : FRep (QpBar p) (AbsGal ℚ)}

lemma raw_unramified [LocalWDTheory] (hp : v.p.val ≠ p) (hX : X.Geometric) :
    (X.map ι.toRingHom).UnramifiedAt v ↔ (localWd ι X v).Unramified := by
  rw [unramifiedAt_map_iff,localWd,wd_twist_unramified,
      wd_map_unramified,hX.wd_unramified_iff hp]

omit [LocalWDData] in
/-- Wall respects a slot map. -/
private lemma acts (s t : Slot ι ℚ) (D : Wall ι W) (f : s.val.Hom t.val) (k : W) (x : s.val) :
    f ((D.act s k).val x) = (D.act t k).val (f x) := by
  let f' : s.val.Hom (t.val.galRes (.id ℚ)) :=
    ⟨f.toLinearMap,fun σ => LinearMap.ext fun y => by
      change f (s.val.ρ σ y) = t.val.ρ ((ClosureHom.id ℚ).galMap σ) (f y)
      rw [ClosureHom.id_galMap_apply,f.isIntertwining]⟩
  let z : KF W (.id ℚ) := ⟨k,(mem_KF ..).mpr ⟨_,ClosureHom.id_galMap_apply _⟩⟩
  have h := D.respect (.id ℚ) s t f' z x
  rw [D.see_self] at h
  exact h


variable [GeoAPI]

private lemma simple_unramified
    (h : Compatible ι D.label (.id W) l L)
    (hX : X.Geometric) (hs : X.Simple) :
    (localWd ι X v).Unramified ↔
      ∀ y : Source v, deg y.1 = 0 →
        D.act (slot ι X (.of_simple hX hs)) (L y) = 1 := by
  let s := slot ι X (.of_simple hX hs)
  rw [← WD.unramified_toParam]
  have a := h.all_plays (Extension.self l) hX hs
  rw [D.label_row _ (.of_simple hX hs)] at a
  have one (y : Source v) :
      D.act s (L y) = 1 ↔ (localType ι X v).rep.ρ y = 1 := by
    let z : KF W (.id ℚ) := ⟨L y,(mem_KF ..).mpr ⟨_,ClosureHom.id_galMap_apply _⟩⟩
    have b : (D.see _ s z).val = 1 ↔ (localType ι X v).rep.ρ y = 1 :=
      (a.eval y z (congrArg L (Extension.self_map l y).symm)).2
    rw [D.see_self] at b
    exact Units.ext_iff.trans b
  exact ⟨fun g y hy => (one y).mpr (g ⟨hy,trivial⟩),
    fun g y hy => (one y).mp (g y hy.1)⟩

variable [LocalWDTheory]

private lemma slot_unramified
    (hp : v.p.val ≠ p) (h : Compatible ι D.label (.id W) l L) (s : Slot ι ℚ) :
    s.val.UnramifiedAt v ↔ ∀ y : Source v, deg y.1 = 0 → D.act s (L y) = 1 := by
  constructor
  · intro hu y hy
    apply Units.ext
    refine slot_ext s _ _ ?_
    intro X hX hs f hi x
    have hx : (X.map ι.toRingHom).UnramifiedAt v := hu.of_embeds ⟨f,hi⟩
    rw [raw_unramified hp hX,simple_unramified h hX hs] at hx
    rw [← acts (slot ι X (.of_simple hX hs)) s D f,hx y hy]
    rfl
  · intro hu g hg
    refine slot_ext s (s.val.ρ (v.loc.galMap g)) 1 ?_
    intro X hX hs f hi x
    have hx : (X.map ι.toRingHom).UnramifiedAt v := by
      rw [raw_unramified hp hX,simple_unramified h hX hs]
      intro y hy
      refine Units.ext (LinearMap.ext fun z => hi ?_)
      rw [acts (slot ι X (.of_simple hX hs)) s D f,hu y hy]
      rfl
    have he : (X.map ι.toRingHom).ρ (v.loc.galMap g) = 1 := hx g hg
    rw [← f.isIntertwining,he]; rfl


lemma ordinary_iff_good (full : Full D.label)
    (hp : v.p.val ≠ p) (h : Compatible ι D.label (.id W) l L) (w : Window ι) :
    Ordinary w v ↔ Good ι D.label (levelMap w D) v := by
  have : IsCompactLie (Image w D) := D.toDisplay.packLie w
  rw [(h.project _).good_iff full (levelMap_surjective w D)]
  exact ⟨fun ho y hy => Subtype.ext (funext fun i => (slot_unramified hp h _).mp (ho i) y hy),
    fun hg i => (slot_unramified hp h _).mpr fun y hy =>
      congrFun (congrArg Subtype.val (hg y hy)) i⟩


omit [GeoAPI] in
lemma Ordinary.unramified {w : Window ι} (ho : Ordinary w v)
    (hp : v.p.val ≠ p) (hX : X.Geometric) (i : w.I)
    (f : (X.map ι.toRingHom).Hom (w.x i).val) (hi : Injective f) :
    (localWd ι X v).Unramified :=
  (raw_unramified hp hX).mp ((ho i).of_embeds ⟨f,hi⟩)

end

/-! ### Weight normalization agrees with phase at ordinary primes -/

section
open WeilDegree _root_.NumberField

open Module Module.End
open Function FRep
open scoped RoomTopology

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} [LocalWDData]
    {W : Type} [Group W] [TopologicalSpace W] [GalCompact W] {D : Wall ι W}
    {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp} {g : LocalWeil v.Comp}
    {L : Source v →ₜ* W}

/-- Centered WD roots are unitary at ordinary primes. -/
private lemma wd_norm (full : Full D.label)
    (h : Compatible ι D.label (.id W) l L)
    {X : FRep (QpBar p) (AbsGal ℚ)} (hX : X.Geometric) (hs : X.Simple)
    (hu : (localWd ι X v).Unramified)
    {z : ℂ} (hz : z ∈ (localWd ι X v).r.roots g) : ‖z‖ = 1 := by
  have hup := (WD.unramified_toParam _).mpr hu
  have hz' : z ∈ (localType ι X v).roots (g,1) := by
    change _ ∈ (localWd ι X v).toParam.roots (ContinuousMonoidHom.inl _ SU2 g)
    rwa [← Param.roots_comp,hup.comp_inl,WD.weilPart_toParam,FRep.roots_toParam]
  let e := ClosureHom.id ℚ
  let Y := D.label.row e X
  let u : KF W e := ⟨L (g,1),(mem_KF ..).mpr ⟨_,ClosureHom.id_galMap_apply _⟩⟩
  have a : Plays (.id W) (L.comp (Extension.self l).map) Y (localType ι X v).rep :=
    h.all_plays (Extension.self l) hX hs
  obtain ⟨E,hE⟩ := a
  have he : E.conj (Y.ρ u) = (localType ι X v).rep.ρ (g,1) := by
    ext b
    change E (Y.ρ u (E.symm b)) = _
    exact (hE (g,1) u (congrArg L (Extension.self_map l _).symm) _).trans
      (by rw [E.apply_symm_apply]; rfl)
  have hy : z ∈ Y.roots u := by
    unfold Param.roots FRep.roots FRep.charpoly at hz'
    rw [← he, LinearEquiv.charpoly_conj] at hz'
    exact hz'
  exact norm_eq_one_of_bounded (full.simple e hX hs).1.unitary.bounded hy

variable [LocalWDTheory] (full : Full D.label)
    (h : Compatible ι D.label (.id W) l L) (hp : v.p.val ≠ p) (hg : deg g = 1)
include full h hp hg

private lemma center_phase
    {X : FRep (QpBar p) (AbsGal ℚ)} (hX : X.Geometric) (hs : X.Simple)
    (hu : (localWd ι X v).Unramified)
    {u : X.map ι.toRingHom} (hne : u ≠ 0)
    {z : ℂ} (hz : (X.map ι.toRingHom).ρ (projection l (g,1)) u = z • u) :
    phase z = ((v.q : ℂ) ^ ((geometricWeight X : ℂ) / 2)) * z := by
  have he : z ∈ (X.map ι.toRingHom).roots (sigmaAt l g) := by
    rw [roots,charpoly, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← hasEigenvalue_iff_isRoot_charpoly]
    rw [hasEigenvalue_iff]
    exact fun hb => hne ((show u ∈ (⊥ : Submodule ℂ _) from by rw [← hb]; exact mem_eigenspace_iff.mpr hz))
  rw [raw_roots ι hX (Subsingleton.elim ..) hp (by simp [hg])] at he
  have hw : ‖((v.q : ℂ) ^ ((geometricWeight X : ℂ) / 2)) * z‖ = 1 := by
    apply wd_norm (g := g) full h hX hs hu
    rw [localWd, WD.r_twist,roots_normTwist,hg,LocalWeil.q_eq,FinPlace.resCard_comp]
    exact Multiset.mem_map.mpr ⟨z,he,by simp⟩
  have hq : (0 : ℝ) < v.q := by exact_mod_cast v.q_pos
  have ht := phase_mul (Real.rpow_pos_of_pos hq ((geometricWeight X : ℝ) / 2)) z
  push_cast [Complex.ofReal_cpow hq.le] at ht
  rw [← ht,phase,hw,Complex.ofReal_one,div_one]


lemma tuple_iff_centered [GeoAPI]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K]
    (act : Actuation K ι) {w : Window ι} (ho : Ordinary w v) (x : w.Room) :
    Tuple w l g x ↔ Centered w l g x := by
  have dne : deg g ≠ 0 := by simp [hg]
  have forward (x) (hx : Tuple w l g x) : Centered w l g x := by
    intro i X hX hs f hi u
    have hd : Diagonalizable ((X.map ι.toRingHom).ρ (projection l (g,1))) :=
      simple_diagonalizable (l := l) (.id _) act (Subsingleton.elim ..) hp dne hX hs
    induction u using hd.induct with
    | zero => rw [map_zero,map_zero,map_zero,smul_zero]
    | add _ _ ha hb => rw [map_add,map_add,map_add,smul_add,ha,hb]
    | eig z u hn hz =>
      have he : (w.orbit (projection l (g,1)) i).val (f u) = z • f u := by
        change (w.x i).val.ρ _ _ = _
        rw [← f.isIntertwining,hz,map_smul]
      rw [he,angular_apply (hx i) he,
        center_phase full h hp hg hX hs (ho.unramified hp hX i f hi) hn hz,mul_smul]
  refine ⟨forward x,fun hc => ?_⟩
  obtain ⟨y,hy,_⟩ := exists_tuple (l := l) act w hp dne
  have : x = y := by
    funext i
    exact Units.ext (slot_ext _ _ _ fun X hX hs f hi u =>
      (hc i X hX hs f hi u).trans (forward y hy i X hX hs f hi u).symm)
  exact this.symm ▸ hy

end

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation
