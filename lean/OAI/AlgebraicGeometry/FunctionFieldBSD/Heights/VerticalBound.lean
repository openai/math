module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.AbsDegree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Generic
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Localization
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.High
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-! Uniform bounds on vertical lines evaluated on sections. -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Topology

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

variable (B : Base) {X : Scheme.{0}}

private lemma shrink [AlgebraicGeometry.IsNoetherian X] (p : X ⟶ B.X)
    {U : Set X} (op : IsOpen U) (h : ∀ x, p x = genericPoint B.X → x ∈ U) :
    ∃ V : B.X.Opens, genericPoint B.X ∈ V ∧ ∀ x, p x ∈ V → x ∈ U := by
  obtain ⟨s,fin,cl,ir,e⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible op.isClosed_compl
  have miss Z (hz : Z ∈ s) : ∀ᶠ y in 𝓝 (genericPoint B.X), y ∉ p '' Z := by
    let a := (ir Z hz).genericPoint
    have gen : IsGenericPoint a Z := (ir Z hz).isGenericPoint_genericPoint (cl Z hz)
    have bad : a ∈ Uᶜ := by rw [e]; exact ⟨Z,hz,gen.mem⟩
    have m : genericPoint B.X ∈ (closure {p a})ᶜ := fun m =>
      bad (h _ (((specializes_iff_mem_closure.mpr m).antisymm (genericPoint_specializes _)).eq))
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds m]
    rintro _ hn ⟨x,hx,rfl⟩
    exact hn (specializes_iff_mem_closure.mp ((gen.specializes hx).map p.continuous))
  obtain ⟨V,hV,vo,m⟩ := mem_nhds_iff.mp ((Filter.eventually_all_finite fin).mpr miss)
  refine ⟨⟨V,vo⟩,m,fun x hx => ?_⟩
  by_contra bad
  have hx' : x ∈ Uᶜ := bad
  obtain ⟨Z,hz,h⟩ := e ▸ hx'
  exact hV hx Z hz ⟨x,h,rfl⟩

variable {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
  [IsIntegral X] [IsIntegral Y] {p : X ⟶ B.X} {i : Y ⟶ X} {q : Y ⟶ Sp B.K}
  (sq : IsPullback i q p B.η.hom)

include sq

private lemma clear {L : X.Line} (h : i.picMap (X.pic L) = 0) :
    ∃ (M : B.X.Line) (s : X.Raw), (p.lineMap M * L).Reg s ∧
      ∀ x, p x = genericPoint B.X → IsUnit (s x) := by
  have : Flat i := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have := sq.mono_fst_of_mono
  obtain ⟨t,ht,hu⟩ := LineBundle.exists_frame_flat_mono i h
  have inRange (x : X) (hx : p x = genericPoint B.X) : x ∈ Set.range i := by
    obtain ⟨y,e,-⟩ := Scheme.exists_preimage_of_isPullback sq x Classical.ofNonempty
      (hx.trans (B.η_apply _).symm)
    exact ⟨y,e⟩
  obtain ⟨V,m,reg⟩ := shrink B p (U := {x | L.RegAt x t})
    (isOpen_iff_mem_nhds.mpr fun _ hx => LineBundle.RegAt.eventually hx)
    (fun x hx => ht (inRange x hx))
  obtain ⟨M,amp⟩ := IsProjective.exists_isAmple B.π
  obtain ⟨k,_,v,hv,mv,-,le⟩ := amp.exists_unitOpen_le m
  have r : L.RegOn (X.unitOpen (p.rawMap v)) t := by
    rw [← hv.preimage_unitOpen]; exact fun x hx => reg x (le hx)
  obtain ⟨n,s,hs,e⟩ := ((hv.pull p).extend_simple r).exists
  refine ⟨(M^k)^n,s,by rw [map_pow]; exact hs,fun x hx => ?_⟩
  have z : x ∈ X.unitOpen (p.rawMap v) := by
    rw [← hv.preimage_unitOpen,p.mem_preimage,hx]; exact mv
  rw [e x z]
  exact (((hv.pull p).mem_unitOpen.mp z).pow n).mul (hu _ (inRange x hx))

private lemma bound_below (P : X.Pic) (h : i.picMap P = 0) :
    ∃ c : ℚ, ∀ s : B.X ⟶ X, s ≫ p = 𝟙 _ → c ≤ B.degQ (s.picMap P) := by
  obtain ⟨L,rfl⟩ := X.pic_surjective P
  obtain ⟨M,t,reg,u⟩ := clear B sq h
  refine ⟨-B.degQ (B.X.pic M),fun s e => ?_⟩
  have unit : IsUnit (s.rawMap t (genericPoint B.X)) :=
    (s.isUnit_rawMap ..).mpr (u _ (by rw [← Scheme.Hom.comp_apply,e]; rfl))
  have hm := reg.pull s
  rw [map_mul, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,e,
    Scheme.Hom.id_lineMap, MonoidHom.id_apply] at hm
  have pos := hm.degree_nonneg B.π B.krullDim_eq_one.le
    (hm.isRegular (fun eq => unit.ne_zero (congrFun eq _)))
  rw [neg_le_iff_add_nonneg', ← map_add, Scheme.Hom.picMap_pic, ← Scheme.pic_mul, B.degQ_pic]
  exact mul_nonneg (by positivity) (by exact_mod_cast pos)

public lemma vertical_bound (P : X.Pic) (h : i.picMap P = 0) :
    ∃ c : ℚ, ∀ s : B.X ⟶ X, s ≫ p = 𝟙 _ → |B.degQ (s.picMap P)| ≤ c := by
  obtain ⟨a,lo⟩ := bound_below B sq P h
  obtain ⟨b,hi⟩ := bound_below B sq (-P) (by rw [map_neg,h,neg_zero])
  refine ⟨max (-b) (-a),fun s e => ?_⟩
  have t := hi s e
  rw [map_neg,map_neg] at t
  exact max_le_max (by simpa using neg_le_neg t) (neg_le_neg (lo s e))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
