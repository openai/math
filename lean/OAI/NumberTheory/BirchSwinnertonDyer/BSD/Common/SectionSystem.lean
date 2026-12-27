module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SectionExtend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.LineBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearFunctor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry
set_option autoImplicit false

/-! ## Computing global sections in families

This file proves a linear-systems version of the global-sections base
change complex, by elementary means: `sectionFunctor_linearSystem`.
If X over a field is qc, separated, divisorial, and each line bundle
has finite-dimensional sections, then for any base ring R over k
and line M on X_R, there is a system of linear equations over R on
finitely many variables presenting sections after any base change.

First we give a useful kernel presentation: if X is covered by basic
opens D(t_i), t_i sections of lines L_i, the map
`Γ(M) → ∏ Γ(M ⊗ L_i)` is injective, cut out by
the pairwise relations x_i t_j = t_i x_j.
-/

variable {R : Type} [CommRing R]
variable {ι : Type}

namespace LineMod

def switch (M L N : LineMod R) : (M*L*N).LEq (M*N*L) :=
  (assoc M L N).trans ((tcongr (.refl ..) (comm L N)).trans (assoc M N L).symm)

variable {M L N : LineMod R}

lemma switch_tmul (a : M) (x : L) (y : N) :
    M.switch L N (tmul (tmul a x) y) = tmul (tmul a y) x := by
  apply (assoc M N L).injective
  simp [switch]

def contractRight (M : LineMod R) {L : LineMod R} (d : (L⁻¹).carrier) :
    (M*L).carrier →ₗ[R] M :=
  (M.rid.toLinearMap).comp (TensorProduct.map .id (L.pair d))

lemma contractRight_tmul (a : M) (x : L) (d : (L⁻¹).carrier) :
    M.contractRight d (tmul a x) = L.pair d x • a := by
  exact congrArg M.rid (TensorProduct.map_tmul (.id : M →ₗ[R] M) (L.pair d) a x)

lemma contractRight_switch (x : (M*L).carrier) (y : N) (d : (L⁻¹).carrier) :
    (M*N).contractRight d (M.switch L N (tmul x y)) = tmul (M.contractRight d x) y := by
  induction x using tensor_ind with
  | zero => simp [Sq.zero_tmul]
  | add => simp_all [Sq.add_tmul]
  | tmul a x =>
    rw [switch_tmul,contractRight_tmul,contractRight_tmul]
    exact TensorProduct.smul_tmul' ..

variable {W : ι → LineMod R} (t : ∀ i, W i)

lemma tmul_ext (h : ⨆ i, (W i).coeff (t i) = ⊤)
    {a b : M} (e : ∀ i, tmul a (t i) = tmul b (t i)) : a = b := by
  have k : (1:R) ∈ ⨆ i, (W i).coeff (t i) := by rw [h]; trivial
  suffices (1:R) • a = (1:R) • b by simpa
  refine Submodule.iSup_induction _ (motive := fun r => r • a = r • b)
    k ?_ (by simp) (by intros; simp_all only [add_smul])
  rintro i _ ⟨d,rfl⟩
  change (W i).pair d (t i) • a = (W i).pair d (t i) • b
  rw [← contractRight_tmul,e,contractRight_tmul]

lemma exists_tmul (h : ⨆ i, (W i).coeff (t i) = ⊤)
    (x : ∀ i, (M*W i).carrier)
    (e : ∀ i j, M.switch _ _ (tmul (x i) (t j)) = tmul (x j) (t i)) :
    ∃ a : M, ∀ i, tmul a (t i) = x i := by
  have k : (1:R) ∈ ⨆ i, (W i).coeff (t i) := by rw [h]; trivial
  suffices ∃ a : M, ∀ i, tmul a (t i) = (1:R) • x i by simpa only [one_smul]
  refine Submodule.iSup_induction _
    (motive := fun r => ∃ a : M, ∀ i, tmul a (t i) = r • x i)
    k ?_ ⟨0,fun _ => by simp [Sq.zero_tmul]⟩ ?_
  · rintro i _ ⟨d,rfl⟩
    exact ⟨M.contractRight d (x i), fun j => by rw [← contractRight_switch,e,contractRight_tmul]; rfl⟩
  · rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, fun _ => by rw [Sq.add_tmul,ha,hb,add_smul]⟩

end LineMod

variable {X : Sch R}
namespace LineBundle

open LineMod

def Iso.switch (M L N : LineBundle X) : (M*L*N).Iso (M*N*L) :=
  (assoc M L N).trans (((refl M).tensor (comm L N)).trans (assoc M N L).symm)

def Covers {W : ι → LineBundle X} (t : ∀ i, (W i).Section) : Prop :=
  ∀ p : X.Arg, ⨆ i, ((W i).modAt p).coeff ((t i).atArg p) = ⊤

section
variable {M : LineBundle X}
variable {W : ι → LineBundle X} {t : ∀ i, (W i).Section}

lemma Covers.bc (h : Covers t) {S : Type} [CommRing S] {f : R →+* S} :
    Covers (fun i => (t i).bc f) :=
  fun p => h (p.unbc f)

lemma covers_of_cover (h : ⨆ i, (t i).basicOpen = ⊤) : Covers t := by
  intro p
  by_contra hn
  obtain ⟨I,hI,le⟩ := Ideal.exists_le_maximal _ hn
  let := Ideal.Quotient.field I
  let j := p.to (.of (Ideal.Quotient.mk I))
  let q := p.under (.of (Ideal.Quotient.mk I))
  have : X.support q.x ∈ (⨆ i, (t i).basicOpen).opens := by
    rw [h,Sch.OpenSub.opens_top]
    trivial
  rw [Sch.OpenSub.opens_iSup, TopologicalSpace.Opens.mem_iSup] at this
  obtain ⟨i,hi⟩ := this
  rw [← (t i).basicOpen.contains_local, Section.mem_basicOpen,
    LineMod.isFrame_iff_coeff, ← (t i).naturality j.φ j.base.w j.comm,
    Trans.coeff] at hi
  have k := Ideal.map_mono (f:=j.φ) (iSup_le_iff.mp le i)
  change Ideal.map j.φ (((W i).modAt p).coeff ((t i).atArg p)) = ⊤ at hi
  rw [hi, show Ideal.map j.φ I = ⊥ from I.map_quotient_self] at k
  exact top_ne_bot (le_antisymm k bot_le)

lemma Covers.ext (h : Covers t) {u v : M.Section}
    (e : ∀ i, u.mul (t i) = v.mul (t i)) : u = v :=
  Section.ext fun x => tmul_ext (fun i => (t i).app x) (h (.of x))
    (fun i => congrArg (fun s => s.app x) (e i))

lemma Covers.kernel (h : Covers t)
    (x : ∀ i, (M*W i).Section)
    (e : ∀ i j, (Iso.switch M _ _).sections ((x i).mul (t j)) = (x j).mul (t i)) :
    ∃ a : M.Section, ∀ i, a.mul (t i) = x i := by
  choose v hv using fun p : X.Arg =>
    exists_tmul (M := M.modAt p) _ (h p) (fun i => (x i).atArg p)
      (fun i j => congrArg (fun s => s.atArg p) (e i j))
  have natural {p q : X.Arg} (k : p ⟶ q) : M.transport k (v p) = v q :=
    tmul_ext _ (h q) (fun i => by
      rw [hv q i, ← (t i).transport k, ← transport_tmul,hv,(x i).transport])
  exact ⟨⟨fun x => v (.of x),fun i e h => natural (Sch.Arg.hom i e h)⟩,
    fun i => Section.ext fun x => hv (.of x) i⟩
end

variable {M L : LineBundle X}

def sectionMap (M : LineBundle X) {S T : Test R} (i : S ⟶ T) :
    (M.bc S.ι).Section →ₛₗ[i.φ] (M.bc T.ι).Section := by
  rw [← i.w]
  exact (M.bc S.ι).bcSection i.φ

@[instance_reducible] def sectionFunctor (M : LineBundle X) : LinearFunctor R where
  point S := (M.bc S.ι).Section
  map i := M.sectionMap i
  map_zero i := _root_.map_zero (M.sectionMap i)

def Iso.functorHom (f : M.Iso L) : M.sectionFunctor.Hom L.sectionFunctor where
  app S := (f.bc S.ι).sections.toLinearMap
  naturality i _ := by induction i using Test.under_induction; rfl

lemma linearSystem_of_cl_eq (e : M.cl = L.cl) (h : L.sectionFunctor.LinearSystem) :
    M.sectionFunctor.LinearSystem := by
  obtain ⟨f⟩ := cl_eq.mp e
  exact h.of_iso f.functorHom (fun S => (f.bc S.ι).sections.bijective)

def timesSection (M : LineBundle X) (t : L.Section) :
    M.sectionFunctor.Hom (M*L).sectionFunctor where
  app S := Section.mulLinear.flip (t.bc S.ι)
  naturality i _ := by induction i using Test.under_induction; rfl

open LinearFunctor

private def embed (M : LineBundle X) {W : ι → LineBundle X} (t : ∀ i, (W i).Section) :
    M.sectionFunctor.Hom (pi (fun i => (M*W i).sectionFunctor)) :=
  intoPi (fun i => timesSection M (t i))

private lemma injective_embed (M : LineBundle X) {W : ι → LineBundle X}
    {t : ∀ i, (W i).Section} (h : Covers t) (T : Test R) :
    Function.Injective ((embed M t).app T) :=
  fun _ _ e => h.bc.ext (fun i => congrFun e i)

theorem sectionFunctor_criterion
    (h : ∀ M : LineBundle X, ∃ (ι : Type) (_ : Finite ι)
      (W : ι → LineBundle X) (t : ∀ i, (W i).Section),
      Covers t ∧ ∀ i, (M*W i).sectionFunctor.LinearSystem)
    (M : LineBundle X) : M.sectionFunctor.LinearSystem := by
  have sep (L : LineBundle X) : L.sectionFunctor.Separated := by
    obtain ⟨_,_,_,t,ht,hs⟩ := h L
    exact (linearSystem_pi _ hs).separated.of_embedding (embed L t) (injective_embed _ ht)
  obtain ⟨_,_,W,t,ht,hs⟩ := h M
  apply (linearSystem_pi _ hs).cut (embed M t) (injective_embed _ ht)
  let G i := (M*W i).sectionFunctor
  let q i j : (pi G).Hom (M*W i*W j).sectionFunctor :=
    (proj G i).then (timesSection _ (t j))
  intro T y hy
  suffices ∃ a : (M.bc T.ι).Section, ∀ i, a.mul ((t i).bc T.ι) = y i by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,funext ha⟩
  apply ht.bc.kernel
  intro i j
  refine test_equalizer (embed M t) hy (sep _)
    ((q i j).then (Iso.switch ..).functorHom) (q j i) ?_
  intro S x
  refine Section.ext fun z => ?_
  exact switch_tmul (Section.app x z)
    (((t i).bc S.ι).app z) (((t j).bc S.ι).app z)

theorem sectionFunctor_of_basis [Finite ι] (M : LineBundle X)
    (b : ∀ S : Test R, Module.Basis ι S (M.bc S.ι).Section)
    (h : ∀ {S T : Test R} (i : S ⟶ T) j, M.sectionMap i (b S j) = b T j) :
    M.sectionFunctor.LinearSystem := by
  classical
  let v (j) : M.sectionFunctor.Forms := ⟨fun S => (b S).coord j, by
    intro S T i x
    let f : S →ₛₗ[i.φ] T := i.φ.toSemilinearMap
    have e : ((b T).coord j).comp (M.sectionMap i) = f.comp ((b S).coord j) := by
      refine (b S).ext fun k => ?_
      rw [LinearMap.comp_apply,LinearMap.comp_apply,h]
      simp [Module.Basis.coord_apply,Finsupp.single_apply,f]
    exact DFunLike.congr_fun e x⟩
  apply of_coordinates v
  intro S
  have e : (fun x i => M.sectionFunctor.eval S x (v i)) = ⇑(b S).equivFun :=
    funext fun x => ((b S).equivFun_apply x).symm
  rw [e]
  exact (b S).equivFun.bijective

variable {K : Type} [Field K] {Y : Sch K}

lemma sectionFunctor_fixed (M : LineBundle Y) [Module.Finite K M.Section]
    (f : K →+* R) : (M.bc f).sectionFunctor.LinearSystem := by
  apply sectionFunctor_of_basis _ (fun S => M.bcBasis (S.ι.comp f) (Module.finBasis _ _))
  intro S T i j
  induction i using Test.under_induction
  rename_i A
  refine (congrArg ((M.bc f).sectionMap (S.to A))
    (M.bcBasis_apply (S.ι.comp f) (Module.finBasis K M.Section) j)).trans ?_
  exact (M.bcBasis_apply ((S.under A).ι.comp f) (Module.finBasis K M.Section) j).symm

theorem sectionFunctor_linearSystem [QuasiCompact Y.scheme.hom] [IsSeparated Y.scheme.hom]
    (hd : Y.Divisorial) (hfin : ∀ L : LineBundle Y, Module.Finite K L.Section)
    {f : K →+* R} (M : LineBundle (Y.bc f)) : M.sectionFunctor.LinearSystem := by
  apply sectionFunctor_criterion
  intro M
  have := MorphismProperty.of_isPullback (P := @QuasiCompact) (Y.isPullback_bc f) inferInstance
  have := MorphismProperty.of_isPullback (P := @IsSeparated) (Y.isPullback_bc f) inferInstance
  obtain ⟨ι,_,a,h⟩ := M⁻¹.eventually_covered ((show Y.DivisorialFamily id from hd).bc f)
  obtain ⟨n,t,ht⟩ := h.exists
  refine ⟨ι,inferInstance,_,t,covers_of_cover ht, fun i => ?_⟩
  apply linearSystem_of_cl_eq (L := ((a i)^n).bc f)
  · change (M * (M⁻¹ * ((a i).bc f ^ n))).cl = ((a i).bc f ^ n).cl
    simp
  · exact sectionFunctor_fixed _ _

/-! ### Evaluation as a linear form -/

namespace Total

variable (a : M.Total (.id R))

/-- Image of a framed point under base change. -/
def baseChange {S : Type} [CommRing S] (f : R →+* S) : (M.bc f).Total (.id S) :=
  M.mapTotal f rfl a

def form : M.sectionFunctor.Forms :=
  ⟨fun S => (a.baseChange S.ι).coordLinear, by
    intro S T i s
    induction i using Test.under_induction with
    | _ T =>
      let b := a.baseChange S.ι
      change (a.baseChange (S.under T).ι).coord (s.bc T.ι) = T.ι (b.coord s)
      have e : b.baseChange T.ι = a.baseChange (S.under T).ι :=
        mapTotal_mapTotal a S.ι rfl T.ι rfl
      rw [← e]
      exact mapTotal_coord b T.ι rfl s⟩

lemma eval_form (T : Test R) (s) :
    M.sectionFunctor.eval T s a.form = (a.baseChange T.ι).coord s := rfl

variable {S : Type} [CommRing S] {f : R →+* S}

def dual (b : M.Total f) : (M⁻¹).Total f := ⟨b.point, b.frame.dual⟩

lemma baseChange_dual :
    a.dual.baseChange f = (a.baseChange f).dual :=
  congrArg (TotalRaw.mk _) (Trans.dual_frame ..)

end Total
end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
