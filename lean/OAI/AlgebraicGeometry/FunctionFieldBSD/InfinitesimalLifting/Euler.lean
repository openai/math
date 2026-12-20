module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.TBundle
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.BundleSh
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Smooth
import OAI.NumberTheory.Transcendence.MixedTate.AV.LineCode

/-! # Euler sequence for a morphism into projective space. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open Limits _root_.AlgebraicGeometry.Scheme Hom PSpace DualNumber

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

attribute [local implicit_reducible] Tan

namespace Euler

variable {ι R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

abbrev base (ι : Type) := terminal.from (PSpace ι)


scoped instance [Finite ι] : Smooth (base ι) := by
  rw [show base ι = (Limits.prod.leftUnitor _).inv ≫ prod.fst from terminal.hom_ext _ _]
  infer_instance

section

variable (x : (PSpace ι).pt R) (v : (base ι).Tangent x) (w : ι → R)

def jet (i : ι) : R[ε] := ⟨x.eval (X i), w i⟩

def Renders : Prop := Rep v.dualPt (jet x w)


lemma renders_exists : ∃ v, Renders x v w := by
  obtain ⟨i, hi⟩ := (rep_eval_X x).unimod.exists_isUnit
  obtain ⟨d, hd⟩ := (unimod_of_isUnit (v := jet x w) (i := i)
    ((isUnit_map_iff (red R) _).mp hi)).exists_pt
  have e : d.map (red R) = x := (hd.map (red R)).unique (rep_eval_X x)
  obtain ⟨v,hv⟩ := Tangent.exists_dualPt (f := base ι) d e (by ext)
  subst d
  exact ⟨v, hd⟩

lemma renders_iff :
    Renders x v w ↔ ∃ r : R, ∀ i, w i = v.raw (X i) + r * x.eval (X i) := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (rep_eval_X _).exists_unit_smul h
    have e (i : ι) : u.val * v.dualPt.eval (X i) = _ := congrFun hu i
    simp only [Tangent.eval_dualPt] at e
    obtain ⟨j,hj⟩ := (rep_eval_X x).unimod.exists_isUnit
    have f : u.val.fst = 1 := hj.mul_right_cancel (by rw [one_mul]; exact congrArg TrivSqZeroExt.fst (e j))
    refine ⟨u.val.snd, fun i => ?_⟩
    have hi := congrArg TrivSqZeroExt.snd (e i).symm
    change w i = u.val.fst * v.raw (X i) + u.val.snd * x.eval (X i) at hi
    simpa only [f, one_mul] using hi
  · rintro ⟨r,hr⟩
    let z : R[ε] := ⟨1,r⟩
    have hz : IsUnit z := (isUnit_map_iff (red R) _).mp isUnit_one
    have e : hz.unit • (fun i => v.dualPt.eval (X i)) = jet x w := by
      funext i
      change z * _ = _
      refine (congrArg (z * ·) (Tangent.eval_dualPt v (X i))).trans ?_
      ext
      · change 1 * x.eval (X i) = x.eval (X i)
        rw [one_mul]
      · change 1 * v.raw (X i) + r * x.eval (X i) = w i
        rw [one_mul, hr]
    unfold Renders
    exact e ▸ (rep_eval_X _).unit_smul hz.unit

def vel := (renders_exists x w).choose

private lemma vel_eq : vel x w = v ↔ Renders x v w := by
  have h : Renders x (vel x w) w := (renders_exists x w).choose_spec
  exact ⟨fun e => e ▸ h, fun g => Tangent.dualPt_injective (Rep.unique h g)⟩

private lemma vel_eqn : ∃ r : R, ∀ i,
    w i = (vel x w).raw (X i) + r * x.eval (X i) :=
  (renders_iff ..).mp ((vel_eq ..).mp rfl)

def velocity : (ι → R) →ₗ[R] (base ι).Tangent x where
  toFun := vel x
  map_add' a b := by
    obtain ⟨r,hr⟩ := vel_eqn x a
    obtain ⟨s,hs⟩ := vel_eqn x b
    rw [vel_eq,renders_iff]
    exact ⟨r + s, fun i => by
      rw [Pi.add_apply,hr,hs,Tangent.add_raw]
      ring⟩
  map_smul' r a := by
    obtain ⟨s,hs⟩ := vel_eqn x a
    rw [vel_eq,renders_iff,RingHom.id_apply]
    exact ⟨r * s, fun i => by
      rw [Pi.smul_apply, hs, smul_eq_mul, Tangent.smul_raw]
      ring⟩

lemma velocity_eq : velocity x w = v ↔ Renders x v w := vel_eq ..

lemma renders : Renders x (velocity x w) w := (velocity_eq ..).mp rfl

lemma velocity_surj : Function.Surjective (velocity x) := by
  intro v
  refine ⟨fun i => v.raw (X i), ?_⟩
  rw [velocity_eq,renders_iff]
  exact ⟨0, fun i => by simp⟩

end

variable {Y : Scheme.{0}} (f : Y ⟶ PSpace ι)

abbrev L := f.lineMap (O1 ι)
abbrev M [Finite ι] : ModSh Y.𝒪 := ModSh.pi (fun _ : ι => (L f).toMod)
abbrev T : Bundle Y := (Tan (base ι)).pull f

def evalVel (x : Y.pt R) (w : ι → Y.Raw) : (T f).fiber x :=
  velocity (f.pt x) (fun i => x.eval (w i))

lemma evalVel_map {x : Y.pt R} {y : Y.pt S}
    (φ : R →+* S) (e : x.map φ = y)
    (w : ι → Y.Raw) (hw : ∀ i, (L f).RegAt x.support (w i)) :
    (T f).map φ e (evalVel f x w) = evalVel f y w := by
  obtain ⟨u,hu⟩ := (L f).existsTravel x φ
  rw [e] at hu
  let z := Units.map (algebraMap S S[ε]).toMonoidHom u
  unfold evalVel
  symm
  change velocity _ _ = (base ι).tangentMap φ _ _
  rw [velocity_eq, Renders, tangentMap_dualPt]
  have h : z • (mapCoeff φ ∘ jet (f.pt x) (fun i => x.eval (w i))) =
      jet (f.pt y) (fun i => y.eval (w i)) := by
    funext i
    change algebraMap S _ u.val * mapCoeff φ _ = _
    rw [jet,jet,hu _ (hw i),pt.eval_pt,pt.eval_pt, hu _ ((generates_pull_X f).reg i _)]
    ext <;> (simp [mapCoeff]; rfl)
  rw [← h]
  exact (Rep.map (renders _ _) _).unit_smul z

lemma evalVel_ptOs (x : Y) (w : ι → Y.Raw) :
    evalVel f (Y.ptOs x) w = velocity (f.pt (Y.ptOs x)) (fun i => w i x) := by
  simp [evalVel, pt.eval_ptOs]
  rfl

variable [Finite ι]

def incl : Y.𝒪.self.Hom (M f) :=
  ModSh.Hom.pi (fun i => ModSh.HomRegOn.hom
    (f := fun x => LinearMap.toSpanSingleton (Y.𝒪 x) ((L f).toMod x) (f.rawMap (X i) x))
    (fun x _ _ h => Scheme.RegAt.smul (M := (L f).toMod) (Y.regAt_𝒪.mp h) ((generates_pull_X f).reg i x)))


variable [IsLocallyNoetherian Y]

def proj : (M f).Hom (T f).sheaf :=
  ModSh.HomRegOn.hom (f := fun x => velocity (f.pt (Y.ptOs x))) (by
    intro x _ s hs
    apply (T f).regAt_iff.mpr
    filter_upwards [hs.eventually] with z hz y g
    have e := evalVel_map f _ (Y.ptOs_map_generizationOs g) (fun i y => s y i)
      (fun i => by rw [pt.support_ptOs]; exact (ModSh.proj _ i).regAt hz)
    rw [evalVel_ptOs,evalVel_ptOs] at e
    exact e)

omit [IsLocallyNoetherian Y] in
lemma incl_eq (x : Y) (r : Y.Os x) (i : ι) :
    (incl f).stalk x r i = r * (f.pt (Y.ptOs x)).eval (X i) := by
  rw [pt.eval_pt,pt.eval_ptOs]
  rfl

lemma sequence : ModSh.ShortExact (incl f) (proj f) where
  inj x a b e := by
    obtain ⟨i,hi⟩ := (rep_eval_X (f.pt (Y.ptOs x))).unimod.exists_isUnit
    exact hi.mul_right_cancel (by rw [← incl_eq, ← incl_eq, e])
  exact x w := by
    change velocity (f.pt (Y.ptOs x)) w = 0 ↔ ∃ r : Y.Os x, (incl f).stalk x r = w
    rw [velocity_eq, renders_iff]
    exact exists_congr fun r => by
      simp only [Tangent.zero_raw,zero_add,← incl_eq]
      exact ⟨fun h => (funext h).symm, fun h => congrFun h.symm⟩
  surj x := velocity_surj _

abbrev coord (s : (M f).Sections) (i : ι) : Y.Raw := fun y => s y () i

omit [IsLocallyNoetherian Y] in
lemma reg_coord (s : (M f).Sections) (i : ι) : (L f).Reg (coord f s i) :=
  fun y => (ModSh.proj _ i).regAt (s.isGlobal.regAt y)

lemma eval_proj (s : (M f).Sections) (x : Y.pt R) :
    Bundle.eval ((proj f).sections s) x = evalVel f x (coord f s) := by
  rw [← evalVel_map f _ x.ptOs_map_evalOs _ (fun i => reg_coord f s i _), evalVel_ptOs]
  rfl

def df {B : Scheme.{0}} (π : Y ⟶ B) : (Tan π).Hom (T f) :=
  diff f (terminal.from _) (terminal.hom_ext _ _)

variable {B Z : Scheme.{0}} {π : Y ⟶ B} [Smooth π]

abbrev fieldAt (t : (Tan π).sheaf.Sections) (x : Y.pt R) : π.Tangent x := Bundle.eval t x

/-- A motion along a vector field, with infinitesimal parameter a. -/
def Motion (t : (Tan π).sheaf.Sections) (p q : Z ⟶ Y) (a : Z.Raw) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Z.pt R),
    ∃ e : R[ε] →+* R, (∀ r s, e ⟨r,s⟩ = r + x.eval a * s) ∧
      (fieldAt t (p.pt x)).dualPt.map e = q.pt x

lemma invariant (t : (Tan π).sheaf.Sections)
    (s : (M f).Sections) (h : (proj f).sections s = (df f π).sheaf.sections t)
    {p q : Z ⟶ Y} {a : Z.Raw} (ha : ∀ z, Z.RegAt z a) (m : Motion t p q a) :
    (q.lineMap (L f)).Isomorphic (p.lineMap (L f)) := by
  let v (i : ι) : Z.Raw := p.rawMap (f.rawMap (X i)) + a * p.rawMap (coord f s i)
  have reg (i : ι) : (p.lineMap (L f)).Reg (v i) :=
    (((generates_pull_X f).reg i).pull _).add (((reg_coord f s i).pull _).left_mul' ha)
  suffices r : HasCoords (q ≫ f) v by
    have := r.lineMap_isomorphic reg
    rw [comp_lineMap] at this
    exact this
  rw [hasCoords_iff_rep]
  intro U _ _ x
  obtain ⟨e,he,d⟩ := m x
  have g := eval_proj f s (p.pt x)
  rw [h, Bundle.Hom.eval] at g
  have r := (velocity_eq ..).mp g.symm
  unfold Renders at r
  change Rep ((dPt _ _ _ _ _).dualPt) _ at r
  rw [dPt_dualPt] at r
  rw [pt.pt_comp, ← d, pt.pt_map]
  convert r.map e using 1
  funext i
  simp only [Function.comp_apply, jet, he, pt.eval_pt, v, map_add, map_mul]

end Euler

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
