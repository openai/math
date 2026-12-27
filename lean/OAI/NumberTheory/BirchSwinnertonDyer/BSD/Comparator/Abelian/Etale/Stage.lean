module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale.Limit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale.Silence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion

/-!
# Single covers on the geometric stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale

open CategoryTheory AlgebraicGeometry Common
open BSDSpec.Abelian.Etale

variable {Ω : Type} [Field Ω] {m : ℕ}

namespace Stage

variable (A : AV Ω)

abbrev X := A.scheme.left
abbrev D := A.pts Ω
abbrev play (m : ℕ) : X A ⟶ X A := (pulse A m).scheme.left
abbrev shift (d : D A) : X A ⟶ X A := (A.translate d).scheme.left

variable {R : Type} [CommRing R] {i : Ω →+* R}

abbrev showAt (x : A.pt i) := A.space.probe x
abbrev speak (i : Ω →+* R) : D A →+ A.pt i := A.map i rfl

lemma showAt_inj : Function.Injective (showAt A (i := i)) := A.space.probe_injective

lemma showAt_play (x : A.pt i) (m : ℕ) :
    showAt A x ≫ play A m = showAt A (m • x) :=
  (Sch.probe_app (pulse A m) x).symm

lemma showAt_shift (x : A.pt i) (d) :
    showAt A x ≫ shift A d = showAt A (x + speak A i d) :=
  (Sch.probe_app (A.translate d) x).symm

lemma showAt_ext {Y : Scheme.{0}} {f g : X A ⟶ Y}
    (h : ∀ {R} [CommRing R] (i : Ω →+* R) (x : A.pt i),
      showAt A x ≫ f = showAt A x ≫ g) : f = g :=
  Sch.test_ext_left (X := A.space) h

lemma shift_zero : shift A 0 = 𝟙 _ :=
  showAt_ext A fun _ _ => by rw [showAt_shift,map_zero,add_zero,Category.comp_id]

lemma shift_add (d d') : shift A (d + d') = shift A d ≫ shift A d' :=
  showAt_ext A fun _ _ => by
    rw [showAt_shift,← Category.assoc,showAt_shift,showAt_shift,map_add,add_assoc]

lemma shift_play (d) (m : ℕ) :
    shift A d ≫ play A m = play A m ≫ shift A (m • d) :=
  showAt_ext A fun _ _ => by
    rw [← Category.assoc,showAt_shift,showAt_play,
      ← Category.assoc,showAt_play,showAt_shift,smul_add,map_nsmul]

lemma deck (d : ntors (D A) m) : shift A d.val ≫ play A m = play A m := by
  have : m • d.val = 0 := d.property
  rw [shift_play,this,shift_zero,Category.comp_id]

lemma play_play (m n : ℕ) :
    play A n ≫ play A m = play A (m*n) :=
  showAt_ext A fun _ _ => by
    rw [← Category.assoc,showAt_play,showAt_play,showAt_play,mul_smul]

variable [CharZero Ω] [NeZero m]

lemma play_etale : Etale (play A m) :=
  A.nsmul_etale m (isUnit_iff_ne_zero.mpr (NeZero.ne _))

lemma play_surj : Surjective (play A m) :=
  (A.nsmul_finiteIsogeny (NeZero.ne _)).surjective

variable [IsAlgClosed Ω] {F : Type} [Field F]

lemma speak_bij (i : Ω →+* F) :
    Function.Bijective (ntors.map m (speak A i)) :=
  A.bijective_ntors_map i rfl m

variable {T : Scheme.{0}}

lemma free (g : T ⟶ X A) (t : T) :
    Function.Injective (fun d : ntors (D A) m => g ≫ shift A d.val) := by
  obtain ⟨i,x,hx⟩ := Sch.exists_probe (X := A.space) (T.fromSpecResidueField t ≫ g)
  change showAt A x = _ at hx
  intro d d' e
  have k := congrArg (T.fromSpecResidueField t ≫ ·) e
  dsimp only at k
  erw [← Category.assoc, ← Category.assoc, ← hx,showAt_shift,showAt_shift] at k
  exact (speak_bij A i).1 (Subtype.ext (add_left_cancel (showAt_inj A k)))

lemma transit_field (f g : Spec (.of F) ⟶ X A) (h : f ≫ play A m = g ≫ play A m) :
    ∃ d : ntors (D A) m, g = f ≫ shift A d.val := by
  obtain ⟨i,x,hx⟩ := Sch.exists_probe (X := A.space) f
  have k : g ≫ A.space.scheme.hom = spMap i := by
    have ov : play A m ≫ A.space.scheme.hom = A.space.scheme.hom := Over.w (pulse A m).scheme
    rw [← ov,← Category.assoc, ← h,Category.assoc,ov, ← hx,Sch.probe_over]
  obtain ⟨y,hy⟩ := Sch.exists_probe_of_over g k
  change A.pt i at x y
  change showAt A x = _ at hx
  change showAt A y = _ at hy
  subst f g
  rw [showAt_play,showAt_play] at h
  obtain ⟨d,hd⟩ := (speak_bij (m := m) A i).2 ⟨y-x,show m • (y-x) = 0 by
    rw [smul_sub,showAt_inj A h,sub_self]⟩
  have hd' : speak A i d.val = y - x := congrArg Subtype.val hd
  exact ⟨d,by rw [showAt_shift,hd',add_sub_cancel]⟩

open Limits

lemma neighborhood {X Y : Scheme.{0}} (p : X ⟶ Y) [Etale p]
    (f g : T ⟶ X) (h : f ≫ p = g ≫ p) (t : T)
    (k : T.fromSpecResidueField t ≫ f = T.fromSpecResidueField t ≫ g) :
    ∃ (U : Scheme.{0}) (u : U ⟶ T), u ≫ f = u ≫ g ∧ Etale u ∧ t ∈ Set.range u := by
  let a := pullback.lift f g h
  let b : X ⟶ pullback p p := pullback.diagonal p
  have : Etale b := by unfold b; infer_instance
  refine ⟨_,pullback.fst a b,?_,inferInstance,?_⟩
  · have e := pullback.condition_assoc (f := a) (g := b) (pullback.fst p p)
    have d := pullback.condition_assoc (f := a) (g := b) (pullback.snd p p)
    simp [a,b] at e d
    exact e.trans d.symm
  · have c : T.fromSpecResidueField t ≫ a = (T.fromSpecResidueField t ≫ f) ≫ b := by
      apply pullback.hom_ext <;> simp [a,b,k]
    exact ⟨pullback.lift _ _ c Classical.ofNonempty,by
      rw [← Scheme.Hom.comp_apply,pullback.lift_fst,Scheme.fromSpecResidueField_apply]⟩

variable (m) in
def loop : Loop (X A) m (ntors (D A) m) where
  connected := by
    have := A.integral_space
    exact inferInstanceAs (ConnectedSpace A.scheme.left)
  p := play A m
  et := play_etale A
  surj := play_surj A
  shift d := shift A d.val
  zero := shift_zero A
  add _ _ := shift_add A _ _
  deck d := deck A d
  free := free A
  transitive {T} f g h t := by
    have := play_etale (m := m) A
    obtain ⟨d,e⟩ := transit_field (m := m) A
      (T.fromSpecResidueField t ≫ f) (T.fromSpecResidueField t ≫ g)
      (by rw [Category.assoc,Category.assoc,h])
    rw [Category.assoc] at e
    obtain ⟨U,u,he,a,b⟩ := neighborhood (play A m) _ _ (by rw [Category.assoc,deck,h]) _ e
    exact ⟨U,u,d,he,a,b⟩
  silent := silent A

def album {Y : Scheme.{0}} (e : X A ≅ Y) (p : Nat.Primes) :
    Album Y (D A) p where
  stage := X A
  e := e
  move := shift A
  loop _ := loop _ A
  shift _ _ := rfl
  next := play A p.val
  next_move d := shift_play A d _
  next_loop _ := play_play A _ _
  onto := A.surjective_nsmul _ _

lemma tracks {Y : Scheme.{0}} (e : X A ≅ Y) (p : Nat.Primes) (f : Y ⟶ Y)
    (u : D A →+ D A)
    (h : ∀ {R} [CommRing R] (i : Ω →+* R), ∃ j, ∃ v : A.pt i →+ A.pt j,
      (∀ x, (showAt A x ≫ e.hom) ≫ f = showAt A (v x) ≫ e.hom) ∧
      (∀ d, v (speak A i d) = speak A j (u d))) :
    (album A e p).Tracks f u := by
  let g := e.hom ≫ f ≫ e.inv
  have k {R} [CommRing R] (i : Ω →+* R) :
      ∃ j, ∃ v : A.pt i →+ A.pt j,
        (∀ x, showAt A x ≫ g = showAt A (v x)) ∧
        (∀ d, v (speak A i d) = speak A j (u d)) := by
    obtain ⟨j,v,b,c⟩ := h i
    exact ⟨j,v,fun x => by
      dsimp only [g]
      rw [← Category.assoc,← Category.assoc,b,Category.assoc,e.hom_inv_id,Category.comp_id], c⟩
  have pg (m) : play A m ≫ g = g ≫ play A m := by
    refine showAt_ext A fun i x => ?_
    obtain ⟨j,v,b,-⟩ := k i
    rw [← Category.assoc, showAt_play,b, ← Category.assoc,b,showAt_play,map_nsmul]
  have sg (d) : shift A d ≫ g = g ≫ shift A (u d) := by
    refine showAt_ext A fun i x => ?_
    obtain ⟨j,v,b,c⟩ := k i
    rw [← Category.assoc,showAt_shift,b, ← Category.assoc,b,showAt_shift,map_add,c]
  exact ⟨g,show g ≫ e.hom = _ by simp [g]; rfl, fun _ => pg _, sg⟩

end Stage

/-! ### Onto the variety in the comparison -/
namespace OnModel

open Limits Stage BSDSpec.Abelian

variable {K R : Type} [Field K] [CommRing R] (A : AV K) (M : A.spec.Model)

abbrev bar (K : Type) [Field K] := AlgebraicClosure K
abbrev into (K : Type) [Field K] := algebraMap K (bar K)

abbrev model : A.space.Model := A.spec.modelEquiv M

lemma reps (u : A.spec.Hom A.spec) : ∃! f, Represents M u f := by
  let n := model A M
  let v := (Points.homEquiv A.toGS A.toGS u).space
  exact ⟨Sch.modelHom n n v, fun i x => (Sch.modelHom_app n n v i x).symm,
    fun _ h => Sch.modelHom_ext n
      (fun i x => (h i x).symm.trans (Sch.modelHom_app n n v i x).symm)⟩

abbrev theStage := A.bc (into K)

abbrev stageModel : (theStage A).space.Model := (model A M).bc (into K)

def e : X (theStage A) ≅ variety M :=
  (Over.forget _).mapIso (Sch.compareModel (theStage A).space.model (stageModel A M))

variable {i : bar K →+* R}

abbrev display (x : (theStage A).pt i) := showAt _ x ≫ (e A M).hom

abbrev leftBase := pullback.fst M.obj.hom (base K)
abbrev rightBase := pullback.snd M.obj.hom (base K)

lemma display_eq (x : (theStage A).pt i) :
    display A M x = ((stageModel A M).equiv i x).left :=
  congrArg (·.left) (Sch.compareModel_app (theStage A).space.model (stageModel A M) i x)

lemma left_display (x : (theStage A).pt i) :
    display A M x ≫ leftBase A M = (M.equiv (i.comp (into K)) x).left := by
  rw [display_eq]; exact pullback.lift_fst ..

lemma right_display (x : (theStage A).pt i) :
    display A M x ≫ rightBase A M = spMap i := by
  rw [display_eq]; exact pullback.lift_snd ..

variable [NumberField K] (p : Nat.Primes)

lemma tracks_induced (u) (f) (h : Represents M u f) :
    (album _ (e A M) p).Tracks (induced M f) (u.app (into K)) := by
  refine tracks _ _ _ _ _ fun j => ⟨j,u.app (j.comp (into K)),fun x => ?_,fun d =>
    u.naturality j rfl d⟩
  change display A M x ≫ _ = display A M _
  apply pullback.hom_ext
  · rw [induced,Category.assoc,pullback.map,pullback.lift_fst,← Category.assoc,left_display,left_display]
    exact congrArg Over.Hom.left (h (j.comp (into K)) x).symm
  · rw [induced,Category.assoc,pullback.map,pullback.lift_snd,Category.comp_id,right_display,right_display]

abbrev gal (σ : Galois K) := σ.toAlgHom.toRingHom

lemma tracks_galois (σ : Galois K) :
    (album _ (e A M) p).Tracks (galois M σ) (A.spec.act σ⁻¹) := by
  apply tracks
  intro S _ f
  let j := f.comp (gal σ)
  have h : (RingHom.id S).comp (f.comp (into K)) = j.comp (into K) := by
    ext x; exact congrArg f (σ.commutes x).symm
  refine ⟨j,A.map (.id S) h,fun x => ?_,fun d => ?_⟩
  · change display A M x ≫ _ = display A M _
    apply pullback.hom_ext
    · rw [galois,Category.assoc,pullback.map,pullback.lift_fst,Category.comp_id,
        left_display,left_display]
      refine Eq.trans ?_ (M.naturality _ h x).symm
      change _ = spMap (.id S) ≫ _
      rw [spMap_id,Category.id_comp]
    · rw [galois,Category.assoc,pullback.map,pullback.lift_snd,← Category.assoc,
        right_display,right_display]
      exact (spMap_comp _ _).symm
  · have sq : (gal (σ⁻¹)).comp (into K) = into K := by ext; exact (σ⁻¹).commutes _
    change A.map _ h (A.map f rfl d) = A.map j rfl (A.map _ sq d)
    rw [GS.map_map,GS.map_map]
    apply GS.map_congr
    ext x; exact congrArg f (σ.apply_symm_apply x).symm

lemma fits : Matches M p :=
  have : Finite (ntors A.spec.geom p.val) := A.finite_ntors (into K) p.val
  matches_album M (album _ (e A M) p) (tracks_galois A M p) (tracks_induced A M p)

end OnModel

theorem result : Comparison :=
  fun _ _ _ _ h M => ⟨OnModel.reps h.av M,OnModel.fits h.av M⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale
