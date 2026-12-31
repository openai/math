module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HMatch
public import OAI.NumberTheory.Langlands.FRep.Char
public import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.NumberTheory.Langlands.BlochKato.Poly.View.ViewExist
import OAI.NumberTheory.Langlands.BlochKato.Poly.Split

/-! # Hasse: assembling global models on character orbits -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open Langlands

section
open scoped TensorProduct
open _root_.Representation Langlands.Representation

variable {ι k G : Type} [Field k] [Group G] (Y : ι → FRep k G)

abbrev box : Model k G := .of (Representation.directSum (fun i => (Y i).ρ))

open DirectSum

lemma box_lof [DecidableEq ι] (g : G) (i : ι) (t : Y i) :
    (box Y).ρ g (lof k ι (fun i => (Y i).V) i t) = lof k ι (fun i => (Y i).V) i ((Y i).ρ g t) :=
  DirectSum.lmap_lof ..

lemma box_smooth [TopologicalSpace G] (h : ∀ i, (Y i).OpenKer) : (box Y).ρ.Smooth := by
  classical
  intro x
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i t =>
    exact (h i).smooth t |>.mono fun g hg => (box_lof Y g i t).trans (by rw [hg]; rfl)
  | add _ _ a b => exact (a.and b).mono fun g ⟨ha,hb⟩ => by rw [map_add, ha, hb]

lemma box_baseChange (l : Type) [Field l] [Algebra k l] :
    ((box Y).baseChange l).Iso (box fun i => (Y i).baseChange l) := by
  classical
  let e := TensorProduct.directSumRight k l l (fun i => (Y i).V)
  refine ⟨.mk e fun g => LinearMap.ext fun z => ?_⟩
  change e ((box Y).ρ.extendScalars l g z) = (box fun i => (Y i).baseChange l).ρ g (e z)
  induction z using TensorProduct.inductionOn with
  | add _ _ a b => simp [a,b]
  | tmul a x =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | add _ _ i j => simp [TensorProduct.tmul_add,i,j]
    | of i t =>
      change e ((box Y).ρ.extendScalars l g (a ⊗ₜ[k] lof k ι (fun i => (Y i).V) i t)) =
        (box fun i => (Y i).baseChange l).ρ g (e (a ⊗ₜ[k] lof k ι (fun i => (Y i).V) i t))
      rw [extendScalars_tmul,box_lof]
      unfold e
      rw [TensorProduct.directSumRight_tmul_lof, TensorProduct.directSumRight_tmul_lof]
      exact (box_lof (fun i => (Y i).baseChange l) g i (a ⊗ₜ[k] t)).symm

lemma box_hom (χ : FRep k G) (i : ι) (h : ∀ j ≠ i, χ.homDim (Y j) = 0) :
    FinHom (box Y) χ ∧ (box Y).mult χ = χ.homDim (Y i) := by
  classical
  let p (j) : (box Y).ρ.IntertwiningMap (Y j).ρ :=
    ⟨component k ι _ j, fun g => LinearMap.ext fun x => by
      change ((box Y).ρ g x : DirectSum _ _) j = _
      exact DirectSum.lmap_apply ..⟩
  let w : (Y i).ρ.IntertwiningMap (box Y).ρ :=
    ⟨lof k ι (fun i => (Y i).V) i, fun g => LinearMap.ext fun x => (box_lof _ g i x).symm⟩
  have hs : ∀ f : χ.ρ.IntertwiningMap (box Y).ρ, ∀ t, ∃ v, w v = f t := by
    intro f t
    refine ⟨p i (f t), DFinsupp.ext fun j => ?_⟩
    change (lof k ι (fun i => (Y i).V) i _) j = p j (f t)
    by_cases hij : j = i
    · subst j
      rw [lof_eq_of,of_eq_same]
    · have : Subsingleton (χ.Hom (Y j)) := Module.finrank_zero_iff.mp (h j hij)
      have hz : (p j).comp f = 0 := Subsingleton.elim _ _
      have : p j (f t) = 0 := DFunLike.congr_fun hz t
      rw [this, lof_eq_of, of_eq_of_ne _ _ _ hij]
  have := intertwining_finite χ.ρ (Y i).ρ
  let e := homIntoEquiv w (of_injective (β := fun i => (Y i).V) i) hs
  exact ⟨e.finiteDimensional, e.finrank_eq.symm⟩

end

variable {E G : Type} [Field E] [Group G]
variable (σ : E →+* ℂ) {χ τ : FRep ℂ G}

def orbit (σ : E →+* ℂ) (χ : FRep ℂ G) : Set (G → ℂ) :=
  {f | ∃ a : ℂ ≃+* ℂ, (∀ x, a (σ x) = σ x) ∧ f = a ∘ χ.char}

lemma self_mem (χ : FRep ℂ G) : χ.char ∈ orbit σ χ :=
  ⟨.refl _, fun _ => rfl, rfl⟩

lemma orbit_eq : orbit σ τ = orbit σ χ ↔ τ.char ∈ orbit σ χ := by
  refine ⟨fun e => e ▸ self_mem σ τ, ?_⟩
  rintro ⟨a,h,e⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨b,hb,rfl⟩
    rw [e]
    exact ⟨a.trans b, by simp [h,hb], rfl⟩
  · rintro _ ⟨b,hb,rfl⟩
    have ha (x) : a.symm (σ x) = σ x := a.injective (by rw [a.apply_symm_apply, h])
    exact ⟨a.symm.trans b, by simp [ha,hb], by rw [e]; ext; simp⟩

lemma mult_iso {k : Type} [Field k] {A B : FRep k G} (X : Model k G) (e : A.Iso B) :
    X.mult A = X.mult B := by
  obtain ⟨e⟩ := e
  let φ : (A.ρ.IntertwiningMap X.ρ) ≃ₗ[k] (B.ρ.IntertwiningMap X.ρ) :=
    { toFun f := f.comp e.symm.toIntertwiningMap
      invFun f := f.comp e.toIntertwiningMap
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv f := DFunLike.ext _ _ fun t => congrArg f (e.symm_apply_apply t)
      right_inv f := DFunLike.ext _ _ fun t => congrArg f (e.apply_symm_apply t) }
  exact φ.finrank_eq

variable [NumberField E] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {s : Shadows E G}

def reView (x : View E) (a : ℂ ≃+* ℂ) : View E := ⟨x.v,x.τ,x.ι.trans a⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma mult_review (s : Shadows E G) (x : View E) (a : ℂ ≃+* ℂ) (χ : FRep ℂ G) :
    s.mult (reView x a) (χ.map a.toRingHom) = s.mult x χ :=
  ((s x.v).map_map x.cast a.toRingHom).symm.mult _ |>.trans
    (((s x.v).map x.cast).mult_map _ _)

lemma mult_orbit (hs : s.Consistent) (x : View E) (hc : χ.OpenKer) (ht : τ.OpenKer)
    (e : τ.char ∈ orbit x.foot χ) :
    s.mult x τ = s.mult x χ := by
  obtain ⟨a,h,e⟩ := e
  have iso : τ.Iso (χ.map a.toRingHom) :=
    ((semisimple ht).iso_iff_char_eq (semisimple (hc.map _))).mpr
      (funext fun g => by rw [e, FRep.char_map]; rfl)
  rw [← mult_review s x a χ,
    hs.compat x (reView x a) (RingHom.ext fun u => (h u).symm) τ ht]
  exact mult_iso _ iso

open scoped Classical in
def Piece (σ : E →+* ℂ) (χ : FRep ℂ G) (m : ℕ) : Prop :=
  ∃ Y : FRep E G, Y.OpenKer ∧ ∀ τ : FRep ℂ G, τ.OpenKer → τ.Simple →
    τ.homDim (Y.map σ) = if τ.char ∈ orbit σ χ then m else 0

lemma build (hs : s.Consistent) (x : View E)
    (p : ∀ χ : FRep ℂ G, χ.OpenKer → χ.Simple → Piece x.foot χ (s.mult x χ)) :
    ∃ X : Model E G, X.ρ.Smooth ∧ ∀ y : View E, y.foot = x.foot →
      (X.map x.foot).Iso ((s y.v).map y.cast) := by
  classical
  let I := {i : Set (G → ℂ) // ∃ χ : FRep ℂ G, χ.OpenKer ∧ χ.Simple ∧ orbit x.foot χ = i}
  choose χ ho hc hi using fun i : I => i.property
  choose Y Yo hY using fun i => p (χ i) (ho i) (hc i)
  refine ⟨box Y, box_smooth Y Yo, fun y e => ?_⟩
  let Z (i) := (Y i).map x.foot
  have iso : ((box Y).map x.foot).Iso (box Z) :=
    letI := x.foot.toAlgebra
    box_baseChange Y ℂ
  have hy := (hs.sound y.v).map y.cast
  refine iso.trans (match_iso (box_smooth Z (fun i => (Yo i).map _)) hy.smooth ?_)
  intro τ ht ht'
  let i : I := ⟨_,τ,ht,ht',rfl⟩
  have e' := (orbit_eq x.foot).mp (hi i).symm
  have z (j) (h : j ≠ i) : τ.homDim (Z j) = 0 :=
    (hY j τ ht ht').trans (ite_eq_right (fun h' => h
      (Subtype.ext (((orbit_eq x.foot).mpr h').trans (hi j)).symm)))
  obtain ⟨hf,hm⟩ := box_hom Z τ i z
  refine ⟨hf, ht.intertwining_finite hy.admissible, ?_⟩
  calc
    _ = τ.homDim (Z i) := hm
    _ = s.mult x (χ i) := (hY i τ ht ht').trans (ite_eq_left e')
    _ = s.mult x τ := (mult_orbit hs x (ho i) ht e').symm
    _ = s.mult y τ := (hs.compat y x e τ ht).symm

lemma resolve (hs : s.Consistent) (x : View E)
    (p : ∀ χ : FRep ℂ G, χ.OpenKer → χ.Simple → Piece x.foot χ (s.mult x χ)) :
    ∃ X : Model E G, s.Realizes X ∧ ∀ Y, s.Realizes Y → X.Iso Y := by
  obtain ⟨X,h,iso⟩ := build hs x p
  have hx : X.Sound := ⟨h,
    Model.admissible_of_map (iso x rfl) ((hs.sound _).map _).admissible⟩
  have hr : s.Realizes X := by
    refine ⟨hx, fun v => ?_⟩
    obtain ⟨y,rfl,e⟩ := View.through v x.foot
    rw [← Model.map_algebraMap]
    refine iso_of_map (hx.map _) (hs.sound _) ((X.map_map _ y.cast).trans ?_)
    exact (show (X.map y.foot).Iso _ by rw [e]; exact iso y e)
  refine ⟨X,hr,fun Y hy => iso_of_map hx hy.sound (i := algebraMap E x.v.Comp) ?_⟩
  rw [Model.map_algebraMap,Model.map_algebraMap]
  exact (hr.iso _).trans (hy.iso _).symm

end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
