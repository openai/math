module

public import OAI.Analysis.AsymptoticField.MovingDomain
public import OAI.Analysis.AsymptoticField.Chain
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Material
import OAI.Analysis.AsymptoticField.Regular


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.MovingDomain

open AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-! ## Frame calculus -/

section
variable {T X E : Type} {S : Set (T × X)}

lemma fibre_image (Y : T × X → E) (t : T) :
    fibre (along Y '' S) t = freeze Y t '' fibre S t := by
  ext y
  constructor
  · rintro ⟨⟨s, x⟩, hx, he⟩
    cases (congrArg Prod.fst he : s = t)
    exact ⟨x, hx, congrArg Prod.snd he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(t, x), hx, rfl⟩

@[simp] lemma along_fst (Y : T × X → E) (p : T × X) : (along Y p).1 = p.1 := rfl

@[simp] lemma along_snd (Y : T × X → E) (p : T × X) : (along Y p).2 = Y p := rfl

variable [TopologicalSpace T] [TopologicalSpace X]

lemma isOpen_fibre (ho : IsOpen S) (t : T) : IsOpen (fibre S t) :=
  ho.preimage (f := Prod.mk t) (by fun_prop)

lemma eventually_freeze {f g : T × X → E} {p : T × X} (h : f =ᶠ[𝓝 p] g) :
    freeze f p.1 =ᶠ[𝓝 p.2] freeze g p.1 :=
  h.comp_tendsto ((show Continuous (Prod.mk p.1 : X → _) by fun_prop).tendsto p.2)

end

variable [Scale]

section
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

alias dirDerivWithin_congr := AsymptoticField.dirDerivWithin_congr_near

lemma dot_congr {f g : 𝓡 × X → E} {p : 𝓡 × X} (h : f =ᶠ[𝓝 p] g) :
    dot f p = dot g p := dirDerivWithin_congr h _

lemma dot_eqOn {f g : 𝓡 × X → E} {S} (o : IsOpen S) (e : EqOn f g S) :
    EqOn (dot f) (dot g) S :=
  fun _ hp => dot_congr (e.eventuallyEq_of_mem (o.mem_nhds hp))

lemma eventually_dot {v w : 𝓡 × X → E} {p} (he : v =ᶠ[𝓝 p] w) :
    dot v =ᶠ[𝓝 p] dot w :=
  he.eventuallyEq_nhds.mono fun _ hq => dot_congr hq

end

@[simp] lemma frame_snd {T : Type} (p : T × AsymptoticVector3) : frame Prod.snd p = 1 :=
  jacobianWithin_id _

lemma frame_congr {T : Type} [TopologicalSpace T]
    {Y Z : T × AsymptoticVector3 → AsymptoticVector3} {p}
    (h : Y =ᶠ[𝓝 p] Z) : frame Y p = frame Z p :=
  jacobianWithin_congr (eventually_freeze h)

section
variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
  [NormedAddCommGroup T] [NormedSpace 𝓡 T]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

lemma _root_.OAI.Analysis.AsymptoticField.RegularOn.timeDot {S : Set (𝓡 × X)} {f : 𝓡 × X → E}
    (h : RegularOn f S) (ho : IsOpen S) : RegularOn (MovingDomain.dot f) S :=
  h.cds_univ ho [(1, 0)]

variable {S : Set (T × X)} {f : T × X → E} {p : T × X}

omit [NormedAddCommGroup T] [NormedSpace 𝓡 T] in
lemma _root_.OAI.Analysis.AsymptoticField.OpenRep.fibre
    [ModelVectorSpace X X₀] (ho : OpenRep S) (t : T) :
    OpenRep (fibre S t) :=
  ho.preimage (f := Prod.mk t) (by fun_prop)

lemma _root_.OAI.Analysis.AsymptoticField.RegularOn.freeze (h : RegularOn f S) (t : T) :
    RegularOn (freeze f t) (fibre S t) :=
  h.comp (f := Prod.mk t) (by fun_prop) fun _ hx => hx

lemma _root_.OAI.Analysis.AsymptoticField.RegularAt.freeze (h : RegularAt f p) :
    RegularAt (freeze f p.1) p.2 :=
  h.holdLeft

lemma dirDerivWithin_freeze (h : RegularAt f p) (d : X) :
    dirDerivWithin univ d (freeze f p.1) p.2 = dirDerivWithin univ (0, d) f p :=
  h.dirDerivWithin_right d

@[fun_prop] lemma _root_.OAI.Analysis.AsymptoticField.RegularOn.along (h : RegularOn f S) :
    RegularOn (along f) S := by unfold MovingDomain.along; fun_prop

@[fun_prop] lemma _root_.OAI.Analysis.AsymptoticField.RegularAt.along (h : RegularAt f p) :
    RegularAt (along f) p := by unfold MovingDomain.along; fun_prop

lemma dirDerivWithin_along (h : RegularAt f p) (d : T × X) :
    dirDerivWithin univ d (along f) p = (d.1, dirDerivWithin univ d f p) := by
  have hi : RegularAt (fun q => q) p := by fun_prop
  unfold along
  rw [hi.fst.cdr.dirDerivWithin_prod h.cdr d, hi.cdr.dirDerivWithin_fst, dirDerivWithin_id_univ]

end

variable {S : Set (T × AsymptoticVector3)}
  {Y Z : T × AsymptoticVector3 → AsymptoticVector3} {p : T × AsymptoticVector3}

lemma frame_mulVec (h : RegularAt Y p) (d : AsymptoticVector3) :
    frame Y p *ᵥ d = dirDerivWithin univ (0, d) Y p := by
  rw [frame, jacobianWithin_mulVec, dirDerivWithin_freeze h]

lemma frame_col (h : RegularAt Y p) (j) :
    (frame Y p).col j = dirDerivWithin univ (0, asymptoticUnitVec j) Y p := by
  rw [frame, jacobianWithin_col, dirDerivWithin_freeze h]

lemma frame_apply (h : RegularAt Y p) (i j) :
    frame Y p i j = dirDerivWithin univ (0, asymptoticUnitVec j) Y p i :=
  congrFun (frame_col h j) i

lemma _root_.OAI.Analysis.AsymptoticField.RegularOn.frame (h : RegularOn Y S) (ho : IsOpen S) :
    RegularOn (frame Y) S :=
  h.jacobianWithin_slice ho

@[fun_prop] lemma _root_.OAI.Analysis.AsymptoticField.RegularAt.frame (h : RegularAt Y p) :
    RegularAt (frame Y) p :=
  h.jacobianWithin_slice

lemma frame_comp (hZ : RegularAt Z (along Y p)) (hY : RegularAt Y p) :
    frame (fun q => Z (along Y q)) p = frame Z (along Y p) * frame Y p :=
  jacobianWithin_comp (g := freeze Z p.1) (f := freeze Y p.1) hZ.freeze.diff hY.freeze.diff

lemma frame_add (hY : RegularAt Y p) (hZ : RegularAt Z p) :
    frame (fun q => Y q + Z q) p = frame Y p + frame Z p :=
  jacobianWithin_add hY.freeze.diff hZ.freeze.diff

lemma frame_sub (hY : RegularAt Y p) (hZ : RegularAt Z p) :
    frame (fun q => Y q - Z q) p = frame Y p - frame Z p :=
  jacobianWithin_sub hY.freeze.diff hZ.freeze.diff

lemma dirDerivWithin_split (h : RegularAt Y p) (v : T) (x : AsymptoticVector3) :
    dirDerivWithin univ (v, x) Y p = dirDerivWithin univ (v, 0) Y p + frame Y p *ᵥ x := by
  rw [frame_mulVec h, ← dirDerivWithin_prod_dir]

lemma dirDerivWithin_comp_along (hZ : RegularAt Z (along Y p))
    (hY : RegularAt Y p) (v : T) (x : AsymptoticVector3) :
    dirDerivWithin univ (v, x) (fun q => Z (along Y q)) p =
      dirDerivWithin univ (v, 0) Z (along Y p) + frame Z
        (along Y p) *ᵥ dirDerivWithin univ (v, x) Y p := by
  rw [hZ.cdr.dirDerivWithin_after hY.along.cdr, dirDerivWithin_along hY]
  exact dirDerivWithin_split hZ _ _

lemma dot_comp {Y Z : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {p : 𝓡 × AsymptoticVector3}
    (hZ : RegularAt Z (along Y p)) (hY : RegularAt Y p) :
    dot (fun q => Z (along Y q)) p =
      dot Z (along Y p) + frame Z (along Y p) *ᵥ dot Y p :=
  dirDerivWithin_comp_along hZ hY _ _

variable [ModelVectorSpace T T₀]

lemma dirDerivWithin_frame (h : RegularAt Y p) (d : T × AsymptoticVector3) :
    dirDerivWithin univ d (frame Y) p = frame (dirDerivWithin univ d Y) p := by
  refine (Material.paramRate_jacobianWithin (W := freeze Y) (t := p.1) (x := p.2)
    d.1 (.const d.2) h).trans ?_
  rw [jacobianWithin_const_univ, mul_zero, sub_zero]
  rfl

lemma dot_frame {Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
    {p : 𝓡 × AsymptoticVector3} (h : RegularAt Y p) :
    dot (frame Y) p = frame (dot Y) p := dirDerivWithin_frame h _

lemma dirDerivWithin_frame_comm (h : RegularAt Y p) (d e : AsymptoticVector3) :
    dirDerivWithin univ (0, d) (frame Y) p *ᵥ e = dirDerivWithin univ (0, e) (frame Y) p *ᵥ d := by
  rw [dirDerivWithin_frame h, dirDerivWithin_frame h, frame_mulVec
    (h.cd _), frame_mulVec (h.cd _), h.dirDerivWithin_comm]

end

/-! ## Time primitives -/

/-- Each vertical through the domain contains the segment to time a. -/
def TimeStar {X : Type} (S : Set (𝓡 × X)) (a : 𝓡) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ t ∈ uIcc a p.1, (t, p.2) ∈ S

section
variable {X : Type} {S : Set (𝓡 × X)} {a : 𝓡}

lemma TimeStar.base (h : TimeStar S a) {p} (hp : p ∈ S) : (a, p.2) ∈ S :=
  h hp a left_mem_uIcc

lemma TimeStar.prod {I : Set 𝓡} (hi : I.OrdConnected) (ha : a ∈ I) (W : Set X) :
    TimeStar (I ×ˢ W) a :=
  fun _ hp _ ht => ⟨hi.uIcc_subset ha hp.1 ht, hp.2⟩

lemma TimeStar.ord (h : TimeStar S a) {p} (hp : p ∈ S) :
    OrdConnected {t | (t, p.2) ∈ S} := by
  have ha : a ∈ {t | (t, p.2) ∈ S} := h.base hp
  exact (ordConnected_iff_uIcc_subset_left ha).mpr fun y hy _ ht =>
    h (p := (y, p.2)) hy _ ht

end

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

variable {S : Set (𝓡 × X)} {f g : 𝓡 × X → E} {p : 𝓡 × X} {a : 𝓡}

lemma _root_.OAI.Analysis.AsymptoticField.RegularAt.hasDerivAt_dot (hf : RegularAt f p) :
    HasDerivAt (fun t => f (t, p.2)) (MovingDomain.dot f p) p.1 :=
  hasDerivAt_dirDerivWithin_left hf.diff

variable [ModelVectorSpace E E₀]

lemma timeFTC (ho : IsOpen S) (hf : RegularOn f S)
    (hp : ∀ t ∈ uIcc a p.1, (t, p.2) ∈ S) :
    intervalIntegral a p.1 (fun t => dot f (t, p.2)) = f p - f (a, p.2) :=
  intervalIntegral_eq_sub (F := fun t => f (t, p.2)) (hf.ni.comp (by fun_prop) fun _ ht => hp _ ht)
    fun _ ht => (hf.regAt (ho.mem_nhds (hp _ ht))).hasDerivAt_dot.hasDerivWithinAt

lemma eq_of_dot_eq (ho : IsOpen S) (hf : RegularOn f S) (hg : RegularOn g S)
    (hp : ∀ t ∈ uIcc a p.1, (t, p.2) ∈ S) (ha : f (a, p.2) = g (a, p.2))
    (hd : ∀ t ∈ uIcc a p.1, dot f (t, p.2) = dot g (t, p.2)) :
    f p = g p := by
  have he : f p - f (a, p.2) = g p - g (a, p.2) := by
    rw [← timeFTC ho hf hp, ← timeFTC ho hg hp]
    exact intervalIntegral_congr fun _ ht => hd _ ht
  exact sub_left_injective (ha ▸ he)

omit [NormedSpace 𝓡 X] in
lemma hasDerivAt_primitive (ho : IsOpen S) (h : TimeStar S a)
    (hf : NearlyInternalOn f S) (hp : p ∈ S) :
    HasDerivAt (fun s => intervalIntegral a s (fun t => f (t, p.2))) (f p) p.1 := by
  have hi : IsOpen {t | (t, p.2) ∈ S} := ho.preimage (f := fun t => (t, p.2)) (by fun_prop)
  exact (hasDerivWithinAt_intervalIntegral (f := fun t => f (t, p.2)) (b := p.1) (a := a) (h.ord hp)
    (hf.comp (by fun_prop) fun _ ht => ht) (h.base hp) hp).hasDerivAt (hi.mem_nhds hp)

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

lemma _root_.OAI.Analysis.AsymptoticField.RegularOn.timePrimitive
    (hf : RegularOn f S) (ho : IsOpen S) (h : TimeStar S a) :
    RegularOn (fun p => intervalIntegral a p.1 (fun t => f (t, p.2))) S :=
  RegularOn.ci (hf.comp (by fun_prop) fun _ hx => h hx.1 _ hx.2)
    (.const _) (by fun_prop) (.of_isOpen ho) ho.uniqueDiffOn

lemma dot_primitive (ho : IsOpen S) (h : TimeStar S a) (hf : RegularOn f S) (hp : p ∈ S) :
    dot (fun q => intervalIntegral a q.1 (fun t => f (t, q.2))) p = f p :=
  ((hf.timePrimitive ho h).regAt (ho.mem_nhds hp)).hasDerivAt_dot.unique
    (hasDerivAt_primitive ho h hf.ni hp)

end AsymptoticField.MovingDomain

end

end OAI.Analysis
