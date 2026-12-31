module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Geometry
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.Param

/-!
# Spatial jet and rate calculus

`Skin S P f a` bundles a jet on `S` with regularity over that set.
`Joint` is joint NI in parameters. We collect some common combinations,
especially with time integrals. The jet directions can be **bigger
than thick directions for S**, without changing anything about
preservation of those bounds under integration and limiting.

Maps of time-Lipschitz spatial jets (`Rate`), including their Jacobians.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix Topology

variable [Scale]

section Joint
omit [Scale]
variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
variable {I : Set T} {S : Set X} {f : T → X → Y}

/-- Joint NI, with convenient composition API. -/
def Joint (I : Set T) (S : Set X) (f : T → X → Y) :=
  NearlyInternalOn (Function.uncurry f) (I ×ˢ S)

lemma Joint.ni (h : Joint I S f) : NearlyInternalOn (Function.uncurry f) (I ×ˢ S) := h

lemma Joint.app (h : Joint I S f) {U : Set Z} {t : Z → T} {x : Z → X}
    (ht : NearlyInternalOn t U) (hx : NearlyInternalOn x U) (hm : ∀ z ∈ U, t z ∈ I ∧ x z ∈ S) :
    NearlyInternalOn (fun z => f (t z) (x z)) U :=
  h.ni.comp (f := fun z => (t z, x z)) (ht.prod hx) hm

lemma Joint.swap (h : Joint I S f) : Joint S I (fun x t => f t x) :=
  h.ni.swapPair

lemma Joint.curve (h : Joint I S f) {x : X} (hx : x ∈ S) :
    NearlyInternalOn (fun t => f t x) I :=
  h.ni.holdRight hx

lemma Joint.mono (h : Joint I S f) {I' S'} (hi : I' ⊆ I) (hs : S' ⊆ S) :
    Joint I' S' f :=
  h.ni.mono (prod_mono hi hs)

lemma Joint.after {U : Set Z} {g : T → Z → X} (h : Joint I S f) (hg : Joint I U g)
    (hm : ∀ t ∈ I, MapsTo (g t) U S) :
    Joint I U (fun t x => f t (g t x)) :=
  h.app NearlyInternalOn.id.fst hg.ni (fun p w => ⟨w.1, hm p.1 w.1 w.2⟩)

lemma Joint.congr {g : T → X → Y} (h : Joint I S f) (he : ∀ t ∈ I, EqOn (g t) (f t) S) :
    Joint I S g :=
  h.ni.congr fun p w => he p.1 w.1 w.2

end Joint

section SkinCalculus

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- A field with a uniform jet bound. -/
structure Skin (S P : Set X) (f : X → Y) (a : ℝ) : Prop where
  reg : RegularOn f S
  jet : ∀ x ∈ S, JetBound P f x a

variable {S P : Set X} {f g : X → Y} {a b : ℝ}

namespace Skin

lemma norm (h : Skin S P f a) {x} (hx : x ∈ S) : ‖f x‖ ≤ a :=
  (h.jet _ hx).norm

lemma mono (h : Skin S P f a) (hle : a ≤ b) : Skin S P f b :=
  ⟨h.reg, fun x hx => (h.jet x hx).mono hle⟩

lemma dirs (h : Skin S P f a) {Q} (hq : Q ⊆ P) : Skin S Q f a :=
  ⟨h.reg, fun x hx => (h.jet x hx).mono_set hq⟩

lemma restrict (h : Skin S P f a) {T} (ht : T ⊆ S) : Skin T P f a :=
  ⟨h.reg.mono ht, fun x hx => h.jet x (ht hx)⟩

lemma congr (h : Skin S P f a) (hs : IsOpen S) (he : EqOn g f S) : Skin S P g a :=
  ⟨h.reg.congr he, fun _ hx =>
    (h.jet _ hx).congr (Filter.mem_of_superset (hs.mem_nhds hx) he)⟩

lemma const (y : Y) : Skin S P (fun _ => y) ‖y‖ :=
  ⟨.const _, fun _ _ => .const _⟩

lemma zero : Skin S P (fun _ => (0 : Y)) 0 := (const 0).mono (norm_zero.le)

variable [ModelVectorSpace Y Y₀]

lemma add (hf : Skin S P f a) (hg : Skin S P g b) :
    Skin S P (fun x => f x + g x) (max a b) :=
  ⟨hf.reg.add hg.reg, fun x hx => (hf.jet x hx).add (hg.jet x hx)⟩

lemma sub (hf : Skin S P f a) (hg : Skin S P g b) :
    Skin S P (fun x => f x - g x) (max a b) :=
  ⟨hf.reg.sub hg.reg, fun x hx => (hf.jet x hx).sub (hg.jet x hx)⟩

lemma smul {r : X → 𝓡} (hr : Skin S P r a) (hf : Skin S P f b) :
    Skin S P (fun x => r x • f x) (a * b) :=
  ⟨hr.reg.smul hf.reg, fun x hx => (hr.jet x hx).smul (hf.jet x hx)⟩

lemma mulVec {m : X → AsymptoticMatrix3} {f : X → AsymptoticVector3}
    (hm : Skin S P m a) (hf : Skin S P f b) :
    Skin S P (fun x => m x *ᵥ f x) (a * b) :=
  ⟨hm.reg.mulVec hf.reg, fun x hx => (hm.jet x hx).mulVec (hf.jet x hx)⟩

lemma matMul {m n : X → AsymptoticMatrix3} (hm : Skin S P m a) (hn : Skin S P n b) :
    Skin S P (fun x => m x * n x) (a * b) :=
  ⟨hm.reg.matMul hn.reg, fun x hx => (hm.jet x hx).matMul (hn.jet x hx)⟩

lemma adj {m : X → AsymptoticMatrix3} (hm : Skin S P m a) :
    Skin S P (fun x => (m x).adjugate) (a ^ 2) :=
  ⟨hm.reg.adjugate, fun x hx => (hm.jet x hx).adjugate⟩

lemma comp [ModelVectorSpace Z Z₀] {T Q} {k : Y → Z} (hk : Skin T Q k a)
    (hf : RegularOn f S) (hj : ∀ x ∈ S, PositiveOrderJetBound P f x Q) (hm : MapsTo f S T) :
    Skin S P (fun x => k (f x)) a :=
  ⟨hk.reg.comp hf hm, fun x hx => (hk.jet _ (hm hx)).comp (hj x hx)⟩

lemma linear [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] {T Q} {k : Y → Z}
    (hk : Skin T Q k a) (L : X →L[𝓡] Y) (hj : MapsTo L P Q) (hm : MapsTo L S T) :
    Skin S P (fun x => k (L x)) a :=
  ⟨hk.reg.comp (RegularOn.id.clm L) hm, fun _ hx => (hk.jet _ (hm hx)).comp_linear L hj⟩

lemma jac {S P} {f : AsymptoticVector3 → AsymptoticVector3} (hf : Skin S P f a) (hs : IsOpen S)
    (hr : 0 < b) (hp : {v | ‖v‖ ≤ b} ⊆ P) : Skin S P (jacobianWithin univ f) (a / b) :=
  ⟨hf.reg.jacobianWithin_univ hs,
    fun _ hx => (hf.jet _ hx).cjac hr (fun _ h => hp (mem_closedBall_zero_iff.mp h))⟩

end Skin

section Thick
omit X₀ [Model X X₀]

/-- Thick in possibly narrower directions (still a neighborhood). -/
def Fits (S P : Set X) : Prop :=
  ∃ Q ∈ 𝓝 (0 : X), Q ⊆ P ∧ JetThick S Q

lemma fits (hp : P ∈ 𝓝 0) (ht : JetThick S P) : Fits S P :=
  ⟨P, hp, Subset.rfl, ht⟩

lemma Fits.mono (hp : Fits S P) {P'} (h : P ⊆ P') : Fits S P' := by
  obtain ⟨Q, hq, hp, ht⟩ := hp
  exact ⟨Q, hq, hp.trans h, ht⟩

lemma Fits.open (hp : Fits S P) : IsOpen S := by
  obtain ⟨Q, hq, _, ht⟩ := hp
  exact ht.isOpen hq

end Thick

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]

omit [FiniteDimensional 𝓡 X] in
lemma Skin.interp (hf : Skin S P f a) (hs : IsOpen S) (ht : JetStep S P)
    (hb : ∀ x ∈ S, ‖f x‖ ≤ b) : Skin S P f b :=
  ⟨hf.reg, hf.reg.interp hs Subset.rfl ht hf.jet hb⟩

open Filter

/-- Jet stability with possibly narrow thickness. -/
lemma skin_limit {g : ℕ → X → Y} (hp : Fits S P)
    (h : ∀ n, Skin S P (g n) a) (ht : TendstoUniformlyOn g f atTop S) :
    Skin S P f a := by
  have hs := hp.open
  obtain ⟨Q, hq, hp, hth⟩ := hp
  obtain ⟨hr, hj, hc⟩ := regularOn_limit_cjet hs hq hth.step
    (fun n => (h n).reg) (fun n => ((h n).dirs hp).jet) ht
  exact ⟨hr, fun x hx => ⟨(hj _ hx).reg, fun vs hv =>
    le_of_tendsto ((hc vs).tendsto_at hx).norm
      (.of_forall fun n => ((h n).jet _ hx).bound vs hv)⟩⟩

omit [FiniteDimensional 𝓡 X] in
lemma Joint.all_cds {T : Type} {T₀ : ℕ → Type} [Model T T₀]
    {I : Set T} {g : T → X → Y} (h : Joint I S g)
    (hp : Fits S P) (hg : ∀ t ∈ I, Skin S P (g t) a) (vs : List X) :
    Joint I S (fun t => cds univ vs (g t)) := by
  have hs := hp.open
  obtain ⟨Q, hq, hp, hth⟩ := hp
  exact Joint.swap (f := fun x t => cds univ vs (g t) x)
    (h.swap.ni.cds_cjet (fun t ht => (hg t ht).reg) hs hq hth
      (fun t ht => ((hg t ht).dirs hp).jet) vs)

omit [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X] in
lemma Joint.jac {T : Type} {T₀ : ℕ → Type} [Model T T₀] {S P}
    {I : Set T} {g : T → AsymptoticVector3 → AsymptoticVector3} (h : Joint I S g)
    (hp : Fits S P) (hg : ∀ t ∈ I, Skin S P (g t) a) :
    Joint I S (fun t => jacobianWithin univ (g t)) :=
  NearlyInternalOn.of_entry (fun i j => (h.all_cds hp hg [asymptoticUnitVec j]).ni.apply i)

/-- Integral rule with possibly narrow thickness. -/
lemma Joint.integrate {l r : 𝓡} {g : 𝓡 → X → Y}
    (h : Joint (uIcc l r) S g)
    (hp : Fits S P) (hg : ∀ t ∈ uIcc l r, Skin S P (g t) a) :
    Skin S P (fun x => intervalIntegral l r (fun t => g t x)) (‖r - l‖ * a) ∧
      ∀ x ∈ S, ∀ vs, cds univ vs (fun y => intervalIntegral l r (fun t => g t y)) x =
        intervalIntegral l r (fun t => cds univ vs (g t) x) := by
  have hn := h.all_cds hp hg
  obtain ⟨Q, hq, hp, hth⟩ := hp
  obtain ⟨hr, hj, hc⟩ := regularOn_intervalIntegral_cjet (f := fun x t => g t x) h.swap.ni
    (fun t ht => (hg t ht).reg) hq hth (fun t ht => ((hg t ht).dirs hp).jet)
  refine ⟨⟨hr, fun x hx => ⟨(hj _ hx).reg, fun vs hv => ?_⟩⟩, hc⟩
  rw [hc x hx]
  exact norm_intervalIntegral_le ((hn vs).curve hx) fun t ht => ((hg t ht).jet x hx).bound vs hv

lemma Joint.skin_intervalIntegral {I : Set 𝓡} {g : 𝓡 → X → Y} {l r : 𝓡}
    (h : Joint I S g) (hp : Fits S P) (hI : uIcc l r ⊆ I)
    (hg : ∀ t ∈ uIcc l r, Skin S P (g t) a) :
    Skin S P (fun x => intervalIntegral l r (fun t => g t x)) (‖r - l‖ * a) :=
  ((h.mono hI Subset.rfl).integrate hp hg).1

section Matrix

variable {l r : 𝓡} {A : 𝓡 → AsymptoticMatrix3}

lemma col_intervalIntegral (h : NearlyInternalOn A (uIcc l r)) (j : Fin 3) :
    (intervalIntegral l r A).col j = intervalIntegral l r (fun t => (A t).col j) :=
  let L : AsymptoticMatrix3 →ₗ[𝓡] AsymptoticVector3 :=
    ⟨⟨fun B => B.col j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  (intervalIntegral_lm h L).symm

lemma trace_intervalIntegral (h : NearlyInternalOn A (uIcc l r)) :
    (intervalIntegral l r A).trace = intervalIntegral l r (fun t => (A t).trace) :=
  (intervalIntegral_lm h (Matrix.traceLinearMap _ 𝓡 𝓡)).symm

lemma transpose_intervalIntegral (h : NearlyInternalOn A (uIcc l r)) :
    (intervalIntegral l r A)ᵀ = intervalIntegral l r (fun t => (A t)ᵀ) :=
  (intervalIntegral_lm h (Matrix.transposeLinearEquiv _ _ 𝓡 𝓡).toLinearMap).symm

lemma Joint.jac_intervalIntegral {S P} {g : Field}
    (h : Joint (uIcc l r) S g)
    (hp : Fits S P) (hg : ∀ t ∈ uIcc l r, Skin S P (g t) a)
    {x} (hx : x ∈ S) :
    jacobianWithin univ (fun y => intervalIntegral l r (fun t => g t y)) x =
      intervalIntegral l r (fun t => jacobianWithin univ (g t) x) := by
  ext i j
  have n := (h.jac hp hg).curve hx
  change _ = (intervalIntegral l r (fun t => jacobianWithin univ (g t) x)).col j i
  rw [col_intervalIntegral n]
  exact congrFun ((h.integrate hp hg).2 x hx [asymptoticUnitVec j]) i

def mv (A : AsymptoticMatrix3) :
    AsymptoticVector3 →L[𝓡] AsymptoticVector3 := A.mulVecLin.toContinuousLinearMap

end Matrix

end SkinCalculus

/-! ## Rooms and zone -/

variable [p : Params]

lemma thick_room : JetThick room room := .box _
lemma thick_inner : JetThick inner inner := .box _
lemma fits_room : Fits room room := fits room_nhds thick_room

/-- Inner on absolute positions in CO axes. -/
def zone : Set AsymptoticVector3 := out ⁻¹' inner

lemma isOpen_zone : IsOpen zone :=
  isOpen_inner.preimage (continuousOn_univ.mp regular_out.continuousOn)

-- Use mem_preimage rather than defeq here (kernel replay cost).
lemma loc_zone {x} (hx : x ∈ inner) : loc x ∈ zone :=
  mem_preimage.mpr (by rwa [out_loc])

lemma zone_iff {x} : x ∈ zone ↔ x - center ∈ inner := by
  change ‖axesᵀ *ᵥ _‖ ≤ _ ↔ _
  rw [norm_axesT_mulVec]; rfl

variable {a : ℝ} in
lemma Skin.wind [FarApart] {g : Field} {t} (h : Skin room room (g t) a) :
    Skin zone inner (SensingAperture.wind g t) a := by
  have j (x) : PositiveOrderJetBound inner out x room := by
    have i : PositiveOrderJetBound inner id x inner := .id_box x (by trop [])
    refine (i.sub_const center).clm (mv axesᵀ) ?_
    intro y hy
    apply inner_room
    exact (norm_axesT_mulVec y).trans_le hy
  have s := h.comp (S := zone) regular_out.onSet (fun x _ => j x) fun _ hx => inner_room hx
  exact ((Skin.const axes).mulVec s).mono (by rw [norm_axes, one_mul])

lemma Joint.wind [FarApart] {I} {g : Field} (h : Joint I room g) :
    Joint I zone (SensingAperture.wind g) :=
  (NearlyInternalOn.const axes).mulVec (h.app NearlyInternalOn.id.fst
    (regular_out.ni.after NearlyInternalOn.id.snd) fun _ p => ⟨p.1, inner_room p.2⟩)

section Disks

abbrev disk (r : ℝ) := {x : AsymptoticVector3 | ‖x‖ ≤ r}

/-- Stable under shifts of the indicated size. -/
structure Roomy (S : Set AsymptoticVector3) (r : ℝ) : Prop where
  pos : 0 < r
  add : ∀ {x v}, x ∈ S → ‖v‖ ≤ r → x + v ∈ S

section
omit p

variable {S : Set AsymptoticVector3} {r : ℝ} {x y : AsymptoticVector3}

lemma Roomy.thick (h : Roomy S r) : JetThick S (disk r) := by
  intro x hx v hv t ht
  apply h.add hx
  trop [ht, show ‖v‖ ≤ r from hv]

lemma Roomy.fits (h : Roomy S r) : Fits S (disk r) :=
  SensingAperture.fits (um_box_mem_nhds h.pos) h.thick

lemma Roomy.open (h : Roomy S r) : IsOpen S := h.fits.open

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {f : AsymptoticVector3 → Y} {a b : ℝ}

lemma Skin.charge (h : Skin S (disk r) f a) (hs : Roomy S r)
    (hb : ∀ x ∈ S, ‖f x‖ ≤ b) :
    Skin S (disk r) f b :=
  h.interp hs.open hs.thick.step hb

lemma Skin.lip (h : Skin S (disk r) f a) (hs : Roomy S r)
    (hy : y ∈ S) (hx : x ∈ S) :
    ‖f y - f x‖ ≤ a / r * ‖y - x‖ := by
  rcases le_total r ‖y - x‖ with hb | hb
  · have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    trop [hb, hs.pos, h.norm hx, h.norm hy]
  · rw [mul_comm]
    refine h.reg.lip_of_cjet hs.open ?_ hs.pos
      (h.dirs (fun _ hz => mem_closedBall_zero_iff.mp hz)).jet
    intro t ht
    apply hs.add hx
    trop [hb, col_unit_le ht]

end

lemma domain_roomy [FarApart] : Roomy a.domain (Q (-2)) where
  pos := Real.exp_pos _
  add hx hv := domain_add hx (raysWide_domain hv)

lemma patch_roomy (z) : Roomy (patch z) (Q (-10)) where
  pos := Real.exp_pos _
  add hx hv := patch_shift hx (by rw [add_sub_cancel_left]; exact hv)

lemma zone_roomy : Roomy zone (wi 0.009) where
  pos := Real.exp_pos _
  add := by
    simp only [zone_iff, inner, mem_ofPred]
    intro x v hx hv
    rw [add_sub_right_comm]
    exact um_add hx hv

end Disks

/-! ## Rates and Jacobians -/

section Rate

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {S P : Set AsymptoticVector3} {f : 𝓡 → AsymptoticVector3 → Y} {a b r : ℝ} {t u : 𝓡}

lemma Rate.skin (h : Rate S P f a) (ht : t ∈ times) :
    Skin S P (f t) a := ⟨h.reg t ht, h.jet t ht⟩

lemma Rate.mono (h : Rate S P f a) (hab : a ≤ b) : Rate S P f b where
  reg := h.reg
  jet _ ht := ((h.skin ht).mono hab).jet
  lip t ht u hu x hx :=
    (h.lip t ht u hu x hx).mono (mul_le_mul_of_nonneg_right hab (norm_nonneg _))

variable [ModelVectorSpace Y Y₀]

lemma Rate.sub (h : Rate S P f a) (ht : t ∈ times) (hu : u ∈ times) :
    Skin S P (f u - f t) (a * ‖u - t‖) :=
  ⟨(h.reg u hu).sub (h.reg t ht), h.lip t ht u hu⟩

/-- Construct a rate: only value-level time estimate needed, by interpolation. -/
lemma rate (hs : Roomy S r) (h : ∀ t ∈ times, Skin S (disk r) (f t) a)
    (hl : ∀ t ∈ times, ∀ u ∈ times, ∀ x ∈ S, ‖f u x - f t x‖ ≤ a * ‖u - t‖) :
    Rate S (disk r) f a where
  reg t ht := (h t ht).reg
  jet t ht := (h t ht).jet
  lip t ht u hu := (((h u hu).sub (h t ht)).charge hs (hl t ht u hu)).jet

lemma rate_dt (hs : Roomy S r) (h : ∀ t ∈ times, Skin S (disk r) (f t) a)
    (hn : Joint times S f) (v : 𝓡 → AsymptoticVector3 → Y)
    (hd : ∀ t ∈ times, ∀ x ∈ S, HasDerivWithinAt (fun s => f s x) (v t x) times t)
    (hb : ∀ t ∈ times, ∀ x ∈ S, ‖v t x‖ ≤ a) :
    Rate S (disk r) f a := by
  apply rate hs h
  intro t ht u hu x hx
  have inc := times_sub ht hu
  rw [mul_comm]
  exact ((hn.curve hx).mono inc).norm_sub_le'
    (fun s hs => (hd s (inc hs) x hx).mono inc) (fun s hs => hb s (inc hs) x hx)

end Rate

def jac (F : Field) (t : 𝓡) := jacobianWithin univ (F t)

lemma Rate.jac {S r} {F : Field} {a : ℝ} (h : Rate S (disk r) F a) (hs : Roomy S r) :
    Rate S (disk r) (jac F) (a / r) := by
  apply rate hs (fun t ht => (h.skin ht).jac hs.open hs.pos Subset.rfl)
  intro t ht u hu x hx
  have c := ((h.sub ht hu).jac hs.open hs.pos Subset.rfl).norm hx
  rw [jacobianWithin_sub (h.jet u hu x hx).reg.diff
    (h.jet t ht x hx).reg.diff, mul_div_right_comm] at c
  exact c

namespace Lease.Valid

variable [FarApart] {l : Lease} (h : l.Valid) {t u : 𝓡} {x : AsymptoticVector3}
include h

lemma jac_ni :
    NearlyInternalOn (fun p => l.jac p.2 p.1) (times ×ˢ a.domain) :=
  Joint.jac h.ni_X domain_roomy.fits (fun _ ht => h.rate_X.skin ht)

lemma jac_rate :
    Rate a.domain raysWide (SensingAperture.jac l.X) (Q 4) :=
  (h.rate_X.jac domain_roomy).mono (by trop [])

lemma jac_bound (ht : t ∈ times) (hx : x ∈ a.domain) :
    ‖l.jac x t‖ ≤ Q 4 :=
  (h.jac_rate.skin ht).norm hx

lemma jac_lip (ht : t ∈ times) (hu : u ∈ times) (hx : x ∈ a.domain) :
    ‖l.jac x u - l.jac x t‖ ≤ Q 4 * ‖u - t‖ :=
  (h.jac_rate.sub ht hu).norm hx

end Lease.Valid

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
