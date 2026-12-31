module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField
public import OAI.Analysis.AsymptoticField.DirectionalJets
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Pulling back fields

Admissible maps of tiles are regular maps respecting domains and mapping
positive-order cap jets into the cap. They may be composed when the target
cap is stable under addition, as is usually the case.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology
open scoped FastNormed FastCol FastPack

variable [Scale]

private theorem dirDerivWithin_eq {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : X → Y} {x} {L : X →L[𝓡] Y} (h : HasFDerivAt f L x) (v) :
    dirDerivWithin univ v f x = L v := by rw [dirDerivWithin_univ, h.fderiv]

/-! ### Field rules on a single tile -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a b : Tile X}

lemma Tile.zero_mem_cap (a : Tile X) : (0 : X) ∈ a.cap := mem_of_mem_nhds a.cap_mem

/-- Bounded coordinate on a tile. -/
lemma Tile.fits_linear {l : X →L[𝓡] 𝓡} (hl : ∃ R, ∀ x ∈ b.dom, ‖l x‖ ≤ R) :
    b.Fits (fun x => (l x : 𝓒)) := by
  let := b.model
  let := b.finite
  obtain ⟨R, hR⟩ := hl
  refine ⟨(RegularOn.id.clm l).ofReal, R, fun x hx => ?_⟩
  have hm : MapsTo l b.cap {u | ‖u‖ ≤ R} := by
    intro v hv
    have hxv := b.step hx hv (t := 1) (by simp)
    rw [one_smul] at hxv
    simpa using um_sub (hR _ hxv) (hR _ hx)
  exact (((PositiveOrderJetBound.id b.zero_mem_cap (subset_refl _)).clm l hm).cjet (hR _ hx)).ofReal

namespace TrigonometricField

open Classical in
/-- Totalized constructor, default zero when inadmissible. -/
def build (a : Tile X) (f : X → 𝓒) : TrigonometricField a :=
  if h : a.Fits f then of f h else 0

theorem build_apply {f : X → 𝓒} (hf : a.Fits f) {x : X} (hx : x ∈ a.dom) :
    build a f x = f x := by
  rw [build, dite_eq_left hf]
  exact of_apply _ _ hx

section Germ
variable {f : TrigonometricField a} {x : X}

theorem pd_germ {g : X → 𝓒} (ha : x ∈ a.dom) (h : f =ᶠ[𝓝 x] g) (v : X) :
    pd v f x = dirDerivWithin univ v g x :=
  (pd_apply _ _ ha).trans (dirDerivWithin_congr_near h v)

theorem pd_congr {g : TrigonometricField b} (ha : x ∈ a.dom) (hb : x ∈ b.dom)
    (h : (f : X → 𝓒) =ᶠ[𝓝 x] g) (v : X) :
    pd v f x = pd v g x :=
  (pd_germ ha h v).trans (pd_apply _ _ hb).symm

theorem pd_germ_zero (ha : x ∈ a.dom) (h : (f : X → 𝓒) =ᶠ[𝓝 x] 0) (v : X) :
    pd v f x = 0 :=
  (pd_germ ha h v).trans (dirDerivWithin_const ..)

/-- Vanishing where indicated within tile. -/
def ZeroOn (s : Set X) (f : TrigonometricField a) : Prop :=
  ∀ x ∈ a.dom, x ∈ s → f x = 0

theorem isClosed_zeroOn (s : Set X) : IsClosed {f : TrigonometricField b | ZeroOn s f} := by
  simp only [ZeroOn, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) continuous_const

namespace ZeroOn
variable {s : Set X} {g : TrigonometricField a}

lemma add (hf : ZeroOn s f) (hg : ZeroOn s g) : ZeroOn s (f + g) :=
  fun x hx hs => by rw [add_apply, hf _ hx hs, hg _ hx hs, add_zero]

lemma sub (hf : ZeroOn s f) (hg : ZeroOn s g) : ZeroOn s (f - g) :=
  fun x hx hs => by rw [sub_apply, hf _ hx hs, hg _ hx hs, sub_zero]

lemma mul_left (hf : ZeroOn s f) (g : TrigonometricField a) : ZeroOn s (g * f) :=
  fun x hx hs => by rw [mul_apply, hf _ hx hs, mul_zero]

lemma mul_right (hf : ZeroOn s f) (g : TrigonometricField a) : ZeroOn s (f * g) :=
  fun x hx hs => by rw [mul_apply, hf _ hx hs, zero_mul]

lemma pd (hf : ZeroOn s f) (hs : IsOpen s) (v : X) : ZeroOn s (pd v f) := by
  intro x hx h
  apply pd_germ_zero hx
  filter_upwards [a.isOpen.eventually_mem hx, hs.eventually_mem h]
  exact hf

end ZeroOn
end Germ

lemma pd_linear (f : TrigonometricField b) (l : X →L[𝓡] 𝓡) (h : ∀ x ∈ b.dom, f x = l x) (v : X) :
    pd v f = TrigonometricField.const (l v) := by
  let L := (Algebra.linearMap 𝓡 𝓒).toContinuousLinearMap.comp l
  ext x hx
  have he : f =ᶠ[𝓝 x] L := Eventually.mono (b.isOpen.mem_nhds hx) h
  rw [pd_germ hx he, dirDerivWithin_univ, L.fderiv]
  rfl

theorem ofReal_cre_apply {f : TrigonometricField a}
    (h : star f = f) (x : X) : (cre (f x) : 𝓒) = f x :=
  ofReal_cre (by rw [← star_apply, h])

/-- Chain rule for reading a tile field along a path. -/
theorem along (f : TrigonometricField a) {t : 𝓡} {g : 𝓡 → X} {v}
    (hg : HasDerivAt g v t) (hm : g t ∈ a.dom) :
    HasDerivAt (fun s => f (g s)) (pd v f (g t)) t := by
  rw [pd_apply _ _ hm]
  exact hasDerivAt_dirDerivWithin_comp (f.diff hm) hg

theorem pd_along (f : TrigonometricField a) {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {g : Y → X} {L : Y →L[𝓡] X} {y} (hg : HasFDerivAt g L y) (hm : g y ∈ a.dom) (v) :
    dirDerivWithin Set.univ v (fun z => f (g z)) y = pd (L v) f (g y) := by
  rw [pd_apply _ _ hm, dirDerivWithin_univ f]
  exact dirDerivWithin_eq ((f.diff hm).hasFDerivAt.comp y hg) v

end TrigonometricField
end

/-! ### Maps between tiles -/

variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

variable {a : Tile X} {b : Tile Y} {c : Tile Z}

namespace Tile

/-- Regular, maps domain to domain, positive jets map cap to cap. -/
structure Maps (a : Tile X) (b : Tile Y) (φ : X → Y) : Prop where
  mapsTo : MapsTo φ a.dom b.dom
  reg : RegularOn φ a.dom
  cds_mem : ∀ x ∈ a.dom, ∀ vs : List X, vs ≠ [] → (∀ v ∈ vs, v ∈ a.cap) →
    cds univ vs φ x ∈ b.cap

namespace Maps

variable {φ : X → Y}

theorem of_cjetMap (hm : MapsTo φ a.dom b.dom) (hr : RegularOn φ a.dom)
    (h : ∀ x ∈ a.dom, PositiveOrderJetBound a.cap φ x b.cap) : Maps a b φ :=
  ⟨hm, hr, fun x hx vs hn hv => (h x hx).maps vs hv hn⟩

theorem cjetMap (h : Maps a b φ) {x} (hx : x ∈ a.dom) : PositiveOrderJetBound a.cap φ x b.cap :=
  ⟨h.reg.regAt (a.isOpen.mem_nhds hx), fun vs hv hn => h.cds_mem _ hx vs hn hv⟩

theorem comp {ψ : Y → Z} (h : Maps b c ψ) (h' : Maps a b φ)
    (hadd : ∀ u ∈ c.cap, ∀ v ∈ c.cap, u + v ∈ c.cap) :
    Maps a c (fun x => ψ (φ x)) := by
  let := b.model
  let := c.model
  exact of_cjetMap (h.mapsTo.comp h'.mapsTo) (h.reg.comp h'.reg h'.mapsTo)
    (fun _ hx => (h.cjetMap (h'.mapsTo hx)).comp (h'.cjetMap hx) hadd)

theorem prodMk {ψ : X → Z} (h : Maps a b φ) (h' : Maps a c ψ) :
    Maps a (b.prod c) (fun x => (φ x, ψ x)) :=
  of_cjetMap (fun _ hx => ⟨h.mapsTo hx, h'.mapsTo hx⟩) (h.reg.prod h'.reg)
    (fun _ hx => (h.cjetMap hx).prod (h'.cjetMap hx))

theorem affine (L : X →L[𝓡] Y) (p : Y)
    (hm : MapsTo (fun x => L x + p) a.dom b.dom) (hc : MapsTo L a.cap b.cap) :
    Maps a b (fun x => L x + p) := by
  let := a.model
  let := a.finite
  let := b.model
  let := b.finite
  exact of_cjetMap hm ((RegularOn.id.clm L).add (.const p))
    (fun _ _ => .affine L p b.zero_mem_cap hc)

theorem linear (L : X →L[𝓡] Y) (hm : MapsTo L a.dom b.dom) (hc : MapsTo L a.cap b.cap) :
    Maps a b (fun x => L x) := by
  simpa using affine L 0 (by simpa using hm) hc

theorem id : Maps a a (fun x => x) :=
  linear (.id 𝓡 X) (fun _ h => h) (fun _ h => h)

theorem mono {a' : Tile X} (hd : a.dom ⊆ a'.dom) (hc : a.cap ⊆ a'.cap) :
    Maps a a' (fun x => x) :=
  linear (.id 𝓡 X) hd hc

theorem const {y : Y} (hy : y ∈ b.dom) : Maps a b (fun _ => y) := by
  simpa using affine (a := a) (b := b) 0 y
    (fun _ _ => by simpa using hy) (fun _ _ => b.zero_mem_cap)

theorem fst : Maps (a.prod b) a (fun x => x.1) :=
  linear (.fst 𝓡 X Y) (fun _ h => h.1) (fun _ h => h.1)

theorem snd : Maps (a.prod b) b (fun x => x.2) :=
  linear (.snd 𝓡 X Y) (fun _ h => h.2) (fun _ h => h.2)

theorem comp_fst (h : Maps a b φ) : Maps (a.prod c) b (fun x => φ x.1) :=
  of_cjetMap (h.mapsTo.comp fst.mapsTo) (h.reg.comp fst.reg fst.mapsTo)
    (fun _ hx => (h.cjetMap hx.1).comp_fst (fun _ hv => hv.1))

theorem comp_snd (h : Maps a b φ) : Maps (c.prod a) b (fun x => φ x.2) :=
  of_cjetMap (h.mapsTo.comp snd.mapsTo) (h.reg.comp snd.reg snd.mapsTo)
    (fun _ hx => (h.cjetMap hx.2).comp_snd (fun _ hv => hv.2))

end Maps

theorem Fits.comp {φ : X → Y} {f : Y → 𝓒} (hf : b.Fits f) (h : Maps a b φ) :
    a.Fits (fun x => f (φ x)) := by
  let := b.model
  obtain ⟨hr, A, hA⟩ := hf
  exact ⟨hr.comp h.reg h.mapsTo, A, fun _ hx => (hA _ (h.mapsTo hx)).comp (h.cjetMap hx)⟩

end Tile

namespace TrigonometricField

variable {φ : X → Y} (h : a.Maps b φ)

def pullₗ (h : a.Maps b φ) : TrigonometricField b →ₗ[𝓒] TrigonometricField a where
  toFun f := of _ (f.fits.comp h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_pullₗ (f : TrigonometricField b) : ‖pullₗ h f‖ ≤ ‖f‖ :=
  norm_le (fun x _ => f.norm_apply_le (φ (a.clip x)))

/-- Pullback along a map of tiles (off-domain values by clipping to domain). -/
def pull (h : a.Maps b φ) : TrigonometricField b →L[𝓒] TrigonometricField a :=
  (pullₗ h).mkContinuous 1 (by simpa using norm_pullₗ h)

theorem pull_apply (f : TrigonometricField b) {x : X} (hx : x ∈ a.dom) :
    pull h f x = f (φ x) :=
  congrArg (fun x => f (φ x)) (a.clip_eq hx)

theorem norm_pull_le (f : TrigonometricField b) : ‖pull h f‖ ≤ ‖f‖ := norm_pullₗ h f

theorem pull_mul (f g : TrigonometricField b) : pull h (f * g) = pull h f * pull h g := rfl
theorem pull_star (f : TrigonometricField b) : pull h (star f) = star (pull h f) := rfl
@[simp] theorem pull_const (z : 𝓒) : pull h (const z) = const z := rfl
@[simp] theorem pull_one : pull h 1 = 1 := rfl

theorem pd_pull_apply (f : TrigonometricField b) (v : X) {x : X} (hx : x ∈ a.dom) :
    pd v (pull h f) x = pd (dirDerivWithin univ v φ x) f (φ x) := by
  have he : (pull h f : X → 𝓒) =ᶠ[𝓝 x] (⇑f) ∘ φ :=
    Eventually.mono (a.isOpen.mem_nhds hx) (fun _ hx => pull_apply h f hx)
  rw [pd_germ hx he]
  refine (f.pd_along (h.cjetMap hx).reg.diff.hasFDerivAt (h.mapsTo hx) v).trans ?_
  rw [dirDerivWithin_univ]

theorem pd_pull (f : TrigonometricField b) (v : X) (w : Y)
    (hw : ∀ x ∈ a.dom, dirDerivWithin univ v φ x = w) :
    pd v (pull h f) = pull h (pd w f) := by
  ext x hx
  rw [pd_pull_apply _ _ _ hx, hw _ hx, pull_apply _ _ hx]

def restrict {a' : Tile X} (hd : a.dom ⊆ a'.dom) (hc : a.cap ⊆ a'.cap) :
    TrigonometricField a' →L[𝓒] TrigonometricField a :=
  pull (.mono hd hc)

section

variable {a' : Tile X} (hd : a.dom ⊆ a'.dom) (hc : a.cap ⊆ a'.cap)

theorem restrict_apply (f : TrigonometricField a') {x : X} (hx : x ∈ a.dom) :
    restrict hd hc f x = f x :=
  pull_apply _ f hx

theorem norm_restrict_le (f : TrigonometricField a') : ‖restrict hd hc f‖ ≤ ‖f‖ := norm_pull_le _ _

theorem pd_restrict (f : TrigonometricField a') (v : X) :
    pd v (restrict hd hc f) = restrict hd hc (pd v f) :=
  pd_pull _ _ _ _ (fun _ _ => dirDerivWithin_id_univ v)

end

/-! ### Products and slices -/

abbrev fst : TrigonometricField a →L[𝓒] TrigonometricField (a.prod b) := pull .fst
abbrev snd : TrigonometricField b →L[𝓒] TrigonometricField (a.prod b) := pull .snd

abbrev slice (y : Y) : TrigonometricField (a.prod b) →L[𝓒] TrigonometricField a :=
  pull (.prodMk .id (.const (b.clip_mem y)))

abbrev lslice (x : X) : TrigonometricField (a.prod b) →L[𝓒] TrigonometricField b :=
  pull (.prodMk (.const (a.clip_mem x)) .id)

theorem fst_apply (f : TrigonometricField a) {x : X × Y} (hx : x ∈ (a.prod b).dom) :
    fst (b := b) f x = f x.1 :=
  pull_apply _ f hx

theorem snd_apply (f : TrigonometricField b) {x : X × Y} (hx : x ∈ (a.prod b).dom) :
    snd (a := a) f x = f x.2 :=
  pull_apply _ f hx

theorem slice_apply (f : TrigonometricField (a.prod b)) {y} (hy : y ∈ b.dom) {x} (hx : x ∈ a.dom) :
    slice y f x = f (x, y) := by
  rw [slice, pull_apply _ _ hx, b.clip_eq hy]

theorem lslice_apply (f : TrigonometricField (a.prod b)) {x} (hx : x ∈ a.dom) {y} (hy : y ∈ b.dom) :
    lslice x f y = f (x, y) := by
  rw [lslice, pull_apply _ _ hy, a.clip_eq hx]

theorem norm_slice_le (f : TrigonometricField (a.prod b)) (y) : ‖slice y f‖ ≤ ‖f‖ := norm_pull_le _ f
theorem norm_lslice_le (f : TrigonometricField (a.prod b))
    (x) : ‖lslice x f‖ ≤ ‖f‖ := norm_pull_le _ f

@[simp]
theorem slice_fst (f : TrigonometricField a) (y) : slice (b := b) y (fst f) = f := by
  ext x hx
  rw [slice, pull_apply _ _ hx, fst_apply _ (show (x, b.clip y) ∈ (a.prod b).dom from
    ⟨hx, b.clip_mem y⟩)]

@[simp]
theorem lslice_snd (f : TrigonometricField b) (x) : lslice (a := a) x (snd f) = f := by
  ext y hy
  rw [lslice, pull_apply _ _ hy, snd_apply _ (show (a.clip x, y) ∈ (a.prod b).dom from
    ⟨a.clip_mem x, hy⟩)]

@[simp]
theorem norm_fst (f : TrigonometricField a) : ‖fst (b := b) f‖ = ‖f‖ :=
  le_antisymm (norm_pull_le _ _) (by simpa using norm_slice_le (fst (b := b) f) 0)

@[simp]
theorem norm_snd (f : TrigonometricField b) : ‖snd (a := a) f‖ = ‖f‖ :=
  le_antisymm (norm_pull_le _ _) (by simpa using norm_lslice_le (snd (a := a) f) 0)

theorem pd_fst (f : TrigonometricField a) (v : X × Y) :
    pd v (fst (b := b) f) = fst (pd v.1 f) :=
  pd_pull _ _ _ _ fun _ _ => dirDerivWithin_eq hasFDerivAt_fst v

theorem pd_snd (f : TrigonometricField b) (v : X × Y) :
    pd v (snd (a := a) f) = snd (pd v.2 f) :=
  pd_pull _ _ _ _ fun _ _ => dirDerivWithin_eq hasFDerivAt_snd v

theorem pd_fst_eq_zero (f : TrigonometricField a) {v : X × Y} (hv : v.1 = 0) :
    pd v (fst (b := b) f) = 0 := by
  rw [pd_fst, hv, pd_zero_dir, ContinuousLinearMap.map_zero]

theorem pd_snd_eq_zero (f : TrigonometricField b) {v : X × Y} (hv : v.2 = 0) :
    pd v (snd (a := a) f) = 0 := by
  rw [pd_snd, hv, pd_zero_dir, ContinuousLinearMap.map_zero]

theorem pd_slice (f : TrigonometricField (a.prod b)) (v : X) (y) :
    pd v (slice y f) = slice y (pd (v, 0) f) :=
  pd_pull _ _ _ _ fun z _ => dirDerivWithin_eq (hasFDerivAt_prodMk_left z (b.clip y)) v

theorem pd_lslice (f : TrigonometricField (a.prod b)) (v : Y) (x) :
    pd v (lslice x f) = lslice x (pd (0, v) f) :=
  pd_pull _ _ _ _ fun z _ => dirDerivWithin_eq (hasFDerivAt_prodMk_right (a.clip x) z) v

/-! ### Higher derivatives -/

theorem pd_through (f : TrigonometricField a) (v) (vs) :
    pd v (pds vs f) = pds vs (pd v f) := by
  induction vs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [pds, ContinuousLinearMap.comp_apply]
    rw [pd_comm, ih]

variable {A : ℝ} {P : Set X} {Q : Set Y} {R : Set (X × Y)}

theorem jet_pd_of_dirDerivWithin {f : TrigonometricField a} {x v} (hx : x ∈ a.dom)
    (h : JetBound P (dirDerivWithin univ v f) x A) : JetBound P (pd v f) x A :=
  h.congr <| eventually_of_mem (a.isOpen.mem_nhds hx) fun _ hz => pd_apply v f hz

theorem jet_pd {f : TrigonometricField a} {x v} (hx : x ∈ a.dom)
    (h : JetBound P f x A) (hv : v ∈ P) : JetBound P (pd v f) x A :=
  jet_pd_of_dirDerivWithin hx (h.cd hv)

theorem jet_pull {f : TrigonometricField b} {φ : X → Y} {m : a.Maps b φ} {x}
    (hx : x ∈ a.dom) (j : PositiveOrderJetBound P φ x Q)
    (h : JetBound Q f (φ x) A) : JetBound P (pull m f) x A := by
  let := b.model
  exact (h.comp j).congr <|
    eventually_of_mem (a.isOpen.mem_nhds hx) fun _ hz => pull_apply m f hz

theorem jet_fst {f : TrigonometricField a} {x} (hx : x ∈ (a.prod b).dom)
    (h : JetBound P f x.1 A) (d : MapsTo Prod.fst R P) :
    JetBound R (fst (b := b) f) x A :=
  (h.comp_fst d).congr <|
    eventually_of_mem ((a.prod b).isOpen.mem_nhds hx) fun _ hz => fst_apply f hz

theorem jet_slice {f : TrigonometricField (a.prod b)} {x y} (hx : x ∈ a.dom) (hy : y ∈ b.dom)
    (h : JetBound R f (x, y) A) (d : MapsTo (fun v => (v, 0)) P R) :
    JetBound P (slice y f) x A :=
  (h.left d).congr <|
    eventually_of_mem (a.isOpen.mem_nhds hx) fun _ hz => slice_apply f hy hz

end TrigonometricField
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
