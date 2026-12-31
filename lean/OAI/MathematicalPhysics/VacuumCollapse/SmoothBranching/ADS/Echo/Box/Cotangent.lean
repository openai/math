module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Region
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.OnTile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Symm

/-!
# Covectors in patch coordinates

Differential identification and transition invariance, including
microlocal invariance within a band. Also compute in canonical coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Region
open ZoomCalc Rays Set

variable [Zoom] {p q : ℝ} {L : K → K} {x y : KESU}

/-! ## Derivatives by radial extension -/

def normalize (a : Cov) : KESU := (a.1, KSph.toSph a.2)

lemma na (x : KESU) : normalize (amb x) = x :=
  Prod.ext rfl (by simpa [normalize, amb] using to_scalar x.2 (show (0:K) < 1 from zero_lt_one))

lemma maps_disc (x) (p : ℝ) :
    MapsTo normalize (disc p (amb x)) (kBall p x) := by
  rintro u ⟨q, hq, ht, hv⟩
  exact ⟨q, hq, ht, to_price hv⟩

lemma hol_amb (U) : Hol amb U := fun _ h _ => h.fst.pair h.snd.ksph_val

lemma lifts_amb : Lifts amb := LiftsOn.id.fst.pair LiftsOn.id.snd.ksph_val

variable [KGeom]

def radial {A : Type} (f : KESU → A) := f ∘ normalize

omit [KGeom] in
lemma settled {a : Cov} (hq : 0 ≤ q) (ha : a ∈ disc q (amb x)) : ExactPrice 0 a.2 :=
  x.2.exactPrice_val.also (((mem_disc.mp ha).snd).mono hq)

lemma norm_hol {S : Set Cov} (h : ∀ a ∈ S, ExactPrice 0 a.2) :
    Hol normalize S :=
  Hol.id.fst.pair ((hol_toSph _ 0).comp Hol.id.snd h)

lemma radial_at {A : Type} [Arcs A] {f : KESU → A} (hf : Hol f (kBall q x)) :
    HolAt (radial f) (amb x) :=
  ⟨max 0 q, hf.comp (norm_hol (fun _ => settled (le_max_left ..))) (fun _ ha =>
    maps_disc x q ((mem_disc.mp ha).mono (le_max_right ..)))⟩

variable [ArcTheory] {F G : Patch → KESU} {B C : KESU → Patch} {u : Patch}
variable (h : Lens L p x F B)
include h

omit [KGeom] [ArcTheory] in
lemma fluency (hu : u ∈ disc (-p) 0) : HolAt (amb ∘ F) u :=
  ⟨_, ((hol_amb _).comp h.hol h.maps).mono (disc_subset hu)⟩

omit [ArcTheory] in
lemma ambient : ∃ S : Set Cov, WideZ S ∧ MapsTo amb (near L x) S ∧
    MapsTo normalize S (near L x) ∧ Hol (radial B) S ∧ LiftsOn (radial B) S := by
  obtain ⟨r, hk⟩ := wide_near h.width x
  let s := max 0 r
  let S := {a | ∃ y ∈ near L x, a ∈ disc s (amb y)}
  have m : MapsTo normalize S (near L x) := by
    rintro a ⟨y, hy, ha⟩
    exact hk ⟨y, hy, maps_disc y r ((mem_disc.mp ha).mono (le_max_right ..))⟩
  have e : ∀ a ∈ S, ExactPrice 0 a.2 := by
    rintro a ⟨y, -, ha⟩
    exact settled (le_max_left ..) ha
  refine ⟨S, ⟨s, ?_⟩, (fun y hy => ⟨y, hy, mem_disc_self⟩), m, h.hol'.comp (norm_hol e) m,
    h.lifts'.comp (LiftsOn.id.fst.pair
      (liftsOn_toSph.comp LiftsOn.id.snd fun a ha => (e a ha).ne_zero)) m⟩
  rintro a ⟨y, hy, ha⟩
  exact fun _ hb => ⟨y, hy, disc_subset ha hb⟩

lemma holDifferential : Hol (Function.uncurry (dAmb B)) (near L x ×ˢ univ) := by
  obtain ⟨_, w, j, -, a, -⟩ := ambient h
  intro f hf hm
  have e : Arc (fun t => amb (f t).1) := hf.fst.fst.pair hf.fst.snd.ksph_val
  let g t := (amb (f t).1, (f t).2)
  have hg : Arc g := e.pair hf.snd
  have h' := a.hol_difZ w hg (fun _ ht => ⟨j (hm ht).1, trivial⟩)
  simp only [radial, Function.comp_def, g, normalize] at h'
  exact h'

omit [ArcTheory] in
lemma liftsDifferential [KCartDiff] :
    LiftsOn (Function.uncurry (dAmb B)) (near L x ×ˢ univ) := by
  obtain ⟨S, ⟨p, w⟩, j, -, a, l⟩ := ambient h
  have m (x : Cov × Cov) (hx : x.2 ∈ S) : MapsTo Prod.snd (kBall p x) S := by
    rw [kBall_prod, kBall_eq_disc _ x.2]
    exact fun y hy => w _ hx hy.2
  have s : SmoothZ (fun x : Cov × Cov => radial B x.2) (univ ×ˢ S) := by
    refine ⟨p, l.comp LiftsOn.id.snd ?_, fun x hx => a.comp Hol.id.snd (m x hx.2)⟩
    rintro _ ⟨x, hx, hy⟩
    exact m x hx.2 hy
  have g : LiftsOn (fun y : KESU × Cov => (y.2, amb y.1)) (near L x ×ˢ univ) :=
    LiftsOn.id.snd.pair (LiftsOn.id.fst.post lifts_amb)
  have e := (s.difZ_snd SmoothZ.id'.fst).liftsOn.comp g (fun _ ht => ⟨trivial, j ht.1⟩)
  simp only [radial, Function.comp_def, normalize] at e
  exact e

omit [ArcTheory] in
lemma base_radial {A : Type} [Arcs A] {f : KESU → A} (hy : y ∈ near L x)
    (hf : Hol f (near L x)) : HolAt (radial f) (amb y) := by
  obtain ⟨r, g⟩ := wide_near h.width x
  exact radial_at (q := r) (hf.mono (fun _ hz => g ⟨_, hy, hz⟩))

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f : KESU → A}

omit [KGeom] in
lemma factor (hu : u ∈ disc (-p) 0) (hf : HolAt (radial f) ((amb ∘ F) u)) :
    HolAt (f ∘ F) u ∧ ∀ v, difZ (f ∘ F) u v = dAmb f (F u) (difZ (amb ∘ F) u v) := by
  have e : f ∘ F = fun u => radial f ((amb ∘ F) u) :=
    funext fun u => (congrArg f (na _)).symm
  rw [e]
  exact ⟨hf.comp (fluency h hu), hf.difZ_comp (fluency h hu)⟩

lemma left (hu : u ∈ disc (-p) 0) (v) :
    dAmb B (F u) (difZ (amb ∘ F) u v) = v := by
  rw [← (factor h hu (base_radial h (h.maps hu) h.hol')).2 v]
  apply HasDifZ.difZ
  refine HasDifZ.id.congr ?_
  filter_upwards [disc_mem_nhdsZ (-p)] with z hz
  exact (h.left (disc_subset hu hz)).symm

lemma split_deriv (hy : y ∈ near L x) (hf : HolAt (radial f) (amb y)) (w) :
    dAmb f y w = difZ (f ∘ F) (B y) (dAmb B y w) := by
  obtain ⟨_, b, j, m, -⟩ := ambient h
  have hb := base_radial h hy h.hol'
  have ha : HolAt (f ∘ F) (B y) :=
    (factor h (h.maps' hy) (by rwa [Function.comp_apply, h.right hy])).1
  have e : radial B (amb y) = B y := congrArg B (na y)
  rw [← e] at ha ⊢
  exact (difZ_congr ((b.near (j hy)).mono (fun _ hz =>
    show radial f _ = (f ∘ F) (radial B _) from (congrArg f (h.right (m hz))).symm)) _).trans
    (ha.difZ_comp hb w)

omit h
def dot (n : ℕ) := LinearMap.mk₂ K (fun a b : Fin n → K => a ⬝ᵥ b)
  add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul

omit [KGeom] [ArcTheory] in
lemma tangent {f : A → KESU} {a v : A} {w}
    (hv : HasDifZ (amb ∘ f) a v w) : Tan (f a) w := by
  have t := hv.snd.bilinear hv.snd (dot 4)
  have t' : HasDifZ (fun _ => (1 : K)) a v
      (w.2 ⬝ᵥ (f a).2.1 + (f a).2.1 ⬝ᵥ w.2) :=
    t.congr (Filter.Eventually.of_forall fun x => (f x).2.2)
  have e := t'.uniq (.const _)
  rw [dotProduct_comm w.2] at e
  unfold Tan
  linarith

include h in
omit [KGeom] in
lemma tan (hu : u ∈ disc (-p) 0) (v) : Tan (F u) (difZ (amb ∘ F) u v) :=
  tangent ((fluency h hu).hasDifZ v)

include h in
lemma right (hy : y ∈ near L x) {w} (hw : Tan y w) :
    difZ (amb ∘ F) (B y) (dAmb B y w) = w := by
  have ha := base_radial h hy (hol_amb _)
  rw [← split_deriv h hy ha]
  generalize hv : dAmb amb y w = v
  have dv : HasDifZ (amb ∘ normalize) (amb y) w v := hv ▸ ha.hasDifZ w
  have dd := dv.fst.congr (g := fun a => a.1) (Filter.Eventually.of_forall fun _ => rfl)
  refine Prod.ext (dd.uniq (HasDifZ.id (x := amb y) (v := w)).fst) ?_
  have ht := tangent dv
  rw [na] at ht
  let m := fun a : Cov => krad a.2
  let b := difZ m (amb y) w
  have hr : HolAt m (amb y) :=
    ⟨0, (hol_krad _ 0).comp Hol.id.snd fun _ => settled le_rfl⟩
  have d := ((hr.hasDifZ w).smul dv.snd).congr
    (g := fun a => a.2) (Filter.Eventually.of_forall fun _ => KSph.krad_smul_toSph _)
  rw [Function.comp_apply, na] at d
  have e : b • y.2.1 + krad y.2.1 • v.2 = w.2 := d.uniq (HasDifZ.id (x := amb y) (v := w)).snd
  rw [KSph.krad_val, one_smul] at e
  unfold Tan at hw ht
  rw [← e, dotProduct_add, ht, add_zero, dotProduct_smul, y.2.2, smul_eq_mul, mul_one] at hw
  rwa [hw, zero_smul, zero_add] at e

/-! ## Cotangent identification -/
section
omit [KGeom] [ArcTheory]
def ci (ξ : Cov) : Cov := (-ξ.1, ξ.2)

lemma ce (ξ v : Cov) : covEval ξ v = pairZ (ci ξ) v := by
  simp [covEval, pairZ_prod, ci, pairZ_pi, dotProduct]

def project (y : KESU) (ξ : Cov) : Cov :=
  (ξ.1, ξ.2 - (y.2.1 ⬝ᵥ ξ.2) • y.2.1)

lemma target (y v) : Tan y (project y v) := by
  simp [Tan, project, dotProduct_sub, dotProduct_smul, y.2.2]

lemma proj_left {v} (hv : Tan y v) (ξ) : covEval (project y ξ) v = covEval ξ v := by
  unfold Tan at hv
  simp [covEval, project, sub_dotProduct, smul_dotProduct, hv]

lemma proj_right {ξ} (hξ : Tan y ξ) (v) : covEval ξ (project y v) = covEval ξ v := by
  unfold Tan at hξ
  simp [covEval, project, dotProduct_sub, dotProduct_smul, dotProduct_comm _ y.2.1, hξ]

lemma ext_pair {v w : A} (e : ∀ z, pairZ v z = pairZ w z) : v = w :=
  Cart.coord.injective (funext fun i => by simpa only [pairZ_unit_right] using e (Cart.unit i))

lemma cov_ext {ξ ζ} (hξ : Tan y ξ) (hζ : Tan y ζ)
    (e : ∀ v, Tan y v → covEval ξ v = covEval ζ v) : ξ = ζ := by
  have j : ci ξ = ci ζ := by
    refine ext_pair fun v => ?_
    rw [← ce, ← ce, ← proj_right hξ, ← proj_right hζ]
    exact e _ (target ..)
  simpa [ci] using congrArg ci j

end

include h

omit [KGeom] in
lemma pairing (hu : u ∈ disc (-p) 0) (ξ v) :
    pairZ (freqAt F u ξ) v = covEval ξ (difZ (amb ∘ F) u v) := by
  obtain ⟨η, e⟩ := OnTile.pair_repr ((pairZLinear (ci ξ)).comp (fluency h hu).difZLinear)
  simp only [LinearMap.comp_apply, pairZLinear_apply, HolAt.difZLinear_apply, ← ce] at e
  rw [← e]
  have j : freqAt F u ξ = η := by
    apply Cart.coord.injective
    rw [freqAt, LinearEquiv.apply_symm_apply]
    exact funext fun i => (e _).symm.trans (pairZ_unit_right ..)
  rw [j]

lemma bij (hu : u ∈ disc (-p) 0) (η) :
    ∃! ξ, Tan (F u) ξ ∧ freqAt F u ξ = η := by
  obtain ⟨ξ, e⟩ := OnTile.pair_repr ((pairZLinear η).comp
    (base_radial h (h.maps hu) h.hol').difZLinear)
  simp only [LinearMap.comp_apply, pairZLinear_apply, HolAt.difZLinear_apply] at e
  have k (v) (hv : Tan (F u) v) :
      covEval (project (F u) (ci ξ)) v = pairZ η (dAmb B (F u) v) := by
    rw [proj_left hv, ce, show ci (ci ξ) = ξ by simp [ci]]
    exact e v
  refine ⟨_, ⟨target (F u) (ci ξ), ext_pair fun v => ?_⟩, fun ζ ⟨hζ, j⟩ =>
    cov_ext hζ (target ..) fun w hw => ?_⟩
  · rw [pairing h hu, k _ (tan h hu v), left h hu]
  · have r := right h (h.maps hu) hw
    rw [h.left hu] at r
    rw [k w hw, ← j, pairing h hu, r]

/-! ## Transition laws -/

variable (g : Lens L p y G C)
variable {z : KESU}
include g
lemma transport (hy : y ∈ near L x) (hz : z ∈ near L x) (v) :
    difZ (C ∘ F) (B z) v = dAmb C z (difZ (amb ∘ F) (B z) v) := by
  have w := base_radial g (near_trans h.width (near_symm h.width hy) (h.maps (h.maps' hz))) g.hol'
  have e := (factor h (h.maps' hz) w).2 v
  rwa [h.right hz] at e

lemma chain (hy : y ∈ near L x) (hz : z ∈ near L x) (v) :
    difZ (amb ∘ G) (C z) (difZ (C ∘ F) (B z) v) =
      difZ (amb ∘ F) (B z) v := by
  rw [transport h g hy hz]
  exact right g ((near_eq h.width hy).symm ▸ hz)
    (by simpa only [h.right hz] using tan h (h.maps' hz) v)

lemma exchange (hy : y ∈ near L x) (hz : z ∈ near L x) (ξ v) :
    pairZ (freqAt F (B z) ξ) v =
      pairZ (freqAt G (C z) ξ) (difZ (C ∘ F) (B z) v) := by
  have hz' := (near_eq h.width hy).symm ▸ hz
  rw [pairing h (h.maps' hz), pairing g (g.maps' hz'), chain h g hy hz]

lemma invert (hy : y ∈ near L x) (hz : z ∈ near L x) (v) :
    difZ (B ∘ G) (C z) (difZ (C ∘ F) (B z) v) = v := by
  have hz' := (near_eq h.width hy).symm ▸ hz
  rw [transport g h (near_symm h.width hy) hz', chain h g hy hz]
  simpa only [h.right hz] using left h (h.maps' hz) v

variable [LocalTheory]

lemma cost (hy : y ∈ near L x) (hz : z ∈ near L x) {ξ}
    (he : Price q (freqAt F (B z) ξ)) : Price q (freqAt G (C z) ξ) := by
  have hz' := (near_eq h.width hy).symm ▸ hz
  refine OnTile.price_of_pair fun v hv => ?_
  rw [exchange g h (near_symm h.width hy) hz']
  exact OnTile.pair_price he ((h.transition g hy).price_dif (g.maps' hz') hv)

omit [ArcTheory] [KGeom] [LocalTheory] in
lemma return_map (hy : y ∈ near L x) :
    LeftInvOn (B ∘ G) (C ∘ F) (tile Patch) := by
  intro u hu
  have w := tile_large h.pos hu
  rw [Function.comp_apply, Function.comp_apply, g.right
    ((near_eq h.width hy).symm ▸ h.maps w), h.left w]

variable [KPolarAPI] [ElemTheory]

lemma changeWave (ha : Adj L p x y) {f : KESU → KC} (hf : LiftsOn f (patchSet L p x))
    (hz : Adj L p x z) {ξ} (hc : Price (-p) (freqAt F (B z) ξ))
    (hw : WF (f ∘ F) (freqAt F (B z) ξ)) : WF (f ∘ G) (freqAt G (C z) ξ) := by
  have hy := patch_subset h.pos ha
  have hs := near_symm h.width hy
  rw [← patch_eq h.width h.pos ha] at hf
  have w : WF (fun u => (f ∘ G) ((C ∘ F) u)) (freqAt F (B z) ξ) :=
    hw.congr fun u hu => congrArg f (g.right
      ((near_eq h.width hy).symm ▸ h.maps (tile_large h.pos hu))).symm
  obtain ⟨η, r, -, e⟩ := w.of_iso (hf.comp g.quiet.lifts (image g))
    (g.transition h hs)
    (by rw [Function.comp_apply, h.zero]; exact pullback g (ha.symm h.width h.pos))
    (h.transition g hy) (return_map h g hy) (return_map g h hs) hc (pullback h hz)
  suffices η = freqAt G (C z) ξ from this ▸ r
  have hz' := near_trans h.width hs (patch_subset h.pos hz)
  refine ext_pair fun v => ?_
  rw [exchange g h hs hz', e, invert g h hs hz']

end Region
end

section
namespace Region
open ZoomCalc Rays Set

variable [Zoom] {p q : ℝ} {L : K → K} {x y : KESU} {ξ : Cov} {η : Patch}

/-! ## Central pullback

Core Cartesian quaternion decomposition. Polar and rim share the
angular differential: infinitesimal rotation of the direction vector.
-/

lemma pair_patch (a b : Patch) : pairZ a b = a.1 * b.1 + (a.2 ⬝ᵥ b.2) := by
  simp [pairZ_prod, pairZ_pi, dotProduct]

def im : (Fin 4 → K) →ₗ[K] Vec := ⟨⟨imQ, kimQ_add⟩, fun _ _ => kimQ_smul ..⟩

def pack : Vec × K →ₗ[K] (Fin 4 → K) :=
  ⟨⟨fun y => packQ y.1 y.2, fun _ _ => kpackQ_add ..⟩, fun _ _ => kpackQ_smul ..⟩

def flat (x : KESU) (ξ : Cov) : Vec :=
  imQ ξ.2 - (reQ ξ.2 / KESU.z x) • x.2.xyz

lemma plane {v} (hv : Tan x v) (hz : KESU.z x ≠ 0) (ξ : Cov) :
    covEval ξ v = -(ξ.1 * v.1) + (flat x ξ ⬝ᵥ imQ v.2) := by
  have t : (x.2.xyz ⬝ᵥ imQ v.2) = -(KESU.z x * reQ v.2) :=
    eq_neg_of_add_eq_zero_left ((kdot_Q ..).symm.trans hv)
  rw [covEval, kdot_Q, flat, sub_dotProduct, smul_dotProduct, smul_eq_mul, t]
  rw [mul_neg, ← mul_assoc, div_mul_cancel₀ _ hz, sub_neg_eq_add]

lemma flat_smul (a : K) : flat x (a • ξ) = a • flat x ξ := by
  rw [flat, flat, Prod.smul_snd, kimQ_smul, kreQ_smul, mul_div_assoc, mul_smul, smul_sub]

variable (hL : Width L) (hp : 0 < p)

include hL hp in
lemma core_pull (hc : Core L x) :
    pull L p x ξ = spanAt L p x.1 • (-ξ.1, flat x ξ) := by
  have hr : ¬Rim L p x := fun r => r.not_core hL hp hc
  simp only [pull, ite_eq_right hr, readout, ite_eq_left hc, view_core hc]
  rw [spanAt, mul_smul]
  congr 1
  exact Prod.ext (smul_neg _ _).symm (flat_smul _)

include hL hp in
lemma core_pair [ArcTheory] [ElemTheory] [KGeom] (hc : Core L x) (w) :
    covEval ξ (difZ (amb ∘ cartMap L p x) 0 w) = pairZ (pull L p x ξ) w := by
  obtain ⟨_, g⟩ := core_pole hL hc
  have h := (g.sharp hp).lens
  have dv := (fluency h mem_disc_self).hasDifZ w
  have ht := tan h mem_disc_self w
  rw [h.zero] at ht
  let a := spanAt L p x.1
  have d := HasDifZ.id (x := 0) (v := w)
  have e := dv.fst.uniq ((HasDifZ.const x.1).add (d.fst.const_smul a))
  have e' := (dv.snd.linear im).uniq
    (((HasDifZ.const x.2.xyz).add (d.snd.const_smul a)).congr
      ((disc_mem_nhdsZ (-p)).mono (fun _ hu => (g.xyz_cart hu).symm)))
  change imQ _ = _ at e'
  rw [plane ht (hc.exact_z hL).ne_zero, e, e', core_pull hL hp hc, pairZ_smul_left, pair_patch]
  simp only [zero_add, dotProduct_smul, smul_eq_mul, a]
  ring

lemma orth_cross (w a : Vec) : cross3 w a ⬝ᵥ a = 0 := by
  rw [kcross3_dot, kcross3_self, dotProduct_zero]

variable [ElemTheory]

lemma shift_n (a : KS2) (b : K) (w : Patch) :
    HasDifZ (fun u : Patch => (moveN a.1 (b • u.2)).1) 0 w (cross3 (b • w.2) a.1) := by
  let f (u : Patch) := tilt a (b • u.2)
  let v := cross3 (b • w.2) a.1
  have df : HasDifZ f 0 w v := by
    have d := (HasDifZ.const a.1).add
      (((HasDifZ.id (x := 0) (v := w)).snd.const_smul b).linear (crossLin.flip a.1))
    rw [zero_add] at d
    exact d
  have e : f 0 = a.1 := by simp [f, tilt, zero_kcross3]
  have d : HasDifZ (fun u => f u ⬝ᵥ f u) 0 w ((v ⬝ᵥ f 0) + (f 0 ⬝ᵥ v)) :=
    df.bilinear df (dot 3)
  rw [dotProduct_comm (f 0), e, orth_cross, zero_add] at d
  have dq : HasDifZ (fun u => krad (f u)) 0 w 0 := by
    have s := d.sqrt (by rw [e, a.2]; exact zero_lt_one)
    rw [zero_div] at s
    exact s.congr (Filter.Eventually.of_forall fun _ => by dsimp only; rw [← krad_sq, K.sqrt_sq (krad_nonneg _)])
  have k := (dq.inv (by rw [e, KSph.krad_val]; exact one_ne_zero)).smul df
  simp [e, KSph.krad_val] at k
  exact k.congr (Filter.Eventually.of_forall fun _ =>
    (KSph.val_toSph (tilt_low a _).ne_zero).symm)

omit [ElemTheory] in
lemma meridian (hs : Rays.s x ≠ 0) (ht : Tan x ξ) :
    KESU.z x * (imQ ξ.2 ⬝ᵥ n x) - Rays.s x * reQ ξ.2 = R x ξ := by
  have t : (x.2.xyz ⬝ᵥ imQ ξ.2) + KESU.z x * reQ ξ.2 = 0 :=
    (kdot_Q ..).symm.trans ht
  rw [← s_smul_n, smul_dotProduct, dotProduct_comm, smul_eq_mul] at t
  rw [R, eq_div_iff hs]
  linear_combination KESU.z x * t - (reQ ξ.2) * sq_s_add_sq_z x

lemma polar_d (hs : Rays.s x ≠ 0) (ht : Tan x ξ) {T C : Patch → K}
    (e : C 0 = χ x) {v : Patch} {a b} (hT : HasDifZ T 0 v a) (hC : HasDifZ C 0 v b) :
    covEval ξ (difZ (amb ∘ (fun u : Patch =>
      (T u, KS3.polar (C u) (moveN (n x) (mon p • u.2))))) 0 v)
      = -(ξ.1 * a) + R x ξ * b + mon p * (J x ξ ⬝ᵥ v.2) := by
  let N : KS2 := ⟨n x, dot_n hs⟩
  have d := hT.pair (((hC.sin.smul (shift_n N (mon p) v)).pair hC.cos).linear pack)
  let F := fun u : Patch => amb (T u, KS3.polar (C u) (moveN (n x) (mon p • u.2)))
  have d' := (d.congr (g := F) (Filter.Eventually.of_forall fun _ =>
    Prod.ext rfl (KS3.val_polar ..).symm)).difZ
  rw [e, cos_χ, Prod.snd_zero, smul_zero, push_zero] at d'
  change covEval ξ (difZ F 0 v) = _
  rw [d', covEval, kdot_Q]
  simp only [pack, LinearMap.coe_mk, AddHom.coe_mk, imQ_packQ, reQ_packQ, N]
  rw [← meridian hs ht, dotProduct_add, dotProduct_smul, dotProduct_smul]
  rw [dotProduct_comm _ (cross3 _ _), kcross3_dot, smul_dotProduct, J, ← s_smul_n,
    smul_kcross3, smul_dotProduct, dotProduct_comm _ v.2]
  simp only [smul_eq_mul, Rays.s]
  ring

omit [ElemTheory] in
lemma forms (a b : K) (v : Patch) (n : Vec) :
    HasDifZ (fun u : Patch => a + b * u.1) 0 v (b * v.1) ∧
    HasDifZ (fun u : Patch => a + b * (n ⬝ᵥ u.2)) 0 v (b * (n ⬝ᵥ v.2)) := by
  have d := HasDifZ.id (x := 0) (v := v)
  have s := (HasDifZ.const a).add (d.fst.const_smul b)
  have t := (HasDifZ.const a).add ((d.snd.linear (dot 3 n)).const_smul b)
  rw [zero_add] at s t
  exact ⟨s, t⟩

omit [ElemTheory] in
lemma half {f : Patch → K} {a v} (h : HasDifZ f 0 v a) :
    HasDifZ (fun u => f u / 2) 0 v (a/2) := by
  simpa [pow_two, mul_div_mul_right _ _ (two_ne_zero' K)] using h.div (HasDifZ.const 2) two_ne_zero

include hL hp

lemma rim_pair (hr : Rim L p x) (ht : Tan x ξ) (v) :
    covEval ξ (difZ (amb ∘ rimMap L p x) 0 v) = pairZ (pull L p x ξ) v := by
  have hc := hr.not_core hL hp
  have e := polar_d (p := p) (s_ne hc) ht (by simp)
    (forms x.1 (spanAt L p (mid x)) v (n x)).2 (forms (χ x) (spanAt L p (mid x)) v 0).1
  refine e.trans ?_
  simp only [pair_patch, pull, ite_eq_left hr, readout, ite_eq_right hc, view_rim hL hp hr,
    Prod.smul_snd, smul_dotProduct, sub_dotProduct, smul_eq_mul, spanAt]
  ring

omit hL hp in
lemma polar_pair (hc : ¬ Core L x) (hr : ¬ Rim L p x) (ht : Tan x ξ) (v) :
    covEval ξ (difZ (amb ∘ polarMap L p x) 0 v) = pairZ (pull L p x ξ) v := by
  have u := (forms (co x .plus) (spanAt L p (co x .plus)) v 0).1
  have z := (forms (co x .minus) (spanAt L p (co x .minus)) v (n x)).2
  have e := polar_d (p := p) (s_ne hc) ht (by simp [co_plus, co_minus])
    (half (u.add z)) (half (z.sub u))
  refine e.trans ?_
  simp only [pull, ite_eq_right hr, readout, ite_eq_right hc, view_polar hc hr, pairZ_smul_left, pair_patch,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, spanAt, w, Dir.val_plus, Dir.val_minus]
  ring

variable [ArcTheory] [KGeom] [KPolarAPI]

lemma at_zero (ht : Tan x ξ) : freqAt (chart L p x) 0 ξ = pull L p x ξ := by
  refine ext_pair fun v => ?_
  rw [pairing (canonical hL hp x).lens mem_disc_self]
  by_cases hc : Core L x
  · rw [chart_core hc, core_pair hL hp hc]
  by_cases hr : Rim L p x
  · rw [chart_rim hL hp hr, rim_pair hL hp hr ht]
  rw [chart_polar hc hr, polar_pair hc hr ht]

lemma onto (x) (η) : ∃ ξ, Tan x ξ ∧ pull L p x ξ = η := by
  have h := (canonical hL hp x).lens
  obtain ⟨ξ, t, e⟩ := (bij h mem_disc_self η).exists
  rw [h.zero] at t
  exact ⟨ξ, t, (at_zero hL hp t).symm.trans e⟩

omit [ElemTheory] [ArcTheory] [KGeom] [KPolarAPI] hL hp

/-! ## Frequency readout algebra and estimates -/

lemma dual_scale (a : K) : dual L p x (a • η) = a • dual L p x η := by
  unfold dual
  simp only [Prod.smul_snd, smul_dotProduct]
  rw [smul_comm a]
  congr 1
  split
  · erw [show (0 : K) = a*0 from (mul_zero _).symm, kpackQ_smul, mul_smul]
    simp [smul_sub]
  split
  · simp [smul_sub, mul_smul]
  · simp [smul_sub, mul_smul]
    funext i; cases i <;> simp

lemma dual_sum (ζ) : dual L p x (η + ζ) = dual L p x η + dual L p x ζ := by
  simp only [dual, Prod.snd_add, add_dotProduct, ← smul_add]
  congr 1
  split
  · have e := kpackQ_add η.2 ζ.2 0 0
    rw [add_zero] at e
    simp [e, add_smul, -neg_add_rev, neg_add, add_sub_add_comm]
  split
  · simp [add_smul, -neg_add_rev, neg_add, add_sub_add_comm]
  · simp [add_smul, add_sub_add_comm, -neg_add_rev, neg_add]
    funext i; cases i <;> simp

lemma read_scale (a : K) (v) : readout L p x (a • v) = a • readout L p x v := by
  unfold readout
  rw [smul_comm a]
  congr 1
  split
  · exact Prod.ext (smul_neg _ _).symm (flat_smul _)
  split <;> simp [smul_sub, mul_smul]

lemma read_sum (v w) :
    readout L p x (v+w) = readout L p x v + readout L p x w := by
  unfold readout
  rw [← smul_add]
  congr 1
  split
  · simp [kimQ_add, kreQ_add, add_div, add_smul, -neg_add_rev, neg_add, add_sub_add_comm]
  split <;> simp [add_smul, -neg_add_rev, neg_add, add_sub_add_comm]

lemma restore (ht : Tan x ξ) (hz : KESU.z x ≠ 0) :
    packQ (flat x ξ) 0 - ((flat x ξ) ⬝ᵥ x.2.xyz) • x.2.1 = ξ.2 := by
  let b := reQ ξ.2 / KESU.z x
  have e : packQ (flat x ξ) 0 = ξ.2 - b • x.2.1 := by
    apply Qext
    · rw [imQ_packQ, kimQ_sub, kimQ_smul]; rfl
    symm
    rw [reQ_packQ, kreQ_sub, kreQ_smul, sub_eq_zero]
    exact (div_mul_cancel₀ _ hz).symm
  have d := kdot_Q (packQ (flat x ξ) 0) x.2.1
  unfold Tan at ht
  rw [imQ_packQ, reQ_packQ, zero_mul, add_zero, e, sub_dotProduct, smul_dotProduct, x.2.2,
    smul_eq_mul, mul_one, dotProduct_comm ξ.2, ht, zero_sub] at d
  change _ = _ ⬝ᵥ x.2.xyz at d
  rw [e, ← d, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma normal_J : J x ξ ⬝ᵥ n x = 0 := by
  rw [J, ← s_smul_n, smul_kcross3, smul_dotProduct, kcross3_dot, dotProduct_comm, orth_cross, smul_zero]

include hL hp

lemma muted :
    mute L p x (pull L p x ξ) = readout L p x (view L p x ξ) := by
  by_cases hr : Rim L p x
  · simp [mute, pull, hr, readout, hr.not_core hL hp]
  simp [mute, pull, hr]

lemma invisible :
    dual L p x (mute L p x η) = dual L p x η := by
  by_cases hr : Rim L p x
  · simp [mute, hr, dual, hr.not_core hL hp]
  simp [mute, hr]

omit hL hp in
lemma scale_clear (a : View) : mon p • (mon p)⁻¹ • a = a :=
  smul_inv_smul₀ (mon_pos _).ne' _

omit hL hp in
lemma tangent_scale (ht : Tan x ξ) (b : K) : Tan x (b • ξ) := by
  unfold Tan at *
  rw [Prod.smul_snd, dotProduct_smul, ht, smul_zero]

lemma decode (ht : Tan x ξ) : dual L p x (pull L p x ξ) = view L p x ξ := by
  rw [← invisible hL hp, muted hL hp, readout, dual_scale, dual, scale_clear]
  by_cases hc : Core L x
  · simp only [ite_eq_left hc, view_core hc, neg_neg]
    exact Prod.ext (Prod.ext rfl
      (restore (tangent_scale ht _) (hc.exact_z hL).ne_zero)) rfl
  have g := dot_n (s_ne hc)
  by_cases hr : Rim L p x
  · simp [hc, hr, view_rim hL hp hr, sub_dotProduct, smul_dotProduct, g, normal_J]
  simp [hc, hr, view_polar hc hr, sub_dotProduct, smul_dotProduct, g, normal_J]
  funext i; cases i <;> rfl

lemma encode [ArcTheory] [KGeom] [ElemTheory] [KPolarAPI] : readout L p x (dual L p x η) = mute L p x η := by
  obtain ⟨ξ, t, rfl⟩ := onto hL hp x η
  rw [muted hL hp, decode hL hp t]

omit hp

lemma fee {v} (h : Price q v) : Price (q+p) (readout L p x v) := by
  rw [readout, add_comm]
  apply (Price.mon _).smul
  split
  · rename_i hc
    have d : Price q (reQ v.1.2 / KESU.z x) := by
      simpa using h.fst.snd.reQ.div (hc.exact_z hL).low
    exact ⟨h.fst.fst.neg, h.fst.snd.imQ.sub (by simpa [KS3.xyz] using d.smul (unit x.2).imQ)⟩
  split
  · exact ⟨.zero, h.snd.snd.sub (by simpa using h.fst.fst.smul (price_n x))⟩
  exact ⟨(h.snd.fst.apply _).neg, h.snd.snd.sub (by
    simpa using (h.snd.fst.apply .minus).smul (price_n x))⟩

omit hL

lemma rate (h : Price q η) : Price (q-p) (dual L p x η) := by
  have d : Price q (η.2 ⬝ᵥ n x) := by simpa using h.snd.kdot (price_n x)
  simp only [dual, (ExactPrice.mon _).inv_smul_price_iff, sub_add_cancel]
  split
  · exact ⟨⟨h.fst.neg, (h.snd.packQ .zero).sub (by
      simpa [KS3.xyz] using (h.snd.kdot (unit x.2).imQ).smul (unit x.2))⟩, .zero⟩
  have t := h.snd.sub (add_zero q ▸ d.smul (price_n x))
  split
  · exact ⟨⟨d.neg, .zero⟩, .zero, t⟩
  refine ⟨.zero, price_pi_iff.mpr ?_, t⟩
  rintro (_|_)
  · exact h.fst.neg
  · exact d.neg

lemma pair_shift {m : ℕ} {a b : K} {v w : Fin m → K}
    (hv : Price 0 v) (hb : Price q b) (hw : Price p (v-w))
    (ha : Price (q+p) (a-b)) (z) :
    Price (q+p) ((z - a • v) - (z - b • w)) := by
  have e := ha.smul hv
  rw [add_zero, sub_smul] at e
  rw [sub_sub_sub_cancel_left]
  simpa [smul_sub] using (e.add (hb.smul hw)).neg

include hL hp

lemma δdual (ha : Adj L p x y) (h : Price q η) :
    Price q (dual L p y η - dual L p x η) := by
  simp only [dual, ← smul_sub, (ExactPrice.mon _).inv_smul_price_iff]
  by_cases hc : Core L x
  · have f := ha.price_val_base hL
    have g := h.snd.kdot f.imQ
    rw [kimQ_sub, dotProduct_sub] at g
    rw [ite_eq_left hc, ite_eq_left (ha.core_right hL hp hc)]
    exact ⟨⟨by simp [Price.zero], pair_shift (unit y.2) (by
      simpa [KS3.xyz] using h.snd.kdot (unit x.2).imQ) f g _⟩, by simp [Price.zero]⟩
  have f := ha.price_n hc
  have g := h.snd.kdot f
  rw [dotProduct_sub] at g
  have v := pair_shift (price_n y) (by simpa using h.snd.kdot (price_n x)) f g η.2
  rw [ite_eq_right hc, ite_eq_right ((ha.core_iff hL hp).not.mp hc)]
  have k := g.neg
  rw [neg_sub, ← neg_sub_neg] at k
  by_cases hr : Rim L p x
  · rw [ite_eq_left hr, ite_eq_left ((ha.rim_iff hL hp).mp hr)]
    exact ⟨⟨k, by simp [Price.zero]⟩, by simp [Price.zero], v⟩
  rw [ite_eq_right hr, ite_eq_right ((ha.rim_iff hL hp).not.mp hr)]
  refine ⟨by simp [Price.zero], price_pi_iff.mpr ?_, v⟩
  rintro (_|_)
  · simp [Price.zero]
  · exact k

end Region
end

section
namespace Region
open ZoomCalc Rays Set

variable [Zoom] {p q : ℝ} {L M : K → K} {x y z : KESU}

/-! ## Recentering -/

lemma raw {a : KS2} {b} (hp : 0 < p) (h : Price p (b-a.1)) :
    Price (p+p) (diffN a.1 b - cross3 a.1 b) := by
  rw [diffN, ← show ∀ u : K, ∀ v : Vec, (u-1) • v = u • v - v from
    fun _ _ => by rw [sub_smul, one_smul]]
  rw [← one_div, div_sub_one (unit_dot_pos hp h).ne']
  have d := (unit_dot_shift h).sub_symm.div (unit_dot_exact hp h).low
  rw [sub_zero] at d
  exact d.smul (cross_price h)

lemma turn_cost {a b : KS2} {c} (hp : 0 < p) (h : Price p (a.1-b.1)) (k : Price p (c-a.1)) :
    Price (p+p) (diffN b.1 c - diffN b.1 a.1 - diffN a.1 c) := by
  have v := h.kcross3 k
  rw [sub_kcross3, kcross3_sub, kcross3_sub, kcross3_self, sub_zero] at v
  convert (((raw hp (show Price p (c-b.1) by simpa using k.add h)).sub (raw hp h)).sub (raw hp k)).sub v using 1
  abel

section

variable (hL : Width L) (hp : 0 < p)
include hL hp

lemma slot {A : Type} [AddCommGroup A] [Prices A] [Module K A] [PriceSMul K A]
    {s t : K} {a b c : A} (h : Price p ((t-s)/L s))
    (k : Price 0 ((spanAt L p s)⁻¹ • (c-a))) :
    Price p ((spanAt L p t)⁻¹ • (c-b) - (spanAt L p t)⁻¹ • (a-b) -
      (spanAt L p s)⁻¹ • (c-a)) := by
  rw [← smul_sub, sub_sub_sub_cancel_right, ← sub_smul]
  have f := (hL.price_rel (hL.symm_rel hp h)).smul k
  rw [add_zero, smul_smul] at f
  convert f using 2
  unfold spanAt
  field_simp [hL.ne _, (mon_pos p).ne']

lemma slotK {s t a b c : K} (h : Price p ((t-s)/L s))
    (k : Price 0 ((c-a)/spanAt L p s)) :
    Price p ((c-b)/spanAt L p t - (a-b)/spanAt L p t - (c-a)/spanAt L p s) := by
  simp only [div_eq_inv_mul] at k ⊢
  exact slot hL hp h k

open Region.Frame

omit hL hp in
lemma offsets {i} (h : Frame L p x i) (hy : Adj L p x y) (hz : Adj L p x z) :
    Price p (pop L p y i z - pop L p y i x - pop L p x i z) := by
  have v (σ) : Price 0 (diff L p x i z σ) := by
    simpa only [sub_self] using h.forward hz σ
  have w (σ) : Price p (diff L p y i z σ - diff L p y i x σ - diff L p x i z σ) := by
    refine slotK h.width h.pos ?_ (v σ)
    cases i
    · exact hy.price_rel h.width σ
    · exact hy.price_mid h.width h.pos (h.rim rfl)
  have f := ((w .minus).smul (price_n y))
  have d := hy.price_n h.polar
  have g := (v .minus).smul d
  rw [add_zero, sub_smul, sub_smul] at f
  rw [zero_add, smul_sub] at g
  have m : Price p ((mon p)⁻¹ •
      (diffN (n y) (n z) - diffN (n y) (n x) - diffN (n x) (n z))) := by
    have k := hz.price_n h.polar
    rw [(ExactPrice.mon p).inv_smul_price_iff]
    rw [← h.angle, ← h.ny (patch_subset h.pos hy)] at *
    exact turn_cost h.pos d.sub_symm k
  rw [smul_sub, smul_sub] at m
  refine ⟨w .plus, ?_⟩
  simp only [pop, Prod.snd_sub]
  convert (f.add g).add m using 1
  abel

variable [ArcTheory] [ElemTheory] [KGeom] [KPolarAPI] [LocalTheory]

lemma shift (hy : Adj L p x y) {u} (hu : Price 0 u) :
    Price p (inChart L p y (chart L p x u) - inChart L p y x - u) := by
  have h := (canonical hL hp x).lens
  have hz := image h hu
  suffices Price p (inChart L p y (chart L p x u) - inChart L p y x -
      inChart L p x (chart L p x u)) by rwa [h.left_tile hu] at this
  have v : Price 0 (inChart L p x (chart L p x u)) := by rwa [h.left_tile hu]
  generalize chart L p x u = z' at *
  by_cases hc : Core L x
  · rw [inChart_core hc] at v ⊢
    rw [inChart_core (hy.core_right hL hp hc)]
    exact ⟨slotK hL hp (hy.core hc).1 v.1, slot hL hp (hy.core hc).1 v.2⟩
  by_cases hr : Rim L p x
  · rw [inChart_rim hL hp hr, inChart_rim hL hp ((hy.rim_iff hL hp).mp hr)]
    have e (x) : rimIn L p x = pop L p x true := rfl
    simp only [e]
    exact offsets (rim hL hp hr) hy hz
  rw [inChart_polar hc hr, inChart_polar (hy.polar_right hL hp hc)
    ((hy.rim_iff hL hp).not.mp hr)]
  have e (x) : polarIn L p x = pop L p x false := rfl
  simp only [e]
  exact offsets (polar hL hp hc) hy hz

lemma wf_shift (hy : Adj L p x y) {η} (hc : Price (-p) η) {f}
    (hf : LiftsOn f (patchSet L p x)) (hw : WF (f ∘ chart L p x) η) :
    WF (f ∘ chart L p y) η := by
  have h := (canonical hL hp x).lens
  have g := (canonical hL hp y).lens
  have hs := hy.symm hL hp
  have e (u) (hu : Price 0 u) := shift hL hp hy hu
  rw [← patch_eq hL hp hy] at hf
  refine WF.of_near_id ?_ (hf.comp g.quiet.lifts (image g))
    ((g.transition h (patch_subset hp hs)).quiet)
    (by rw [h.zero]; exact pullback g hs)
    (fun u hu => by rw [h.zero]; exact e u hu) hp hc
  exact hw.congr fun _ hu => congrArg f (g.right_patch
    (hs.trans hL hp (image h hu))).symm

lemma shift_d (hy : Adj L p x y) {v} (hv : Price 0 v) :
    Price p (difZ (inChart L p y ∘ chart L p x) (inChart L p x y) v - v) := by
  let u := inChart L p x y
  have h := (canonical hL hp x).lens
  have g := (canonical hL hp y).lens
  have r := g.transition h (patch_subset hp (hy.symm hL hp))
  have hu : Price 0 u := pullback h hy
  have k := r.remainder (tile_large hp hu) (tile_large hp (hv.add hu))
    (q := 0) (by rwa [add_sub_cancel_right])
  rw [add_sub_cancel_right, mul_zero, add_zero] at k
  unfold Function.comp
  convert ((shift hL hp hy (hv.add hu)).sub (shift hL hp hy hu)).sub k using 1
  dsimp only [u]
  abel

omit [LocalTheory] in
lemma change_cov (hy : Adj L p x y) {ξ} (ht : Tan y ξ) (v) :
    pairZ (freqAt (chart L p x) (inChart L p x y) ξ - pull L p y ξ) v =
      pairZ (pull L p y ξ)
        (difZ (inChart L p y ∘ chart L p x) (inChart L p x y) v - v) := by
  have h := (canonical hL hp x).lens
  have g := (canonical hL hp y).lens
  have s := patch_subset hp hy
  rw [pairZ_sub_left, pairZ_sub_right, exchange h g s s, g.zero', at_zero hL hp ht]

lemma recentred (hy : Adj L p x y) {ξ} (ht : Tan y ξ) (hc : Price q (pull L p y ξ)) :
    Price (q+p) (freqAt (chart L p x) (inChart L p x y) ξ - pull L p y ξ) := by
  refine OnTile.price_of_pair fun v hv => ?_
  rw [change_cov hL hp hy ht]
  exact hc.pairZ (shift_d hL hp hy hv)

lemma tangential (hy : Adj L p x y) (hr : Rim L p x) {v} (hv : Price 0 v)
    (hz : v.1 = 0) :
    (difZ (inChart L p y ∘ chart L p x) (inChart L p x y) v).1 = 0 := by
  let G := inChart L p y ∘ chart L p x
  have h := (canonical hL hp x).lens
  have r := (canonical hL hp y).lens.transition h (patch_subset hp (hy.symm hL hp))
  let u := inChart L p x y
  have hu : Price 0 u := pullback h hy
  have g : HolAt G u := ⟨_, r.hol.mono (disc_subset (tile_large hp hu))⟩
  have e (w : Patch) (hw : Price 0 w) :
      (G w).1 = (χ x + spanAt L p (mid x) * w.1 - χ y) / spanAt L p (mid y) := by
    have c : χ (rimMap L p x w) = _ :=
      congrFun ((rim hL hp hr).coord_push (tile_large hp hw)) .plus
    unfold G
    rw [chart_rim hL hp hr, inChart_rim hL hp ((hy.rim_iff hL hp).mp hr),
      Function.comp_apply, rimIn, c]
    rfl
  change (difZ G u v).1 = 0
  rw [← g.difZ_fst]
  refine Eq.trans (difZ_congr_line ?_) (difZ_const ((G u).1) u v)
  filter_upwards [disc_mem_nhdsZ 0] with t ht
  have p := (mem_disc.mp ht).price
  rw [sub_zero] at p
  have k := p.smul hv
  rw [add_zero] at k
  simp [e _ (hu.add k), e _ hu, hz]

lemma recentred_muted (hy : Adj L p x y) {ξ} (ht : Tan y ξ)
    (hc : Price q (mute L p y (pull L p y ξ))) :
    Price (q+p) (mute L p x (freqAt (chart L p x) (inChart L p x y) ξ)
      - mute L p y (pull L p y ξ)) := by
  by_cases hr : Rim L p x
  · simp only [mute, ite_eq_left hr, ite_eq_left ((hy.rim_iff hL hp).mp hr)] at hc ⊢
    refine OnTile.price_of_pair fun v hv => ?_
    let w : Patch := (0, v.2)
    have hw : Price 0 w := ⟨.zero, (mem_tile.mp hv).snd⟩
    have j := tangential hL hp hy hr hw rfl
    have k := change_cov hL hp hy ht w
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, mul_zero, zero_add, pair_patch, j, show w.1 = 0 from rfl] at k
    have m := hc.pairZ (shift_d hL hp hy hw)
    simp only [pair_patch, zero_mul, zero_add, Prod.snd_sub] at m
    rw [← k] at m
    simpa [pair_patch, w] using m
  simp only [mute, ite_eq_right hr, ite_eq_right ((hy.rim_iff hL hp).not.mp hr)] at hc ⊢
  exact recentred hL hp hy ht hc

lemma boundary_slice (hr : Rim L p x) {a} (ha : Price 0 a) :
    let y := chart L p x (a, 0)
    (∀ v, edge L p y v = chart L p x (a, v)) ∧ dual L p y = dual L p x := by
  intro y
  have k : (a, (0:Vec)) ∈ tile Patch := ⟨ha, .zero⟩
  have d := tile_large hp k
  have hy : Adj L p x y := image (canonical hL hp x).lens k
  have ry := (hy.rim_iff hL hp).mp hr
  have e : y = rimMap L p x (a, 0) := congrFun (chart_rim hL hp hr) _
  have t : y.1 = x.1 := by simp [e, rimMap]
  have m : mid y = mid x := by rw [mid, mid, t]
  have f := rim hL hp hr
  have c : χ y = χ x + spanAt L p (mid x) * a :=
    by rw [e]; exact congrFun (f.coord_push d) .plus
  have s : n y = n x := by
    have l := f.n_push d
    rw [smul_zero, ← f.angle, push_zero, f.angle] at l
    rw [e]; exact l
  constructor
  · intro v
    simp only [edge, chart_rim hL hp ry, chart_rim hL hp hr, rimMap, t, m, c, s, mul_zero, add_zero]
  · funext η
    simp [dual, ry.not_core hL hp, hr.not_core hL hp, hr, ry, s]

end

/-! ## Refinement -/

open Region.Frame

def stretch (x : KESU) (b : K) : Vec →ₗ[K] Vec :=
  (b-1) • (dot 3 (n x)).smulRight (n x) + LinearMap.id

lemma stretch_eq (b) (v) :
    stretch x b v = ((b-1) * (n x ⬝ᵥ v)) • n x + v := by
  rw [mul_smul]
  rfl

lemma stretch_dot (hs : Rays.s x ≠ 0) (b v) :
    n x ⬝ᵥ stretch x b v = b * (n x ⬝ᵥ v) := by
  rw [stretch_eq, dotProduct_add, dotProduct_smul, dot_n hs, smul_eq_mul]
  ring

lemma stretch_price {b v} (hb : Price 0 b) (hv : Price 0 v) :
    Price 0 (stretch x b v) := by
  rw [stretch_eq]
  exact Price.add (by
    simpa using ((hb.sub Price.one).mul ((price_n x).kdot hv)).smul (price_n x)) hv

lemma stretch_move (b v) (c : K) :
    moveN (n x) (c • stretch x b v) = moveN (n x) (c • v) := by
  rw [stretch_eq, smul_add, smul_smul, push_add]

structure Expansion (L M : K → K) (p : ℝ) (x : KESU) where
  D : Patch →ₗ[K] Patch
  T : Vec →ₗ[K] Vec
  small : MapsTo D (tile Patch) (tile Patch)
  tangent v : D (0, v) = (0, T v)
  relation v : chart L p x (D v) = chart M p x v

variable (h : Finer M p L p)
include h

lemma expansion_of {i : Bool} (hs : Rays.s x ≠ 0)
    (hl : chart L p x = push L p x i) (hm : chart M p x = push M p x i) :
    Nonempty (Expansion L M p x) := by
  let b σ := M (site i x σ) / L (site i x σ)
  let T := stretch x (b .minus)
  let D : Patch →ₗ[K] Patch := (b .plus • LinearMap.id).prodMap T
  refine ⟨D, T, ?_, ?_, ?_⟩
  · intro v hv
    have pv := mem_tile.mp hv
    exact ⟨show Price 0 (b .plus * v.1) by simpa [b] using (h.price_rel _).mul pv.fst,
      stretch_price (h.price_rel _) pv.snd⟩
  · intro v; exact Prod.ext (mul_zero (b .plus)) rfl
  intro v
  have w (σ) : code x (D v) σ = b σ * code x v σ := by
    cases σ
    · rfl
    · exact stretch_dot hs _ _
  have e : step L p x i (D v) = step M p x i v := by
    funext σ
    simp only [step, w, span, spanAt, b]
    rw [mul_assoc, mul_assoc, ← mul_assoc (L _) (_/_), mul_div_cancel₀ _ (h.old.ne _)]
  rw [hl, hm, push, push, e]
  exact congrArg _ (stretch_move _ _ _)

variable [ArcTheory] [ElemTheory] [KGeom] [KPolarAPI]
variable (hp : 0 < p)
include hp

lemma expand_pull (e : Expansion L M p x) {ξ} (ht : Tan x ξ) (v) :
    pairZ (pull L p x ξ) (e.D v) = pairZ (pull M p x ξ) v := by
  have a := (canonical h.old hp x).lens
  have b := (canonical h.new hp x).lens
  rw [← at_zero h.old hp ht, ← at_zero h.new hp ht, pairing a mem_disc_self, pairing b mem_disc_self]
  have g : amb ∘ chart M p x = fun u => (amb ∘ chart L p x) (e.D u) :=
    funext fun u => congrArg _ (e.relation u).symm
  have k := fluency a (show e.D 0 ∈ _ by rw [map_zero]; exact mem_disc_self)
  have d := k.difZ_comp (HolAt.id.linear e.D) v
  rw [(HasDifZ.id.linear e.D).difZ, map_zero] at d
  rw [g, d]

variable [LocalTheory]

lemma refinement (hc : ¬ Core L x) (hr : Rim L p x → Rim M p x)
    {f : KESU → KC}
    (hf : LiftsOn f {y | Adj L p x y ∧ (Rim L p x → χ y = χ x)}) {η}
    (hw : Saw M p x f η) :
    ∃ ξ, Tan x ξ ∧ Saw L p x f (mute L p x (pull L p x ξ)) ∧
      Price 0 (η - mute M p x (pull M p x ξ)) := by
  have g := (canonical h.old hp x).lens
  by_cases r : Rim L p x
  · obtain ⟨e⟩ := expansion_of h (i := true) (s_ne hc)
      (chart_rim h.old hp r) (chart_rim h.new hp (hr r))
    obtain ⟨hz, w⟩ := (saw_rim (hr r)).mp hw
    have w' : WF (fun v => (f ∘ edge L p x) (0 + e.T v)) η.2 :=
      w.congr fun v _ => by
        simp only [Function.comp_apply, edge, zero_add, ← e.tangent, e.relation]
    have emb : MapsTo (fun v : Vec => (0, v)) (tile Vec) (tile Patch) :=
      fun _ m => ⟨Price.zero, m⟩
    have l : LiftsOn (f ∘ edge L p x) (tile Vec) := by
      refine hf.comp (g.quiet.lifts.comp ((LiftsOn.const _).pair .id) emb)
        (fun v m => ⟨image g (emb m), fun _ => ?_⟩)
      rw [edge, chart_rim h.old hp r]
      exact (congrFun ((rim h.old hp r).coord_push (tile_large hp (emb m))) .plus).trans
        (show χ x + _ * 0 = _ by simp)
    have m : MapsTo e.T (tile Vec) (tile Vec) := by
      intro v k
      have j := e.small (emb k)
      rw [e.tangent] at j
      exact (mem_tile.mp j).snd
    obtain ⟨ζ, t, c⟩ := w'.of_affine l m (mem_tile.mpr .zero)
    obtain ⟨ξ, b, k⟩ := onto h.old hp x (0, ζ)
    refine ⟨ξ, b, ?_, ?_⟩
    · rw [k, mute, ite_eq_left r, saw_rim r]
      exact ⟨rfl, t⟩
    rw [mute, ite_eq_left (hr r)]
    refine ⟨by simp [hz, Price.zero], OnTile.price_of_pair fun v m => ?_⟩
    have j := expand_pull h hp e b (0, v)
    rw [k, e.tangent, pairZ_prod, pairZ_prod] at j
    simp only [pairZ_zero_right, zero_add] at j
    simp only [Prod.snd_sub, pairZ_sub_left]
    rw [← j]
    exact c _ m
  · have s : ¬ Rim M p x := mt h.rim r
    obtain ⟨e⟩ := expansion_of h (i := false) (s_ne hc)
      (chart_polar hc r) (chart_polar (mt h.core hc) s)
    have w : WF (fun v => (f ∘ chart L p x) (0 + e.D v)) η :=
      ((saw_not_rim s).mp hw).congr (fun _ _ => by rw [zero_add, Function.comp_apply, e.relation])
    obtain ⟨ζ, t, c⟩ := w.of_affine (hf.comp g.quiet.lifts (fun _ m =>
      ⟨image g m, fun h => (r h).elim⟩)) e.small (mem_tile.mpr .zero)
    obtain ⟨ξ, b, k⟩ := onto h.old hp x ζ
    refine ⟨ξ, b, ?_, OnTile.price_of_pair fun v m => ?_⟩
    · rw [k, mute, ite_eq_right r, saw_not_rim r]
      exact t
    rw [mute, ite_eq_right s, pairZ_sub_left, ← expand_pull h hp e b, k]
    exact c _ m

end Region
end

section

open ZoomCalc Box.Region

theorem provideChart [LocalTheory] [ArcTheory] [ElemTheory] [KmanTheory]
    [KPolarAPI] : ChartTheory where
  maps_tile := Region.image
  maps_patch := Region.pullback
  adj_iff := fun h _ _ _ => Region.compare h
  wide_patch := Region.wide_patch
  wide_near := Region.wide_near
  close_adj := fun hL _ _ _ _ => Region.close_box hL
  moveN_zero := push_zero
  diffN_moveN := recover_offset
  moveN_diffN := recover_angle
  moveN_add := push_add
  dot_diffN := orth
  lifts_moveN := push_lifts LiftsOn.id.fst LiftsOn.id.snd
  liftsOn_diffN := offset_lifts LiftsOn.id.fst LiftsOn.id.snd (fun _ => id)
  hol_moveN := fun hf hm => push_arc hf.fst hf.snd (fun _ ht => (hm ht).2)
  hol_diffN := fun _ _ hf hm => offset_arc hf.fst hf.snd (fun _ ht => hm ht)
  price_moveN := fun a _ _ => push_price a
  price_diffN := offset_price
  polar_lens := fun hL hp _ hx => (polar hL hp hx).sharp.lens
  chart_lens := fun hL hp x => (canonical hL hp x).lens
  xyz_cartMap := fun hL _ _ hc _ =>
    let ⟨_, h⟩ := core_pole hL hc
    h.xyz_cart
  co_plus_polarMap := fun hL hp _ hx _ hu => congrFun ((polar hL hp hx).coord_push hu) .plus
  co_minus_polarMap := fun hL hp _ hx _ hu => congrFun ((polar hL hp hx).coord_push hu) .minus
  n_polarMap := fun hL hp _ hx _ => (polar hL hp hx).n_push
  χ_rimMap := fun hL hp _ hx _ hu => congrFun ((rim hL hp hx).coord_push hu) .plus
  n_rimMap := fun hL hp _ hx _ => (rim hL hp hx).n_push

  tan_dif := fun h _ => tan h
  dAmb_dif := fun h _ => left h
  dif_dAmb := fun h _ hy _ => right h hy
  lifts_dAmb := fun h => liftsDifferential h
  hol_dAmb := holDifferential
  dAmb_eq := fun h _ _ _ _ _ _ _ _ _ hy hf => split_deriv h hy (radial_at hf)
  pair_freqAt := fun h _ => pairing h
  bij_freqAt := fun h _ => bij h
  pair_change := fun h _ _ _ g hy _ => exchange h g hy
  price_change := fun h _ _ _ g hy _ hz _ _ => cost h g hy hz
  wf_change := fun h _ _ _ g hy _ _ hf hz _ => changeWave h g hy hf hz

  freqAt_zero := fun h p _ _ => at_zero h p
  dual_pull := fun h p _ _ => Region.decode h p
  mute_pull := fun h p _ _ => muted h p
  dual_mute := fun h p _ _ => invisible h p
  readout_dual := fun h p _ _ => Region.encode h p
  dual_add := fun _ _ _ _ => dual_sum
  dual_smul := fun _ _ _ _ _ => dual_scale _
  readout_add := fun _ _ _ => read_sum
  readout_smul := fun _ _ _ => read_scale
  price_dual := fun _ _ _ _ _ => Region.rate
  price_readout := fun h _ _ _ _ => fee h
  adj_dual := fun h p _ _ e _ _ => δdual h p e
  price_transition := fun h p _ _ e => shift h p e
  wf_adj := fun h p _ _ e => wf_shift h p e
  adj_freq := fun h p _ _ e _ t _ => recentred h p e t
  adj_muted := fun h p _ _ e _ t _ => recentred_muted h p e t
  rim_edge := fun h p _ r _ a => (boundary_slice h p r a).1
  rim_dual := fun h p _ r _ a => (boundary_slice h p r a).2
  saw_finer := fun h p => refinement h p

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Box.provideChart

/-!
# Patch symmetries as orthogonal transformations

The choice of coordinates (including angular orientations) permits very
simple frequency action.
-/

section
namespace Orthogonal
open ZoomCalc Rays Set

variable [Zoom]

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def Preserves (m : A → A) := ∀ u v, pairZ (m u) (m v) = pairZ u v

namespace Preserves
variable {m : A → A} (h : Preserves m)
include h

lemma add (x y) : m (x+y) = m x + m y := by
  apply sub_eq_zero.mp
  apply pairZ_self_eq_zero.mp
  simp only [pairZ_sub_left, pairZ_sub_right, pairZ_add_left, pairZ_add_right, h _ _]
  ring

lemma smul (c : K) (x) : m (c • x) = c • m x := by
  apply sub_eq_zero.mp
  apply pairZ_self_eq_zero.mp
  simp only [pairZ_sub_left, pairZ_sub_right, pairZ_smul_left, pairZ_smul_right, h _ _]
  ring

def linear : A →ₗ[K] A where
  toFun := m
  map_add' := h.add
  map_smul' := h.smul

lemma price (q : ℝ) (x) : Price q (m x) ↔ Price q x := by
  rw [← price_pairZ_self, h, price_pairZ_self]

lemma bij : Function.Bijective m := by
  have i : Function.Injective m := fun x y e =>
    Region.ext_pair (fun z => by rw [← h, ← h y, e])
  have : FiniteDimensional K A :=
    .of_injective Cart.coord.toLinearMap Cart.coord.injective
  exact ⟨i, (LinearMap.injective_iff_surjective (f := h.linear)).mp i⟩

variable {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable [LocalTheory]

lemma forward {f : A → KC} (hf : LiftsOn f (tile A)) {ξ}
    (w : WF (fun u => f (m u)) ξ) : WF f (m ξ) := by
  have wf : WF (fun u => f (0 + h.linear u)) ξ := by simp only [zero_add]; exact w
  obtain ⟨η, wη, e⟩ := wf.of_affine hf (fun _ => (h.price ..).mpr) (mem_tile.mpr .zero)
  apply wη.saturate
  refine Cart.price_iff.mpr (fun i => ?_)
  obtain ⟨x, hx⟩ := h.bij.2 (Cart.unit i)
  rw [← pairZ_unit_right, ← hx, pairZ_sub_left, h]
  exact e x ((h.price ..).mp (hx ▸ Cart.price_unit i))

lemma wave {f g : A → KC} (hf : LiftsOn f (tile A))
    (e : EqOn g (fun u => f (m u)) (tile A)) (ξ) :
    WF g ξ ↔ WF f (m ξ) := by
  refine ⟨fun w => h.forward hf (w.congr e), fun w => ?_⟩
  have l := Function.leftInverse_invFun h.bij.1
  have r := Function.rightInverse_invFun h.bij.2
  have i : Preserves (Function.invFun m) := fun x y => by rw [← h, r x, r y]
  have hf' : LiftsOn (fun u => f (m u)) (tile A) :=
    hf.comp (LiftsOn.id.linear h.linear) (fun _ => (h.price ..).mpr)
  rw [← l ξ]
  exact (i.forward hf' (w.congr (fun x _ => congrArg f (r x).symm))).congr e.symm

end Preserves

end
variable {L : K → K} {p : ℝ} {x : KESU}

section
variable {g : KESU → KESU} {m : Patch → Patch} {c : Cov → Cov} {v : View → View}
variable (h : Match L p x g m c v)
include h

variable [LocalTheory] [ChartTheory]

lemma wave {f} (hf : LiftsOn f (patchSet L p (g x))) (ξ) :
    WF (f ∘ g ∘ chart L p x) ξ ↔ WF (f ∘ chart L p (g x)) (m ξ) :=
  let a := chart_lens h.width h.pos (g x)
  Preserves.wave h.pair (hf.comp a.quiet.1 a.maps_tile)
    (fun _ hu => congrArg f (h.chart_eq hu).symm) ξ

lemma detected {f} (hf : LiftsOn f (sensed L p (g x))) (ξ) :
    Saw L p x (f ∘ g) ξ ↔ Saw L p (g x) f (m ξ) := by
  by_cases hr : Rim L p x
  · have r := h.rim_iff.mpr hr
    rw [saw_rim hr, saw_rim r]
    have e (u) : (0, (m u).2) = m (0, u.2) := by
      have b := h.mute_eq u
      rwa [mute, mute, ite_eq_left r, ite_eq_left hr] at b
    have a : (m ξ).1 = 0 ↔ ξ.1 = 0 := by
      have j : m ξ = (0, (m ξ).2) ↔ ξ = (0, ξ.2) := by rw [e, h.bij.1.eq_iff]
      simpa only [Prod.ext_iff, and_true] using j
    rw [a]
    apply and_congr_right
    intro hξ
    let n y := (m (0, y)).2
    have en (y) : (0, n y) = m (0, y) := e _
    have i : Preserves n := by
      intro y z
      have j := h.pair (0, y) (0, z)
      rwa [←en, ←en, pairZ_prod, pairZ_prod, add_right_inj] at j
    have lf : LiftsOn (fun v => f (edge L p (g x) v)) (tile Vec) :=
      hf.comp ((chart_lens h.width h.pos (g x)).quiet.1.comp
          ((LiftsOn.const _).pair LiftsOn.id) (fun _ hu => mem_tile.mpr ⟨.zero, hu⟩))
        (fun _ hu => ⟨adj_edge h.width h.pos hu, fun _ => χ_edge h.width h.pos r hu⟩)
    rw [show (m ξ).2 = n ξ.2 by dsimp [n]; rw [← hξ]]
    refine i.wave lf (fun y hy => congrArg f ?_) _
    rw [edge, edge, en, h.chart_eq (u := (0, y)) ⟨.zero, hy⟩]
  · have r := mt h.rim_iff.mp hr
    rw [saw_not_rim hr, saw_not_rim r]
    exact wave h (hf.mono (fun _ hy => ⟨hy, fun hy' => (r hy').elim⟩)) ξ

end

lemma wave_congr {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {S : Type} [Reps A S]
    {f g : A → KC} (e : EqOn f g (tile A)) (ξ) : WF f ξ ↔ WF g ξ :=
  ⟨fun h => h.congr e, fun h => h.congr e.symm⟩

lemma congr [ChartTheory] (h : Width L) (hp : 0 < p)
    {f g} (e : EqOn f g (sensed L p x)) (ξ) : Saw L p x f ξ ↔ Saw L p x g ξ := by
  by_cases hr : Rim L p x
  · rw [saw_rim hr, saw_rim hr]
    exact and_congr_right fun _ => wave_congr
      (fun _ hu => e ⟨adj_edge h hp hu, fun _ => χ_edge h hp hr hu⟩) _
  rw [saw_not_rim hr, saw_not_rim hr]
  exact wave_congr (fun _ hu => e ⟨adj_chart h hp hu, fun r => (hr r).elim⟩) _

/-! ## Criterion: the chart intertwines an ambient affine isometry and
an orthogonal action on patches. -/

lemma criterion [ChartTheory] [ArcTheory] (h : Width L) (hp : 0 < p)
    {g : KESU → KESU} {m : Patch → Patch} {c : Cov →ₗ[K] Cov} {v : View → View}
    (i : Preserves m)
    (hc : Core L (g x) ↔ Core L x) (hr : Rim L p (g x) ↔ Rim L p x)
    (tan : ∀ {ξ}, Tan x ξ → Tan (g x) (c ξ))
    (hv : ∀ ξ, view L p (g x) (c ξ) = v (view L p x ξ))
    (a : Cov) (ha : ∀ y, amb (g y) = c (amb y) + a)
    (iso : ∀ u w, covEval (c u) (c w) = covEval u w)
    (mu : Rim L p x → ∀ u, (0, (m u).2) = m (0, u.2))
    (e : ∀ u, Price 0 u → chart L p (g x) (m u) = g (chart L p x u)) :
    Match L p x g m c v := by
  have f := chart_lens h hp x
  have b := chart_lens h hp (g x)
  have z : m 0 = 0 := map_zero i.linear
  have d (w) : difZ (amb ∘ chart L p (g x)) 0 (m w) =
      c (difZ (amb ∘ chart L p x) 0 w) := by
    have d : HasDifZ m 0 w (m w) := HasDifZ.id.linear i.linear
    have t := d.comp (Region.fluency b (by rw [z]; exact mem_disc_self))
    rw [z] at t
    have s := (((Region.fluency f mem_disc_self).hasDifZ w).linear c).add (.const a)
    rw [add_zero] at s
    refine (t.congr ?_).uniq s
    filter_upwards [disc_mem_nhdsZ 0] with u hu
    simp only [mem_disc, sub_zero] at hu
    rw [Function.comp_apply, e u hu.price, ha]
    rfl
  have pu {ξ} (hξ : Tan x ξ) : pull L p (g x) (c ξ) = m (pull L p x ξ) := by
    apply Region.ext_pair
    intro u
    obtain ⟨w, rfl⟩ := i.bij.2 u
    rw [i, ←freqAt_zero h hp (tan hξ), ←freqAt_zero h hp hξ,
      b.pair_freqAt mem_disc_self, f.pair_freqAt mem_disc_self, d, iso]
  refine ⟨h, hp, i.add, i.smul, i, i.price, i.bij, hc, hr, e _, ?_, tan, pu, ?_⟩
  · intro u
    by_cases r : Rim L p x
    · rw [mute, mute, ite_eq_left r, ite_eq_left (hr.mpr r)]
      exact mu r u
    rw [mute, mute, ite_eq_right r, ite_eq_right (mt hr.mp r)]
  · intro u
    obtain ⟨ξ, hξ, rfl⟩ := exists_pull h hp x u
    rw [←pu hξ, dual_pull h hp (tan hξ), dual_pull h hp hξ, hv]

lemma via_inverse [ChartTheory] (h : Width L) (hp : 0 < p)
    {g : KESU → KESU} {m : Patch → Patch}
    (adj : ∀ {y}, Adj L p x y → Adj L p (g x) (g y))
    (e : ∀ y, inChart L p (g x) (g y) = m (inChart L p x y))
    (u : Patch) (hu : Price 0 u) : chart L p (g x) (m u) = g (chart L p x u) := by
  have d := (chart_lens h hp (g x)).right_patch (adj (adj_chart h hp hu))
  rwa [e, (chart_lens h hp x).left_tile hu] at d

/-! ## Shifts -/
lemma shift [ChartTheory] [ArcTheory] (h : Width L) (hp : 0 < p) {t} (ht : K.sin t = 0) (x) :
    Match L p x (KESU.shift t) id id id := by
  refine criterion (c := LinearMap.id) h hp (fun _ _ => rfl)
    (core_shift h ht) (rim_shift h ht) (fun h => h) (view_shift h ht p x) (t, 0)
    (fun y => Prod.ext rfl (add_zero _).symm) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  refine via_inverse h hp (fun a => a.shift h ht) (fun y => ?_)
  have f (z : KESU) : (KESU.shift t z).1 = z.1+t := rfl
  simp only [id_eq]
  by_cases c : Core L x
  · rw [inChart_core c, inChart_core ((core_shift h ht).mpr c)]
    simp only [cartIn, f, spanAt, h.add_of_sin_zero _ ht, add_sub_add_right_eq_sub]
    rfl
  by_cases r : Rim L p x
  · rw [inChart_rim h hp r, inChart_rim h hp ((rim_shift h ht).mpr r)]
    simp only [rimIn, f, spanAt, mid_shift, h.add_of_sin_zero _ ht, add_sub_add_right_eq_sub]
    rfl
  rw [inChart_polar c r, inChart_polar (mt (core_shift h ht).mp c) (mt (rim_shift h ht).mp r)]
  simp only [polarIn, co_shift, spanAt, h.add_of_sin_zero _ ht, add_sub_add_right_eq_sub]
  rfl

lemma forward_shift [ChartTheory] [ArcTheory] (h : Width L) (hp : 0 < p) {t} (ht : K.sin t = 0)
    (x f ξ) : Saw L p x (f ∘ KESU.shift t) ξ ↔ Saw L p (KESU.shift t x) f ξ := by
  have g := shift h hp ht x
  by_cases hr : Rim L p x
  · rw [saw_rim hr, saw_rim (g.rim_iff.mpr hr)]
    exact and_congr_right fun _ => wave_congr
      (fun y hu => congrArg f (g.chart_eq (u := (0, y)) ⟨.zero, hu⟩).symm) _
  rw [saw_not_rim hr, saw_not_rim (mt g.rim_iff.mp hr)]
  exact wave_congr (fun _ hu => congrArg f (g.chart_eq hu).symm) _

/-! ## Mirror -/

lemma mirror_ortho : Preserves (mirrorPatch L p x) := by
  intro u v
  rw [Region.pair_patch, Region.pair_patch]
  unfold mirrorPatch
  split_ifs with c
  · rfl
  · simp
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
    dot_n (s_ne c), smul_eq_mul]
  rw [dotProduct_comm u.2 (n x)]
  ring

lemma mirror [ChartTheory] [ArcTheory] (h : Width L) (hp : 0 < p) (x) :
    Match L p x KESU.mirror (mirrorPatch L p x) mirrorCov mirrorView := by
  refine criterion h hp mirror_ortho core_mirror rim_mirror Tan.mirror
    (view_mirror h p x) 0 (fun _ => (add_zero _).symm)
    (by simp only [covEval, mirror_fst, mirror_snd, dot_mirror, implies_true])
    (by intro r u; simp [mirrorPatch, r, r.not_core h hp]) ?_
  refine via_inverse h hp (fun a => a.mirror h) (fun y => ?_)
  by_cases c : Core L x
  · rw [inChart_core c, inChart_core (core_mirror.mpr c), mirrorPatch, ite_eq_left c]
    simp only [cartIn, KESU.mirror, KS3.xyz_mirror]
  by_cases r : Rim L p x
  · rw [inChart_rim h hp r, inChart_rim h hp (rim_mirror.mpr r), mirrorPatch, ite_eq_right c, ite_eq_left r]
    simp only [rimIn, χ_mirror, n_mirror]
    rw [show K.pi - χ y - (K.pi - χ x) = -(χ y - χ x) by ring, neg_div]
    rfl
  rw [inChart_polar c r, inChart_polar (mt core_mirror.mp c) (mt rim_mirror.mp r),
    mirrorPatch, ite_eq_right c, ite_eq_right r]
  simp only [polarIn, spanAt, h.co_mirror]
  simp only [co_mirror, n_mirror, sub_sub_sub_cancel_right, Dir.neg_minus, Dir.neg_plus,
    dotProduct_add, dotProduct_smul, dot_n (s_ne c), dot_diffN, smul_eq_mul,
    mul_one, mul_zero, add_zero]
  rw [sub_smul]
  congr 1
  abel

/-! ## Inversion -/

lemma inv_ortho : Preserves (inversionPatch L x) := by
  intro u v
  rw [Region.pair_patch, Region.pair_patch]
  unfold inversionPatch
  split_ifs with c
  · simp [dotProduct_neg, neg_dotProduct]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    dot_n (s_ne c), smul_eq_mul]
  rw [dotProduct_comm u.2 (n x)]
  ring

lemma inversion [ChartTheory] [ArcTheory] (h : Width L) (hp : 0 < p) (x) :
    Match L p x KESU.inversion (inversionPatch L x) inversionCov inversionView := by
  refine criterion h hp inv_ortho core_inversion rim_inversion Tan.inversion
    (view_inversion L p x) 0 (fun _ => (add_zero _).symm)
    (by simp only [covEval, inversion_fst, inversion_snd, dot_inversion, implies_true])
    (fun _ _ => rfl) ?_
  refine via_inverse h hp (fun a => a.inversion h) (fun y => ?_)
  have f (z : KESU) : z.inversion.1 = z.1 := rfl
  by_cases c : Core L x
  · have s (z : KESU) : KS3.xyz z.inversion.2 = -KS3.xyz z.2 := im_inversion _
    rw [inChart_core c, inChart_core (core_inversion.mpr c), inversionPatch, ite_eq_left c]
    simp [cartIn, f, s, smul_sub]
    abel
  have e (t a : K) :
      (t, a • n x.inversion + (mon p)⁻¹ • diffN (n x.inversion) (n y.inversion)) =
      inversionPatch L x (t, a • n x + (mon p)⁻¹ • diffN (n x) (n y)) := by
    have d (a b) : diffN (-a) (-b) = diffN a b := by
      simp [diffN, kcross3_neg, neg_kcross3, dotProduct_neg, neg_dotProduct]
    rw [inversionPatch, ite_eq_right c]
    simp only [n_inversion, d, dotProduct_add, dotProduct_smul, dot_n (s_ne c), dot_diffN,
      smul_eq_mul, mul_one, mul_zero, add_zero, smul_neg, two_mul, add_smul]
    congr 1
    abel
  by_cases r : Rim L p x
  · rw [inChart_rim h hp r, inChart_rim h hp (rim_inversion.mpr r)]
    simp only [rimIn, χ_inversion]
    exact e _ _
  rw [inChart_polar c r, inChart_polar (mt core_inversion.mp c) (mt rim_inversion.mp r)]
  simp only [polarIn, co_inversion]
  exact e _ _

end Orthogonal
end

section

open ZoomCalc

theorem provideSymm [LocalTheory] [ChartTheory] [ArcTheory] : SymmTheory where
  match_shift h p ht := Orthogonal.shift h p ht
  match_inversion := Orthogonal.inversion
  match_mirror := Orthogonal.mirror
  wf_iff h _ hf := Orthogonal.wave h hf
  saw_iff h _ hf := Orthogonal.detected h hf
  saw_congr h p _ _ _ e := Orthogonal.congr h p e
  saw_shift h p ht := Orthogonal.forward_shift h p ht

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Box.provideSymm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
