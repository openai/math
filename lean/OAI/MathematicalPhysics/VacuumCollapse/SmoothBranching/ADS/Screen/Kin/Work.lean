module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Pure

/-!
# Work identity at the screen

* Transfer of the skin term between cabin and lab.
* Compatibility of bare work: transport a surface current and test
  with infinitesimal gauge vectors (also using the general testing
  lemmas of `Pure`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Ext Filter
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

open Cal Ext.EE.Spot WAction.Skin Surf AxK
open Bridge hiding srad

variable [GenericTheory] [ElemTheory] [ArcTheory] [KmanTheory] [Cal.ZoomTheory]
  [AxK.Theory] [WAction.Skin.Theory] [IntegrationTheory] [KBridgeTheory]
  [TorusAPI.SpaceTheory] [TorusAPI.HaarTheory]
  [LinearTheory] [EE.Theory] [WAction.Theory] [ADS.Collar.Theory]

namespace Work

/-! ## Exact radial coordinate changes -/

lemma same_form : Lab.conormal = conormal := by
  funext x i
  unfold Lab.conormal conormal dr
  rw [Bridge.srad, neg_smul]
  induction i using Fin.cases <;> simp
  rfl

variable {x : KV 4}

lemma touch {φ : KV 4 → KV 4} {d : K} (hd : 0 < d) (he : ∀ y, srad (φ y) = d * srad y)
    (hx : 0 < srad x) (hm : niceV φ x) :
    Touch conormal conormal φ d x := by
  have k (y) (hy : 0 < srad y) (hn : niceV φ y) :
      (Jac φ y)ᵀ *ᵥ conormal (φ y) = d • conormal y := by
    rw [conormal, conormal, Matrix.mulVec_neg, smul_neg]
    congr 1; funext i
    have p : 0 < srad (φ y) := (he y).symm ▸ mul_pos hd hy
    have t := D_comp (nice_rad p) hn i
    simp only [D_srad p] at t
    rw [funext he, D_const_mul d (nice_rad hy), D_srad hy] at t
    exact t.symm
  refine ⟨k x hx hm, fun {v w} _ _ => ?_⟩
  let V y := (Jac φ y)ᵀ *ᵥ conormal (φ y)
  have e : Jac V x = d • Jac conormal x := by
    ext i j
    change Cal.D j (fun y => V y i) x = d * (Cal.D j (fun y => conormal y i) x)
    rw [← D_const_mul d (formNice hx i)]
    symm
    apply D_congr ((nice_const d).mul (formNice hx i))
    have r : ∀ᶠ y in hood x, 0 < srad y := by rw [hood_zoom]; exact radial_pos hx
    filter_upwards [r, hm.eventually] with y p n
    exact congrFun (k y p n).symm i
  rw [e, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma face_rad (t n) : srad (face t n) = 3 := by
  rw [Bridge.srad, face, ksp_ktx, krad_smul, KSph.krad_val, mul_one, abs_of_pos (by norm_num)]

lemma on_mem (hx : srad x = 3) : x ∈ cabin :=
  ⟨hx.ge, by rw [hx]; norm_num⟩

lemma face_mem (t n) : face t n ∈ cabin := on_mem (face_rad t n)

lemma soft_cabin {P} {f} (h : Neat P f) (hx : x ∈ cabin) : Soft f.1 x :=
  ⟨h.bulk.smooth.mono (Set.singleton_subset_iff.mpr hx),
    shell_symm (a := 3) (b := 4) (by norm_num) (by norm_num)
      (shell_cabin.symm ▸ hx) (cabin_hol h hx) (shell_cabin.symm ▸ h.sym)⟩

/-! ## Periodic family regularity -/

lemma translate (t : K) (x) : shiftT t x = x + ktx t 0 := by
  funext i
  induction i using Fin.cases
  · rfl
  · rw [Pi.add_apply, ktx_succ, Pi.zero_apply, add_zero]
    simp [shiftT]; rfl

lemma shifted (t : K) (hx : x ∈ cabin) : shiftT t x ∈ cabin := by
  rw [← shell_cabin] at *
  exact shift_shell t hx

lemma ball_shifted (t : K) {q : ℝ} :
    Set.MapsTo (shiftT t) (kBall q x) (kBall q (shiftT t x)) := by
  intro y hy
  change High _ (_ - _)
  rw [translate, translate, add_sub_add_right_eq_sub]
  exact hy

lemma jac_shifted (t x) : niceV (shiftT t) x ∧ Jac (shiftT t) x = 1 := by
  rw [funext (translate t)]
  constructor
  · exact fun i => (nice_proj i).add (nice_const _)
  · ext i j
    change Cal.D j (fun y => y i + ktx t 0 i) x = _
    rw [D_add (nice_proj _) (nice_const _), D_proj, D_const, add_zero, Matrix.one_apply]
    simp [eq_comm]

lemma compact_slab (P : K) {r} :
    CompactZ {x | x ∈ shell 3 r ∧ x 0 ∈ Set.Icc 0 P} := by
  let f : K × KV 3 → KV 4 := fun a => ktx a.1 a.2
  have e : {x | x ∈ shell 3 r ∧ x 0 ∈ Set.Icc 0 P} = f '' (Set.Icc 0 P ×ˢ belt 3 r) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨(x 0, ksp x), ⟨h, hx⟩, ktx_ksp _⟩
    · rintro ⟨⟨t, y⟩, ⟨h, hx⟩, rfl⟩
      exact ⟨by rw [shell_iff, Bridge.srad, show f _ = ktx t y from rfl, ksp_ktx]; exact hx, h⟩
  rw [e]
  exact ((KModel.compactZ_Icc _ _).prod (belt_compact (by norm_num))).image
    (lifts_tx (.fst .id) (.snd .id))

variable {P j : K}

lemma step (hP : 0 < P) (t : K) : ∃ j, IntK j ∧ t + P*j ∈ Set.Icc 0 P := by
  obtain ⟨j, hj, h, k⟩ := IntK.exists_floor (t / P)
  rw [le_div_iff₀ hP] at h
  rw [div_lt_iff₀ hP] at k
  exact ⟨-j, hj.neg, by linarith only [h], by linarith only [k]⟩

lemma per_ball {q} {f : Inn} (hf : RegularZ q f cabin) (h : PerF P f) (hj : IntK j)
    (hx : x ∈ cabin) :
    Set.EqOn (fun y => f (shiftT (P*j) y)) f (disc q x) := by
  apply shell_eq (a := 3) (b := 4) (by norm_num) (by norm_num)
    (shell_cabin.symm ▸ hx) _ (hf.hol x hx)
  · intro y hy
    exact h _ (shell_cabin ▸ hy.1) _ hj
  · apply (hf.hol _ (shifted (P*j) hx)).comp _ (ball_shifted _)
    rw [funext (translate (P*j))]
    exact fun _ ha _ => ha.add (.const _)

lemma per_germ {c} (h : Neat P c) (hj : IntK j) (hx : x ∈ cabin) :
    ∀ᶠ y in nhdsZ x, c.1 (shiftT (P*j) y) = c.1 y := by
  obtain ⟨q, hf⟩ := h.bulk.smooth
  filter_upwards [disc_mem_nhdsZ q] with y hy using per_ball hf h.bulk.per hj hx hy

lemma discs {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {s : Set A} {x : A}
    (h : s ∈ nhdsZ x) : ∀ᶠ q in atTop, disc q x ⊆ s :=
  let ⟨_, a⟩ := mem_nhdsZ_iff.mp h
  (eventually_ge_atTop _).mono fun _ k _ hy => a _ ((mem_disc.mp hy).mono k).price

def front : Set (KV 4) := {x | srad x = 3}

lemma front_shell : front = shell 3 3 := Set.ext fun _ => by
  rw [shell_iff]; exact (le_antisymm_iff.trans and_comm)

lemma faceRange_front : faceRange Set.univ = {0} ×ˢ front := by
  unfold faceRange; congr 1
  ext x
  constructor
  · rintro ⟨t, _, n, rfl⟩
    exact face_rad _ _
  · intro hx
    change srad x = 3 at hx
    rw [Bridge.srad] at hx
    have hn : ksp x ≠ 0 := by intro e; rw [e, krad_zero] at hx; norm_num at hx
    refine ⟨x 0, trivial, KSph.toSph (ksp x), ?_⟩
    rw [face, KSph.val_toSph hn, hx, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul, ktx_ksp]

/-- Everywhere in the cabin. -/
def Holding (g : Inn) : Prop :=
  (∀ x ∈ cabin, (g x).det ≠ 0) ∧ (∀ x ∈ front, lsq g conormal x ≠ 0)

structure Strip (P : K) (g : K → Inn) : Prop where
  pos : 0 < P
  sm : SmoothZ (Function.uncurry g) ({0} ×ˢ cabin)
  per : ∀ᶠ z in nhdsZ 0, PerF P (g z)
  holds : Holding (g 0)

namespace Strip
variable {g : K → Inn} (h : Strip P g)
include h

lemma wrap {r} (hr : shell 3 r ⊆ cabin) :
    Wrap ({0} ×ˢ shell 3 r) (fun p => (g p.1 p.2, conormal p.2)) := by
  refine ⟨_, fun _ e => ⟨e.1, e.2.1⟩, (CompactZ.singleton 0).prod (compact_slab P), ?_⟩
  filter_upwards [h.sm.eventually, discs h.per] with q sm k
  rintro ⟨z, x⟩ ⟨(e : z = 0), hx⟩
  subst z
  obtain ⟨j, hj, l⟩ := step h.pos (x 0)
  let Y := shiftT (P*j) x
  have n (y) : conormal y = conormal (shiftT (P*j) y) := by
    rw [conormal, conormal, dr, dr, shift_rad, shiftT, ksp_ktx]
  refine ⟨(0, Y), ⟨rfl, shift_shell _ hx, l⟩, Prod.ext ((k mem_disc_self) x (hr hx) j hj).symm (n x), ?_⟩
  rintro ⟨z, y⟩ a
  obtain ⟨az, ay⟩ := mem_kBall_prod.mp a
  have s : RegularZ q (g z) cabin := sm.thick.right (fun y hy =>
    ⟨(0, y), ⟨rfl, hy⟩, mem_kBall_prod.mpr ⟨az, mem_kBall⟩⟩)
  exact ⟨(z, shiftT (P*j) y), mem_kBall_prod.mpr ⟨az, ball_shifted _ ay⟩,
    Prod.ext (per_ball s (k az) hj (hr hx) ay).symm (n y)⟩

lemma medium : Medium ({0} ×ˢ cabin) g where
  sm := h.sm
  det := by
    rintro ⟨z, x⟩ ⟨(e : z = 0), hx⟩
    subst z; exact h.holds.1 x hx
  wrap := by
    rw [← shell_cabin]
    exact (h.wrap shell_cabin.subset).post Prod.fst

lemma sheet : Sheet ({0} ×ˢ front) g conormal where
  sm := h.sm.mono fun _ e => ⟨e.1, on_mem e.2⟩
  det _ e := h.medium.det _ ⟨e.1, on_mem e.2⟩
  nonnull := by
    rintro ⟨z, x⟩ ⟨(e : z = 0), hx⟩
    subst z; exact h.holds.2 x hx
  form :=
    let ⟨p, hp⟩ := exists_low (by norm_num : (3 : K) ≠ 0)
    (formSm (u := front) (p := p) fun _ (e : srad _ = 3) => by rw [e]; exact hp).pre_snd (fun _ e => e.2)
  wrap := by
    rw [front_shell]
    exact h.wrap (front_shell ▸ (fun _ e => on_mem e))

lemma faces : Sheet (faceRange Set.univ) g conormal := faceRange_front.symm ▸ h.sheet

lemma stays : ∀ᶠ z in nhdsZ 0, Holding (g z) := h.medium.nz.and h.sheet.nz

end Strip

variable {c f k : Pair}

lemma Holding.ripe (h : Holding c.1) (hc : Neat P c) (hx : x ∈ front) : Ripe c.1 x :=
  ⟨soft_cabin hc (on_mem hx), (show srad x = 3 from hx).symm ▸ (by norm_num),
    h.1 x (on_mem hx), h.2 x hx⟩

lemma strip_line (hP : 0 < P) (h : Holding c.1) (hc : Neat P c) (hf : Neat P f) :
    Strip P (fun z => c.1 + z • f.1) where
  pos := hP
  holds := by simpa
  sm := (hc.bulk.smooth.pre_snd (fun _ e => e.2)).add
    (.smul (.fst .id') (hf.bulk.smooth.pre_snd (fun _ e => e.2)))
  per := .of_forall fun z x hx j hj => by
    simp only [Pi.add_apply, Pi.smul_apply, hc.bulk.per x hx j hj, hf.bulk.per x hx j hj]

lemma strip_const (hP : 0 < P) (h : Holding c.1) (hc : Neat P c) :
    Strip P (fun _ => c.1) :=
  ⟨hP, hc.bulk.smooth.pre_snd (fun _ e => e.2), .of_forall fun _ => hc.bulk.per, h⟩

/-! ## Unadjusted skin work -/

def traction (g h : Inn) (y : KV 4) := dMom (vol g) g conormal h y

def punch (g h j : Inn) (t : K) (n : KS2) :=
  EE.pair (traction g h (face t n)) (j (face t n))

section
variable (h : Holding c.1) (hc : Neat P c) (hf : Neat P f)
include h hc hf

lemma punch_lifts (hP : 0 < P) (hk : Neat P k) : Lifts (Function.uncurry (punch c.1 f.1 k.1)) := by
  have t := (strip_line hP h hc hf).sheet
  have s : LiftsOn (traction c.1 f.1) front :=
    (varSm t.momSm).liftsOn.congr fun _ hx =>
      ((h.ripe hc hx).momHas (soft_cabin hf (on_mem hx))).difZ
  have j := hk.bulk.smooth.liftsOn.mono (show front ⊆ cabin from fun _ => on_mem)
  exact (ee_lifts s j).comp tightFace.smoothZ.liftsOn (fun _ _ => face_rad _ _)

lemma traction_per (hj : IntK j) (hx : x ∈ front) :
    traction c.1 f.1 (shiftT (P*j) x) = traction c.1 f.1 x := by
  let t := P*j
  have hy : shiftT t x ∈ front := (shift_rad _ _).trans hx
  have e {q} (hq : Neat P q) :
      ∀ᶠ y in nhdsZ x, q.1 y = (1 : K)^2 • ((Jac (shiftT t) y)ᵀ * q.1 (shiftT t y) * Jac (shiftT t) y) :=
    (per_germ hq hj (on_mem hx)).mono fun y l => by
      rw [(jac_shifted _ _).2]; simpa using l.symm
  obtain ⟨n, d⟩ := jac_shifted t x
  have u := touch one_pos (fun y => by rw [one_mul, shift_rad]) (h.ripe hc hx).radius n
  have r := Ripe.dmom_transfer n (by simp [d]) one_pos one_pos u (h.ripe hc hy) (h.ripe hc hx)
    (soft_cabin hf (on_mem hy)) (soft_cabin hf (on_mem hx)) (e hc) (e hf)
  simpa [d, traction] using r.symm

lemma punch_per (hk : Neat P k) (t n) :
    punch c.1 f.1 k.1 (t+P) n = punch c.1 f.1 k.1 t n := by
  have e : face (t+P) n = shiftT (P*1) (face t n) := by simp [face, shiftT]
  rw [punch, e, traction_per h hc hf IntK.one (face_rad _ _), hk.bulk.per _ (face_mem _ _) _ IntK.one]
  rfl

end

/-! ## Holding in the lab -/

section

variable {m : K} {Q : KMat 3 3} (H : Seating m Q) (hm : 2*m < 1)

lemma phys_length (g : LabTen) (y) :
    lsq (phys g 0) conormal y = kZ y ^ 2 * lsq (g 0) conormal y := by
  rw [lsq, w, phys, WAction.phys, minv_scale, inv_inv, Matrix.smul_mulVec, dotProduct_smul]
  rfl

include H

lemma jac_lab (y) : (Jac (toLab m Q) y).det = m^4 / 8 := by
  rw [← jac_self, H.jac_det]

lemma jac_pos (y) : 0 < (Jac (toLab m Q) y).det := by rw [← jac_self]; exact H.jac_pos _

lemma lab_eq (g y) :
    inner m Q g y = m⁻¹ ^2 • ((Jac (toLab m Q) y)ᵀ * phys g 0 (toLab m Q y) * Jac (toLab m Q) y) := by
  rw [H.covector, ← jac_self, inv_pow]; rfl

lemma touch_lab (hx : x ∈ front) : Touch conormal conormal (toLab m Q) (m/2) x :=
  touch (half_pos H.pos) H.lab_srad ((show srad x = 3 from hx).symm ▸ (by norm_num)) (H.chart _).nice

lemma edge (hx : x ∈ front) : srad (toLab m Q x) = 3/2*m := by
  rw [H.lab_srad, show srad x = 3 from hx]; ring

lemma edge_cabin (hx : x ∈ front) : toLab m Q x ∈ cabinShell m :=
  (H.lab_mem _).mpr (on_mem hx)

lemma lab_low : 0 < 3/2*m := mul_pos (by norm_num) H.pos

include hm

variable {σ : Speed} {G : LabTen} (h : FitG σ (3/2*m) G)
include h

lemma det (y) (hy : y ∈ cabinShell m) : (G 0 y).det ≠ 0 :=
  h.det 0 y (cabin_sub hm hy)

lemma length_ne (hx : x ∈ front) : lsq (phys G 0) conormal (toLab m Q x) ≠ 0 := by
  have t := h.timelike (lab_low H) 0 _ (shell_iff.mpr ⟨(edge H hx).ge, (edge H hx).le⟩)
  rw [same_form] at t
  rw [phys_length]
  exact mul_ne_zero (pow_ne_zero _ (z_ne hm (edge_cabin H hx))) t.ne'

lemma holds : Holding (inner m Q G) := by
  constructor
  · intro y hy
    have l := (H.lab_mem _).mpr hy
    rw [H.det_inner]
    exact div_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ (z_ne hm l))) (det H hm h _ l)) (by norm_num)
  intro y hy
  have e := lsq_pull (jac_pos H y).ne' (lab_eq H G y) (touch_lab H hy).value
  intro z; rw [z, mul_zero] at e
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (inv_ne_zero H.pos.ne'))) (length_ne H hm h hy) e.symm

omit h

variable {G J L : LabTen} {a b d : Dials} {ν : Phase}

def stampedMetric (ν : Phase) (g : LabTen) (θ : Phase) :=
  stamp ν (phys g) θ

lemma agrees (hg : NeatB m (G, a)) (hx : x ∈ front) (ν θ) :
    stampedMetric ν G θ =ᶠ[nhdsZ (toLab m Q x)] phys G 0 :=
  ((neat_calm H hm hg ν (edge_cabin H hx)).neutral θ).mono fun y e =>
    congrArg ((kZ y ^2)⁻¹ • ·) e

lemma stamped_soft (hg : NeatB m (G, a)) (hx : x ∈ front) (ν θ) :
    Soft (stampedMetric ν G θ) (toLab m Q x) := by
  let t := toLab m Q x
  have ht := edge_cabin H hx
  have e := (agrees H hm hg hx ν θ).symm
  obtain ⟨q, w⟩ := (discs e).exists
  have s : SmoothZ (phys G 0) {t} :=
    ((z_inv (lab_low H).le hm).mono (Set.singleton_subset_iff.mpr ht)).smul
      (hg.smooth.smooth.right (fun _ (f : _ = t) => ⟨trivial, f.symm ▸ cabin_sub hm ht⟩))
  refine ⟨s.congr (r := q) ?_, ?_⟩
  · rintro y ⟨x, (j : x = t), hy⟩
    subst x; exact w hy
  · filter_upwards [(neat_calm H hm hg ν ht).symm, e] with y hy l
    rw [← l]
    exact hy.smul _

lemma stamped_pull (hg : NeatB m (G, a)) (hx : x ∈ front) (ν θ) :
    ∀ᶠ y in nhdsZ x, inner m Q G y =
      m⁻¹^2 • ((Jac (toLab m Q) y)ᵀ * stampedMetric ν G θ (toLab m Q y) * Jac (toLab m Q) y) := by
  have t : Tendsto (toLab m Q) (nhdsZ x) (nhdsZ (toLab m Q x)) := by
    exact (niceV_zoom.mp (H.chart x).nice).contAtZ.tendsto
  filter_upwards [t.eventually (agrees H hm hg hx ν θ)] with y e
  rw [e, lab_eq H]

variable (hg : NeatB m (G, a)) (fg : FitG σ (3/2*m) G)
include hg fg

lemma stamped_ripe (hx : x ∈ front) (ν θ) :
    Ripe (stampedMetric ν G θ) (toLab m Q x) := by
  have e := hood_self (agrees H hm hg hx ν θ)
  refine ⟨stamped_soft H hm hg hx ν θ, (edge H hx).symm ▸ lab_low H, ?_, ?_⟩
  · rw [e, phys, WAction.phys, Matrix.det_smul]
    have t := edge_cabin H hx
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ (z_ne hm t)))) (det H hm fg _ t)
  · rw [lsq, w, e]
    exact length_ne H hm fg hx

variable (hj : NeatB m (J, b)) (hl : NeatB m (L, d))
include hj

lemma transmits (hx : x ∈ front) (ν θ) :
    Jac (toLab m Q) x * traction (inner m Q G) (inner m Q J) x * (Jac (toLab m Q) x)ᵀ =
      (m^3/4) • linMomIn ν G J θ (toLab m Q x) := by
  let t := θ - toLab m Q x 0 • ν
  have n : Ripe (inner m Q G) x :=
    Holding.ripe (c := dome m Q G a) (holds H hm fg) (dome_neat H hm hg).1 hx
  have h := Ripe.dmom_transfer (H' := inner m Q J) (H.chart _).nice (jac_pos H x).ne' (inv_pos.mpr H.pos)
    (half_pos H.pos) (touch_lab H hx) (stamped_ripe H hm hg fg hx ν t) n
    (stamped_soft H hm hj hx ν t) (soft_cabin (dome_neat H hm hj).1 (on_mem hx))
    (stamped_pull H hm hg hx ν t) (stamped_pull H hm hj hx ν t)
  rw [abs_of_pos (jac_pos H _), jac_lab H, show m^4/8/(m/2) = m^3/4 by field_simp [H.pos.ne']; norm_num] at h
  rw [linMomIn, same_form]; exact h

include hl

lemma point (ν θ t n) :
    EE.pair (linMomIn ν G J θ (toLab m Q (face t n))) (phys L θ (toLab m Q (face t n))) =
      4/m * punch (inner m Q G) (inner m Q J) (inner m Q L) t n := by
  have l : phys L θ (toLab m Q (face t n)) = phys L 0 (toLab m Q (face t n)) :=
    congrArg ((kZ _ ^2)⁻¹ • ·) (hl.neutral θ _ (edge_cabin H (face_rad t n)))
  rw [l, punch, lab_eq H L, pair_smul_right, pair_transfer,
    transmits H hm hg fg hj (face_rad t n) ν θ, Surf.pair_smul]
  field_simp [H.pos.ne']

lemma skin_work (ν) :
    skin (3/2*m) (fun θ x => EE.pair (linMomIn ν G J θ x) (phys L θ x)) =
      2*m^2 * ∫ᶻ t in 0..K.pi/m, ∫ᶻ n, 9*punch (inner m Q G) (inner m Q J) (inner m Q L) t n ∂kArea2 := by
  have h : Holding (dome m Q G a).1 := holds H hm fg
  have ng := (dome_neat H hm hg).1
  have nj := (dome_neat H hm hj).1
  have nl := (dome_neat H hm hl).1
  rw [show 3/2*m = m/2*3 by ring, skin_compare H 3 (4/m)
      (punch_lifts h ng nj (div_pos K.pi_pos H.pos) nl) (punch_per h ng nj nl) (point H hm hg fg hj hl ν)]
  simp only [integralZ_const_mul, dome]
  field_simp [H.pos.ne']
  ring

end

/-! ## The bulk density term on strips -/

def bulkField (Λ : K) (g : Inn) : Inn := density Λ (vol g) g

def bulkVar (Λ : K) (g h : Inn) : Inn := linDensity Λ (vol g) g h

private def smoothRel (s : Set (K × KV 4)) : EE.Rel K (K × KV 4 → K) where
  r _ _ b := SmoothZ b s
  mono h _ := h
  add := SmoothZ.add
  mul := SmoothZ.mul
  neg := SmoothZ.neg
  zero := .const 0
  one := .const 1
  half := .const EE.half

variable (Λ : K)

lemma bulk_smooth {s} {g} (h : Medium s g) :
    SmoothZ (fun p => bulkField Λ (g p.1) p.2) s := by
  have d := dmSm h.sm
  apply SmoothZ.matrix
  exact (smoothRel s).density_pi (p := 0) (Λ := 0) (μ := 0) (g := 0) (u := 0) (dg := 0) (ddg := 0)
    (Λ' := fun _ => Λ) (μ' := fun p => vol (g p.1) p.2)
    (g' := Function.uncurry g) (u' := fun p => (g p.1 p.2)⁻¹)
    (dg' := fun p => dm (g p.1) p.2) (ddg' := fun p => ddm (g p.1) p.2)
    (SmoothZ.const Λ) h.volume h.sm.entry h.inverse.entry (fun i => (d.apply i).entry)
    (fun i j => ((dmSm (g := fun z y => dm (g z) y j) (d.apply j)).apply i).entry)

lemma cabin_symm (hc : Neat P c) (hx : x ∈ cabin) : IsSymmAt c.1 x :=
  ⟨cabin_nice hc hx, (soft_cabin hc hx).symm⟩

lemma bulk_sym (hc : Neat P c) : SymF (bulkField Λ c.1) :=
  fun _ hx => (cabin_symm hc hx).density_isSymm _ _

lemma cabin_metric (hc : Neat P c) (h : Holding c.1) (hx : x ∈ cabin) :
    IsMetricAt c.1 x :=
  ⟨cabin_nice hc hx, (soft_cabin hc hx).symm, h.1 x hx⟩

lemma bulk_neat (hP : 0 < P) (hc : Neat P c) (h : Holding c.1) :
    NeatF P (bulkField Λ c.1) := by
  refine ⟨(bulk_smooth Λ (strip_const hP h hc).medium).right (fun _ e => ⟨rfl, e⟩), ?_⟩
  intro x hx j hj
  let φ := shiftT (P*j)
  have l y : EE.Spot.jac K φ y = 1 := by rw [jac_self]; exact (jac_shifted _ _).2
  have r : IsChartAt φ x :=
    ⟨(jac_shifted _ _).1, by rw [(jac_shifted _ _).2]; simp⟩
  have e : c.1 =ᶠ[hood x] EE.Spot.pull φ c.1 := by
    rw [hood_zoom]
    filter_upwards [per_germ hc hj hx] with y w
    rw [EE.Spot.pull, EE.pull, l]
    simpa using w.symm
  have h0 := r.density_pull (cabin_metric hc h (shifted (P*j) hx)) Λ (vol c.1)
    (ν := vol c.1) (by rw [l, Matrix.det_one, one_mul, vol, vol, hc.bulk.per x hx j hj])
  have k := cabin_nice hc hx
  rw [density, ← ddm_congr k e, ← dm_congr k e, ← hood_self e, pullDen, l] at h0
  simpa [bulkField, density] using h0.symm

lemma bulk_div (hc : Neat P c) (h : Holding c.1) (hx : x ∈ cabin) :
    divDen c.1 (bulkField Λ c.1) x = 0 :=
  let k := cabin_metric hc h hx
  k.divDen_density Λ k.isVolumeAt

end Work

/-! ## Ward identity at the screen -/

namespace BaseWork

open Work Face Rock
open Matrix

variable [AFTheory] [SS.ToolsTheory] [WidthTheory] [KShellTheory]

/-- Regular configuration for computing bare work. -/
structure Active (p : Pilot) (P : K) (c : Pair) : Prop where
  shape : p.Shape
  pos : 0 < P
  neat : Neat P c
  hold : Holding c.1

variable {p : Pilot} {P : K} {c : Pair}

lemma mild (q : Neat P c) (T) : Gentle T c.1 :=
  ⟨q.bulk.smooth.mono (by rintro _ ⟨n, rfl⟩; exact face_mem ..),
    fun n => (soft_cabin q (face_mem T n)).symm⟩

lemma Active.clear (m : Active p P c) (T) : Clear T c.1 :=
  ⟨mild m.neat T, fun _ => m.hold.1 _ (face_mem ..), fun _ => m.hold.2 _ (face_rad ..)⟩

lemma taut {a} (h : NeatK P a) : Wire Set.univ (fun _ => a) :=
  h.smooth.pre_snd (fun _ _ => trivial)

lemma nice_screen {a} (h : NeatK P a) (T) : (a T).Nice :=
  (taut h).at_time (Set.mem_univ T)

def sent (p : Pilot) (c : Pair) : Dials := fun T => msg p c.1 (c.2 T) T

lemma read_wire {a} (h : Wire Set.univ a) : SmoothZ (readK (a 0)) Set.univ :=
  SmoothZ.right h (fun _ _ => ⟨rfl, trivial, trivial⟩)

lemma jac_lapse (T t y) : Jac (glide T t false 0).map y = 1 := by
  rw [Screw.jac_map, glide_jac, moveM_zero]

lemma slide_warp (q : Neat P c) {j} (hj : IntK j) (T) :
    Warps T (glide T (T+P*j) false 0).map c.1 c.1 := by
  intro n
  filter_upwards [per_germ q hj (face_mem T n)] with y h
  rw [jac_lapse, tumble_map, moveM_zero, one_mulVec, h, transpose_one, one_mul, mul_one]

namespace Active

variable (m : Active p P c)
include m

lemma strip : Strip P (fun _ => c.1) := strip_const m.pos m.hold m.neat

lemma sent_neat : NeatK P (sent p c) := by
  refine ⟨read_wire ((pilot_zero m.shape).msgWire m.strip.faces (taut m.neat.screen)), ?_⟩
  intro T j hj
  have k := view_cov T (P*j) false 0 (slide_warp m.neat hj T) (m.clear _) m.shape
    (nice_screen m.neat.screen (T+P*j))
  rw [wheel_zero, wheel_zero] at k
  rw [sent, sent, ← k, m.neat.screen.per T j hj]

lemma bare_neat (Λ) : Neat P (bare p Λ c) :=
  ⟨bulk_neat Λ m.pos m.neat m.hold, m.sent_neat, bulk_sym Λ m.neat⟩

lemma sent_even (h : EvenPair c) : EvenK (sent p c) := by
  intro T n
  let s := glide T (T+0) true 0
  have e : Set.EqOn c.1 (s.pull c.1) cabin := by
    intro y hy
    have q := moveM_orth true 0
    rw [moveM_parity, transpose_parityM] at q
    rw [Screw.pull, tumble_map, glide_jac, moveM_parity, parityM_mulVec, shiftT_zero,
      transpose_parityM, h.bulk y hy, ← mul_assoc, ← mul_assoc, q, one_mul, mul_assoc, q, mul_one]
  have u : ∀ j, c.1 =ᶠ[nhdsZ (face T j)] s.pull c.1 := fun j =>
    cabin_spread (face_mem T j) (cabin_hol m.neat (face_mem T j))
      (atZ (screw_gentle s (mild m.neat _)).smooth ⟨j, rfl⟩) e
  have k := screw_msg m.shape s one_pos (m.clear _) (nice_screen m.neat.screen T)
  have w : wheel true 0 (c.2 T) = c.2 T :=
    Prod.ext (funext fun j => by simp [wheel, move_parity, h.screen T j]) rfl
  rw [glide_knob, glide_dual, w] at k
  change msg _ _ _ T = wheel _ _ (msg _ _ _ (T+0)) at k
  rw [← msg_congr p (jet_germ u), add_zero] at k
  simpa [wheel, move_parity, sent] using congrArg (fun r => r.1 n) k.symm

end Active

/-! ### Infinitesimal trace

Realize the gauge jet by differentiating affine screw jets. Only
tangential agreement is needed; the probe itself need not be an
infinitesimal screw off the surface.
-/

def generator : KMat 4 4 := difZ (moveM false) 0 1

lemma generator_mul (x) : generator *ᵥ x = axis x := by
  rw [generator, difZ_moveM, moveM_zero, one_mulVec]

def spinField (α β : K → K) (x : KV 4) :=
  α (x 0) • dt + β (x 0) • (generator *ᵥ x)

variable {X : KV 4 → KV 4} {α β : K → K}

lemma spin_jet {x : KV 4} (a : HolAt α (x 0)) (b : HolAt β (x 0)) :
    HolAt (spinField α β) x ∧
    Jac (spinField α β) x =
      β (x 0) • generator + rate (difZ α (x 0) 1) (difZ β (x 0) 1) x := by
  have z := (HolAt.id (x := x)).apply 0
  have h : HolAt (spinField α β) x :=
    ((z.thenAtR a).smul (.const _)).add
      ((z.thenAtR b).smul ((HolAt.const _).mulVecZ .id))
  refine ⟨h, h.Jac_eqR fun v => ?_⟩
  have i := HasDifZ.id (x := x) (v := v)
  have j := (((i.apply 0).comp a).smul (.const dt)).add
    (((i.apply 0).comp b).smul ((HasDifZ.const generator).mulVecZ i))
  rw [smul_zero, add_zero, zero_mulVec, zero_add, a.difZ_eq_smul, b.difZ_eq_smul] at j
  rw [add_mulVec, smul_mulVec, rate_mulVec]
  rw [add_comm, smul_add, smul_smul, smul_smul, ← generator_mul, add_assoc]
  exact j

def bolt (α β : K → K) (T z : K) : Screw :=
  ⟨T, T+z*α T, false, z*β T, 1+z*difZ α T 1, z*difZ β T 1⟩

lemma rot_has (u : K) :
    HasDifZ (fun z => moveM false (z*u)) 0 1 (u • generator) := by
  have t := dScaled (t := 0) HasDifZ.id u
  rw [one_smul] at t
  have j := t.comp (holAt_moveM false _)
  rw [zero_smul, (holAt_moveM false 0).difZ_eq_smul] at j
  exact j

section
variable (α β) (T : K) (n : KS2)

lemma bolt_map (z) :
    (bolt α β T z).map (face T n) =
      moveM false (z*β T) *ᵥ face T n + (z*α T) • dt := by
  simp [Screw.map_eq, swing_add, face_zero, bolt, Screw.phase, Screw.clock]

lemma bolt_jac (z) :
    (bolt α β T z).jac (face T n) =
      moveM false (z*β T) * (1 + z • rate (difZ α T 1) (difZ β T 1) (face T n)) := by
  rw [(bolt α β T z).jac_eq (x := face T n) rfl]
  simp only [bolt, kick_shunt, shunt]

lemma bolt_id : (bolt α β T 0).map (face T n) = face T n := by
  simp [bolt_map, moveM_zero]

lemma bolt_one : (bolt α β T 0).jac (face T n) = 1 := by
  simp [bolt_jac, moveM_zero]

lemma bolt_map_d :
    HasDifZ (fun z => (bolt α β T z).map (face T n)) 0 1 (spinField α β (face T n)) := by
  have j := ((rot_has (β T)).mulVecZ (.const (face T n))).add
    (dScaled (dScaled HasDifZ.id (α T)) dt)
  rw [smul_mulVec, mulVec_zero, add_zero, one_smul] at j
  rw [funext (bolt_map α β T n), spinField, face_zero, add_comm (_ • dt)]
  exact j

lemma bolt_jac_d (a : HolAt α T) (b : HolAt β T) :
    HasDifZ (fun z => (bolt α β T z).jac (face T n)) 0 1 (Jac (spinField α β) (face T n)) := by
  rw [funext (bolt_jac α β T n), (spin_jet (x := face T n) a b).2, face_zero]
  have j := (rot_has (β T)).mul
    (dLine 1 (rate (difZ α T 1) (difZ β T 1) (face T n)))
  rwa [zero_smul, add_zero, mul_one, zero_mul, moveM_zero, one_mul] at j

lemma bolt_pull (a : HolAt α T) (b : HolAt β T) (m : Neat P c) :
    HasDifZ (fun z => (bolt α β T z).pull c.1 (face T n)) 0 1
      (lieCov (spinField α β) c.1 (face T n)) :=
  dGraph (cabin_nice m (face_mem T n)) (bolt_id α β T n) (bolt_one α β T n)
    (bolt_map_d α β T n) (bolt_jac_d α β T n a b)

open Kiosk (display)
open Kiosk.Shelf

variable {a : Dials} (q : NeatK P a)

def moved (a : Dials) (z : K) : Knob :=
  wheel false (z*β T) (a (T+z*α T))

lemma rest (a : Dials) : moved α β T a 0 = a T := by simp [moved, wheel_zero]

include q

lemma dial_moved :
    Dial (moved α β T a) 0 (α T • dTime a T + β T • angular (a T)) := by
  intro n
  have k := q.field.holAt (face_mem T n)
  have d : difZ (display a) (face T n) dt = display (dTime a) (face T n) := by
    rw [dt_eq]; exact time_display k
  have j := (bolt_map_d α β T n).comp (g := display a) (by rw [bolt_id]; exact k)
  rw [bolt_id, spinField, generator_mul, k.difZ_dir_add, k.difZ_dir_smul, k.difZ_dir_smul,
    angular_display (face_pos T n) k, d, display_face, display_face, face_zero] at j
  have e (z) := (bolt α β T z).map_face n
  change ∀ z, (bolt α β T z).map (face T n) = _ at e
  simp only [e, display_face] at j
  exact j

omit q

def keyed (a : Dials) (z : K) := (bolt α β T z).knob (a ((bolt α β T z).t))

lemma keyed_eq (a : Dials) (z) :
    keyed α β T a z = moved α β T a z +
      (z * difZ α T 1) • lev (moved α β T a z) + (z * difZ β T 1) • spinSlot := by
  apply Prod.ext
  · simp only [lev, spinSlot, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero];rfl
  apply Prod.ext <;> simp [keyed, Screw.knob, lev, spinSlot, moved, bolt, wheel, add_mul]

lemma keyed_id (a : Dials) : keyed α β T a 0 = a T := by simp [keyed_eq, rest]

include q
omit q in
lemma dial_add {f g : K → Knob} {b c} (h : Dial f 0 b) (k : Dial g 0 c) :
    Dial (fun z => f z+g z) 0 (b+c) := by
  intro n
  have r (x y : Knob) : Knob.point n (x+y) = x.point n+y.point n := by
    exact Prod.ext rfl rfl
  simp only [r]
  exact (h n).add (k n)

omit q in
lemma dial_lin {f : K → Knob} {b} (h : Dial f 0 b) (r : K) :
    Dial (fun z => (z*r) • f z) 0 (r • f 0) := by
  intro n
  have j := (dScaled HasDifZ.id r).smul (h n)
  rw [zero_smul, zero_smul, add_zero, one_smul] at j
  exact j

omit q in
lemma dial_lev {f : K → Knob} {b} (h : Dial f 0 b) :
    Dial (fun z => lev (f z)) 0 (lev b) :=
  fun n => (HasDifZ.const (0:K)).pair (h n).snd

lemma bolt_knob : Dial (keyed α β T a) 0 (gaugeKnob a α β T) := by
  rw [funext (keyed_eq α β T a), gaugeKnob]
  have j := dial_moved α β T q
  have u := dial_lin (dial_lev j) (difZ α T 1)
  rw [rest] at u
  have v : Dial (fun _ => spinSlot) 0 0 := fun _ => .const _
  exact dial_add (dial_add j u) (dial_lin v _)

end

lemma tangent_field (hp : Probe P X α β) (T n) :
    spinField α β (face T n) = X (face T n) := by
  rw [spinField, face_zero, generator_mul, hp.trace]

lemma cut_lie (hp : Probe P X α β) (m : Neat P c) (T n) :
    cut n (lieCov (spinField α β) c.1 (face T n)) =
      cut n (lieCov X c.1 (face T n)) := by
  have j := jac_tang_congr
    (spin_jet (x := face T n) (hp.alpha.holAt T) (hp.beta.holAt T)).1
    (hp.field.holAt (face_mem T n)) (onto_germ_congr (.of_forall (tangent_field hp)))
  have k := congrArg Matrix.transpose j
  simp only [transpose_mul, transpose_tang] at k
  have q := cabin_nice m (face_mem T n)
  rw [Spy.lie_eval q, Spy.lie_eval q, tangent_field hp, cut, cut]
  simp only [mul_add, add_mul]
  rw [← mul_assoc _ (_ᵀ), k]
  simp only [mul_assoc, j]

lemma bolt_gap (m : Active p P c) (fit : Fits p c) (T z n) :
    gap p ((bolt α β T z).pull c.1) (keyed α β T c.2 z) T n = 0 := by
  let s := bolt α β T z
  have j := screw_cuts m.shape s (c.2 s.t) 0 n
  change gap _ (s.pull _) (s.knob _) s.T _ = _
  rw [gap, j.1, j.2.1, sub_eq_zero.mp (fit _ _), sub_self]

lemma gauge_fit (m : Active p P c) (fit : Fits p c)
    (hp : Probe P X α β) : dFits p c (gauge c X α β) := by
  intro T n
  have d := (gap_has p (g := fun z => (bolt α β T z).pull c.1)
    (bolt_pull α β T n (hp.alpha.holAt T) (hp.beta.holAt T) m.neat)
    (bolt_knob α β T m.neat.screen)).difZ
  rw [keyed_id, cut_lie hp m.neat,
    funext (fun z => bolt_gap (α := α) (β := β) m fit T z n), difZ_const] at d
  exact sub_eq_zero.mp d.symm

/-! ### Surface currents -/

def bareCurrent (g : Inn) (X : KV 4 → KV 4) (x) :=
  (WAction.Skin.mom (vol g) g conormal x * g x) *ᵥ X x

def radialCurrent (g : Inn) (X : KV 4 → KV 4) (x) :=
  area (vol g) g conormal x • ((tangent g conormal x * g x) *ᵥ X x)

def reset (x : KV 4) := ktx 0 (ksp x)

def weight (p : Pilot) (x : KV 4) :=
  4/3 * mean p.g conormal (reset x)

def current (p : Pilot) (g : Inn) (X : KV 4 → KV 4) (x) :=
  bareCurrent g X x + weight p x • radialCurrent g X x

lemma front_image {x} (h : x ∈ front) : ∃ t n, face t n = x := by
  have r : (0, x) ∈ faceRange Set.univ := faceRange_front.symm ▸ ⟨rfl, h⟩
  obtain ⟨_, t, _, n, e⟩ := r
  exact ⟨t, n, e⟩

lemma tight_reset : TightZ reset front := by
  constructor
  · apply LiftsOn.pi
    intro i
    induction i using Fin.cases
    · exact .const _
    · exact LiftsOn.id.apply _
  · intro _ a _ i
    induction i using Fin.cases
    · exact .const _
    · exact a.apply _
  · intro r _ x _ y hy
    obtain ⟨q, j, e⟩ := mem_disc.mp hy
    refine ⟨q, j, fun i => ?_⟩
    induction i using Fin.cases with
    | zero =>
      change Price q ((0:K)-0)
      rw [sub_self]; exact .zero
    | succ i => exact e i.succ

lemma reset_face (T n) : reset (face T n) = face 0 n := by rw [reset, face, ksp_ktx];rfl

lemma current_face (p : Pilot) (g X T n) :
    current p g X (face T n) =
      (plastic p g T n * g (face T n)) *ᵥ X (face T n) := by
  simp only [current, bareCurrent, radialCurrent, weight, reset_face, plastic, add_mul, smul_mul_assoc,
    add_mulVec, smul_mulVec, smul_smul]

lemma weight_smooth (m : p.Shape) : SmoothZ (weight p) front := by
  have a := (pilot_clear m 0).sheet
  rw [param] at a
  exact (SmoothZ.const (4/3)).mul
    ((a.meanSm.right (t := site 0) (fun _ e => ⟨rfl, e⟩)).pre (f := reset) tight_reset
      (fun _ e => by obtain ⟨t, n, rfl⟩ := front_image e; rw [reset_face]; exact ⟨n, rfl⟩))

lemma weight_zero (m : p.Shape) (h : Probe P X α β) (T n) :
    difZ (weight p) (face T n) (X (face T n)) = 0 := by
  have i := atZ (weight_smooth m) (show face T n ∈ front from face_rad _ _)
  have j := ((bolt_map_d α β T n).comp (g := weight p) (by rw [bolt_id]; exact i)).difZ
  have e (z) : weight p ((bolt α β T z).map (face T n)) = weight p (face T n) := by
    let s := bolt α β T z
    change weight p (s.map (face s.T n)) = _
    rw [s.map_face, weight, weight, reset_face, reset_face]
    exact congrArg _ (mean_invariant m 0 0 s.b s.φ n).symm
  rw [bolt_id, tangent_field h, funext e, difZ_const] at j
  exact j.symm

lemma current_div {x} {w : KV 4 → K} {U V : KV 4 → KV 4}
    (j : niceV U x) (k : niceV V x) (h : nice w x)
    (d : difZ w x (V x) = 0) :
    divergence (fun y => U y + w y • V y) x =
      divergence U x + w x * divergence V x := by
  rw [difZ_eq_sum_D h] at d
  have e (i : Fin 4) :
      Cal.D i (fun y => (U y + w y • V y) i) x =
        Cal.D i (fun y => U y i) x +
          (V x i • Cal.D i w x + w x * Cal.D i (fun y => V y i) x) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [D_add (j i) (h.mul (k i)), D_mul h (k i), mul_comm _ (V x i)]
  simp only [divergence, e, Finset.sum_add_distrib, d, zero_add, Finset.mul_sum]

lemma probe_tan (h : Probe P X α β) (T n) :
    conormal (face T n) ⬝ᵥ X (face T n) = 0 := by
  rw [h.trace, conormal, neg_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dr_dot_axis, dotProduct_comm, dt_dotProduct, dr_zero]
  simp

lemma parallel {g : Inn} {x} (k : Ripe g x) (p : Pilot) (X) :
    ∀ᶠ y in nhdsZ x, conormal y ⬝ᵥ current p g X y = 0 := by
  have r := k.goodAt
  have a := r.metric.eventually
  have n : nice (lsq g conormal) x :=
    r.nice.dot ((r.metric.nice.inv r.metric.det_ne).mulVec r.nice)
  have b := n.eventually_ne r.nonnull
  rw [hood_zoom] at a b
  filter_upwards [a, b, radial_pos k.radius] with y i j h
  have d := good h i j
  have z (M : KMat 4 4) (e : Both (conormal y) M) :
      conormal y ⬝ᵥ (M*g y) *ᵥ X y = 0 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, e.left, zero_dotProduct]
  rw [current, bareCurrent, radialCurrent, dotProduct_add, dotProduct_smul, dotProduct_smul,
    z _ (mom_both d _), z _ (tangent_both d)]
  simp

namespace Active

variable (m : Active p P c)
include m

lemma ready (T n) : Good c.1 conormal (face T n) :=
  ((m.clear T).ripe n).goodAt

lemma plastic_period (n) : plastic p c.1 P n = plastic p c.1 0 n := by
  let s := glide 0 (0+P*1) false 0
  have e := plastic_cov m.shape (s.warp_map one_pos) (slide_warp m.neat IntK.one 0) (m.clear _) n
  rw [jac_lapse] at e
  simpa [glide, Screw.turn, s, move_zero] using e.symm

variable (hp : Probe P X α β)
include hp

lemma currents :
    SmoothZ (bareCurrent c.1 X) front ∧ SmoothZ (radialCurrent c.1 X) front := by
  have s := m.strip.sheet
  have x := hp.field.smooth.mono (show front ⊆ cabin from fun _ => on_mem)
  have g := m.neat.bulk.smooth.mono (show front ⊆ cabin from fun _ => on_mem)
  exact ⟨mvSm ((s.momSm.right (fun _ e => ⟨rfl, e⟩)).mul g) x,
    (s.areaSm.right (fun _ e => ⟨rfl, e⟩)).smul
      (mvSm ((s.tangentSm.right (fun _ e => ⟨rfl, e⟩)).mul g) x)⟩

lemma end_current (n) : current p c.1 X (face P n) = current p c.1 X (face 0 n) := by
  have e : face P n = shiftT (P*1) (face 0 n) := by simp [face, shiftT]
  rw [current_face, current_face, m.plastic_period, e,
    m.neat.bulk.per _ (face_mem ..) _ IntK.one, hp.field.per _ (face_mem ..) _ IntK.one]

lemma zero_div :
    (∫ᶻ t in 0..P, ∫ᶻ n, divergence (current p c.1 X) (face t n) ∂kArea2) = 0 :=
  let a := m.currents hp
  skin_IBP (V := current p c.1 X) (a.1.add ((weight_smooth m.shape).smul a.2))
    (fun t n => parallel ((m.clear t).ripe n) p X)
    (fun n => by rw [m.end_current hp])

lemma div_split (T n) :
    let x := face T n
    divergence (current p c.1 X) x =
      divergence (bareCurrent c.1 X) x + weight p x * divergence (radialCurrent c.1 X) x := by
  obtain ⟨a, b⟩ := m.currents hp
  have h : face T n ∈ front := face_rad T n
  have i := atZ (weight_smooth m.shape) h
  refine current_div (niceV_zoom.mpr (atZ a h)) (niceV_zoom.mpr (atZ b h)) (nice_zoom.mpr i) ?_
  rw [radialCurrent, tangent_metric (m.ready T n), sub_mulVec, smul_mulVec, vecMulVec_mulVec,
    probe_tan hp, MulOpposite.op_zero, zero_smul, smul_zero, sub_zero, one_mulVec, i.difZ_dir_smul,
    weight_zero m.shape hp, smul_zero]

lemma ward_local (Λ T n) :
    let x := face T n
    EE.pair (plastic p c.1 T n) (lieCov X c.1 x) +
      2 * (conormal x ⬝ᵥ bulkField Λ c.1 x *ᵥ c.1 x *ᵥ X x) =
      2 * divergence (current p c.1 X) x := by
  have k := m.ready T n
  have u := hp.field.niceV (face_mem T n)
  have e := (WAction.Skin.facts k k.metric.isVolumeAt).codazzi u (probe_tan hp T n) Λ
  have f := area_lie k k.metric.isVolumeAt u (probe_tan hp T n)
  simp only [plastic, Surf.pair_add, Surf.pair_smul, mulVec_mulVec, m.div_split hp, weight,
    reset_face, bulkField]
  unfold bareCurrent radialCurrent
  rw [← f, dArea, add_right_comm, e]
  ring

lemma ward_ring (fit : Fits p c) (Λ T) :
    flux c.1 (bulkField Λ c.1) X T +
      pair (draft p c.1 (c.2 T) T) (gaugeKnob c.2 α β T) =
        18 * ∫ᶻ n, divergence (current p c.1 X) (face T n) ∂kArea2 := by
  rw [flux, draft, (field_rows _ _ _ _).payment, ← integralZ_const_mul, ← integralZ_add,
    ← integralZ_const_mul]
  apply integralZ_congr; intro n _
  beta_reduce
  have e : dpin p (c.2 T) (gaugeKnob c.2 α β T) n = cut n (lieCov X c.1 (face T n)) :=
    (gauge_fit m fit hp T n).symm
  rw [field, e, (plastic_both p (m.ready T n)).pair_cut]
  linear_combination 9 * m.ward_local hp Λ T n

lemma offset :
    (∫ᶻ t in 0..P, pair (draft p p.g stand 0) (gaugeKnob c.2 α β t)) = 0 := by
  have i : SmoothZ (fun t => (c.2 t).2) Set.univ :=
    (m.neat.screen.smooth.left (b := KSph.toSph 0) (fun _ _ => trivial)).snd
  have j : Loop P (fun t => (c.2 t).2.1) :=
    ⟨i.fst, fun t _ e => by rw [m.neat.screen.per t _ e]⟩
  have k : Loop P (fun t => (c.2 t).2.2) :=
    ⟨i.snd, fun t _ e => by rw [m.neat.screen.per t _ e]⟩
  have u := hp.alpha.integral_product j
  have v := hp.alpha.integral_product k
  rw [integralZ_add, add_comm, ← integralZ_add] at u v
  simp [pair, draft_zero m.shape, gaugeKnob, dTime, lev, angular, spinSlot]
  rw [integralZ_add, integralZ_const_mul, integralZ_const_mul, u,
    integralZ_add, v, hp.beta.integral_dif]
  simp

omit hp

lemma faith (fit : Fits p c) (Λ) : Faith P c (bare p Λ c) := by
  intro X α β hp
  change slab P (fun x => EE.pair (bulkField Λ c.1 x) (lieCov X c.1 x)) +
    (∫ᶻ t in 0..P, pair (msg p c.1 (c.2 t) t) (gaugeKnob c.2 α β t)) = 0
  have e (t b) : pair (msg p c.1 (c.2 t) t) b =
      pair (draft p c.1 (c.2 t) t) b - pair (draft p p.g stand 0) b := by
    rw [eq_sub_iff_add_eq, ← Kin.pair_add, msg, sub_add_cancel]
  rw [flux_work m.neat.bulk (bulk_neat _ m.pos m.neat m.hold) m.neat.sym
    (bulk_sym _ m.neat) m.hold.1 (fun _ => bulk_div _ m.neat m.hold) hp.field hp.outer]
  simp only [e, integralZ_sub, m.offset hp, sub_zero]
  rw [← integralZ_add]
  simp only [m.ward_ring hp fit, integralZ_const_mul, m.zero_div hp, mul_zero]

lemma compat (fit : Fits p c) (Λ) : Compat c (bare p Λ c) :=
  (faith_iff m.pos m.neat (m.bare_neat Λ) m.hold.1).mp (m.faith fit Λ)

end Active
end BaseWork

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
