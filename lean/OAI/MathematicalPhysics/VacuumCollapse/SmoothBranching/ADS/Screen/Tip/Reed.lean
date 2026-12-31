module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Family
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# Annular profiles and the leading term calculus

Proof of the stationary calculus in `Ear`. Also provides tools for
germs at zero (`Bud`): in particular we separate out the regularity
and the price estimate on arbitrary annuli (`Free`, `Fee`), without
any Laurent-log condition.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Reed

set_option autoImplicit false

noncomputable section

section

open ZoomCalc AxK
open scoped Matrix

-- Throughout this implementation of the `EarTheory` contract we work
-- in blocks with a fixed set of prerequisite contracts and the full
-- structure on ranges (representatives, coordinates, etc.).

set_option linter.unusedSectionVars false

section

variable [Zoom] {E R : Type}
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
variable {F S : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
  [Reps F S] [AddCommGroup S] [Module ℝ S] [RepsCart F S]
variable {X Y : Type} [Reps X Y]

variable {U V : Set K} {w p q r q' : ℝ} {T : K} {k l : ℤ} {x y : KV 4} {f g : KV 4 → E}

lemma exact_zpow {a : K} (ha : ExactPrice q a) (k : ℤ) : ExactPrice (k*q) (a^k) := by
  cases k with
  | ofNat n => simpa using ha.pow n
  | negSucc n =>
    change ExactPrice (↑(-↑(n+1 : ℕ) : ℤ)*q) (a^(-↑(n+1 : ℕ) : ℤ))
    rw [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, neg_mul]
    exact (ha.pow (n+1)).inv

lemma norm_price {a : K} {e : E} {s : ℝ} (ha : ExactPrice (-s) a) :
    Price q (a^(-k) • e) ↔ Price (q - k*s) e := by
  constructor
  · intro h
    have := (exact_zpow ha k).price.smul h
    rwa [zpow_neg, smul_inv_smul₀ (zpow_ne_zero k ha.ne_zero),
      mul_neg, neg_add_eq_sub] at this
  · intro h
    have := (exact_zpow ha (-k)).price.smul h
    rwa [Int.cast_neg, neg_mul_neg, add_sub_cancel] at this

/-! ### Regularity on annuli -/

def ann (U : Set K) : Set (KV 4) := {x | srad x ∈ U}

structure Zone (U : Set K) (w : ℝ) : Prop where
  width : 0 ≤ w
  pos : ∀ {x}, x ∈ ann U → 0 < srad x
  disc : ∀ {x}, x ∈ ann U → discAF w x ⊆ ann U

def Fee (U : Set K) (k : ℤ) (q : ℝ) (f : KV 4 → E) : Prop :=
  ∀ x ∈ ann U, srad x ≠ 0 → Price q ((srad x)^(-k) • f x)

variable [AxK.Theory] [AFTheory] [ArcTheory]

lemma shift (h : x ∈ ann U) (t : K) : shiftT t x ∈ ann U := by
  change srad (shiftT t x) ∈ U
  rwa [srad_shiftT]

lemma Zone.nezero (h : Zone U w) (hx : x ∈ ann U) : srad x ≠ 0 :=
  (h.pos hx).ne'

lemma rate (hx : srad x ≠ 0) : ∃ s, ExactPrice (-s) (srad x) :=
  let ⟨s, h⟩ := exists_exact hx; ⟨-s, by simpa using h⟩

lemma Zone.rate (h : Zone U w) (hx : x ∈ ann U) : ∃ s, ExactPrice (-s) (srad x) :=
  Reed.rate (h.nezero hx)

lemma Fee.val (h : Fee U k q f) (hx : x ∈ ann U) (hs : ExactPrice (-r) (srad x)) :
    Price (q-k*r) (f x) :=
  (norm_price hs).mp (h x hx hs.ne_zero)

lemma fee_iff : Fee U k q f ↔
    ∀ x ∈ ann U, ∀ s : ℝ, ExactPrice (-s) (srad x) → Price (q-k*s) (f x) :=
  ⟨fun h _ hx _ => h.val hx, fun h x hx hn =>
    let ⟨s, hs⟩ := rate hn; (norm_price hs).mpr (h x hx s hs)⟩

structure Free (U : Set K) (w : ℝ) (k : ℤ) (f : KV 4 → E) : Prop where
  lifts : LiftsOn f (ann U)
  hol : ∀ x ∈ ann U, Hol f (discAF w x)
  sta : ∀ x ∈ ann U, StationaryAt f x
  bounded : ∃ q, Fee U k q f

lemma Free.holAt (h : Free U w k f) (hx : x ∈ ann U) : HolAt f x :=
  let ⟨_, _, hd⟩ := hasBasis_nhdsZ.mem_iff.mp (discAF_mem x w)
  ⟨_, (h.hol x hx).mono hd⟩

lemma Fee.congr (h : Fee U k q f) (he : Set.EqOn f g (ann U)) : Fee U k q g :=
  fun x hx hn => he hx ▸ h x hx hn

lemma Fee.restrict (h : Fee U k q f) (he : ann V ⊆ ann U) : Fee V k q f :=
  fun _ hx => h _ (he hx)

lemma Free.congr (h : Free U w k f) (hz : Zone U w) (he : Set.EqOn f g (ann U)) :
    Free U w k g where
  lifts := h.lifts.congr he
  hol x hx := (h.hol x hx).congr (he.mono (hz.disc hx))
  sta x hx t := by rw [← he (shift hx t), ← he hx]; exact h.sta x hx t
  bounded := let ⟨q, hq⟩ := h.bounded; ⟨q, hq.congr he⟩

lemma Free.restrict (h : Free U w k f) (he : ann V ⊆ ann U) (hw : w ≤ p) :
    Free V p k f where
  lifts := h.lifts.mono he
  hol x hx := (h.hol x (he hx)).mono (discAF_mono hw x)
  sta x hx := h.sta x (he hx)
  bounded := let ⟨q, hq⟩ := h.bounded; ⟨q, hq.restrict he⟩

lemma Fee.mono (h : Fee U k q f) (hle : q' ≤ q) : Fee U k q' f :=
  fun x hx hn => (h x hx hn).mono hle

lemma Fee.add (h : Fee U k q f) (hg : Fee U k q g) : Fee U k q (fun x => f x + g x) := by
  intro x hx hn
  rw [smul_add]
  exact (h x hx hn).add (hg x hx hn)

lemma Free.add (h : Free U w k f) (hg : Free U w k g) :
    Free U w k (fun x => f x + g x) where
  lifts := h.lifts.add hg.lifts
  hol x hx := (h.hol x hx).add (hg.hol x hx)
  sta x hx t := congrArg₂ _ (h.sta x hx t) (hg.sta x hx t)
  bounded :=
    let ⟨q,hq⟩ := h.bounded
    let ⟨r,hr⟩ := hg.bounded
    ⟨min q r, (hq.mono (min_le_left ..)).add (hr.mono (min_le_right ..))⟩

lemma Fee.smul {a : KV 4 → K} (h : Fee U k q a) (hg : Fee U l r g) :
    Fee U (k+l) (q+r) (fun x => a x • g x) := by
  apply fee_iff.mpr
  intro x hx s hs
  rw [Int.cast_add, add_mul, add_sub_add_comm]
  exact (h.val hx hs).smul (hg.val hx hs)

lemma Free.smul {a : KV 4 → K} (h : Free U w k a) (hg : Free U w l g) :
    Free U w (k+l) (fun x => a x • g x) where
  lifts := h.lifts.smul hg.lifts
  hol x hx := (h.hol x hx).smul (hg.hol x hx)
  sta x hx t := congrArg₂ _ (h.sta x hx t) (hg.sta x hx t)
  bounded :=
    let ⟨q,hq⟩ := h.bounded
    let ⟨r,hr⟩ := hg.bounded
    ⟨q+r, hq.smul hr⟩

lemma Free.const (c : E) : Free U w 0 (fun _ => c) where
  lifts := .const _
  hol _ _ := .const _
  sta _ _ _ := rfl
  bounded :=
    let ⟨q,hq⟩ := exists_price c
    ⟨q, fun _ _ _ => by simpa using hq⟩

lemma Free.zero : Free U w k (fun _ => (0 : E)) where
  lifts := .const _
  hol _ _ := .const _
  sta _ _ _ := rfl
  bounded := ⟨0, fun _ _ _ => by rw [smul_zero]; exact Price.zero⟩

lemma Free.linear (h : Free U w k f) (L : E →ₗ[K] F) :
    Free U w k (fun x => L (f x)) where
  lifts := h.lifts.linear L
  hol _ hx := (h.hol _ hx).linear L
  sta _ hx t := congrArg L (h.sta _ hx t)
  bounded := by
    obtain ⟨q,hq⟩ := h.bounded
    obtain ⟨r,hr⟩ := ((Hol.id (U := disc (q-1) 0)).linear L).exists_price
      (sub_lt_self q zero_lt_one)
    refine ⟨r, fun x hx hn => ?_⟩
    rw [← map_smul]
    exact hr _ (by rw [sub_zero]; exact hq x hx hn)

lemma lifts_rad {A : Set (KV 4)} : LiftsOn srad A :=
  model_srad.lifts.mono (Set.subset_univ _)

lemma lifts_pow {A : Set X} {a : X → K} (h : LiftsOn a A)
    (hn : ∀ x ∈ A, a x ≠ 0) (k : ℤ) : LiftsOn (fun x => a x ^ k) A := by
  cases k with
  | ofNat n => simpa using h.pow n
  | negSucc n => simpa using (h.pow (n+1)).inv (fun x hx => pow_ne_zero _ (hn x hx))

lemma hol_pow [Arcs X] {A : Set X} {a : X → K} (h : Hol a A)
    (hn : ∀ x ∈ A, ExactPrice q (a x)) (k : ℤ) : Hol (fun x => a x ^ k) A := by
  cases k with
  | ofNat n => simpa using h.pow n
  | negSucc n => simpa using (h.inv hn).pow (n+1)

lemma hol_rad (hw : 0 ≤ w) (hx : srad x ≠ 0) : Hol srad (discAF w x) := by
  obtain ⟨s,hs⟩ := rate hx
  rw [discAF_eq hs]
  exact hol_srad (hs.low.mono (by linarith only [hw]))

lemma Free.of_approx (hz : Zone U w) (ha : ∀ q, ∃ g, Free U w k g ∧ Fee U k q (f-g)) :
    Free U w k f where
  lifts := by
    have L := lifts_pow lifts_rad (fun _ hx => hz.nezero hx)
    have hl : LiftsOn (fun x => srad x ^ (-k) • f x) (ann U) := by
      apply LiftsOn.limit
      intro q
      obtain ⟨g,hg,h⟩ := ha q
      refine ⟨_, (L (-k)).smul hg.lifts, ?_⟩
      intro x hx
      apply Price.sub_symm
      rw [← smul_sub]
      exact h x hx (hz.nezero hx)
    refine ((L k).smul hl).congr ?_
    intro x hx
    dsimp only
    rw [zpow_neg, smul_inv_smul₀ (zpow_ne_zero _ (hz.nezero hx))]
  hol x hx c hc hm := by
    obtain ⟨s,hs⟩ := hz.rate hx
    apply arc_of_approx
    intro r hr q
    obtain ⟨g,hg,h⟩ := ha (q+k*s)
    refine ⟨_, (hg.hol x hx).arc hc hm, fun t ht => ?_⟩
    have hy := hm (ht.high hr)
    simpa only [Pi.sub_apply, add_sub_cancel_right] using
      h.val (hz.disc hx hy) (cost_discAF hs hz.width hy)
  sta x hx t := by
    obtain ⟨s,hs⟩ := hz.rate hx
    apply eq_of_price
    intro q
    obtain ⟨g,hg,h⟩ := ha (q+k*s)
    have h₁ := h.val hx hs
    have h₂ := h.val (shift hx t) (r := s) (by rwa [srad_shiftT])
    simp only [add_sub_cancel_right, Pi.sub_apply, hg.sta x hx t] at h₁ h₂
    exact h₂.sub_trans h₁.sub_symm
  bounded := by
    obtain ⟨g,hg,h⟩ := ha 0
    obtain ⟨q,hq⟩ := hg.bounded
    have := (h.mono (min_le_left 0 q)).add (hq.mono (min_le_right ..))
    exact ⟨_, by simpa using this⟩

lemma sliceLift {A : Set X} {B : Set (KV 4)} {f : X → KV 4 → E}
    (hl : LiftsOn (Function.uncurry f) (A ×ˢ B)) (hx : x ∈ B) :
    LiftsOn (fun u => f u x) A :=
  hl.comp (LiftsOn.id.pair (.const x)) fun _ h => ⟨h,hx⟩

lemma Free.integral [GenericTheory] [IntegrationTheory]
    (hz : Zone U w) {μ : MeasureZ X} [μ.Finite] {f : X → KV 4 → E}
    (hf : ∀ u ∈ μ.set, Free U w k (f u))
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ ann U))
    (hb : ∀ u ∈ μ.set, Fee U k q (f u)) :
    Free U w k (fun x => ∫ᶻ u, f u x ∂μ) where
  lifts := .integralZ_finite (f := fun x u => f u x)
    (hl.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ h => ⟨h.2,h.1⟩))
  hol x hx := hol_integralZ (f := fun x u => f u x) (fun u hu => (hf u hu).hol x hx)
    (fun _ hy => (sliceLift hl (hz.disc hx hy)).integrableZ)
  sta x hx t := integralZ_congr fun {u} hu => (hf u hu).sta x hx t
  bounded := by
    obtain ⟨p,hp⟩ := exists_price μ.mass
    refine ⟨p+q, fee_iff.mpr (fun x hx s hs => ?_)⟩
    rw [add_sub_assoc]
    exact price_integralZ_finite hp (sliceLift hl hx) (fun u hu => (hb u hu).val hx hs)

/-- Closure assumptions for difference quotients. -/
structure Shut (U : Set K) (k : ℤ) (P : (KV 4 → E) → Prop) : Prop where
  sub : ∀ {f g}, P f → P g → P (fun x => f x - g x)
  smul : ∀ (c : K) {f}, P f → P (fun x => c • f x)
  approx : ∀ {f}, (∀ q, ∃ g, P g ∧ Fee U k q (f-g)) → P f

lemma Shut.dif {P : (KV 4 → E) → Prop} (hc : Shut U k P)
    {A : Type} [AddCommGroup A] [Module K A] {f : A → KV 4 → E} {u v : A}
    (hp : ∀ t ∈ delta, P (f (u + t • v)))
    (hb : ∀ t ∈ delta, Fee U k q (f (u + t • v)))
    (ha : ∀ x ∈ ann U, Arc (fun t => f (u + t • v) x)) :
    P (fun x => difZ (fun y => f y x) u v) := by
  apply hc.approx
  intro r
  obtain ⟨p,hp'⟩ := exists_gt (max 0 (r-q))
  obtain ⟨hp0,hpr⟩ := max_lt_iff.mp hp'
  have hm := Price.mon p
  have hm' : mon p ∈ delta := hm.high hp0
  have hd : (0 : K) ∈ delta := High.zero
  have hu : P (f u) := by simpa using hp 0 hd
  refine ⟨_, hc.smul (mon p)⁻¹ (hc.sub (hp _ hm') hu), fee_iff.mpr ?_⟩
  intro x hx s hs
  let a y := f y x
  suffices Price (r-k*s) (slopeZ a u v 0 - slopeZ a u v (mon p)) by
    rw [slopeZ_zero, slopeZ_of_ne _ _ _ (ExactPrice.mon p).ne_zero] at this
    exact this
  rw [slopeZ_eq_shiftZ]
  have h := ha x hx
  exact (h.shift.price_sub (h.price_shift (fun t ht => (hb t ht).val hx hs))
    hm' hd (by simpa using hm)).sub_symm.mono (by linarith only [hpr])

/-- A homogeneous coordinate map preserving zones and their regularity discs. -/
structure Glide (w : ℝ) (φ : KV 4 → KV 4) : Prop where
  scale : ∀ x (c : K), 0 < c → φ (c • x) = c • φ x
  shift : ∀ t x, φ (shiftT t x) = shiftT t (φ x)
  rate : ∀ {s x}, ExactPrice (-s) (srad x) → ExactPrice (-s) (srad (φ x))
  lifts : LiftsOn φ punctured
  zone : ∀ {U p}, Zone U p → p ≤ w → Set.MapsTo φ (ann U) (ann U)
  disc : ∀ {p x}, 0 ≤ p → p ≤ w → x ∈ punctured →
    Hol φ (discAF p x) ∧ Set.MapsTo φ (discAF p x) (discAF p (φ x))

variable {φ : KV 4 → KV 4} {v : KV 4}

lemma Fee.glide (h : Fee U k q f) (hz : Zone U p) (hφ : Glide w φ) (hle : p ≤ w) :
    Fee U k q (fun x => f (φ x)) :=
  fee_iff.mpr fun _ hx _ hs => h.val (hφ.zone hz hle hx) (hφ.rate hs)

lemma Free.glide (h : Free U p k f) (hz : Zone U p) (hφ : Glide w φ) (hle : p ≤ w) :
    Free U p k (fun x => f (φ x)) where
  lifts := h.lifts.comp (hφ.lifts.mono (fun _ hx => hz.pos hx)) (hφ.zone hz hle)
  hol _ hx :=
    let ⟨h₁,h₂⟩ := hφ.disc hz.width hle (hz.pos hx)
    (h.hol _ (hφ.zone hz hle hx)).comp h₁ h₂
  sta x hx t := by dsimp only; rw [hφ.shift]; exact h.sta _ (hφ.zone hz hle hx) t
  bounded := let ⟨q,hq⟩ := h.bounded; ⟨q, hq.glide hz hφ hle⟩

lemma recenter (hw : 0 ≤ w) (hx : srad x ≠ 0) (hy : y ∈ discAF w x) :
    discAF w y = discAF w x := by
  obtain ⟨s,hs⟩ := rate hx
  rw [discAF_eq hs, discAF_eq (cost_discAF hs hw hy)]
  rw [discAF_eq hs] at hy
  exact disc_eq hy

lemma rad_eq (x : KV 4) : srad x = krad (ksp x) := by
  rw [srad, ← krad_sq, K.sqrt_sq (krad_nonneg _)]

lemma radial (x : KV 4) {c : K} (hc : 0 < c) : srad (c • x) = c * srad x := by
  rw [rad_eq, ksp_smul, krad_smul, abs_of_pos hc, rad_eq]

def press (v x : KV 4) := x + srad x • v

lemma mem_press (hv : High w v) (hx : srad x ≠ 0) : press v x ∈ discAF w x := by
  change High w _
  rwa [press, add_sub_cancel_left, inv_smul_smul₀ hx]

lemma glide_press (hw : 0 ≤ w) (hv : High w v) : Glide w (press v) where
  scale x c hc := by rw [press, press, radial x hc, mul_smul, smul_add]
  shift t x := by
    rw [press, press, srad_shiftT, shiftT_eq_add_smul, shiftT_eq_add_smul, add_right_comm]
  lifts := LiftsOn.id.add (lifts_rad.smul (.const _))
  rate hs := cost_discAF hs hw (mem_press hv hs.ne_zero)
  zone hz hle _ hx := hz.disc hx (mem_press (hv.mono hle) (hz.nezero hx))
  disc {p x} hp hle hx := by
    have hn : srad x ≠ 0 := ne_of_gt hx
    refine ⟨Hol.id.add ((hol_rad hp hn).smul (.const _)), fun y hy => ?_⟩
    obtain ⟨_,hs⟩ := rate hn
    rw [recenter hp hn (mem_press (hv.mono hle) hn), ← recenter hp hn hy]
    exact mem_press (hv.mono hle) (cost_discAF hs hp hy).ne_zero

lemma price_basis (i : Fin 4) : Price 0 (Pi.single i (1 : K) : KV 4) := by
  apply price_pi_iff.mpr
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

lemma Free.price_D (h : Free U w k f) (hz : Zone U w) (hb : Fee U k q f) (i : Fin 4) :
    Fee U (k-1) (q-w) (Cal.D i f) := by
  apply fee_iff.mpr
  intro x hx s hs
  have hv : ∀ y ∈ discAF w x, Price (q-k*s) (f y) :=
    fun _ hy => hb.val (hz.disc hx hy) (cost_discAF hs hz.width hy)
  have hh := h.hol x hx
  rw [discAF_eq hs] at hv hh
  have hd := hh.price_difZ_disc hv mem_disc_self (price_basis i)
  rw [Cal.D_zoom, Int.cast_sub, Int.cast_one, (by ring :
    q-w-(k-1)*s = q-k*s+0-(w-s))]
  exact hd

lemma Shut.congr {P : (KV 4 → E) → Prop} (hc : Shut U k P)
    (hf : P f) (he : Set.EqOn f g (ann U)) : P g := by
  refine hc.approx fun _ => ⟨_, hf, fun x hx _ => ?_⟩
  rw [Pi.sub_apply, he hx, sub_self, smul_zero]
  exact Price.zero

/-- Differentiate via the homogeneous perturbations
`x ↦ x + t * r(x) * v`, which change rays to rays. -/
lemma Shut.diff_scaled {P : (KV 4 → E) → Prop} (hc : Shut U k P)
    (hz : Zone U w) (h : Free U w k f)
    (hg : ∀ φ, Glide w φ → P (fun x => f (φ x)))
    (i : Fin 4) : P (fun x => srad x • Cal.D i f x) := by
  let e : KV 4 := Pi.single i 1
  let c := mon w
  let v := c • e
  let path (t : K) x := x + t • srad x • v
  have hp t : path t = press (t • v) := funext fun x => by
    dsimp only [path, press]
    rw [smul_comm t]
  have hv : Price w v := by simpa using (Price.mon w).smul (price_basis i)
  have high (t : K) (ht : t ∈ delta) : High w (t • v) := by
    simpa using High.smul_price ht hv
  have glide (t : K) (ht : t ∈ delta) : Glide w (path t) :=
    (hp t).symm ▸ glide_press hz.width (high t ht)
  have hd : P (fun x => difZ (fun t => f (path t x)) 0 1) := by
    obtain ⟨q,hq⟩ := h.bounded
    apply hc.dif (q := q) (f := fun t x => f (path t x))
    · intro t ht
      rw [smul_eq_mul, mul_one, zero_add]
      exact hg _ (glide t ht)
    · intro t ht
      rw [smul_eq_mul, mul_one, zero_add]
      exact hq.glide hz (glide t ht) le_rfl
    · intro x hx
      simp only [smul_eq_mul, mul_one, zero_add]
      apply (h.hol x hx).arc
      · exact (Arc.const x).add (Arc.id.smul (.const _))
      · intro t ht
        show path t x ∈ discAF w x
        rw [hp]
        exact mem_press (high t ht) (hz.nezero hx)
  refine hc.congr (hc.smul c⁻¹ hd) ?_
  intro x hx
  dsimp only [path, v]
  rw [difZ_line, (h.holAt hx).difZ_dir_smul, (h.holAt hx).difZ_dir_smul,
    smul_comm (srad x), inv_smul_smul₀ (show c ≠ 0 from (ExactPrice.mon _).ne_zero), Cal.D_zoom]

variable {Q : KMat 3 3}

def actionL (Q : KMat 3 3) : KV 4 →ₗ[K] KV 4 where
  toFun := action Q
  map_add' x y := by simp only [action, Pi.add_apply, ksp_add, Matrix.mulVec_add, ktx_add]
  map_smul' c x := by
    change action Q (c • x) = c • action Q x
    rw [action, action, Pi.smul_apply, smul_eq_mul, ksp_smul, Matrix.mulVec_smul, ktx_smul]

lemma action_rad (hq : Qᵀ * Q = 1) (x : KV 4) : srad (action Q x) = srad x := by
  rw [srad, srad, action, ksp_ktx, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hq, Matrix.one_mulVec]

lemma high_action (hq : Qᵀ * Q = 1) (hx : High p x) : High p (action Q x) := by
  have hr : High p (srad (action Q x)) := by
    rw [action_rad hq, rad_eq]
    exact hx.ksp.krad
  rw [rad_eq, action, ksp_ktx, high_krad_iff] at hr
  exact (hx.apply 0).ktx hr

lemma glide_action (hq : Qᵀ * Q = 1) : Glide w (action Q) where
  scale x c _ := (actionL Q).map_smul c x
  shift t x := by simp [action, shiftT]
  rate hs := by rwa [action_rad hq]
  lifts := LiftsOn.id.linear (actionL Q)
  zone {U _} _ _ x hx := by
    change srad (action Q x) ∈ U
    rwa [action_rad hq]
  disc {p x} _ _ _ := by
    refine ⟨Hol.id.linear (actionL Q), fun y hy => ?_⟩
    change High p ((srad (action Q x))⁻¹ • (actionL Q y - actionL Q x))
    rw [action_rad hq, ← map_sub, ← map_smul]
    exact high_action hq hy

/-! ### Rays -/

def emit (n : KS2) (a : K) : KV 4 := ktx 0 (a • n.1)
def angle (x : KV 4) : KS2 := KSph.toSph (ksp x)

variable {a b : K} {n : KS2}

lemma emit_rad (n : KS2) (ha : 0 < a) : srad (emit n a) = a := by
  rw [rad_eq, emit, ksp_ktx, krad_smul, abs_of_pos ha, KSph.krad_val, mul_one]

lemma emit_pos (n : KS2) (ha : 0 < a) : emit n a ∈ punctured :=
  show 0 < _ by rwa [emit_rad n ha]

lemma dir_eq (x : KV 4) : srad x • (angle x).1 = ksp x := by
  rw [rad_eq, angle, KSph.krad_smul_toSph]

lemma emit_dir (n : KS2) (ha : 0 < a) : angle (emit n a) = n := by
  apply Subtype.ext
  apply smul_right_injective _ ha.ne'
  have h := dir_eq (emit n a)
  rw [emit_rad n ha] at h
  dsimp only
  rw [h, emit, ksp_ktx]

lemma angle_shift (t : K) (x : KV 4) : angle (shiftT t x) = angle x := by
  rw [angle, ksp_shiftT]
  rfl

lemma ray_eq (hx : StationaryAt f x) : f (emit (angle x) (srad x)) = f x := by
  simpa [shiftT, emit, dir_eq] using hx (-x 0)

lemma pos_of_rate (h : ExactPrice q (srad x)) : 0 < srad x :=
  (srad_nonneg x).lt_of_ne h.ne_zero.symm

lemma Glide.rays (h : Glide w φ) (f : KV 4 → E) (n : KS2) :
    ∃ b : K, 0 < b ∧ ExactPrice 0 b ∧ ∃ m : KS2, ∀ a, 0 < a →
      StationaryAt f (φ (emit n a)) → f (φ (emit n a)) = f (emit m (a*b)) := by
  let y := φ (emit n 1)
  have hy : ExactPrice 0 (srad y) := by
    rw [← neg_zero]
    apply h.rate
    rw [neg_zero, emit_rad n zero_lt_one]
    exact .one
  refine ⟨srad y, pos_of_rate hy, hy, angle y, fun a ha => ?_⟩
  have e : emit n a = a • emit n 1 := by
    simp only [emit, ← ktx_smul, one_smul, mul_zero]
  rw [e, h.scale _ _ ha]
  intro hs
  simpa only [y, shiftT, add_neg_cancel, ksp_smul, emit, mul_smul, dir_eq]
    using (hs (-((a • y) 0))).symm

def spatial : KV 4 →ₗ[K] KV 3 where
  toFun := ksp
  map_add' := ksp_add
  map_smul' := ksp_smul

def embed : KV 3 →ₗ[K] KV 4 where
  toFun := ktx 0
  map_add' x y := by rw [← ktx_add, add_zero]
  map_smul' c x := by rw [RingHom.id_apply, ← ktx_smul, mul_zero]

lemma lifts_emit {A : Set X} {n : X → KS2} {a : X → K} (hn : LiftsOn n A) (ha : LiftsOn a A) :
    LiftsOn (fun x => emit (n x) (a x)) A :=
  (ha.smul hn.ksph_val).linear embed

lemma hol_emit (a : K) (n : KS2) : Hol (fun m => emit m a) (kBall p n) :=
  fun _ ha _ => ((Arc.const _).smul ha.ksph_val).linear embed

lemma emit_disc (n : KS2) (ha : 0 < a) :
    Set.MapsTo (fun m => emit m a) (kBall p n) (discAF p (emit n a)) := by
  intro m hm
  change High p ((srad _)⁻¹ • (emit m a - emit n a))
  rw [emit_rad n ha, emit, emit, ← ktx_sub, sub_self, ← smul_sub, ← ktx_smul,
    inv_smul_smul₀ ha.ne', mul_zero]
  exact High.zero.ktx (KSph.mem_kBall_iff.mp hm)

lemma exact_sp (h : ExactPrice q (srad x)) : ExactPrice q (ksp x) := by
  rwa [rad_eq, exactPrice_krad_iff] at h

lemma lifts_angle : LiftsOn angle punctured := by
  refine liftsOn_toSph.comp (LiftsOn.id.linear spatial) ?_
  intro x hx
  obtain ⟨_,hs⟩ := rate (ne_of_gt hx)
  exact (exact_sp hs).ne_zero

variable [KmanTheory]

lemma hol_angle (hw : 0 ≤ w) (hx : srad x ≠ 0) : Hol angle (discAF w x) :=
  let ⟨_,hs⟩ := rate hx
  (hol_toSph _ _).comp (Hol.id.linear spatial)
    (fun _ hy => exact_sp (cost_discAF hs hw hy))

lemma angle_disc (hw : 0 ≤ w) (hx : srad x ≠ 0) :
    Set.MapsTo angle (discAF w x) (kBall w (angle x)) := by
  intro y hy
  rw [KSph.mem_kBall_iff, mem_disc]
  obtain ⟨s,hs⟩ := rate hx
  have hh : Hol (fun x => (angle x).1) (discAF 0 x) :=
    fun _ ha hm => ((hol_angle le_rfl hx).arc ha hm).ksph_val
  have hy' := discAF_mono hw _ hy
  rw [discAF_eq hs] at hh hy hy'
  have := hh.high_sub_disc (fun _ _ => (exactPrice_ksph_val _).price)
    hy' mem_disc_self (mem_disc.mp hy)
  simpa only [zero_add, sub_sub_sub_cancel_right, sub_zero] using this

/-! ### Notes -/

variable [ElemTheory] [Neck.TateTheory]

def positive : Set K := Set.Ioi 0

lemma zone_pos (hw : 0 ≤ w) : Zone positive w := by
  refine ⟨hw, fun hx => hx, fun {x} hx y hy => ?_⟩
  obtain ⟨_,hs⟩ := rate (ne_of_gt hx)
  exact pos_of_rate (cost_discAF hs hw hy)

lemma tune_fee : InTune k q f ↔ Fee positive k q f :=
  ⟨fun h _ hx _ => h _ hx, fun h _ hx => h _ hx (ne_of_gt hx)⟩

lemma tune_iff : InTune k q f ↔
    ∀ x ∈ punctured, ∀ s, ExactPrice (-s) (srad x) → Price (q-k*s) (f x) :=
  tune_fee.trans fee_iff

lemma note_free (h : Note p k f) : Free positive p k f :=
  ⟨h.lifts,h.hol,h.sta, h.bounded.imp fun _ hb => tune_fee.mp hb⟩

lemma note (h : Free positive p k f) (ht : ∀ n, ∃ c : K → E, Neck.Tate c ∧
    ∀ a, 0 < a → f (emit n a) = a^k • c (K.log a)) : Note p k f :=
  ⟨h.lifts,h.hol,h.sta, h.bounded.imp fun _ hb => tune_fee.mpr hb, ht⟩

lemma note_congr (h : Note p k f) (hp : 0 ≤ p) (he : Set.EqOn f g punctured) : Note p k g := by
  apply note ((note_free h).congr (zone_pos hp) he)
  intro n
  obtain ⟨c,hc,hs⟩ := h.tone n
  exact ⟨c,hc,fun a ha => (he (emit_pos n ha)).symm.trans (hs a ha)⟩

lemma note_mono (h : Note p k f) (hp : p ≤ w) : Note w k f :=
  note ((note_free h).restrict Set.Subset.rfl hp) h.tone

lemma tone (h : Note p k f) (n : KS2) :
    ∃ c : K → E, Neck.Tate c ∧ ∀ a, 0 < a → f (emit n a) = a^k • c (K.log a) :=
  h.tone n

lemma note_add (h : Note p k f) (hg : Note p k g) : Note p k (fun x => f x + g x) := by
  apply note ((note_free h).add (note_free hg))
  intro n
  obtain ⟨_,hc,hc'⟩ := tone h n
  obtain ⟨_,hd,hd'⟩ := tone hg n
  refine ⟨_,hc.add hd, fun a ha => ?_⟩
  rw [hc' a ha, hd' a ha, smul_add]

lemma note_linear (h : Note p k f) (L : E →ₗ[K] F) : Note p k (fun x => L (f x)) := by
  apply note ((note_free h).linear L)
  intro n
  obtain ⟨_,hc,hc'⟩ := tone h n
  exact ⟨_,hc.linear L, fun a ha => by rw [hc' a ha, map_smul]⟩

lemma note_smul {u : KV 4 → K} (h : Note p k u) (hg : Note p l g) :
    Note p (k+l) (fun x => u x • g x) := by
  apply note ((note_free h).smul (note_free hg))
  intro n
  obtain ⟨_,hc,hc'⟩ := tone h n
  obtain ⟨_,hd,hd'⟩ := tone hg n
  refine ⟨_,hc.smul hd, fun a ha => ?_⟩
  rw [hc' a ha, hd' a ha, zpow_add₀ ha.ne', smul_eq_mul, mul_smul, mul_smul, smul_comm _ (a^l)]

lemma note_zero : Note p k (fun _ => (0 : E)) :=
  note .zero (fun _ => ⟨_, .const 0, fun _ _ => (smul_zero _).symm⟩)

lemma note_const (c : E) : Note p 0 (fun _ => c) :=
  note (.const _) (fun _ => ⟨_, .const c, fun _ _ => by rw [zpow_zero, one_smul]⟩)

lemma note_coord (i : Fin 3) : Note p 1 (fun x => x i.succ) where
  lifts := LiftsOn.id.apply _
  hol _ _ := Hol.id.apply _
  sta x _ t := by simp [shiftT,ksp_apply]
  bounded := by
    refine ⟨0, tune_iff.mpr (fun x _ s hs => ?_)⟩
    have := (exact_sp hs).price.apply i
    simpa [ksp_apply] using this
  tone n := ⟨_, .const (n.1 i), fun _ _ => by simp⟩

lemma note_glide (h : Note p k f) (hp : 0 ≤ p) (hg : Glide p φ) :
    Note p k (fun x => f (φ x)) := by
  apply note ((note_free h).glide (zone_pos hp) hg le_rfl)
  intro n
  obtain ⟨b,hb,-,m,he⟩ := hg.rays f n
  obtain ⟨c,hc,hc'⟩ := tone h m
  have ht : Neck.Tate (fun z => c (z + K.log b)) :=
    hc.comp (Neck.Tate.id.add (.const _)) fun _ hz => Price.add hz (.log _)
  refine ⟨_,ht.const_smul (b^k), fun a ha => ?_⟩
  have hx : φ (emit n a) ∈ punctured := hg.zone (zone_pos hp) le_rfl (emit_pos n ha)
  rw [he a ha (h.sta _ hx), hc' _ (mul_pos ha hb), K.log_mul ha.ne' hb.ne', mul_zpow, mul_smul]

variable {c : KS2 → K → E}

lemma make_emit (k : ℤ) (c : KS2 → K → E) (n : KS2) (ha : 0 < a) :
    Note.make k c (emit n a) = a^k • c n (K.log a) := by
  change srad (emit n a) ^ k • c (angle (emit n a)) _ = _
  rw [emit_rad n ha, emit_dir n ha]

lemma tune_make (k : ℤ) (hb : ∀ n z, Price 0 z → Price q (c n z)) :
    InTune k q (Note.make k c) := by
  intro x hx
  rw [Note.make, zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ (ne_of_gt hx))]
  exact hb _ _ (.log _)

lemma lifts_log : LiftsOn (fun x => K.log (srad x)) punctured :=
  lifts_rad.log (fun _ hx => ne_of_gt hx)

lemma hol_log_rad (hp : 0 ≤ p) (hx : srad x ≠ 0) :
    Hol (fun x => K.log (srad x)) (discAF p x) := by
  intro d ha hm
  obtain ⟨_,hs⟩ := rate hx
  have h0 := cost_discAF hs hp (hm High.zero)
  exact ((hol_rad hp hx).arc ha hm).log h0.low
    (fun _ ht => (cost_discAF hs hp (hm ht)).price.sub h0.price)

lemma lifts_zpow (k : ℤ) : LiftsOn (fun x => srad x ^ k) punctured :=
  lifts_pow lifts_rad (fun _ hx => ne_of_gt hx) k

lemma hol_zpow (hp : 0 ≤ p) (hx : srad x ≠ 0) (k : ℤ) :
    Hol (fun x => srad x ^ k) (discAF p x) :=
  let ⟨_,hs⟩ := rate hx
  hol_pow (hol_rad hp hx) (fun _ => cost_discAF hs hp) k

lemma hol_coeff (h : Note.Coeff p c) (n : KS2) :
    Hol (Function.uncurry c) (kBall p n ×ˢ Neck.logDisk) :=
  hol_prod (fun m _ => (h.tate m).hol) (fun _ hz => h.ang _ hz n)

lemma note_make (h : Note.Coeff p c) (hp : 0 ≤ p) (k : ℤ) : Note p k (Note.make k c) where
  lifts := (lifts_zpow k).smul
    (h.lifts.comp (lifts_angle.pair lifts_log) (fun _ _ => ⟨trivial,Price.log _⟩))
  hol x hx :=
    have hn : srad x ≠ 0 := ne_of_gt hx
    (hol_zpow hp hn k).smul
      ((hol_coeff h _).comp ((hol_angle hp hn).pair (hol_log_rad hp hn))
        (fun _ hy => ⟨angle_disc hp hn hy, Price.log _⟩))
  sta _ _ _ := by rw [Note.make, Note.make, srad_shiftT, ksp_shiftT]
  bounded := h.bounded.imp (fun _ => tune_make k)
  tone n := ⟨_,h.tate n,fun _ ha => make_emit k c n ha⟩

lemma coeff_const (u : E) : Note.Coeff p (fun _ _ => u) where
  tate _ := .const _
  lifts := .const _
  ang _ _ _ := .const _
  bounded := let ⟨q,hq⟩ := exists_price u; ⟨q, fun _ _ _ => hq⟩

lemma note_rad (hp : 0 ≤ p) (k : ℤ) : Note p k (fun x => srad x ^ k) := by
  refine note_congr (note_make (coeff_const (1 : K)) hp k) hp ?_
  intro x _
  simp [Note.make]

/-! ### The two exterior annuli -/

def flank (w : ℝ) : Set K := {a | 3 ≤ a ∨ High w (a-3)}
def far (w : ℝ) (T : K) : Set K := {a ∈ flank w | High 0 (T/a)}

lemma far_sub : ann (far w T) ⊆ ann (flank w) := fun _ hx => hx.1

lemma zone_flank (hw : 0 ≤ w) : Zone (flank w) w :=
  ⟨hw, srad_pos hw, discAF_subset hw⟩

lemma tpos (ht : Tuned w p T) : 0 < T := zero_lt_one.trans_le ht.one_le

lemma tlow (ht : Tuned w p T) : Low 0 T :=
  ExactPrice.one.low.of_abs_le (by rw [abs_one, abs_of_pos (tpos ht)]; exact ht.one_le)

lemma far_mem (ht : Tuned w p T) (ha : 0 < a) (hr : High 0 (T/a)) :
    a ∈ far w T := by
  refine ⟨Or.inl ?_,hr⟩
  by_contra! he
  have : Price 0 a := (Price.ofNat 3).of_le ha.le he.le
  have h := hr.mul_price this
  rw [add_zero, div_mul_cancel₀ _ ha.ne'] at h
  exact (lt_irrefl _ (h.lt (tlow ht)))

lemma zone_far (ht : Tuned w p T) : Zone (far w T) p where
  width := ht.nonneg
  pos hx := srad_pos ht.nonneg' hx.1
  disc {x} hx y hy := by
    obtain ⟨_,hs⟩ := (zone_flank ht.nonneg').rate hx.1
    have hs' := cost_discAF hs ht.nonneg hy
    apply far_mem ht (pos_of_rate hs')
    have := hx.2.mul_price (hs.price.div hs'.low)
    rwa [sub_self, add_zero, div_mul_div_cancel₀ hs.ne_zero] at this

def point (T : K) (n : KS2) (a : K) := emit n (T/a)

lemma point_rad (ht : Tuned w p T) (n : KS2) (ha : a ∈ Neck.belt 0) :
    srad (point T n a) = T/a :=
  emit_rad n (div_pos (tpos ht) ha.1)

lemma point_far (ht : Tuned w p T) (n : KS2) (ha : a ∈ Neck.belt 0) :
    point T n a ∈ ann (far w T) := by
  change srad _ ∈ far w T
  rw [point_rad ht n ha]
  apply far_mem ht (div_pos (tpos ht) ha.1)
  rw [div_div_cancel₀ (tpos ht).ne']
  exact ha.2.1

lemma far_belt (ht : Tuned w p T) (hx : x ∈ ann (far w T)) :
    T/srad x ∈ Neck.belt 0 :=
  Neck.mem_belt_zero.mpr ⟨div_pos (tpos ht) ((zone_far ht).pos hx), hx.2⟩

include R in
lemma fee_flank : Fee (flank w) k q f ↔ BoundAF w 0 (-(k:ℝ)) q f := by
  rw [fee_iff]
  simp only [sub_eq_add_neg, ← neg_mul]
  exact ⟨BoundAF.of_val, fun h _ hx _ => h.val hx⟩

include R in
lemma bound (h : InTune k q f) (hw : 0 ≤ w) : BoundAF w 0 (-(k:ℝ)) q f :=
  fee_flank.mp ((tune_fee.mp h).restrict (fun _ hx => srad_pos hw hx))

include R in
lemma bound_iff (hw : 0 ≤ w) : BoundAF w 0 (-(k:ℝ)) q f ↔
    ∀ x ∈ extAF w, Price q (srad x ^ (-k) • f x) :=
  fee_flank.symm.trans ⟨fun h _ hx => h _ hx ((zone_flank hw).nezero hx), fun h _ hx _ => h _ hx⟩

lemma flank_free (h : Ear w p T k f) : Free (flank w) w k f :=
  ⟨h.reg.lifts, h.reg.hol, h.sta, h.bounded.imp fun _ => fee_flank.mpr⟩

lemma far_free (h : Ear w p T k f) : Free (far w T) p k f where
  lifts := h.reg.lifts.mono far_sub
  hol x hx := h.wide x hx.1 hx.2
  sta x hx := h.sta x hx.1
  bounded := (flank_free h).bounded.imp fun _ hb => hb.restrict far_sub

lemma ear (hf : Free (flank w) w k f) (hf' : Free (far w T) p k f)
    (hn : ∀ n, Neck.End (Ear.ray T k f n)) : Ear w p T k f where
  reg := ⟨hf.lifts,hf.hol⟩
  sta := hf.sta
  bounded := hf.bounded.imp fun _ => fee_flank.mp
  neck := hn
  wide x hx h' := hf'.hol x ⟨hx,h'⟩

lemma ray_def (T : K) (k : ℤ) (f : KV 4 → E) (n : KS2) (a : K) :
    Ear.ray T k f n a = (T/a)^(-k) • f (point T n a) := rfl

lemma ray_here (ht : Tuned w p T) (hx : StationaryAt f x) :
    Ear.ray T k f (angle x) (T/srad x) = srad x ^ (-k) • f x := by
  rw [ray_def, point, div_div_cancel₀ (tpos ht).ne', ray_eq hx]

lemma ray_price (ht : Tuned w p T) (hb : Fee (far w T) k q f) (n : KS2)
    (a : K) (ha : a ∈ Neck.belt 0) : Price q (Ear.ray T k f n a) := by
  have hx := point_far ht n ha
  have := hb _ hx ((zone_far ht).nezero hx)
  rw [point_rad ht n ha] at this
  exact this

lemma ray_congr (ht : Tuned w p T) (he : Set.EqOn f g (extAF w)) (n : KS2) :
    Set.EqOn (Ear.ray T k f n) (Ear.ray T k g n) (Neck.belt 0) := by
  intro a ha
  rw [ray_def, ray_def, he (point_far ht n ha).1]

lemma ear_congr (h : Ear w p T k f) (ht : Tuned w p T) (he : Set.EqOn f g (extAF w)) :
    Ear w p T k g :=
  ear ((flank_free h).congr (zone_flank ht.nonneg') he)
    ((far_free h).congr (zone_far ht) (he.mono far_sub))
    (fun n => (h.neck n).congr (ray_congr ht he n))

variable [Neck.ExpansionTheory] [Neck.NeckTheory]

lemma ear_zero : Ear w p T k (fun _ => (0 : E)) := by
  apply ear .zero .zero
  intro n
  apply (Neck.Both.const .zero 0).congr
  intro a _
  simp [Ear.ray]

lemma ear_const (c : E) : Ear w p T 0 (fun _ => c) := by
  apply ear (.const _) (.const _)
  intro n
  apply (Neck.Both.const .zero c).congr
  intro a _
  simp [Ear.ray]

lemma ear_add (h : Ear w p T k f) (hg : Ear w p T k g) : Ear w p T k (fun x => f x + g x) := by
  apply ear ((flank_free h).add (flank_free hg)) ((far_free h).add (far_free hg))
  intro n
  apply ((h.neck n).add (hg.neck n)).congr
  intro a _
  simp [Ear.ray]

lemma ear_linear (h : Ear w p T k f) (L : E →ₗ[K] F) : Ear w p T k (fun x => L (f x)) := by
  apply ear ((flank_free h).linear L) ((far_free h).linear L)
  intro n
  apply ((h.neck n).linear L).congr
  intro a _
  simp [Ear.ray]

lemma ear_smul {u : KV 4 → K} (h : Ear w p T k u) (hg : Ear w p T l g) :
    Ear w p T (k+l) (fun x => u x • g x) := by
  apply ear ((flank_free h).smul (flank_free hg)) ((far_free h).smul (far_free hg))
  intro n
  by_cases he : T = 0
  · subst T
    unfold Ear.ray
    simp only [zero_div]
    exact .const .zero _
  apply ((h.neck n).smul (hg.neck n)).congr
  intro a ha
  simp only [Ear.ray]
  rw [neg_add, zpow_add₀ (div_ne_zero he ha.1.ne'), smul_eq_mul, mul_smul, mul_smul,
    smul_comm _ ((T/a)^(-l))]

lemma ear_sub (h : Ear w p T k f) (hg : Ear w p T k g) : Ear w p T k (f-g) := by
  rw [sub_eq_add_neg]
  exact ear_add h (ear_linear hg (-LinearMap.id))

lemma shut_ear (ht : Tuned w p T) :
    Shut (flank w) k (Ear w p T k (E := E)) where
  sub := ear_sub
  smul c _ h := ear_linear h (c • LinearMap.id)
  approx {f} ha := by
    apply ear
    · apply Free.of_approx (zone_flank ht.nonneg')
      exact fun q => let ⟨_,hg,hb⟩ := ha q; ⟨_,flank_free hg,hb⟩
    · apply Free.of_approx (zone_far ht)
      exact fun q => let ⟨_,hg,hb⟩ := ha q; ⟨_,far_free hg,hb.restrict far_sub⟩
    · intro n
      apply Neck.Both.of_uniform
      intro q
      obtain ⟨g,hg,hb⟩ := ha q
      refine ⟨_,hg.neck n,fun a nh => ?_⟩
      simpa only [ray_def, Pi.sub_apply, smul_sub] using ray_price ht (hb.restrict far_sub) n a nh

lemma ear_glide (h : Ear w p T k f) (ht : Tuned w p T) (hg : Glide w φ) :
    Ear w p T k (fun x => f (φ x)) := by
  apply ear ((flank_free h).glide (zone_flank ht.nonneg') hg le_rfl)
    ((far_free h).glide (zone_far ht) hg ht.le)
  intro n
  obtain ⟨b,hb,hpb,m,he⟩ := hg.rays f n
  have hi : Price 0 b⁻¹ := by simpa using hpb.inv.price
  apply (((h.neck m).scale_end (inv_pos.mpr hb) hi).const_smul (b^k)).congr
  intro a ha
  have hx := hg.zone (zone_far ht) ht.le (point_far ht n ha)
  have hr := div_pos (tpos ht) ha.1
  simp only [ray_def, point]
  rw [he _ hr (h.sta _ hx.1), mul_comm b⁻¹, ← div_div, div_inv_eq_mul,
    mul_zpow, mul_smul, smul_comm (b^k), zpow_neg b, smul_inv_smul₀ (zpow_ne_zero _ hb.ne')]

lemma ear_up (h : Ear w p T k f) (ht : Tuned w p T) (hl : k ≤ l) :
    Ear w p T l f := by
  refine { h with bounded := ?_, neck := ?_ }
  · obtain ⟨q,hb⟩ := h.bounded
    exact ⟨q,hb.decay ht.nonneg' (neg_le_neg (by exact_mod_cast hl))⟩
  · obtain ⟨d,hd⟩ : ∃ d : ℕ, l = k+d := ⟨(l-k).toNat, by omega⟩
    intro n
    have hp : Neck.End (fun a => (a/T)^d) := by
      simp only [div_eq_mul_inv]
      exact ((Neck.Both.id .zero).mul (.const .zero _)).pow d
    apply (hp.smul (h.neck n)).congr
    intro a ha
    simp only [ray_def]
    rw [← mul_smul, hd, neg_add_rev, zpow_add₀ (div_ne_zero (tpos ht).ne' ha.1.ne'),
      zpow_neg _ (d : ℤ), ← inv_zpow, inv_div, zpow_natCast]

lemma ear_mono (h : Ear w p T k f) (ht : Tuned w p T)
    {w' p' : ℝ} {T' : K} (ht' : Tuned w' p' T')
    (hw : w ≤ w') (hp : p ≤ p') (hb : Price 0 (T / T')) (hk : k ≤ l) :
    Ear w' p' T' l f := by
  refine ear_up (k := k) ?_ ht' hk
  apply ear ((flank_free h).restrict (extAF_mono hw) hw)
  · refine (far_free h).restrict (fun x hx => ⟨extAF_mono hw hx.1,?_⟩) hp
    have := hb.mul_high hx.2
    rwa [add_zero, div_mul_div_cancel₀ (tpos ht').ne'] at this
  · intro n
    apply ((h.neck n).scale_end (div_pos (tpos ht) (tpos ht')) hb).congr
    intro a _
    simp only [ray_def, point]
    rw [← div_div, div_div_cancel₀ (tpos ht).ne']

lemma tate_reflect {c : K → E} (h : Neck.Tate c) (T : K) :
    Neck.Tate (fun z => c (K.log T - z)) :=
  h.comp ((Neck.Tate.const _).sub .id) fun _ hz => (Price.log T).sub hz

lemma tone_solo {c : K → E} (hc : Neck.Tate c)
    (he : ∀ a, 0 < a → f (emit n a) = a^k • c (K.log a))
    (ht : 0 < T) :
    Neck.End (Ear.ray T k f n) ∧ ∀ z, Price 0 z → Ear.leading T k f n z = c z := by
  have hd := tate_reflect hc T
  have hg := hd.both_log .zero
  have h : Set.EqOn (Ear.ray T k f n) (fun a => c (K.log T - K.log a)) (Neck.belt 0) := by
    intro a ha
    have hp := div_pos ht ha.1
    rw [ray_def, point, he _ hp, zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ hp.ne'),
      K.log_div ht.ne' ha.1.ne']
  refine ⟨hg.congr h.symm,fun z hz => ?_⟩
  rw [Ear.leading, ← hg.coeff_congr h.symm, hd.coeff_log .zero 0 ((Price.log T).sub hz),
    ite_eq_left rfl, sub_sub_cancel]

lemma leading_make (h : Note.Coeff p c) (ht : 0 < T) (k : ℤ) (n : KS2) (z : K)
    (hz : Price 0 z) : Ear.leading T k (Note.make k c) n z = c n z :=
  (tone_solo (h.tate n) (fun _ => make_emit k c n) ht).2 z hz

lemma note_ear (h : Note p k f) (ht : Tuned w p T) : Ear w p T k f :=
  ear ((note_free h).restrict (fun _ hx => srad_pos ht.nonneg' hx) ht.le)
    ((note_free h).restrict (fun _ hx => (zone_far ht).pos hx) le_rfl)
    (fun n => let ⟨_,hc,he⟩ := tone h n; (tone_solo hc he (tpos ht)).1)

lemma note_top (h : Note p k f) (ht : 0 < T) : Set.EqOn f (Ear.top T k f) punctured := by
  intro x hx
  obtain ⟨_,hc,he⟩ := tone h (angle x)
  change f x = srad x ^ k • Ear.leading T k f (angle x) _
  rw [(tone_solo hc he ht).2 _ (Price.log _), ← he _ hx, ray_eq (h.sta x hx)]

lemma ear_D (h : Ear w p T k f) (ht : Tuned w p T) (i : Fin 4) :
    Ear w p T (k-1) (Cal.D i f) := by
  have hd := (shut_ear ht).diff_scaled (zone_flank ht.nonneg') (flank_free h)
    (fun _ => ear_glide h ht) i
  rw [sub_eq_neg_add]
  refine ear_congr (ear_smul (note_ear (note_rad ht.nonneg (-1)) ht) hd) ht ?_
  intro x hx
  dsimp only
  rw [zpow_neg, zpow_one, inv_smul_smul₀ (srad_pos ht.nonneg' hx).ne']

/-! ### Sentinels and uniqueness -/

lemma window_leading (h : Neck.End (Ear.ray T k f n)) (hr : 0 < r)
    (ha : ∀ a ∈ Neck.belt 0, ExactPrice r a → Price q (Ear.ray T k f n a))
    (z : K) : Price q (Ear.leading T k f n z) := by
  have hm : mon r ∈ Neck.belt 0 := Neck.mem_belt_zero.mpr ⟨mon_pos _, (Price.mon r).high hr⟩
  have hwin (t : K) (ht : t ∈ delta) := ha _ (Neck.belt_window hm ht)
    (by simpa using (ExactPrice.mon r).mul (ExactPrice.one.add ht))
  simpa [Ear.leading, Neck.monom] using h.window hm hwin 0 (K.log T - z)

lemma note_sentinel (h : Note p k f) (s : ℝ)
    (hb : ∀ x ∈ punctured, ExactPrice s (srad x) → Price q (srad x ^ (-k) • f x)) :
    InTune k q f := by
  let T := mon (s+1)
  have ht : 0 < T := mon_pos _
  refine InTune.congr ?_ (note_top h ht).symm
  change InTune _ _ (Note.make _ _)
  apply tune_make
  intro n z _
  obtain ⟨_,hc,he⟩ := tone h n
  refine window_leading (tone_solo hc he ht).1 zero_lt_one (fun a ha hp => ?_) z
  have hr := div_pos ht ha.1
  have := hb _ (emit_pos n hr)
  rw [emit_rad n hr] at this
  exact this (by simpa using (ExactPrice.mon (s+1)).div hp)

lemma ratio_small (hx : x ∈ extAF w) (hn : x ∉ ann (far w T)) :
    Price 0 (srad x / T) := by
  have hnot : ¬ High 0 (T / srad x) := fun h => hn ⟨hx,h⟩
  have hl : Low 0 (T / srad x) := hnot
  simpa using hl.inv

lemma ear_sentinel (h : Ear w p T k f) (ht : Tuned w p T)
    (hb : ∀ q' < q, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ extAF w, Price (-δ) (srad x / T) →
      Price q' (srad x ^ (-k) • f x)) :
    BoundAF w 0 (-(k:ℝ)) q f := by
  refine (bound_iff ht.nonneg').mpr (fun x hx => ?_)
  by_cases hn : x ∈ ann (far w T)
  · rw [← ray_here ht (h.sta x hx)]
    refine (h.neck _).sentinel_end ?_ _ (far_belt ht hn)
    intro q' hq'
    obtain ⟨δ,hδ,hl⟩ := hb q' hq'
    refine ⟨δ,hδ,fun a ha hpa => ?_⟩
    have := hl _ (point_far ht (angle x) ha).1
    rw [point_rad ht _ ha, div_right_comm T a T, div_self (tpos ht).ne', one_div] at this
    exact this (Low.of_not hpa).inv
  · exact Price.close fun q' hq' =>
      let ⟨_,hδ,hl⟩ := hb q' hq'
      hl x hx ((ratio_small hx hn).mono (neg_nonpos.mpr hδ.le))

lemma leading_add (h : Ear w p T k f) (hg : Ear w p T k g) (n : KS2) (z : K) :
    Ear.leading T k (fun x => f x + g x) n z = Ear.leading T k f n z + Ear.leading T k g n z := by
  have he : Ear.ray T k (fun x => f x + g x) n =
      fun a => Ear.ray T k f n a + Ear.ray T k g n a :=
    funext fun _ => smul_add _ _ _
  rw [Ear.leading, he]
  exact (h.neck n).coeff_add (hg.neck n) _ _

lemma leading_sub (h : Ear w p T k f) (hg : Ear w p T k g) (n : KS2) (z : K) :
    Ear.leading T k (f-g) n z = Ear.leading T k f n z - Ear.leading T k g n z := by
  apply eq_sub_of_add_eq
  rw [← leading_add (ear_sub h hg) hg]
  simp

lemma leading_zero (h : Ear w p T k f) (ht : Tuned w p T)
    {b : ℝ} (hb : BoundAF w 0 (-b) q f) (hk : b < k) (n : KS2) (z : K) :
    Ear.leading T k f n z = 0 := by
  apply eq_of_price
  intro q'
  rw [sub_zero]
  obtain ⟨t,htt⟩ := exists_exact (tpos ht).ne'
  obtain ⟨r,hr⟩ := exists_gt (max 0 ((q'-q)/(k-b) + t))
  obtain ⟨hr0,hqr⟩ := max_lt_iff.mp hr
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (sub_pos.mpr hk)] at hqr
  refine window_leading (h.neck n) hr0 (fun a ha hp => ?_) z
  have hs : ExactPrice (-(r-t)) (srad (point T n a)) := by
    rw [point_rad ht _ ha, neg_sub]
    exact htt.div hp
  rw [ray_def, ← point_rad ht n ha, norm_price hs]
  exact (hb.val (point_far ht _ ha).1 hs).mono (by linarith only [hqr])

lemma top_unique (h : Ear w p T k f) (ht : Tuned w p T) (hg : Note p k g) {b : ℝ}
    (hb : BoundAF w 0 (-b) q (f-g)) (hk : b < k) : Set.EqOn (Ear.top T k f) g punctured := by
  intro x hx
  have hg' := note_ear hg ht
  have he n z := leading_zero (ear_sub h hg') ht hb hk n z
  simp only [leading_sub h hg', sub_eq_zero] at he
  rw [note_top hg (tpos ht) hx, Ear.top, Ear.top, he]

lemma top_eq (h : Ear w p T k f) (ht : Tuned w p T) (hg : Note p k g)
    (hfg : Ear w p T (k-1) (f-g)) : Set.EqOn (Ear.top T k f) g punctured :=
  let ⟨_,hb⟩ := hfg.bounded
  top_unique h ht hg hb (by simp)

lemma top_congr (h : Ear w p T k f) (ht : Tuned w p T) (he : Set.EqOn f g (extAF w)) :
    Ear.top T k f = Ear.top T k g := by
  funext x
  unfold Ear.top Ear.leading
  rw [(h.neck _).coeff_congr (ray_congr ht he _)]

lemma top_add (h : Ear w p T k f) (hg : Ear w p T k g) :
    Ear.top T k (fun x => f x + g x) = Ear.top T k f + Ear.top T k g := by
  funext x
  simp only [Ear.top, leading_add h hg, smul_add, Pi.add_apply]

lemma top_sub (h : Ear w p T k f) (hg : Ear w p T k g) :
    Ear.top T k (f-g) = Ear.top T k f - Ear.top T k g := by
  funext x
  simp only [Ear.top, leading_sub h hg, smul_sub, Pi.sub_apply]

lemma top_linear (h : Ear w p T k f) (L : E →ₗ[K] F) :
    Ear.top T k (fun x => L (f x)) = fun x => L (Ear.top T k f x) := by
  have he n : Ear.ray T k (fun x => L (f x)) n = fun a => L (Ear.ray T k f n a) :=
    funext fun _ => (L.map_smul _ _).symm
  funext x
  unfold Ear.top Ear.leading
  rw [he, (h.neck _).coeff_linear, map_smul]

lemma coeff_zero (hz : ∀ n z, Price 0 z → Ear.leading T k f n z = 0)
    (n : KS2) : Neck.coeff 0 (Ear.ray T k f n) 0 = 0 := by
  funext z
  by_cases hp : Price 0 z
  · have := hz n _ ((Price.log T).sub hp)
    rwa [Ear.leading, sub_sub_cancel] at this
  · exact Neck.coeff_off hp

lemma bound_drop (h : Ear w p T k f) (ht : Tuned w p T)
    (hz : ∀ n z, Price 0 z → Ear.leading T k f n z = 0)
    (hb : Fee (flank w) k q f) (hp : Price r T) :
    Fee (flank w) (k-1) (q+r) f := by
  intro x hx hn
  rw [neg_sub, sub_eq_add_neg, zpow_add₀ hn, zpow_one, mul_smul]
  by_cases he : x ∈ ann (far w T)
  · obtain ⟨s,hs⟩ := exists_exact hn
    have hl := (h.neck (angle x)).price_sub_log_end
      (ray_price ht (hb.restrict far_sub) _) (far_belt ht he) (hp.div hs.low)
    rw [coeff_zero hz, Pi.zero_apply, sub_zero, ray_here ht (h.sta x hx)] at hl
    exact (hs.price.smul hl).mono (by linarith only)
  · have hl := (ratio_small hx he).mul hp
    rw [div_mul_cancel₀ _ (tpos ht).ne', zero_add] at hl
    rw [add_comm]
    exact hl.smul (hb x hx hn)

lemma ear_drop (h : Ear w p T k f) (ht : Tuned w p T)
    (hz : ∀ n z, Price 0 z → Ear.leading T k f n z = 0) : Ear w p T (k-1) f := by
  refine { h with bounded := ?_, neck := ?_ }
  · obtain ⟨_,hb⟩ := (flank_free h).bounded
    obtain ⟨_,hp⟩ := exists_price T
    exact ⟨_,fee_flank.mp (bound_drop h ht hz hb hp)⟩
  · intro n
    apply (((h.neck n).inverse_shift_end (coeff_zero hz n)).const_smul T).congr
    intro a ha
    simp only [ray_def]
    rw [neg_sub, sub_eq_add_neg, zpow_add₀ (div_ne_zero (tpos ht).ne' ha.1.ne'), zpow_one,
      mul_smul, ← mul_smul T, ← div_eq_mul_inv]

lemma improve (h : Ear w p T k f) (ht : Tuned w p T) {b : ℝ}
    (hb : BoundAF w 0 (-b) q f) (hl : b < (l:ℝ) + 1) : Ear w p T l f := by
  induction hn : (k-l).toNat generalizing k with
  | zero => exact ear_up h ht (by omega)
  | succ n ih =>
    have hk : b < k := hl.trans_le (by exact_mod_cast (show l+1 ≤ k by omega))
    exact ih (ear_drop h ht (fun n z _ => leading_zero h ht hb hk n z)) (by omega)

/-! ### Extracting the leading term -/

variable [Neck.FamilyTheory]

lemma price_leading (h : Ear w p T k f) (ht : Tuned w p T)
    (hb : BoundAF w 0 (-(k:ℝ)) q f) (n : KS2) (z : K) :
    Price q (Ear.leading T k f n z) :=
  (h.neck n).price_coeff (ray_price ht ((fee_flank.mpr hb).restrict far_sub) n) _ _

lemma price_top (h : Ear w p T k f) (ht : Tuned w p T)
    (hb : BoundAF w 0 (-(k:ℝ)) q f) : InTune k q (Ear.top T k f) :=
  tune_make k (fun n z _ => price_leading h ht hb n z)

/-- Angular regularity of log coefficients, using only annular regularity
at radii used in the expansion. Here `u` maps neck to physical radii. -/
lemma hol_from_neck (h : Free U w k f)
    {u : K → K} (hu : ∀ a ∈ Neck.belt 0, 0 < u a ∧ u a ∈ U)
    (hn : ∀ n, Neck.End (fun a => (u a)^(-k) • f (emit n (u a))))
    (j : ℤ) (z : K) (n : KS2) :
    Hol (fun m => Neck.coeff 0 (fun a => (u a)^(-k) • f (emit m (u a))) j z) (kBall w n) := by
  intro d hd hm
  refine Neck.arc_coeff (fun t _ => hn (d t)) (fun a ha => ?_) j z
  have hx : emit n (u a) ∈ ann U := by
    change srad _ ∈ U
    rw [emit_rad n (hu a ha).1]
    exact (hu a ha).2
  have hg := (h.hol _ hx).comp (hol_emit _ _) (emit_disc _ (hu a ha).1)
  exact (Arc.const _).smul (hg.arc hd hm)

variable {A : Set X}

lemma lifts_coeff {f : X → K → E} (h : ∀ x ∈ A, Neck.End (f x))
    (hl : LiftsOn (Function.uncurry f) (A ×ˢ Neck.belt 0)) (j : ℤ) :
    LiftsOn (fun v => Neck.coeff 0 (f v.1) j v.2) (A ×ˢ Neck.logDisk) :=
  Neck.lifts_coeff (.const 0) h hl (.inr fun _ _ => rfl) j

section

variable {F₀ : X → KV 4 → E} {d : X → KS2}
  (ht : Tuned w p T) (hf : ∀ x ∈ A, Ear w p T k (F₀ x))
  (hl : LiftsOn (Function.uncurry F₀) (A ×ˢ extAF w))
  (hd : LiftsOn d A)

include ht hl hd

lemma lifts_ray :
    LiftsOn (fun v => Ear.ray T k (F₀ v.1) (d v.1) v.2) (A ×ˢ Neck.belt 0) := by
  have h : LiftsOn (fun v => T / v.2) (A ×ˢ Neck.belt 0) :=
    (LiftsOn.const _).div (LiftsOn.id.snd) (fun _ hv => hv.2.1.ne')
  exact (lifts_pow h (fun _ hv => (div_pos (tpos ht) hv.2.1).ne') _).smul
    (hl.comp (LiftsOn.id.fst.pair
      (lifts_emit (hd.comp LiftsOn.id.fst (fun _ hv => hv.1)) h))
      (fun _ hv => ⟨hv.1, (point_far ht _ hv.2).1⟩))

include hf

lemma lifts_leading :
    LiftsOn (fun v => Ear.leading T k (F₀ v.1) (d v.1) v.2) (A ×ˢ Neck.logDisk) :=
  (lifts_coeff (fun x hx => (hf x hx).neck (d x)) (lifts_ray ht hl hd) 0).comp
    (LiftsOn.id.fst.pair ((LiftsOn.const _).sub LiftsOn.id.snd))
    (fun _ hv => ⟨hv.1, (Price.log T).sub hv.2⟩)

omit hd in
lemma lifts_top : LiftsOn (fun v => Ear.top T k (F₀ v.1) v.2) (A ×ˢ punctured) := by
  let X₀ := A ×ˢ punctured
  have hx : Set.MapsTo Prod.snd X₀ punctured := fun _ hv => hv.2
  have hl' : LiftsOn (fun z => F₀ z.1.1 z.2) (X₀ ×ˢ extAF w) :=
    hl.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hv => ⟨hv.1.1,hv.2⟩)
  have he := lifts_leading (A := X₀) ht (fun v hv => hf v.1 hv.1)
    hl' (lifts_angle.comp LiftsOn.id.snd hx)
  exact ((lifts_zpow k).comp LiftsOn.id.snd hx).smul
    (he.comp (LiftsOn.id.pair (lifts_log.comp LiftsOn.id.snd hx)) (fun _ hv => ⟨hv, Price.log _⟩))

end

lemma leading_coeff (h : Ear w p T k f) (ht : Tuned w p T) :
    Note.Coeff p (Ear.leading T k f) where
  tate n := tate_reflect ((h.neck n).tate_coeff 0) T
  lifts := lifts_leading ht (fun _ _ => h) (h.reg.lifts.comp LiftsOn.id.snd (fun _ hv => hv.2))
    (LiftsOn.id (U := Set.univ))
  bounded := h.bounded.imp fun _ hb n z _ => price_leading h ht hb n z
  ang z _ n := by
    refine hol_from_neck (far_free h) (u := (T / ·)) ?_ h.neck 0 (K.log T - z) n
    intro a ha
    refine ⟨div_pos (tpos ht) ha.1, ?_⟩
    rw [← point_rad ht n ha]
    exact point_far ht n ha

lemma top_note (h : Ear w p T k f) (ht : Tuned w p T) : Note p k (Ear.top T k f) :=
  note_make (leading_coeff h ht) ht.nonneg k

lemma remainder (h : Ear w p T k f) (ht : Tuned w p T) :
    Ear w p T (k-1) (f - Ear.top T k f) := by
  have hg := note_ear (top_note h ht) ht
  apply ear_drop (ear_sub h hg) ht
  intro n z hz
  rw [leading_sub h hg, sub_eq_zero]
  exact (leading_make (leading_coeff h ht) (tpos ht) k n z hz).symm

lemma arc_top {f : K → KV 4 → E} (ht : Tuned w p T)
    (h : ∀ t ∈ delta, Ear w p T k (f t))
    (ha : ∀ x ∈ extAF w, Arc (fun t => f t x)) (x : KV 4) :
    Arc (fun t => Ear.top T k (f t) x) :=
  (Arc.const _).smul (Neck.arc_coeff (fun t h' => (h t h').neck (angle x))
    (fun _ h' => (Arc.const _).smul (ha _ (point_far ht _ h').1)) _ _)

lemma top_smul {u : KV 4 → K} (h : Ear w p T k u) (hg : Ear w p T l g)
    (ht : Tuned w p T) :
    Set.EqOn (Ear.top T (k+l) (fun x => u x • g x))
      (fun x => Ear.top T k u x • Ear.top T l g x) punctured := by
  apply top_eq (ear_smul h hg) ht (note_smul (top_note h ht) (top_note hg ht))
  have ha := ear_smul (remainder h ht) hg
  have hb := ear_smul (note_ear (top_note h ht) ht) (remainder hg ht)
  rw [show k-1+l = k+l-1 by omega] at ha
  rw [← add_sub_assoc] at hb
  apply ear_congr (ear_add ha hb) ht
  intro x _
  rw [Pi.sub_apply]
  simp only [Pi.sub_apply, sub_smul, smul_sub, sub_add_sub_cancel]

lemma note_sub (h : Note p k f) (hg : Note p k g) : Note p k (f-g) := by
  rw [sub_eq_add_neg]
  exact note_add h (note_linear hg (-LinearMap.id))

lemma shut_note (hp : 0 ≤ p) : Shut positive k (Note p k (E := E)) where
  sub := note_sub
  smul c _ h := note_linear h (c • LinearMap.id)
  approx {f} ha := by
    have ht : Tuned p p 1 := ⟨hp,le_rfl,le_rfl⟩
    have he : ann (flank p) ⊆ ann positive := fun _ hx => srad_pos hp hx
    have hf : Ear p p 1 k f :=
      (shut_ear ht).approx (fun q =>
        let ⟨_,hg,hb⟩ := ha q; ⟨_,note_ear hg ht,hb.restrict he⟩)
    refine note_congr (top_note hf ht) hp ?_
    intro x hx
    apply eq_of_price
    intro q
    obtain ⟨s,hs⟩ := rate (ne_of_gt hx)
    obtain ⟨g,hg,hb⟩ := ha (q+k*s)
    have h₁ := hb.val hx hs
    have hge := note_ear hg ht
    have h₂ := price_top (ear_sub hf hge) ht (fee_flank.mp (hb.restrict he))
    rw [top_sub hf hge] at h₂
    have h₃ := (tune_fee.mp h₂).val hx hs
    rw [Pi.sub_apply, ← note_top hg zero_lt_one hx] at h₃
    simpa only [add_sub_cancel_right] using h₃.sub_trans h₁.sub_symm

lemma note_D (h : Note p k f) (hp : 0 ≤ p) (i : Fin 4) :
    Note p (k-1) (Cal.D i f) := by
  have hd := (shut_note hp).diff_scaled (zone_pos hp) (note_free h) (fun _ => note_glide h hp) i
  rw [sub_eq_neg_add]
  refine note_congr (note_smul (note_rad hp (-1)) hd) hp ?_
  intro x hx
  dsimp only
  rw [zpow_neg, zpow_one, inv_smul_smul₀ (ne_of_gt hx)]

lemma top_D (h : Ear w p T k f) (ht : Tuned w p T) (i : Fin 4) :
    Set.EqOn (Ear.top T (k-1) (Cal.D i f)) (Cal.D i (Ear.top T k f)) punctured := by
  have hg := top_note h ht
  apply top_eq (ear_D h ht i) ht (note_D hg ht.nonneg i)
  refine ear_congr (ear_D (remainder h ht) ht i) ht ?_
  intro x hx
  exact (h.reg.holAt hx).difZ_sub ((note_ear hg ht).reg.holAt hx) _

variable [GenericTheory] [IntegrationTheory]

lemma ear_average {μ : MeasureZ X} [μ.Finite] {f : X → KV 4 → E} (ht : Tuned w p T)
    (h : ∀ u ∈ μ.set, Ear w p T k (f u))
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ extAF w))
    (hb : ∀ u ∈ μ.set, BoundAF w 0 (-(k:ℝ)) q (f u)) :
    Ear w p T k (fun x => ∫ᶻ u, f u x ∂μ) ∧
    ∀ x, Ear.top T k (fun y => ∫ᶻ u, f u y ∂μ) x = ∫ᶻ u, Ear.top T k (f u) x ∂μ := by
  have h₁ := fun u hu => fee_flank.mpr (hb u hu)
  have h₂ := fun u hu => (h₁ u hu).restrict (far_sub (T := T))
  have hr n : Ear.ray T k (fun y => ∫ᶻ u, f u y ∂μ) n = fun a => ∫ᶻ u, Ear.ray T k (f u) n a ∂μ :=
    funext fun _ => (integralZ_smul ..).symm
  have hn n u hu := (h u hu).neck n
  have hli n := lifts_ray (k := k) ht hl (.const n)
  have hp n : ∃ q, ∀ u ∈ μ.set, ∀ a ∈ Neck.belt 0, Price q (Ear.ray T k (f u) n a) :=
    ⟨q, fun u hu => ray_price ht (h₂ u hu) n⟩
  constructor
  · apply ear
    · exact Free.integral (zone_flank ht.nonneg') (fun u hu => flank_free (h u hu)) hl h₁
    · exact Free.integral (zone_far ht) (fun u hu => far_free (h u hu))
        (hl.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)) h₂
    · intro n
      rw [hr]
      exact Neck.both_integralZ .zero (hn n) (hli n) (hp n)
  · intro x
    unfold Ear.top Ear.leading
    rw [hr, Neck.coeff_integralZ .zero (hn _) (hli _) (hp _), integralZ_smul]

lemma note_integral {μ : MeasureZ X} [μ.Finite] {f : X → KV 4 → E}
    (hp : 0 ≤ p) (h : ∀ u ∈ μ.set, Note p k (f u))
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ punctured))
    (hb : ∀ u ∈ μ.set, InTune k q (f u)) :
    Note p k (fun x => ∫ᶻ u, f u x ∂μ) := by
  have ht : Tuned p p 1 := ⟨hp,le_rfl,le_rfl⟩
  obtain ⟨he,hs⟩ := ear_average ht (fun u hu => note_ear (h u hu) ht)
    (hl.mono (fun _ hx => ⟨hx.1,srad_pos hp hx.2⟩)) (fun u hu => bound (hb u hu) hp)
  exact note_congr (top_note he ht) hp fun x hx =>
    (hs x).trans (integralZ_congr' fun u hu => (note_top (h u hu) zero_lt_one hx).symm)

lemma closed_eq (hw : 0 ≤ w) (hf : RegAF w f) (hg : RegAF w g)
    (he : Set.EqOn f g {x | 3 ≤ srad x}) : Set.EqOn f g (extAF w) := by
  intro x hx
  rcases hx with hx|hr
  · exact he hx
  have hx : x ∈ extAF w := Or.inr hr
  let n := angle x
  let R (t : K) := 3 + mon w * (mon 1 + t)
  let j (a : K) := ktx (x 0) (a • n.1)
  have hj : j (srad x) = x := by simp only [j, n, dir_eq, ktx_ksp]
  have h1 := (Price.mon 1).high zero_lt_one
  have hm : Set.MapsTo (fun t => j (R t)) delta (discAF w x) := by
    intro t ht
    have hh : High w (R t - srad x) := by
      have := ((Price.mon w).mul_high (h1.add ht))
      rw [add_zero] at this
      rw [show R t - srad x = mon w * (mon 1 + t) - (srad x - 3) by unfold R; ring]
      exact this.sub hr
    have hv := hh.smul_price (exactPrice_ksph_val n).price
    rw [add_zero] at hv
    have ha : High w (j (R t) - j (srad x)) := by
      unfold j
      rw [← ktx_sub, sub_self, ← sub_smul]
      exact High.zero.ktx hv
    rw [hj] at ha
    change High w _
    simpa using (srad_low hw hx).inv.smul_high ha
  have ha : Arc (fun t => j (R t)) :=
    (Arc.const _).ktx (((Arc.const _).add
      ((Arc.const _).mul ((Arc.const _).add Arc.id))).smul (.const _))
  let y := (srad x - 3)/mon w - mon 1
  have hy : y ∈ delta := by
    have := hr.div (ExactPrice.mon w).low
    rw [sub_self] at this
    exact this.sub h1
  have hyr : R y = srad x := by
    dsimp only [R, y]
    rw [add_sub_cancel, mul_div_cancel₀ _ (mon_pos w).ne', add_sub_cancel]
  suffices f (j (R y)) = g (j (R y)) by rwa [hyr,hj] at this
  refine ((hf.hol x hx).arc ha hm).eqOn_of_eventuallyEq ((hg.hol x hx).arc ha hm) ?_ hy
  apply eventually_nhdsZ_iff.mpr
  refine ⟨2, fun t ht => he ?_⟩
  rw [sub_zero] at ht
  have hpos : 0 < mon 1 + t := by
    by_contra! hn
    have hp := ht.neg.of_le (mon_pos 1).le (show mon 1 ≤ -t by linarith only [hn])
    exact (by norm_num : ¬(2:ℝ) ≤ 1) (hp.le (ExactPrice.mon 1).low)
  have hl : 3 ≤ R t := le_add_of_nonneg_right (mul_pos (mon_pos w) hpos).le
  change 3 ≤ srad (ktx _ _)
  rwa [rad_eq, ksp_ktx, krad_smul, KSph.krad_val, mul_one,
    abs_of_nonneg (le_trans (by norm_num) hl)]

end

theorem theory [AxK.Theory] [AFTheory] [ArcTheory] [KmanTheory]
    [ElemTheory] [GenericTheory] [IntegrationTheory]
    [Neck.TateTheory] [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory] : EarTheory where
  congr := ear_congr
  add := ear_add
  linear := ear_linear
  smul := ear_smul
  zero := ear_zero
  const := ear_const
  mono := fun h ht ht' => ear_mono h ht ht'
  D := ear_D
  comp_action := fun h ht hq => ear_glide h ht (glide_action hq)
  sentinel := ear_sentinel
  improve := fun h ht hb => improve h ht hb
  leading_coeff := leading_coeff
  price_leading := fun h ht hb n z _ => price_leading h ht hb n z
  note_top := top_note
  price_top := price_top
  remainder := remainder
  top_unique := fun h ht hg hb => top_unique h ht hg hb
  lifts_top := lifts_top
  arc_top := fun ht h ha x _ => arc_top ht h ha x
  top_eq := top_eq
  top_add := fun h hg _ _ _ => congrFun (top_add h hg) _
  top_linear := fun h _ L _ _ => congrFun (top_linear h L) _
  top_smul := top_smul
  top_D := top_D
  top_congr := fun h ht he _ _ => congrFun (top_congr h ht he) _
  note_congr := note_congr
  note_add := note_add
  note_linear := note_linear
  note_smul := note_smul
  note_zero := note_zero
  note_const := note_const
  note_coord := note_coord
  note_rad := note_rad
  note_mono := note_mono
  note_D := note_D
  note_price_D := fun h hp hb i =>
    tune_fee.mpr ((note_free h).price_D (zone_pos hp) (tune_fee.mp hb) i)
  note_comp_action := fun h hp hq => note_glide h hp (glide_action hq)
  note_make := note_make
  leading_make := fun h _ ht => leading_make h (zero_lt_one.trans_le ht)
  note_sentinel := note_sentinel
  ear := note_ear
  note_eq_top := fun h _ ht => note_top h (zero_lt_one.trans_le ht)
  inTune_iff := tune_iff
  bound := bound
  boundAF_iff := bound_iff
  integral := fun ht h hl hb => (ear_average ht h hl hb).1
  note_integral := note_integral
  of_approx := fun ht ha => (shut_ear ht).approx fun q =>
    let ⟨g,hg,hb⟩ := ha q; ⟨g,hg,fee_flank.mpr hb⟩
  dif := fun ht h hb ha => (shut_ear ht).dif h (fun t ht => fee_flank.mpr (hb t ht)) ha
  note_of_approx := fun hp ha => (shut_note hp).approx fun q =>
    let ⟨g,hg,hb⟩ := ha q; ⟨g,hg,tune_fee.mp hb⟩
  note_dif := fun hp h hb ha => (shut_note hp).dif h (fun t ht => tune_fee.mp (hb t ht)) ha
  eqOn_closed := closed_eq
  top_integral := fun ht h hl hb x _ => (ear_average ht h hl hb).2 x
  holAt := fun h _ _ hx => h.reg.holAt hx
  note_holAt := fun h _ hx => (note_free h).holAt hx

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Tip.Reed.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Reed
