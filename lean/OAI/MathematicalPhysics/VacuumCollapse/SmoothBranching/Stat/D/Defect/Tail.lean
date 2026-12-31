module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.DefectAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Secant estimate for the Einstein tail

* Throughout, the jet of a field is read at scale `r/N` (`r` physical radius).
  Thus the factor converting the jet remainder to the Einstein remainder
  in cylinder units is `N^2`.
* `jet_price`: smooth Taylor quotients, made to have tiny inputs by factoring
  out slightly *less* decay than is available. This gives Lipschitz control
  as part of the two-colour estimate `Dip` (see `Scale`). Only the linear
  high-low terms come close to the target; this is where the precise leak
  and high-slot rates matter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Render Micro
open scoped Matrix.Norms.Elementwise Render.ModuleShortcut
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open Filter
open scoped Topology ContDiff

local notation "N" => Freq.N

open EinTaylor
local notation "J" => Jets ℝ

section
variable [Freq] [Later] [DilationAPI]

private theorem quotient {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set E} {p : Ground S} {b : Bath}
    {g x y : Hy (Duo E)} {A R : Hy ℝ}
    (hg : Dip b 1 g g) (hs : Side p g g) (hx : Dip b A x y)
    (hp : Ev (R ≠ 0)) (ha : A ≺ₛ R) (hr : R ≺ₛ 1)
    {M : E → E → F} {T : E × E × ℝ → F} {n : ℕ}
    (hd : ∀ z ∈ S, ContDiffAt ℝ ∞ T (z, 0, 0))
    (he : ∀ z ∈ S, ∀ᶠ w in 𝓝 ((z, 0, 0) : E × E × ℝ),
      M w.1 (w.2.2 • w.2.1) = w.2.2 ^ n • T w) :
    Dip b (R ^ n) (fun i => puncture fun z => M (g i z) (x i z))
      (fun i => puncture fun z => M (g i z) (y i z)) := by
  let c : Hy (Duo ℝ) := fun _ => puncture fun _ => R
  have hc : Dip b R c c :=
    .fixed b ((CNice.const (by fgrow [])).scC wide _)
  have ht : R⁻¹ * A ≺ₛ 1 := by fgrow [ha]
  have u := hx.smul R⁻¹
  have v := hs.prod ((u.side_zero ht).prod (hc.side_zero hr))
  have w := (hg.pair ((u.trans ht.bound).pair (hc.trans hr.bound))).compose v
    (Φ := T) (by
      rintro ⟨_, _, _⟩ ⟨hz, rfl, rfl⟩; exact hd _ hz)
  have eqn {x : Hy (V 4 → E)} (i : Bool)
      (hw : At (p.prod (Ground.zero.prod Ground.zero)) (duo (g i) (duo (R⁻¹ • x) (c i)))) :
      Ev (R ^ n • post T (duo (g i) (duo (R⁻¹ • x) (c i))) =
        puncture fun z => M (g i z) (x z)) := by
    have hv := hw.ev (r := fun a => M a.1 (a.2.2 • a.2.1) = a.2.2 ^ n • T a)
      (by rintro ⟨_, _, _⟩ ⟨hz, rfl, rfl⟩; exact he _ hz)
    filter_upwards [hv, hp] with _ hv hp
    funext z
    by_cases hz : z = 0
    · simp [hz, post]
    · simpa [post, duo, c, puncture_eq _ hz, smul_inv_smul₀ hp] using (hv z hz).symm
  exact ((w.smul (R ^ n)).trans (.of_ev_eq (.of_forall (mul_one _)))).congr
    (fun i => eqn i (v.main i)) (fun i => eqn i (v.base i))

private theorem touch {p : Ground {g : J | g.Regular}} {b : Bath}
    {g h u : Hy (Duo J)} {A B : Hy ℝ}
    (hg : Dip b 1 g g) (hs : Side p g g)
    (hh : Dip b A h h) (ha : A ≺ₛ 1) (hu : Dip b B u 0) :
    Dip b (A * B)
      (fun i => puncture fun z =>
        (fderiv ℝ einMap (g i z + h i z) - fderiv ℝ einMap (g i z)) (u i z)) 0 := by
  have v := hg.echo hs hh ha fun _ hz => (einMap_cd hz).fderiv_right le_top
  refine (v.bi (ContinuousLinearMap.id ℝ _) hu).congr (fun i => .of_forall ?_)
    (fun i => .of_forall ?_)
  · intro; funext z
    by_cases hz : z = 0
    · simp [hz, post]
    · simp only [Pi.sub_apply, post, puncture_eq _ hz, Pi.add_apply, ContinuousLinearMap.id_apply]
  · intro; funext z; simp

def pocket (t : Tune) : Hy ℝ := N ^ (-1 - sExp - 0.2 * t.δ)
def pool (t : Tune) : Hy ℝ := N ^ (-1 - 0.8 * t.δ)
def drop (t : Tune) : Hy ℝ := N ^ (-1 - 0.8 * t.δ - t.beta)
def goal (t : Tune) : Hy ℝ := N ^ (-2 - 0.8 * t.δ - t.beta / 4)

variable {t : Tune}

theorem jet_price (ht : t.Good)
    {p : Ground {g : J | g.Regular}} {b : Bath} (he : ∀ [UIdx], b.e = pocket t)
    {g x l u v : Hy (Duo J)}
    (hg : Dip b 1 g g) (hs : Side p g g)
    (hx : Dip b N⁻¹ x x) (hl : Dip b (pool t) l l)
    (hu : Dip b (drop t) u 0) (hv : Dip b (pool t) v 0) :
    Dip b (goal t) (fun i => puncture fun z =>
      residual (g i z) (x i z) (l i z + x i z) (u i z) (v i z)) 0 := by
  have h₁ : N⁻¹ ≺ₛ 1 := by dgrow [ht.powers]
  have h₂ : pool t ≺ₛ 1 := by dgrow [ht.powers] unfolding [pool]
  have h := (hl.trans (by dgrow [ht.powers] unfolding [pool])).add hx
  have r₄ := quotient (R := N ^ (-0.99 : ℝ)) hg hs h
    (Freq.huge.pos.mono fun hp => (by positivity))
    (by dgrow [ht.powers]) (by dgrow [ht.powers])
    (fun _ => cd_tail₄) (fun _ => eventually_tail₄)
  have w₄ := (r₄.trans (B := b.e * goal t)
    (by simp only [he]; dgrow [ht.powers] unfolding [pocket, goal])).roughen
    (by simp only [he]; dgrow [ht.powers] unfolding [pocket])
  have r₂ := quotient (R := N ^ (-1 - 0.7 * t.δ)) (hg.add (h.trans h₁.bound)) (hs.plus h h₁)
    ((hu.trans (by dgrow [ht.powers] unfolding [drop, pool])).add hv)
    (Freq.huge.pos.mono fun hp => (by positivity))
    (by dgrow [ht.powers] unfolding [pool]) (by dgrow [ht.powers])
    (fun _ => cd_tail₂) (fun _ => eventually_tail₂)
  have a := touch hg hs h h₁ hu
  have c := touch (hg.add (hx.trans h₁.bound)) (hs.plus hx h₁) hl h₂ hv
  have w := ((w₄.add (r₂.trans (by dgrow [ht.powers] unfolding [goal]))).add
    (a.trans (by dgrow [ht.powers] unfolding [drop, goal]))).add
    (c.trans (by dgrow [ht.powers] unfolding [pool, goal]))
  refine w.congr (fun i => .of_forall ?_) (fun i => .of_forall ?_)
  · intro; funext z; by_cases hz : z = 0
    · simp [hz]
    · simp only [Pi.add_apply, puncture_eq _ hz, EinTaylor.residual]
      rw [add_assoc (g i z), add_comm (x i z)]
  · intro; funext z; by_cases hz : z = 0
    · simp [hz]
    · simp [puncture_eq _ hz, rem₂]

end

/-! ## Scans -/

open EAlg

private theorem scan_wj {f : Tensor} (hf : IsCd 2 f) (p : ℝ) (z) :
    (scan p f z).toWJ =
      ((f z, fun i => p⁻¹ • rpd i f z),
        fun i j => p⁻¹ ^ 2 • (rpd i (rpd j f) z - dir z i • rpd j f z)) := by
  have h := phys_wj hf z
  rw [rj2_eq hf, rj1_eq] at h
  have hv := congrArg (fun a => a.1.1) h
  have hg i := congrArg (fun a => a.1.2 i) h
  have hd i j := congrArg (fun a => a.2 i j) h
  simp only [Jets.toWJ] at hv hg hd
  simp only [scan, Jets.toWJ, Jets.part_scale, hv, hg, hd]
  simp [DiffSlot.order, DiffSlot.list]

private theorem scan_add (f g : Tensor) (p : ℝ) : scan p (f + g) = scan p f + scan p g := by
  funext; rw [scan, jPhys_add, Jets.scale_add]; rfl

variable [Freq] {fjet : Hy (V 4 → J)} {f : Hy Tensor} {k : ℕ} {A : Hy ℝ}

private theorem jetC (hf : C k A (fun z => (fjet z).toWJ)) : C k A fjet :=
  (hf.clm Jets.wjEquiv.symm.toContinuousLinearMap).congr
    (.of_forall (funext fun _ => Jets.ofWJ_toWJ _))

private theorem jetH (hf : H k A (fun z => (fjet z).toWJ)) : H k A fjet :=
  (hf.clm Jets.wjEquiv.symm.toContinuousLinearMap).congr
    (.of_forall (funext fun _ => Jets.ofWJ_toWJ _))

private theorem direction (i : Ix) : C k 1 (fun z => dir z i) :=
  C.of_cd ((cnice_dir.apply i).cdGauge k)

private theorem second (hf : C (k + 2) A f) : Ev (IsCd 2 f) := by
  simpa using (hf.lower (show 2 ≤ k + 2 by omega)).isCd

private theorem scanC (hf : C (k + 2) A f) : C k A (scan N f) := by
  apply jetC
  refine C.congr ?_ ((second hf).mono fun h => (funext (scan_wj h N)).symm)
  refine .pair (.pair (hf.lower (by omega)) (.pi fun i => ?_)) (.pi fun i => .pi fun j => ?_)
  · exact (((hf.rdiff i).lower (by omega)).smul N⁻¹).trans (by dgrow [freq_hints])
  · exact (((hf.rdiff j).rdiff i |>.sub
      (((direction i).bi (ContinuousLinearMap.lsmul ℝ ℝ) ((hf.rdiff j).lower (by omega))).trans
        (by dgrow [freq_hints]))).smul (N⁻¹ ^ 2)).trans (by dgrow [freq_hints])

private theorem scanH [DilationAPI] (hf : H (k + 2) A f) (hc : Ev (IsCd 2 f)) :
    H k A (scan N f) := by
  have d := hf.rdiff (hc.mono fun h => h.of_le (by decide))
  apply jetH
  refine H.congr ?_ (hc.mono fun h => (funext (scan_wj h N)).symm)
  refine .pair (.pair (hf.lower (by omega)) (.pi fun i => ?_)) (.pi fun i => .pi fun j => ?_)
  · exact (((d i).lower (by omega)).smul N⁻¹).trans (by dgrow [freq_hints])
  · exact ((((d j).rdiff (hc.mono fun h => h.rpd j (by decide)) i).sub
      (((direction i).mulH (ContinuousLinearMap.lsmul ℝ ℝ) ((d j).lower (by omega))).trans
        (by dgrow [freq_hints]))).smul (N⁻¹ ^ 2)).trans (by dgrow [freq_hints])

def vscan (p : ℝ) (f : Tensor) := fun z => EinTaylor.val (scan p f z)
def gscan (p : ℝ) (f : Tensor) := fun z => EinTaylor.grad (scan p f z)

omit [Freq] in
private theorem vscan_add (f g : Tensor) (p : ℝ) : vscan p (f + g) = vscan p f + vscan p g := by
  unfold vscan; rw [scan_add]; funext z; simp only [Pi.add_apply]
  apply Jets.ext; intro slot; rw [Jets.part_add]
  cases slot
  · rfl
  all_goals exact (add_zero _).symm

omit [Freq] in
private theorem gscan_add (f g : Tensor) (p : ℝ) : gscan p (f + g) = gscan p f + gscan p g := by
  unfold gscan; rw [scan_add]; funext z; simp only [Pi.add_apply]
  apply Jets.ext; intro slot; rw [Jets.part_add]
  cases slot
  · exact (add_zero _).symm
  · rfl
  · exact (add_zero _).symm

omit [Freq] in
private theorem vscan_wj {f : Tensor} (hf : IsCd 2 f) (p : ℝ) (z) :
    (vscan p f z).toWJ = ((f z, 0), 0) := by
  change (((scan p f z).toWJ.1.1, _), _) = _
  rw [scan_wj hf]
  rfl

omit [Freq] in
private theorem gscan_wj {f : Tensor} (hf : IsCd 2 f) (p : ℝ) (z) :
    (gscan p f z).toWJ = ((0, fun i => p⁻¹ • rpd i f z), 0) := by
  change ((_, (scan p f z).toWJ.1.2), _) = _
  rw [scan_wj hf]
  rfl

variable {t : Tune}

def low (N₀ : ℝ) (t : Tune) : Y →ₗ[ℝ] Tensor :=
  Parts.v N₀ ∘ₗ crop (cropFreq N₀ t.beta)

def drip (N₀ : ℝ) (t : Tune) (y : Y) : V 4 → J :=
  scan N₀ (y.v - low N₀ t y) + vscan N₀ y.w

def tap (N₀ : ℝ) (y : Y) : V 4 → J := gscan N₀ y.w

omit [Freq] in
private theorem drip_add (p : ℝ) (t : Tune) (y z : Y) :
    drip p t (y + z) = drip p t y + drip p t z := by
  unfold drip
  rw [map_add, map_add, ← sub_add_sub_comm, map_add, scan_add, vscan_add, add_add_add_comm]

omit [Freq] in
private theorem tap_add (p : ℝ) (y z : Y) :
    tap p (y + z) = tap p y + tap p z := by
  rw [tap, map_add, gscan_add]
  rfl

omit [Freq] in
def tubIdx (k : ℕ) := 50 + k / 2

/-- Bounds used on the non-wave input; `r` is 1 or the secant scale. -/
structure Soak (t : Tune) (k : ℕ) (r : Hy ℝ) (y : Hy Y) : Prop where
  mild : C (k + 2) (r * pool t) (low N t y)
  leak : C (tubIdx k + 2) (r * drop t) (y.v - low N t y)
  leakH : H (k + 2) (pocket t * (r * drop t)) (y.v - low N t y)
  peak : C (tubIdx k + 2) (r * drop t) y.w
  sob : H k (pocket t * (r * drop t)) y.w
  high : H (k + 1) (pocket t * (r * pool t)) y.w

variable {y : Hy Y} {r : Hy ℝ}

theorem Soak.smul (h : Soak t k 1 y) (a : Hy ℝ) : Soak t k a (a • y) where
  mild := by simpa only [map_smul, one_mul] using h.mild.smul a
  leak := by simpa only [map_smul, one_mul, smul_sub] using h.leak.smul a
  peak := by simpa only [map_smul, one_mul] using h.peak.smul a
  leakH := by
    simpa only [map_smul, one_mul, smul_sub, mul_left_comm] using h.leakH.smul a
  sob := by simpa only [map_smul, one_mul, mul_left_comm] using h.sob.smul a
  high := by simpa only [map_smul, one_mul, mul_left_comm] using h.high.smul a

theorem soak {cal : Hy Calendar} {d : Hy Core}
    (ht : t.Good) (hk : RunLevel t k) (hy : BudgetY cal t d k y)
    (hg : Groomed t k y (crop (cropFreq N t.beta) y)) :
    Soak t k 1 y := by
  obtain ⟨hv, hw, -⟩ := gbound_yG.mp hy.soft
  have v := ((gbound_vG Freq.huge.pos).mp hv).1
  obtain ⟨w, ws, wh⟩ := (gbound_wG Freq.huge.pos).mp hw
  have hs : C (30 + k) _ (low N t y) := hg.smooth
  have hi : tubIdx k + 2 ≤ midLevel k := by unfold tubIdx midLevel; omega
  have hl : tubIdx k + 2 ≤ 30 + k := by have := hk.big; unfold tubIdx; omega
  have tail := hg.tail
  simp only [← Nat.cast_add_one, show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by simp] at wh tail
  refine ⟨(hs.lower (by omega)).trans ?_,
    ((C.lower v hi).trans ?_).sub ((hs.lower hl).trans ?_),
    H.trans tail ?_, (C.lower w hi).trans ?_, H.trans ws ?_, H.trans wh ?_⟩ <;>
      dgrow [ht.powers] unfolding [pocket, pool, drop]

variable [DilationAPI]

private theorem Soak.drip_bound (h : Soak t k r y) :
    C (tubIdx k) (r * drop t) (drip N t y) ∧
      H k (pocket t * (r * drop t)) (drip N t y) := by
  have hw := (second h.peak).mono fun hc => (funext (vscan_wj hc N)).symm
  exact ⟨(scanC h.leak).add (jetC
      ((C.pair ((h.peak.lower (by omega)).pair C.zero) C.zero).congr hw)),
    (scanH h.leakH (second h.leak)).add (jetH
      ((H.pair (h.sob.pair H.zero) H.zero).congr hw))⟩

private theorem Soak.tap_bound (h : Soak t k r y) (ht : t.Good) :
    C (tubIdx k) (r * pool t) (tap N y) ∧
      H k (pocket t * (r * pool t)) (tap N y) := by
  have hw := (second h.peak).mono fun hc => (funext (gscan_wj hc N)).symm
  constructor
  · refine jetC (C.congr (.pair (.pair .zero (.pi fun i => ?_)) .zero) hw)
    exact (((h.peak.rdiff i).lower (by omega)).smul N⁻¹).trans
      (by dgrow [ht.powers] unfolding [drop, pool])
  · refine jetH (H.congr (.pair (.pair .zero (.pi fun i => ?_)) .zero) hw)
    exact ((h.high.rdiff (h.peak.first (by omega)) i).smul N⁻¹).trans
      (by dgrow [ht.powers])

variable {d : Hy Core}

omit [DilationAPI] in
private theorem halo_scan (h : Background d) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    Halo 2 {g : J | g.Regular} (scan N d.g x) := by
  have he : N⁻¹ * 1 ≲[sharp] 1 := by fgrow [wide]
  have hu := Halo.univ_of_norm ((h.g.phys_scaled .rfl he).val x)
  let q : J → Ten ℝ := fun j => j.toWJ.1.1
  have hc : Continuous q := Jets.wjEquiv.continuous.fst.fst
  have hm : Halo 2 {a | Sliced (mat a)} (q (scan N d.g x)) :=
    (h.metric hx).congr ((h.g.cd (.of_forall one_ne_zero) 2).mono fun h => by
      simp [q, scan_wj (by simpa using h)])
  exact (hu.preimage (fun _ _ => hc.continuousAt) hm).mono fun _ (hs : Sliced _) => hs.det_ne

omit [Freq] [DilationAPI] in
private theorem dsub {E F : Type} [AddCommGroup E] [AddCommGroup F]
    {m : E → F} (h : ∀ x y, m (x + y) = m x + m y) (x y : E) : m (x - y) = m x - m y :=
  eq_sub_iff_add_eq.mpr (by rw [←h, sub_add_cancel])

def spill (p : ℝ) (t : Tune) (d : Core) (X : Y → Tensor) (y : Y) :=
  tail p d.g (X y) (low p t y) y

omit [DilationAPI] in
theorem H.to_plus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} (hf : H k A f) (hk : 1 ≤ k) :
    f ≲g[subpow, plusG N k] (N ^ sExp * A) := by
  simpa only [sub_zero] using gbound_twoG_raise Freq.huge.pos hf
    (.of_forall (by norm_num [sExp])) (.of_forall (sExp_le hk))

variable [Later]

/-- The non-polynomial remainder estimate. -/
theorem tail_secant {cal : Hy Calendar} {X V' : Hy (Y → Tensor)}
    {y z : Hy Y} {τ : Hy ℝ}
    (ht : t.Good) (hk : RunLevel t k) (hd : Background d)
    (hr : Ready cal t d X V')
    (hy : BudgetY cal t d k y) (hz : BudgetY cal t d k z) (hτ : τ ≲ 1) :
    (∀ y : Hy Y, BudgetY cal t d k y → Groomed t k y (crop (cropFreq N t.beta) y)) →
    (spill N t d X y ≲g[subpow, plusG N k] defectRate t) ∧
    (spill N t d X (y + τ • z) - spill N t d X y ≲g[subpow, plusG N k] τ * defectRate t) := by
  intro groom
  let b : Bath :=
    ⟨k, tubIdx k, pocket t, τ,
      by unfold tubIdx; omega, by unfold tubIdx; omega, by have := hk.big; unfold tubIdx; omega⟩
  let w : Hy (Bool → Y) := fun | true => y + τ • z | false => y
  have hw (i : Bool) : BudgetY cal t d k (w i) := by
    cases i
    · exact hy
    · exact hy.step hz hτ
  have hs (i) := soak ht hk (hw i) (groom _ (hw i))
  have hj := (soak ht hk hz (groom _ hz)).smul τ
  have hu : Dip b (drop t) (fun i => drip N t (w i)) 0 := by
    refine .rough (fun i => ?_) ?_
    · simpa only [one_mul] using (hs i).drip_bound
    simp only [jump, w, drip_add, add_sub_cancel_left]
    exact hj.drip_bound
  have hv : Dip b (pool t) (fun i => tap N (w i)) 0 := by
    refine .rough (fun i => ?_) ?_
    · simpa only [one_mul] using (hs i).tap_bound ht
    simp only [jump, w, tap_add, add_sub_cancel_left]
    exact hj.tap_bound ht
  have hx := Dip.clear (b := b) (x := fun i => scan N (X (w i)))
    (fun i => scanC (((hr.wave ((hw i).bot hk)).nice).scC wide _))
    (by
      have h := hr.nice_diff (hy.bot hk) (hz.bot hk) hτ
      exact ((scanC (h.scC wide _)).trans (.of_ev_eq (.of_forall (mul_comm ..)))).congr
        (.of_forall (dsub (fun f g => scan_add f g N) _ _)))
  have hl := Dip.clear (b := b) (A := pool t) (x := fun i => scan N (low N t (w i)))
    (fun i => scanC (by simpa only [one_mul] using (hs i).mild))
    (by simp only [jump, w, map_add, scan_add, add_sub_cancel_left]; exact scanC hj.mild)
  let p : Ground {g : J | g.Regular} := ⟨scan N d.g, halo_scan hd⟩
  have hg := Dip.fixed b (scanC (C.of_cd ((hd.g.cdGauge _).mono sharp_le)))
  have h := jet_price ht (p := p) (by intro; rfl) hg
    ⟨fun _ => p.at_ref, fun _ => p.at_ref⟩ hx hl hu hv
  have hs' : Dip b (N ^ 2 * goal t) (fun i => spill N t d X (w i)) 0 := by
    refine (h.smul (N ^ 2)).congr (fun i => .of_forall ?_) (fun _ => .of_forall (by simp))
    intro
    rw [spill, tail]
    simp only [scan_add]
    rfl
  constructor
  · exact ((hs'.end_H false).to_plus hk.pos).trans
      (by dsimp only [b]; dgrow [ht.powers] unfolding [pocket, goal, defectRate])
  · exact (hs'.gap_H.to_plus hk.pos).trans
      (by dsimp only [b]; dgrow [ht.powers] unfolding [pocket, goal, defectRate])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect
