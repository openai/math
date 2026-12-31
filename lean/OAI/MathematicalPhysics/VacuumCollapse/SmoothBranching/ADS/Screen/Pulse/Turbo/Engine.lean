module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.BridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.TurboRunup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CenterTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Reed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Steer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Engine for the two-model short solve

Given a source at the two models (flat/time-dependent and stationary),
and approximate compatibility separately at each model, solve at both
with exact matching at their common end.

The solve goes:
1. apply the flat indicial solve at the common end;
2. flat time-dependent solution using this germ (up to free offset);
3. station solution with this germ plus offset as boundary condition,
   using frozen playback in the short time variable.

Next we interface with splitting and splicing a short packet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Turbo

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc AxK Ext Tip Playback Center
open scoped Matrix

variable [Request] [Design] [Block]

section

variable (p w : ℝ) (T : BandSpec) (v : ℝ)

def inflate (y : KV 4) := (T.eps⁻¹ : K) • y

def Registered (k : ℤ) (F : SS.Ten) (f : K → SS.Ten) : Prop :=
  ∀ q y, y ∈ punctured →
    srad y ^ (-k) • stem T k F q y =
      srad (inflate T y) ^ (-k) • Ear.top burner k (f q) (inflate T y)

structure Duet (k : ℤ) (F : SS.Ten) (f : K → SS.Ten) : Prop where
  outer : Coil p T k v F
  inner : Film w p burner T k v f
  join : Registered T k F f

variable (P : Pilot)

structure Harmony (F : SS.Ten) (f : K → SS.Ten) : Prop where
  outer (y) (hy : y ∈ punctured) (hr : Low (s 435) (srad y)) :
    Price (v + s 444) ((srad y ^ 2 * min 1 (srad y)) • EE.Spot.divDen level F y)
  inner (q) : Tip.Compat P w (v + s 444) (f q)

structure Duo (D : K) (F : SS.Ten) (f : K → SS.Ten) (j : K → Knob)
    (J B : Tail) (H : SS.Ten) (h : K → SS.Ten) (l : K → Knob) (u : K → KV 2) : Prop
    extends Duet p w T (v - s 448) 0 H h where
  knob : Key w p T (v - s 448) l
  velocity : Leaning T (v - s 448) u
  stem_band (y) (hy : y ∈ punctured) : T.string (fun q => stem T 0 H q y)
  error_outer (y) (hy : y ∈ punctured) (hr : srad y ≤ 2 * D) :
    Price (v + s 443) (srad y ^ 2 • (chop level H y - F y))
  error_inner (q y) (hy : y ∈ extAF w) :
    Price (v + s 443) (srad y ^ 2 • (chop P.g (h q) y + tilt P (u q) y - f q y))
  clin (q t) : Kin.clin P (h q) (l q) t = 0
  reply (q t) : Kin.reply P (h q) (l q) t = j q
  tail (q r) (hr : r ∈ Set.Icc D (2 * D)) (n : KS2) :
    Price (v + s 443) (r • H (ktx q (r • n.1)) - shore (B (q+r) n + (J-B) (q-r) n))

end

variable {p w v d : ℝ} {T T' : BandSpec} {P : Pilot}
variable {F : SS.Ten} {f : K → SS.Ten} {j : K → Knob}

theorem srad_inflate (T : BandSpec) (y) :
    srad (inflate T y) = T.eps⁻¹ * srad y :=
  srad_scale (inv_pos.mpr T.eps_pos).le _

theorem inflate_pos (T : BandSpec) {y} (hy : y ∈ punctured) : inflate T y ∈ punctured :=
  show 0 < _ by rw [srad_inflate]; exact mul_pos (inv_pos.mpr T.eps_pos) hy

theorem inflate_knot [Neck.TateTheory] {k : K → SS.Ten} (hk : Knot p T v k) :
    Knot p T v (fun q y => k q (inflate T y)) where
  lifts := hk.lifts.comp (.pair (.fst .id) (.smul (.const T.eps⁻¹) (.snd .id)))
    (fun _ hx => ⟨hx.1, inflate_pos T hx.2⟩)
  band _ hy := hk.band _ (inflate_pos T hy)
  chord q := (hk.chord q).scale (inv_pos.mpr T.eps_pos)
  price q _ hy := hk.price q _ (inflate_pos T hy)

section
variable [ArcTheory] [Neck.TateTheory] [EarTheory]

theorem Duet.primed (hf : Duet p w T v (-2) F f) (hc : Harmony w v P F f)
    {k} (hk : Knot p T v k)
    (he : ∀ q, Tuneful burner (v + s 444) (f q) (k q)) :
    Primed p T v F (fun q y => k q (inflate T y)) where
  source := hf.outer
  divergence y hy hr := (hc.outer y hy hr).mono (by zprice [])
  knot := knot_mono (inflate_knot hk) (by zprice [])
  indicial q y hy := by
    have hj := hf.join q y hy
    have h := he q _ (inflate_pos T hy)
    simp only [Pi.sub_apply, neg_neg, zpow_ofNat] at hj h
    rw [smul_sub, ← hj, srad_inflate, mul_comm _ (srad y), mul_pow, mul_smul] at h
    rw [smul_sub]
    unfold inflate
    rw [chop_scale ((hk.chord q).holAt _ (inflate_pos T hy))]
    exact h.mono (by zprice [])

variable [AxK.Theory] [IntegrationTheory] [GenericTheory] [TimeTheory] [SongTheory]
variable [FixTheory] [CenterTheory]

/-- Combined solve at the two models of a short pulse. In station
units for the inner outputs (`h`, `l`, `u`). -/
theorem duet (hv : Venue P w p burner (s 430)) (hp : Wave.Tier p)
    (ht : Step T T' d) (hl : T.lower = true)
    (hf : Duet p w T v (-2) F f) (hc : Harmony w v P F f)
    (hj : Key w p T v j) :
    ∃ J, Ringing p T (v - s 438) J ∧
      ∀ B, Ringing p T (v - s 441) B →
      ∃ H h l u, Duo p w T' v P (mon (-d)) F f j J B H h l u := by
  let k q := song burner (f q)
  have hk : Knot p T v k := hf.inner.knot hv.toTuned
  have he (q) : Tuneful burner (v + s 444) (f q) (k q) :=
    hv.tuneful_song (hf.inner.pipe q) (hc.inner q)
  obtain ⟨J, hJ, solve⟩ := CenterTheory.center hp ht.ok hl (hf.primed hc hk he)
    ht.ok' ht.eq ht.neck ht.lo ht.hi
  refine ⟨J, hJ, fun B hB => ?_⟩
  obtain ⟨H, a, ho⟩ := solve B hB
  -- Prescribed station response at infinity.
  have hv' : v - s 447 ≤ v := by zprice []
  have hk' : Knot p T' (v - s 447) k := knot_mono
    { hk with band := fun y hy => (hk.band y hy).mono ht.loosen ht.freq.symm } hv'

  have hk'' := knot_add hk' ho.offset
  obtain ⟨h, l, u, hh, hl', hu, hi⟩ :=
    playback hv (hf.inner.loosen ht.loosen ht.freq.symm hv')
      (hj.loosen ht.loosen ht.freq.symm hv') hk''
  have cost : v - s 448 ≤ v - s 447 - loss (s 430) := by unfold loss; zprice []
  refine ⟨H, h, l, u, {
    outer := { ho.solution with price := ho.solution.price.mono (by zprice []) }
    inner := hh.mono cost
    join := ?_
    knob := hl'.mono cost
    velocity := hu.mono cost
    stem_band := ?_
    error_outer := ho.error
    error_inner := ?_
    clin := fun q => (hi q).clin
    reply := fun q => (hi q).reply
    tail := ho.match_tail
  }⟩
  · intro q y hy
    have h' := (hi q).corner (inflate_pos T hy)
    rw [show inflate T' y = inflate T y by rw [inflate, inflate, ht.eps]]
    simp only [neg_zero, zpow_zero, one_smul, ho.corner q y hy]
    exact h'.symm
  · intro y hy
    simp_rw [fun q => ho.corner q y hy]
    exact hk''.band _ (inflate_pos T hy)
  · intro q y hy
    have hb := (hi q).error (hc.inner q) ((he q).add_const (hk.chord q) _)
    rw [show (2 : ℝ) = -((-2 : ℤ) : ℝ) by norm_num,
      boundAF_iff hv.toTuned.nonneg'] at hb
    specialize hb y hy
    rw [neg_neg, zpow_ofNat] at hb
    exact hb.mono (by unfold loss; zprice [])

end

/-! ## Ray conversions -/

open DrumKit

variable {r : K} {y : KV 4} {k : ℤ} {o i : Roll}

abbrev unit (y : KV 4) := KSph.toSph (ksp y)
def shot (q r : K) (n : KS2) := ktx q (r • n.1)

theorem time_shot (q r n) : shot q r n 0 = q := ktx_zero _ _

theorem radial_unit (y : KV 4) : srad y • (unit y).1 = ksp y :=
  by rw [srad, ← krad_sq, K.sqrt_sq (krad_nonneg _)]; exact KSph.krad_smul_toSph _

theorem shot_unit (y : KV 4) : shot (y 0) (srad y) (unit y) = y := by
  rw [shot, radial_unit, ktx_ksp]

theorem srad_shot (q) (hr : 0 < r) (n) : srad (shot q r n) = r := by
  rw [srad, shot, ksp_ktx, smul_dotProduct, dotProduct_smul, n.2, smul_eq_mul,
    smul_eq_mul, mul_one, ← sq, K.sqrt_sq hr.le]

theorem unit_shot (q) (hr : 0 < r) (n) : unit (shot q r n) = n := by
  apply Subtype.ext
  apply smul_right_injective _ hr.ne'
  have h := radial_unit (shot q r n)
  rw [srad_shot _ hr, shot, ksp_ktx] at h
  exact h

theorem unit_inflate (T : BandSpec) (hy : y ∈ punctured) :
    unit (inflate T y) = unit y := by
  apply Subtype.ext
  apply smul_right_injective _ (ne_of_gt (inflate_pos T hy))
  beta_reduce
  rw [radial_unit, srad_inflate, mul_smul, radial_unit, inflate, ksp_smul]

theorem z_cancel (hr : 0 < r) (k : ℤ) (M : KMat 4 4) : r ^ (-k) • r ^ k • M = M := by
  rw [zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ hr.ne')]

def rollF (k : ℤ) (F : SS.Ten) : Roll :=
  fun q r n => r ^ (-k) • F (shot q r n)
def rollI (T : BandSpec) (k : ℤ) (f : K → SS.Ten) : Roll :=
  fun q r n => (r / T.eps) ^ (-k) • f q (shot 0 (r / T.eps) n)

theorem foreRay_rollF (T : BandSpec) (k F q n) :
    foreRay T (rollF k F) q n = ray T k F q n := rfl

theorem aftRay_rollI (T : BandSpec) (k f q n) :
    aftRay T (rollI T k f) q n = Ear.ray burner k (f q) n := by
  funext x
  rw [aftRay, rollI, T.shortY_eq, div_right_comm, mul_div_cancel_right₀ _ T.eps_ne]
  rfl

theorem stem_rim (T : BandSpec) (k F q) (hy : y ∈ punctured) :
    srad y ^ (-k) • stem T k F q y = rim T (rollF k F) q (srad y) (unit y) := z_cancel hy k _

theorem top_rim (T : BandSpec) (k f q) (hy : y ∈ punctured) :
    srad (inflate T y) ^ (-k) • Ear.top burner k (f q) (inflate T y) =
      Neck.coeff 0 (aftRay T (rollI T k f) q (unit y)) 0 (K.log (T.shortY (srad y))) := by
  have e : T.shortY (srad y) = burner / srad (inflate T y) := by
    rw [T.shortY_eq, srad_inflate, ← div_div, div_inv_eq_mul]
  rw [Ear.top, z_cancel (inflate_pos T hy), Ear.leading, aftRay_rollI, ← unit_inflate T hy, e,
    K.log_div burner_pos.ne' (ne_of_gt (inflate_pos T hy))]

theorem punct_shot (q) (hr : 0 < r) (n) : shot q r n ∈ punctured := by
  show 0 < _
  rwa [srad_shot _ hr]

theorem registered_iff :
    Registered T k F f ↔ Match T (rollF k F) (rollI T k f) := by
  constructor
  · intro h q r hr n
    have h' := h q _ (punct_shot q hr n)
    rwa [stem_rim _ _ _ _ (punct_shot q hr n), top_rim _ _ _ _ (punct_shot q hr n),
      unit_shot _ hr, srad_shot _ hr] at h'
  · intro h q y hy
    rw [stem_rim _ _ _ _ hy, top_rim _ _ _ _ hy]
    exact h q _ hy _

def feed (k : ℤ) (o : Roll) : SS.Ten :=
  fun y => srad y ^ k • o (y 0) (srad y) (unit y)

def loop (T : BandSpec) (k : ℤ) (i : Roll) (q : K) : SS.Ten :=
  fun y => srad y ^ k • i q (T.eps * srad y) (unit y)

theorem feed_shot (k o q) (hr : 0 < r) (n) :
    feed k o (shot q r n) = r ^ k • o q r n := by
  rw [feed, srad_shot _ hr, time_shot, unit_shot _ hr]

theorem rollF_feed (k o q) (hr : 0 < r) (n) :
    rollF k (feed k o) q r n = o q r n := by
  rw [rollF, feed_shot _ _ _ hr, z_cancel hr]

theorem rollI_loop (T : BandSpec) (k i q) (hr : 0 < r) (n) :
    rollI T k (loop T k i) q r n = i q r n := by
  have hp := div_pos hr T.eps_pos
  rw [rollI, loop, srad_shot _ hp, unit_shot _ hp, z_cancel hp, mul_div_cancel₀ _ T.eps_ne]

theorem ray_feed (T : BandSpec) (k o q n) :
    Set.EqOn (foreRay T o q n) (ray T k (feed k o) q n) (Neck.belt 0) := by
  intro x hx
  exact (rollF_feed k o q (mul_pos T.b_pos hx.1) n).symm

theorem ray_loop (T : BandSpec) (k i q n) :
    Set.EqOn (aftRay T i q n) (Ear.ray burner k (loop T k i q) n) (Neck.belt 0) := by
  rw [← aftRay_rollI]
  intro x hx
  exact (rollI_loop T k i q (T.shortY_pos hx.1) n).symm

theorem registered_feed [Neck.ExpansionTheory] (ho : Fore p T v o) (hi : Aft p w T v i)
    (hm : Match T o i) (k : ℤ) :
    Registered T k (feed k o) (loop T k i) := by
  apply registered_iff.mpr
  intro q r hr n
  rw [rim, foreRay_rollF, aftRay_rollI, ← (ho.neck q n).coeff_congr (ray_feed T k o q n),
    ← (hi.neck q n).coeff_congr (ray_loop T k i q n)]
  exact hm q r hr n

theorem parity_shot (q r n) : parity (shot q r n) = shot q r (-n) := by
  rw [parity, shot, ktx_zero, ksp_ktx, ← smul_neg]
  rfl

theorem unit_parity (hy : y ∈ punctured) : unit (parity y) = -unit y := by
  conv_lhs => rw [← shot_unit y, parity_shot, unit_shot _ hy]

theorem lifts_shot {X S : Type} [Reps X S] {U : Set X}
    {q r : X → K} {n : X → KS2}
    (hq : LiftsOn q U) (hr : LiftsOn r U) (hn : LiftsOn n U) :
    LiftsOn (fun y => shot (q y) (r y) (n y)) U := by
  refine .pi (Fin.cases ?_ ?_)
  · simp_rw [time_shot]
    exact hq
  · intro j
    simp_rw [shot, ktx_succ]
    exact (hr.smul hn.ksph_val).apply j

/-! ## Outer polar conversions -/

theorem rollF_zero (F) : rollF 0 F = fun q r n => F (shot q r n) := by
  funext q r n
  simp [rollF]

theorem rollF_fore [ArcTheory] [ElemTheory] [KmanTheory] (h : Coil p T 0 v F) (hp : 0 ≤ p) :
    Fore p T v (rollF 0 F) := by
  have hn (q n) : Neck.End (foreRay T (rollF 0 F) q n) := h.neck q n
  rw [rollF_zero] at hn ⊢
  refine {
    lifts := h.lifts.comp (lifts_shot (.fst .id) (.fst (.snd .id)) (.snd (.snd .id)))
      (fun _ hx => punct_shot _ hx.2.1 _)
    symm := fun q _ hr n => h.symm _ (punct_shot q hr n)
    even := ?_
    price := fun q _ hr n => by simpa using h.price _ (punct_shot q hr n)
    string := h.band
    yaw := fun q _ hr n => (h.angle q _ hr n).comp (Steer.hol_turn hp n) (Steer.turn_ball hp n)
    neck := hn
    clear := fun r hr => ⟨fun q => h.radius q r hr, fun q => h.angle q r hr⟩
    support := ?_
  }
  · intro q r hr n
    rw [← parity_shot]
    exact h.even _ (punct_shot q hr n)
  · intro q r hr n hne
    have hs := h.support _ (punct_shot q hr n) hne
    rwa [srad_shot _ hr] at hs

section

variable [ArcTheory] [AxK.Theory] [AFTheory]

theorem lifts_srad : LiftsOn srad punctured := Reed.lifts_rad
theorem lifts_unit : LiftsOn unit punctured := Reed.lifts_angle

theorem lifts_rpow (k : ℤ) : LiftsOn (fun y => srad y ^ k) punctured :=
  Reed.lifts_pow lifts_srad (fun _ hy => ne_of_gt hy) k

theorem hol_pow (k : ℤ) (hp : 0 ≤ p) (hr : 0 < r) :
    Hol (fun x => x ^ k) (relBall p r) := by
  obtain ⟨d, hd⟩ := exists_exact hr.ne'
  exact Reed.hol_pow .id (fun _ hx => exact_rel hp hd hx) k

theorem coil_feed (h : Fore p T v o) (hp : 0 ≤ p) (k : ℤ) :
    Coil p T k v (feed k o) where
  lifts := (lifts_rpow k).smul (h.lift (.apply .id 0) lifts_srad lifts_unit (fun _ hy => hy))
  band r hr n := by
    change T.string (fun q => feed _ _ (shot q r n))
    simp_rw [fun q => feed_shot k o q hr n]
    exact (h.string _ hr n).const_smul _
  radius q r hr n :=
    (((hol_pow k hp hr).mono Set.inter_subset_right).smul ((h.clear _ hr).radius q n)).congr
      (fun _ hx => (feed_shot _ _ _ (pos_of_relBall hp hr hx.2) n).symm)
  angle q r hr n :=
    (Hol.smul (.const _) ((h.clear _ hr).angle q n)).congr (fun _ _ => (feed_shot _ _ _ hr _).symm)
  support y hy hn :=
    h.support (y 0) _ hy (unit y) (fun he => hn (by rw [feed, he, smul_zero]))
  symm y hy := (h.symm _ _ hy _).smul _
  even y hy := by
    rw [EvenAt, feed, feed, srad_parity, unit_parity hy, parity, ktx_zero,
      h.even _ _ hy, mul_smul_comm, smul_mul_assoc]
  price y hy := by
    rw [feed, z_cancel hy]
    exact h.price _ _ hy _
  neck q n := (h.neck q n).congr (ray_feed _ _ _ _ _)

end

/-! ## Inner polar conversions -/

theorem range_eps (T : BandSpec) :
    T.eps * r ∈ range T w ↔ HaloLE w 3 r := by
  rw [range, T.reach_center, T.floor_eq, mul_comm (3 : K), HaloLE,
    mul_le_mul_iff_right₀ T.eps_pos, ← mul_sub, HaloLE]
  exact or_congr Iff.rfl ⟨fun h => by zprice [h, T.eps_exact], fun h => by zprice [h, T.eps_exact]⟩

theorem range_ext (T : BandSpec) :
    T.eps * srad y ∈ range T w ↔ y ∈ extAF w :=
  range_eps T

theorem ext_pos (hw : 0 ≤ w) (hy : y ∈ extAF w) : y ∈ punctured := by
  rcases hy with h|h
  · exact lt_of_lt_of_le (by norm_num) h
  · have hp : -1 < srad y - 3 := by zprice +sign [h, hw]
    show 0 < _
    linarith

theorem range_shot (hw : 0 ≤ w) (hr : r ∈ range T w) (q n) :
    shot q (r / T.eps) n ∈ extAF w := by
  rw [← range_ext T, srad_shot _ (div_pos (T.reach_pos hw hr) T.eps_pos),
    mul_div_cancel₀ _ T.eps_ne]
  exact hr

theorem far_eps (T : BandSpec) : T.shortY (T.eps * r) = burner / r := by
  rw [T.shortY_eq, ← div_div, mul_div_cancel_right₀ _ T.eps_ne]

theorem mul_rel {u a : K} (h : u ∈ relBall p r) (ha : a ≠ 0) :
    a * u ∈ relBall p (a * r) := by
  rw [mem_relBall, ← mul_sub, mul_div_mul_left _ _ ha]
  exact mem_relBall.mp h

theorem rot_shot (z q r n) : rot z (shot q r n) = shot q r (turn z n) :=
  Steer.rot_ray z q r n

theorem unit_rot (hy : y ∈ punctured) (z) : unit (rot z y) = turn z (unit y) := by
  conv_lhs => rw [← shot_unit y, rot_shot, unit_shot _ hy]

section

variable [ArcTheory] [AxK.Theory] [AFTheory] [KmanTheory]

theorem polar_hol (hp : 0 ≤ p) (hy : y ∈ punctured) :
    Hol srad (discAF p y) ∧ Hol unit (discAF p y) ∧
      Set.MapsTo srad (discAF p y) (relBall p (srad y)) ∧
      Set.MapsTo unit (discAF p y) (kBall p (unit y)) := by
  have hn := ne_of_gt hy
  refine ⟨Reed.hol_rad hp hn, Reed.hol_angle hp hn, ?_, Reed.angle_disc hp hn⟩
  intro z hz
  obtain ⟨d, hd⟩ := exists_exact hn
  have hs : High (p + d) (z - y) := by
    change High p ((srad y)⁻¹ • _) at hz
    zprice [hz, hd]
  have h : High (p + d) (srad z - srad y) :=
    let ⟨_, hq, h⟩ := hs; ⟨_, hq, price_srad_sub h⟩
  rw [mem_relBall]
  zprice [h, hd]

theorem shot_disc (hr : 0 < r) (n) :
    Set.MapsTo (fun a => shot 0 a n) (relBall p r) (discAF p (shot 0 r n)) ∧
      Set.MapsTo (shot 0 r) (kBall p n) (discAF p (shot 0 r n)) := by
  refine ⟨?_, Reed.emit_disc n hr⟩
  intro x hx
  change High p ((srad _)⁻¹ • _)
  beta_reduce
  rw [srad_shot _ hr, shot, shot, ← ktx_sub, sub_self, ← sub_smul, ← ktx_smul, mul_zero,
    ← mul_smul, ← div_eq_inv_mul]
  refine High.zero.ktx ?_
  zprice [exactPrice_ksph_val n, mem_relBall.mp hx]

theorem hol_loop (hp : 0 ≤ p) (hy : y ∈ punctured)
    (hc : ∀ s ∈ relBall p (T.eps * srad y), Clear p (relBall p s) i s) (k q) :
    Hol (loop T k i q) (discAF p y) := by
  obtain ⟨h₁, h₂, m₁, m₂⟩ := polar_hol hp hy
  have h : Hol (fun (x : K × KS2) => i q x.1 x.2)
      (relBall p (T.eps * srad y) ×ˢ kBall p (unit y)) :=
    hol_prod (fun s hs => (hc s hs).angle q _) (fun n _ => (hc _ self_shortBall.2).radius q n)
  exact ((hol_pow k hp hy).comp h₁ m₁).smul (h.comp ((Hol.mul (.const _) h₁).pair h₂)
    (fun _ hx => ⟨mul_rel (m₁ hx) T.eps_ne, m₂ hx⟩))

theorem film_loop [EarTheory] (hp : 0 ≤ p) (hw : 0 ≤ w)
    (h : Aft p w T v i) (k : ℤ) :
    Film w p burner T k v (loop T k i) := by
  have hy' : extAF w ⊆ punctured := fun _ hy => ext_pos hw hy
  have hi : LiftsOn (Function.uncurry (loop T k i)) (Set.univ ×ˢ extAF w) :=
    ((lifts_rpow k).comp (f := Prod.snd) (.snd .id) (fun _ hx => hy' hx.2)).smul
      (h.lift (.fst .id) (.mul (.const _)
        (lifts_srad.comp (f := Prod.snd) (.snd .id) (fun _ hx => hy' hx.2)))
        (lifts_unit.comp (f := Prod.snd) (.snd .id) (fun _ hx => hy' hx.2)) (fun _ hx => (range_ext T).mpr hx.2))

  have hv (q y) (hy : y ∈ extAF w) : Price v (srad y ^ (-k) • loop T k i q y) := by
    rw [loop, z_cancel (hy' hy)]
    exact h.price _ _ ((range_ext T).mpr hy) _
  refine {
    lifts := hi
    band := fun _ hy => (h.string _ ((range_ext T).mpr hy) _).const_smul _
    yaw := fun q y hy => ?_
    price := hv
    pipe := fun q => {
      reg := {
        lifts := hi.comp (f := fun y => (q, y)) (.pair (.const q) .id) (fun _ hy => ⟨trivial, hy⟩)
        hol := fun _ hy => hol_loop hw (hy' hy)
          (fun _ hs => h.clear _ (T.reach_rel hw ((range_ext T).mpr hy) hs)) _ _
      }
      sta := fun _ _ t => by simp only [loop, srad_shiftT, unit, ksp_shiftT]
      bounded := ⟨v, (boundAF_iff hw).mpr (hv q)⟩
      neck := fun n => (h.neck q n).congr (ray_loop T k i q n)
      wide := ?_
      symm := fun _ hy => (h.symm _ _ ((range_ext T).mpr hy) _).smul _
      even := fun _ hy => by
        rw [EvenAt, loop, loop, srad_parity, unit_parity (hy' hy),
          h.even _ _ ((range_ext T).mpr hy), mul_smul_comm, smul_mul_assoc]
    }
  }
  · intro y hy hz
    rw [← far_eps T] at hz
    have hr := mul_pos T.eps_pos (hy' hy)
    exact hol_loop hp (hy' hy) (fun _ hs => h.far _ (T.reach_rel_far hp hr hz hs)
      (T.shortY_high hp hr hs hz)) k q
  · unfold Playback.Yaw loop
    simp_rw [srad_rot, unit_rot (hy' hy)]
    rw [← kBall_eq_disc]
    exact .smul (.const _) (h.yaw _ _ ((range_ext T).mpr hy) _)

end

theorem rollI_zero (T : BandSpec) (f) :
    rollI T 0 f = fun q r n => f q (shot 0 (r / T.eps) n) := by
  funext q r n
  simp [rollI]

theorem shot_arc {q r : K → K} {n : K → KS2} (hq : Arc q) (hr : Arc r) (hn : Arc n) :
    Arc (fun z => shot (q z) (r z) (n z)) := hq.ktx (hr.smul hn.ksph_val)

section
variable [ArcTheory] [AxK.Theory] [AFTheory] [KmanTheory]

theorem rollI_clear (T : BandSpec) (hr : 0 < r)
    (h : ∀ q n, Hol (f q) (discAF p (shot 0 (r / T.eps) n))) :
    Clear p (relBall p r) (rollI T 0 f) r := by
  have hp' := div_pos hr T.eps_pos
  rw [rollI_zero]
  constructor
  · intro q n u hu hm
    refine h q n (shot_arc (.const _) ?_ (.const _)) (fun x hx => (shot_disc hp' n).1 ?_)
    · simp_rw [div_eq_mul_inv]
      exact hu.mul (.const _)
    · rw [div_eq_inv_mul, div_eq_inv_mul]
      exact mul_rel (hm hx) (inv_ne_zero T.eps_ne)
  · intro q n m hm hb
    exact h q n (shot_arc (.const _) (.const _) hm) (fun _ hx => (shot_disc hp' n).2 (hb hx))

theorem rollI_aft (hw : 0 ≤ w) (h : Film w p burner T 0 v f) :
    Aft p w T v (rollI T 0 f) where
  toRig := by
    rw [rollI_zero]
    refine {
      lifts := h.lifts.comp
        (.pair (.fst .id) (lifts_shot (.const 0) ?_ (.snd (.snd .id))))
        (fun _ hx => ⟨trivial, range_shot hw hx.2.1 _ _⟩)
      symm := fun q _ hr n => (h.pipe q).symm _ (range_shot hw hr 0 n)
      even := fun q _ hr n => by
        rw [← parity_shot]
        exact (h.pipe q).even _ (range_shot hw hr 0 n)
      price := fun q _ hr n => by simpa using h.price q _ (range_shot hw hr 0 n)
      string := fun _ hr n => h.band _ (range_shot hw hr 0 n)
      yaw := fun q _ hr n => by
        simp_rw [← rot_shot]
        rw [kBall_eq_disc]
        exact h.yaw q _ (range_shot hw hr 0 n)
    }
    simp_rw [div_eq_mul_inv]
    exact .mul (.fst (.snd .id)) (.const _)
  neck q n := by rw [aftRay_rollI]; exact (h.pipe q).neck n
  clear r hr := rollI_clear T (T.reach_pos hw hr)
    (fun q n => (h.pipe q).reg.hol _ (range_shot hw hr 0 n))
  far r hr hy := rollI_clear T (T.reach_pos hw hr)
    (fun q n => (h.pipe q).wide _ (range_shot hw hr 0 n) (by
      rwa [srad_shot _ (div_pos (T.reach_pos hw hr) T.eps_pos), ← far_eps T,
        mul_div_cancel₀ _ T.eps_ne]))

end

/-! ## Assembled station solve -/

structure Link (T : BandSpec) (k : ℤ) (v : ℝ) (W : Roll) (F : SS.Ten)
    (f : K → SS.Ten) : Prop where
  outer (y : KV 4) (hy : Out T (srad y)) :
    Price (v + s 468) (W (y 0) (srad y) (unit y) - srad y ^ (-k) • F y)
  inner (q) (y : KV 4) (hy : In T (T.eps * srad y)) :
    Price (v + s 468) (W q (T.eps * srad y) (unit y) - srad y ^ (-k) • f q y)

variable {W : Roll}

theorem In.station (hy : In T (T.eps * srad y)) : 3 ≤ srad y := by
  simpa only [mul_div_cancel_left₀ _ T.eps_ne] using hy.three

theorem In.ext (hy : In T (T.eps * srad y)) : y ∈ extAF w := Or.inl hy.station

theorem In.highX (hr : In T r) (ht : T.OK) : High 0 (DrumKit.shortX T r) :=
  (hr.shortX ht).mono (by zprice [])

variable [Neck.NeckTheory] [Neck.ExpansionTheory] [Neck.FamilyTheory]
  [ArcTheory] [ElemTheory] [GenericTheory] [TimeTheory] [IntegrationTheory]
  [AxK.Theory] [EarTheory]
variable [AFTheory] [KmanTheory]

theorem split (ht : T.OK) (hp : 0 ≤ p) (hw : p ≤ w) (h : Drum p w T v W) (k : ℤ) :
    ∃ F f, Duet p w T v k F f ∧ Link T k v W F f := by
  have ho := h.fore_ok ht hp
  have hi := h.aft_ok ht hp hw
  refine ⟨_, _, ⟨coil_feed ho hp k, film_loop hp (hp.trans hw) hi k,
    registered_feed ho hi h.split_match k⟩, ?_, ?_⟩
  · intro y hy
    rw [feed, z_cancel hy.pos, ← neg_sub]
    exact (h.fore_close _ _ hy.pos (hy.far ht) (hy.shortY ht).price).neg
  · intro q y hy
    rw [loop, z_cancel (ext_pos (hp.trans hw) hy.ext), ← neg_sub]
    exact (h.aft_close _ _ hy.pos (hy.highX ht) (hy.shortX ht).price).neg

omit [GenericTheory] [TimeTheory] [IntegrationTheory] [EarTheory]
theorem join [Neck.TateTheory] (ht : T.OK) (hp : 0 ≤ p) (hw : p ≤ w)
    (h : Duet p w T v 0 F f)
    (hb : ∀ y ∈ punctured, T.string (fun q => stem T 0 F q y)) :
    ∃ W, Drum p w T v W ∧ Link T 0 v W F f := by
  have ho := rollF_fore h.outer hp
  have hi := rollI_aft (hp.trans hw) h.inner
  have hm := registered_iff.mp h.join
  refine ⟨_, ho.splice_ok hi ht hp hw ?_, ?_, ?_⟩
  · intro r hr n
    have e (q) := stem_rim T 0 F q (punct_shot 0 hr n)
    simp only [srad_shot _ hr, neg_zero, zpow_zero, one_smul, unit_shot _ hr] at e
    simp_rw [← e]
    exact hb _ (punct_shot _ hr n)
  · intro y hy
    have h' := hm.fore_close hi (y 0) (unit y) hy.pos (hy.far ht) (hy.shortY ht).price
    rwa [rollF, shot_unit] at h'
  · intro q y hy
    have hs := (h.inner.pipe q).sta y hy.ext (-(y 0))
    rw [shiftT, add_neg_cancel] at hs
    have h' := ho.aft_close (rollI T 0 f) q (unit y) hy.pos (hy.highX ht) (hy.shortX ht).price
    rwa [rollI, mul_div_cancel_left₀ _ T.eps_ne, shot, radial_unit, hs] at h'

end

/-!
## Two chart lenses

We use one of two lenses depending on which model is being tested.
These are just two different choices of scale for the laboratory
coordinates. No translation in time is done here; it will instead be
applied in setting up the outer model.

A guard restricts radius only and corresponds directly to one of the
two sentinel regimes.
-/

open ZoomCalc Wave Wave.Lab AxK
open scoped Matrix

inductive Lens
  | O | I

variable [Request] [Design] [Block]

theorem srad_eq (x) : srad x = krad (ksp x) := by
  rw [srad, ← krad_sq, K.sqrt_sq (krad_nonneg _)]

theorem rho_eq (x) : rhoDisk x = 2 * srad x := by rw [srad_eq]; rfl

theorem srad_disc {p : ℝ} {y y' : KV 4} (h : y' ∈ disc p y) :
    Price p (srad y' - srad y) := by
  rw [srad_eq, srad_eq]
  change High _ _ at h
  exact Price.krad_sub (fun i => h.price.apply i.succ)

namespace Lens

variable (l : Lens) (T : BandSpec)

/-- Chart scale (lab-units per chart-unit). -/
def size : K :=
  match l with
  | O => T.N⁻¹
  | I => ftn

def speed : ℝ :=
  match l with
  | O => T.r
  | I => life

/-- Short radius as read at chart point y. -/
def span (y : KV 4) : K :=
  match l with
  | O => srad y
  | I => T.eps * srad y

def zone (r : K) : Prop :=
  match l with
  | O => Out T r
  | I => In T r

def Guard (y : KV 4) : Prop := l.zone T (l.span T y)

def lever (y : KV 4) : K :=
  match l with
  | O => min 1 (srad y)
  | I => srad y

abbrev lab (Q : KMat 3 3) := Kin.toLab (l.size T) Q
abbrev cab (Q : KMat 3 3) := Kin.toCabin (l.size T) Q

/-- Fast time. -/
def beat (τ : K) (y : KV 4) : K := T.N * (l.size T * y 0 - τ)

def Lit (τ : K) (y : KV 4) : Prop := Primary τ (l.size T * y 0)

theorem size_pos : 0 < l.size T := by
  cases l
  · exact inv_pos.mpr T.N_pos
  · exact mon_pos _

theorem size_exact : ExactPrice (l.speed T) (l.size T) := by
  cases l
  · simp only [size, speed]
    zprice [T.N_exact]
  · simp only [size, speed]
    zprice []

theorem span_eq (y) : l.span T y = T.N * (l.size T * srad y) := by
  cases l
  · exact (mul_inv_cancel_left₀ T.N_ne _).symm
  · change ftn * T.N * _ = T.N * (ftn * _)
    ring

variable {T}

theorem speed_r (ht : T.OK) : T.r ≤ l.speed T := by
  cases l
  · exact le_rfl
  · change _ ≤ life
    price [ht.eps_cost]

theorem speed_le (ht : T.OK) : (s 459 : ℝ) ≤ l.speed T := by
  price [l.speed_r ht, ht.high]

variable {l} {r τ : K} {x y y' : KV 4} {Q : KMat 3 3}

theorem zone.mid (h : l.zone T r) : Mid T r := by
  cases l
  · exact Out.toMid h
  · exact In.toMid h

namespace Guard

variable (h : l.Guard T y)
include h

theorem mid : Mid T (l.span T y) := zone.mid h

theorem pos : 0 < srad y := by
  have hp := h.mid.pos
  rw [span_eq] at hp
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp T.N_pos.le) (l.size_pos T).le

theorem punct : y ∈ punctured := h.pos

theorem price : Price (-(s 447 : ℝ)) (srad y) := by
  cases l
  · exact h.mid.small
  · have hh := In.inner h
    rw [span, mul_div_cancel_left₀ _ T.eps_ne] at hh
    exact hh.mono (by price [])

theorem low : Low (s 435) (srad y) := by
  cases l
  · exact Out.outer h
  · zprice +sign [In.station h]

theorem lever_eq (ht : T.OK) :
    min 1 (l.span T y) / T.N = l.size T * l.lever y := by
  cases l
  · exact div_eq_inv_mul ..
  · rw [min_eq_right (by zprice +sign [In.high h ht]), span_eq, mul_div_cancel_left₀ _ T.N_ne]
    rfl

theorem lever : Price (-(s 447 : ℝ)) (l.lever y) := by
  cases l
  · change Price _ (min _ _)
    zprice +sign [h.pos, h.price]
  · exact h.price

theorem af {w : ℝ} (hw : w ≤ s 447) :
    disc (s 448) y ⊆ discAF w y := by
  intro z hz
  change High _ _ at hz ⊢
  zprice [h.low, hz, hw]

theorem stay (ht : T.OK) (hy : y' ∈ disc (s 448) y) (hr : srad y ≤ srad y') :
    l.Guard T y' := by
  have hh' := srad_disc hy
  cases l with
  | O =>
    apply out_ready ht (h.pos.trans_le hr)
    · zprice [hh', h.price]
    · zprice [hh', h.low]
  | I =>
    apply in_scaled ht ((In.station h).trans hr)
    have hh'' := In.inner h
    rw [span, mul_div_cancel_left₀ _ T.eps_ne] at hh''
    zprice [hh', hh'']

end Guard

theorem Lit.stay (h : l.Lit T τ y) (ht : T.OK) (hy : y' ∈ disc (s 448) y) :
    l.Lit T τ y' := by
  change High _ _ at hy
  apply Primary.stay h
  rw [← mul_sub]
  have h0 : High (s 448) (y' 0 - y 0) := hy.apply 0
  zprice [h0, l.size_exact T, l.speed_le ht]

theorem lit_active (ht : T.OK) (h : Price (-T.β) (l.beat T τ y)) :
    l.Lit T τ y := primary_fast ht h

theorem hol_lab {U} : Hol (l.lab T Q) U :=
  (Hol.const _).smul (Hol.id.linear (Kin.cabinMat Q).mulVecLin)

end Lens

structure Axes (Q : KMat 3 3) : Prop where
  ortho : Qᵀ * Q = 1
  det : Q.det = 1

namespace Axes

variable [Loom] [Kin.BridgeTheory] {Q : KMat 3 3} (h : Axes Q)
include h

theorem bridge {m} (hm : 0 < m) : Kin.Transfer m Q := Kin.transfer ⟨hm, h.ortho, h.det⟩

theorem base : Kin.Transfer ftn Q := h.bridge (mon_pos _)

variable (l : Lens) (T : BandSpec)

theorem chart : Kin.Transfer (l.size T) Q := h.bridge (l.size_pos T)

theorem time_lab (y) : l.lab T Q y 0 = l.size T * y 0 := by
  rw [Lens.lab, (h.chart l T).toLab_eq, ktx_zero]

theorem beat_lab (τ y) : T.N * (l.lab T Q y 0 - τ) = l.beat T τ y := by
  rw [h.time_lab]; rfl

theorem rho_lab (y) : rhoDisk (l.lab T Q y) = l.size T * srad y := by
  rw [rho_eq, Lens.lab, (h.chart l T).lab_srad]; ring

theorem sx_lab (y) : T.sx (l.lab T Q y) = l.span T y := by
  rw [BandSpec.sx, h.rho_lab, Lens.span_eq]

theorem lab_here (y) :
    l.lab T Q y =
      here T (l.size T * y 0) (l.span T y) (Steer.steer Q (unit y)) := by
  rw [Lens.lab, (h.chart l T).toLab_eq, here, Lens.span_eq, mul_div_cancel_left₀ _ T.N_ne,
    show _ * srad y / 2 = l.size T / 2 * srad y by ring, mul_smul, Steer.val h.ortho,
    ← radial_unit, Matrix.mulVec_smul]

theorem lab_disc (y) : Set.MapsTo (l.lab T Q) (disc (s 448) y)
    (disc (l.speed T + s 448) (l.lab T Q y)) := by
  intro z hz
  change High _ _ at hz ⊢
  rw [Lens.lab, Kin.toLab, Kin.toLab, ← smul_sub, ← Matrix.mulVec_sub]
  zprice [l.size_exact T, h.base.cabin_price.1, hz]

theorem lab_cab (x) : l.lab T Q (l.cab T Q x) = x := (h.chart l T).lab_cabin x

theorem span_cab (x) : l.span T (l.cab T Q x) = T.sx x := by
  rw [← h.sx_lab, h.lab_cab]

theorem guard_cab (x) :
    l.Guard T (l.cab T Q x) ↔ l.zone T (T.sx x) := by
  rw [Lens.Guard, h.span_cab]

theorem prim_lab (τ y) :
    Primary τ (l.lab T Q y 0) ↔ l.Lit T τ y := by rw [h.time_lab]; rfl

theorem lit_cab (τ x) :
    l.Lit T τ (l.cab T Q x) ↔ Primary τ (x 0) := by
  rw [← h.prim_lab, h.lab_cab]

variable {l T} {y : KV 4}

theorem mid_lab (hy : l.Guard T y) : Mid T (T.sx (l.lab T Q y)) :=
  (h.sx_lab l T y).symm ▸ hy.mid

theorem hull_lab (ht : T.OK) (hy : l.Guard T y) : Hull (l.lab T Q y) :=
  (h.mid_lab hy).hull ht

theorem dir_lab (hy : l.Guard T y) :
    dirAt (l.lab T Q y) = Steer.steer Q (unit y) := by
  rw [h.lab_here, dir_here T hy.mid.pos]

end Axes

open Lens Playback Center DrumKit

/-- In the outer lens the chart origin of time is `T.N * τ`. -/
def front (T : BandSpec) (τ : K) := shiftT (-(T.N * τ))

/-- The field of the appropriate model for this lens. In the
inner lens this uses a frozen time, specified by the anchor
(inner clock reading u). -/
def Lens.model (l : Lens) (T : BandSpec) (τ : K) (F : SS.Ten) (f : K → SS.Ten)
    (u : K) : SS.Ten :=
  match l with
  | O => fun y => F (front T τ y)
  | I => f (tick T τ u)

structure Script (T : BandSpec) (k : ℤ) (v : ℝ) (W : Roll) (F : SS.Ten)
    (f : K → SS.Ten) : Prop where
  hol {l y} (hy : Lens.Guard l T y) (τ u : K) :
    Hol (l.model T τ F f u) (disc (s 448) y)
  price {l y} (hy : Lens.Guard l T y) (τ u : K) :
    Price v (srad y ^ (-k) • l.model T τ F f u y)
  error {l y} (hy : Lens.Guard l T y) (τ u : K) (hu : Price 0 (y 0 - u)) :
    Price (v + s 468)
      (W (l.beat T τ y) (l.span T y) (unit y) - srad y ^ (-k) • l.model T τ F f u y)

variable {T T' : BandSpec} {y : KV 4} {k : ℤ} {v w p d : ℝ} {W : Roll}
variable {F : SS.Ten} {f : K → SS.Ten}

theorem Lens.Guard.step {l : Lens} (hy : l.Guard T y) (ht : Step T T' d) :
    l.Guard T' y := by
  cases l
  · exact Out.step hy ht
  · change In T' (T'.eps * _)
    rw [ht.eps]
    exact In.step hy ht

theorem Script.shrink (h : Script T' k v W F f) (ht : Step T T' d) :
    Script T k v W F f := by
  constructor
  · intro l y hy
    have H := h.hol (hy.step ht)
    rw [ht.eq] at H
    exact H
  · intro l y hy
    have H := h.price (hy.step ht)
    rw [ht.eq] at H
    exact H
  · intro l y hy
    have H := h.error (hy.step ht)
    rw [ht.eq] at H
    exact H

theorem shift_eq (t y) : shiftT t y = y + ktx t 0 := by
  funext i
  rw [Pi.add_apply]
  cases i using Fin.cases
  · rw [shiftT, ktx_zero, ktx_zero]
  · rw [shiftT, ktx_succ, ktx_succ, Pi.zero_apply, add_zero]
    rfl

theorem hol_shift (t) {U} : Hol (shiftT t) U := by
  simp only [funext (shift_eq t)]
  exact Hol.id.add (.const _)

theorem shift_disc (t p y) :
    Set.MapsTo (shiftT t) (disc p y) (disc p (shiftT t y)) := by
  intro z hz
  change High _ _
  rwa [shift_eq, shift_eq, add_sub_add_right_eq_sub]

section

variable (T : BandSpec) (τ : K) [AxK.Theory]

theorem srad_front (y) : srad (front T τ y) = srad y := srad_shiftT ..

theorem punct_front (hy : y ∈ punctured) : front T τ y ∈ punctured := by
  change 0 < srad _
  rw [srad_front]
  exact hy

theorem guard_front (hy : O.Guard T y) : O.Guard T (front T τ y) := by
  change Out T (srad _)
  rw [srad_front]
  exact hy

theorem unit_front (y) : unit (front T τ y) = unit y := by
  rw [front, unit, ksp_shiftT]

theorem front_neg (y) : front T τ (front T (-τ) y) = y := by
  rw [front, front, ← shiftT_add, mul_neg, neg_neg, neg_add_cancel, shiftT_zero]

omit [AxK.Theory] in
theorem time_front (y) : front T τ y 0 = O.beat T τ y := by
  rw [front, shiftT, ktx_zero, beat, mul_sub, size, mul_inv_cancel_left₀ T.N_ne, sub_eq_add_neg]

end

section

variable [ArcTheory] [AxK.Theory] [AFTheory] [KmanTheory]

theorem coil_hol (ht : T.OK) (hp : 0 ≤ p) (hp' : p ≤ s 447) (h : Coil p T k v F)
    (hy : O.Guard T y) : Hol F (disc (s 448) y) := by
  have pos {r} (hr : r ∈ shortBall p (srad y)) : 0 < r := by
    have hh := hr.2
    change High _ _ at hh
    zprice +sign [hh, hp, hy.pos]
  have hh : Hol (fun a => F (shot a.1 a.2.1 a.2.2))
      (kBall 0 (y 0) ×ˢ shortBall p (srad y) ×ˢ kBall p (unit y)) :=
    hol_prod (fun t _ => hol_prod (fun r hr => h.angle t r (pos hr) _)
      (fun n _ => h.radius t _ hy.pos n)) (fun a ha =>
        (h.band _ (pos ha.1) a.2).band.hol.mono ht.h_sub _)
  obtain ⟨a, b, c, d⟩ := polar_hol hp hy.punct
  have sub := hy.af hp'
  refine (hh.comp ((Hol.id.apply 0).pair ((a.pair b).mono sub)) ?_).congr ?_
  · intro z hz
    refine ⟨?_, ⟨?_, c (sub hz)⟩, d (sub hz)⟩
    · rw [kBall_eq_disc]
      change High _ _ at hz
      exact (hz.apply 0).mono (by price [])
    · rw [kBall_eq_disc]
      exact (srad_disc hz).high (by price [])
  · intro z _
    simp only [shot_unit]

theorem script (ht : T.OK) (hp : 0 ≤ p) (hpw : p ≤ w) (hw : w ≤ s 447)
    (h : Duet p w T v k F f) (hl : Link T k v W F f) :
    Script T k v W F f where
  hol {l y} hy τ u := by
    cases l
    · exact (coil_hol ht hp (hpw.trans hw) h.outer (guard_front T τ hy)).comp
        (hol_shift _) (shift_disc _ _ _)
    · exact ((h.inner.pipe _).reg.hol y (In.ext hy)).mono (hy.af hw)
  price {l y} hy τ u := by
    cases l
    · have hh := h.outer.price _ (punct_front T τ hy.punct)
      rw [srad_front] at hh
      exact hh
    · exact h.inner.price _ y (In.ext hy)
  error {l y} hy τ u hu := by
    cases l
    · have hh := hl.outer _ (guard_front T τ hy)
      rw [time_front, srad_front, unit_front] at hh
      exact hh
    · let q := I.beat T τ y
      have he : y ∈ extAF w := In.ext hy
      have hf := freeze ht ((h.inner.band y he).const_smul _)
        (fun _ => h.inner.price _ _ he) τ hu
      have hh := (hl.inner q y hy).add (hf.mono (by price []))
      rw [show tick T τ (y 0) = q from rfl, sub_add_sub_cancel] at hh
      exact hh

end

open Ext Tip Filter Ext.EE.Spot

section Flat
variable (T : BandSpec) (τ : K)

theorem dif_front (f : KV 4 → K) (y v) :
    difZ (fun z => f (front T τ z)) y v = difZ f (front T τ y) v := by
  have e : HasDifZ (fun z => f (front T τ z)) y v = HasDifZ f (front T τ y) v := by
    funext b
    simp only [HasDifZ, front, shift_eq, add_right_comm y _ (ktx _ 0)]
  unfold difZ
  rw [e]

theorem dm_front (f : SS.Ten) (y) :
    dm (fun z => f (front T τ z)) y = dm f (front T τ y) := by
  ext i j k
  exact dif_front T τ (fun z => f z j k) y _

theorem ddm_front (f : SS.Ten) (y) :
    ddm (fun z => f (front T τ z)) y = ddm f (front T τ y) := by
  funext i j
  unfold ddm
  simp only [dm_front]
  exact congrFun (dm_front T τ (fun z => dm f z j) y) i

theorem div_front (f : SS.Ten) (y) :
    divDen level (fun z => f (front T τ z)) y = divDen level f (front T τ y) := by
  change divDen (fun z => level (front T τ z)) _ _ = _
  simp only [divDen, christ, dm_front]

theorem chop_front (f : SS.Ten) (y) :
    chop level (fun z => f (front T τ z)) y = chop level f (front T τ y) := by
  change chop (fun z => level (front T τ z)) _ _ = _
  simp only [chop, linDensity, vol, dm_front, ddm_front]

end Flat

def Lens.floorMetric (l : Lens) (P : Pilot) : SS.Ten :=
  match l with
  | O => level
  | I => P.g

/-- Divergence test localized to guards and primary times. -/
def Check (T : BandSpec) (τ : K) (P : Pilot) (v : ℝ) (F : SS.Ten) (f : K → SS.Ten) :
    Prop :=
  ∀ {l : Lens} {y}, l.Guard T y → l.Lit T τ y →
    Price (v + s 444)
      ((srad y ^ 2 * l.lever y) • divDen (l.floorMetric P) (l.model T τ F f (y 0)) y)

variable {τ : K} {P : Pilot}

variable [Cal.ZoomTheory]

theorem div_off (g : SS.Ten)
    (h : ∀ z ∈ disc (s 448) y, F z = 0) : divDen g F y = 0 := by
  rw [← (divDen_linear g).zero y]
  symm
  apply (divDen_linear g).congr (.const _)
  exact mem_nhdsZ.mpr ⟨s 448, fun z hz => (h z hz).symm⟩

theorem Check.outer [AxK.Theory] (hc : Check T τ P v F f)
    (ht : T.OK) (h : Coil p T k v F)
    (hy : y ∈ punctured) (hr : Low (s 435) (srad y)) :
    Price (v + s 444) ((srad y ^ 2 * min 1 (srad y)) • divDen level F y) := by
  by_cases he : ∀ z ∈ disc (s 448) y, F z = 0
  · rw [div_off level he, smul_zero]
    exact Price.zero
  push Not at he
  obtain ⟨z, hz, hn⟩ := he
  have hh := srad_disc hz
  have hp : 0 < srad z := by zprice +sign [hh, hr, (show 0 < srad y from hy)]
  have hg : O.Guard T y := out_ready ht (r := srad y) hy
    (by zprice [hh, h.support z hp hn, ht.buffer.2]) hr
  have hu : Price (-T.β) (z 0) := (h.band _ hp (unit z)).support _
    (show F (shot _ _ _) ≠ 0 by rwa [shot_unit])
  have hu' : Price (-T.β) (y 0) := by
    change High _ _ at hz
    zprice [hu, (show High _ (z 0 - y 0) from hz.apply 0), ht.β_pos]
  have hl : O.Lit T τ (front T (-τ) y) := by
    apply lit_active ht
    rwa [← time_front, front_neg]
  have hg' := hc (guard_front T _ hg) hl
  change Price _ (_ • divDen level (fun x => F (front T τ x)) _) at hg'
  rwa [lever, div_front, front_neg, srad_front] at hg'

theorem Check.examine [AxK.Theory] [AFTheory] (hc : Check T τ P v F f)
    (ht : T.OK) (hw : 0 ≤ w) (hw' : w ≤ s 447)
    (h : Film w p burner T k v f) (q)
    (hy : I.Guard T y) (hs : StationaryAt (divDen P.g (f q)) y) :
    Price (v + s 444) ((srad y ^ 2 * srad y) • divDen P.g (f q) y) := by
  have he : y ∈ extAF w := In.ext hy
  by_cases hq : Price (-T.β) q
  · let z := shiftT (cue T τ q - y 0) y
    have hz : srad z = srad y := srad_shiftT ..
    have hz' : tick T τ (z 0) = q := by
      rw [show z 0 = cue T τ q from (ktx_zero ..).trans (add_sub_cancel _ _), tick_cue]
    have hl : I.Lit T τ z := lit_active ht (show Price _ (tick T τ (z 0)) from hz'.symm ▸ hq)
    have hh := hc (show I.Guard T z by change In T (_ * srad z); rw [hz]; exact hy) hl
    change Price _ (_ • divDen P.g (f (tick T τ (z 0))) z) at hh
    rwa [lever, hz, hz', hs] at hh
  · have hh : divDen P.g (f q) y = 0 := div_off _ fun z hz =>
      (h.band z (discAF_subset hw he (hy.af hw' hz))).off hq
    rw [hh, smul_zero]
    exact Price.zero

variable [ArcTheory] [AxK.Theory] [AFTheory] [KmanTheory]
variable [EarTheory] [SongTheory]

omit [Cal.ZoomTheory] [SongTheory] in
theorem sentinel_div {g : KV 4 → KV 4}
    (hv : Venue P w p burner (s 430)) (ht : T.OK) (hg : Ear w p burner (-3) g)
    (hp : ∀ y, I.Guard T y → Price v ((srad y ^ 2 * srad y) • g y)) :
    BoundAF w 0 3 v g := by
  have hw := hv.nonneg.trans hv.le
  rw [show (3 : ℝ) = -((-3 : ℤ) : ℝ) by norm_num]
  apply hg.sentinel hv.toTuned
  intro v' hv'
  refine ⟨1, zero_lt_one, ?_⟩
  intro y he hy
  apply Price.mono _ hv'.le
  rcases (show 3 ≤ srad y ∨ _ from he) with hh|hh
  · rw [neg_neg, zpow_ofNat, pow_succ]
    exact hp y (in_scaled ht hh (by zprice +sign [hy, hv.buffer, hv.one_le]))
  rw [← hg.sta y he (-(y 0)), shiftT, add_neg_cancel, ← radial_unit]
  set n := unit y
  change Price v (srad y ^ _ • g (shot 0 (srad y) n))
  have h3 : (0 : K) < 3 := by norm_num
  have e3 : shot 0 3 n ∈ extAF w := .inl (srad_shot _ h3 n).ge
  have heq : relBall w 3 = disc w 3 := by
    rw [relBall_eq_kBall _ (show ExactPrice 0 3 by zprice []), add_zero, kBall_eq_disc]

  refine HalfDisc.disc_right (f := fun r => r ^ (-(-3 : ℤ)) • g (shot 0 r n)) ?_ ?_ _ hh
  · rw [← heq]
    refine (hol_pow _ hw h3).smul
      ((hg.reg.hol _ e3).comp ?_ (shot_disc h3 n).1)
    intro a ha _
    exact shot_arc (.const _) ha (.const _)
  · intro r hr hr'
    rw [neg_neg, zpow_ofNat, pow_succ]
    have hrr := srad_shot 0 (h3.trans_le hr') n
    have hguard : I.Guard T (shot 0 r n) := by
      change In T (_ * srad _)
      rw [hrr]
      change High _ _ at hr
      exact in_scaled ht hr' (by zprice [hr, hw])
    simpa only [hrr] using hp _ hguard

theorem Check.inner (hc : Check T τ P v F f)
    (hv : Venue P w p burner (s 430)) (ht : T.OK) (h : Film w p burner T (-2) v f)
    (q) : BoundAF w 0 3 (v + s 444) (divDen P.g (f q)) := by
  have hd := SongTheory.div_ear (P := P) (h.pipe q) hv.toTuned ⟨hv.good, hv.width⟩
  apply sentinel_div hv ht hd
  intro y hy
  exact hc.examine ht (hv.nonneg.trans hv.le) (by price [hv.fee]) h q hy
    (hd.sta y (In.ext hy))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Turbo
