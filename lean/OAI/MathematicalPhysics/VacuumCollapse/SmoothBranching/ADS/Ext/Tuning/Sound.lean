module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Symbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawClock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BWidthPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierBand
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KHullArc

/-!
# Tone compiler I: grammar, rays and spectrum

* Grammar closure and exact selection rules
* Stripes and their decomposition theorem
* Rates and spectrum constraints
* Regularity, motions of slot geometry, and stripping carriers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning

set_option autoImplicit false

noncomputable section

@[expose] public section

/-!
# Tone packet grammar: qualitative closure

We prove stability under linear operations and mixtures, multiplication,
and differentiation in spacetime (at fixed physical clock shift).
For differentiation, split into spacetime differentiation of the
sections and chain-rule terms involving differentiation of the clock.
Thus we can use the original ground grammar's closure under
spacetime differentiation; the clock derivatives are limits of
differences of sections. Crucially, infinitesimal displacements
preserve mask slots and timelikeness, so the exact charge selection
rule is preserved too.

A few abstract hypotheses here, like transmission of paid harmonics
under displacements; the quantitative verification will be separate.
-/

section

open ZoomCalc DSL Hull
variable [Zoom] {ι : Type}

/-! ## The charge rule as homogeneous equations -/

variable {s : Scene} {b : Badge ι} {keys : Set ι} {q : ι → ℤ} {x : K4} {τ : K}
  {F : K4 → KC}

theorem Morph.shift (h : Morph s b keys q x τ F) (y : K4) (w : KC)
    (hw : ∀ j, Paid s b keys q x τ j → waveZ j y = w)
    (a : K4) :
    F (y + a) = w * F a := by
  rcases h with rfl | ⟨j, hj, hF⟩
  · exact (mul_zero _).symm
  rw [hF (y + a), hF a, waveZ_add_right, hw _ hj, mul_assoc]

theorem morph_iff (hd : b.Disjoint) :
    Morph s b keys q x τ F ↔
    ∀ y w, (∀ j, Paid s b keys q x τ j → waveZ j y = w) →
      F y = w * F 0 := by
  constructor
  · intro h y w hw
    simpa only [add_zero] using h.shift y w hw 0
  · intro h
    by_cases hn : ∃ j, Paid s b keys q x τ j
    · obtain ⟨j, hj⟩ := hn
      exact .inr ⟨j, hj, fun y => h y _ fun j' hj' => by rw [hj'.unique hd hj]⟩
    · exact .inl <| funext fun y =>
        (h y 0 (fun j hj => (hn ⟨j, hj⟩).elim)).trans (zero_mul _)

/-! ## Stability -/

variable [Request] [Design] [Forecast] {t : Tune} {σ β ρ : Type}

namespace Film

variable {c : Film t σ β ρ ι} {n : MI σ}
  {P Q R : Ground β ρ → Prop} {f : Sheet β t.key ρ}

theorem play_iff (hd : c.badge.Disjoint) {b : β} {z : Stage ρ}
    {F : Clock Key → KC} :
    c.Play n b z F ↔
    PeriodicZ F ∧
    (∀ X, Hol F (disc (c.page.s 135000) X)) ∧
    (∀ r y w, (∀ j, Paid (c.scene z.1) c.badge c.keys (c.charge n) z.2 r j → waveZ j y = w) →
      F (roll r y) = w * F (roll r 0)) ∧
    (z.2 ∉ c.air (b, z.1) → ∀ X, F X = F 0) :=
  ⟨fun h => ⟨h.per, h.hol, fun r => (morph_iff hd).mp (h.song.morph r), h.song.mute⟩,
   fun ⟨hp, hh, hm, ha⟩ => ⟨hp, hh, fun r => (morph_iff hd).mpr (hm r), ha⟩⟩

section

variable [HullTheory] [Finite ρ]

omit [Request] [Design] [Forecast] [HullTheory] [Finite ρ] in
private theorem stable_conj
    {A B : Sheet β t.key ρ → Prop}
    (ha : Stable (fun f => Good f ∧ A f))
    (hb : Stable (fun f => Good f ∧ B f)) :
    Stable (fun f => Good f ∧ A f ∧ B f) :=
  (ha.and hb).congr fun _ =>
    ⟨fun ⟨⟨g, a⟩, _, b⟩ => ⟨g, a, b⟩, fun ⟨g, a, b⟩ => ⟨⟨g, a⟩, g, b⟩⟩

omit [Request] [Design] [Forecast] in
private theorem stable_eq_mul (b : β) (a a' : Site t.key ρ) (w : KC) :
    Stable (fun f : Sheet β t.key ρ => Good f ∧ f b a = w * f b a') := by
  let fix (y : Site t.key ρ) (f : Sheet β t.key ρ) : Unit → K → KC := fun _ _ => f b y
  have nrm (y) : IsNormal (fix y) := normal_pull (fun _ => b) (fun _ => LiftsOn.const y)
  have cost : Good (fun _ : Unit => fun _ : K => w) := fun _ => LiftsOn.const _
  refine (stable_good.comap_eq (nrm a) ((nrm a').then (normal_mul cost))).congr fun f => ?_
  exact and_congr_right fun _ =>
    ⟨fun h => congrFun (congrFun h ()) 0, fun h => funext fun _ => funext fun _ => h⟩

private theorem stable_play (hd : c.badge.Disjoint)
    (b : β) (z : Stage ρ) :
    Stable (fun f => Good f ∧ c.Play n b z (fun X => c.demod f X b z)) := by
  simp only [play_iff hd]
  refine stable_conj ?_ (stable_conj ?_ (stable_conj ?_ ?_))
  · apply stable_good.forall_of_and; intro X
    apply stable_good.forall_of_and; intro Y
    apply stable_good.forall_of_and; intro _
    exact stable_eqAt b _ b _
  · apply stable_good.forall_of_and; intro _
    apply stable_good.forall_of_and; intro g
    apply stable_good.forall_of_and; intro hg
    apply stable_good.forall_of_and; intro _
    have h : Arc (fun t => c.reset (g t) z) := by
      refine Arc.pair ?_ (.const _)
      intro i
      by_cases hi : i = c.note
      · subst i; simpa only [Pi.single_eq_same] using hg.sub (.const (c.shift z))
      · simp only [Pi.single_eq_of_ne hi]
        exact .const _
    exact stable_arc b h
  · apply stable_good.forall_of_and; intro _
    iterate 3 apply stable_good.forall_of_and; intro _
    exact stable_eq_mul b _ _ _
  · apply stable_good.forall_of_and; intro _
    apply stable_good.forall_of_and; intro _
    exact stable_eqAt b _ b _

theorem mood_stable (hd : c.badge.Disjoint) (hs : Lifts c.shift)
    (hp : Stable P) : Stable (c.Mood n P) := by
  have h : Stable (fun f => Good f ∧
      (∀ b y, c.modulate (c.demod f) b y = f b y) ∧
      (∀ X, P (c.demod f X)) ∧
      (∀ b z, c.Play n b z (fun X => c.demod f X b z))) := by
    refine stable_conj ?_ (stable_conj ?_ ?_)
    · iterate 2 apply stable_good.forall_of_and; intro _
      exact stable_eqAt ..
    · apply stable_good.forall_of_and; intro X
      have hreset : Lifts (c.reset X) :=
        ((LiftsOn.const X).pair LiftsOn.id).post (lifts_reset hs)
      exact stable_good.comap hp (normal_pull id (fun _ => hreset))
    · iterate 2 apply stable_good.forall_of_and; intro _
      exact stable_play hd _ _
  refine h.congr fun f => ?_
  exact ⟨fun ⟨g, r, p, q⟩ => ⟨g, funext fun b => funext (r b), p, q⟩,
    fun ⟨g, r, p, q⟩ => ⟨g, fun b y => congrFun (congrFun r b) y, p, q⟩⟩

end

/-! ## Inert sheets and products -/

theorem mood_inert (hn : c.charge n = 0)
    {g : Ground β ρ} (hg : Good g) (hp : P g) :
    c.Mood n P g.inert where
  good := fun b => LiftsOn.id.snd.post (hg b)
  reconstruct := rfl
  ground _ := hp
  play b z := ⟨fun _ _ _ => rfl, fun _ _ _ _ => .const (g b z),
    by rw [hn]; exact .const (g b z)⟩

theorem Mood.mul (hd : c.badge.Disjoint) {m d : MI σ}
    (hdg : c.charge d = c.charge n + c.charge m)
    (hm : ∀ f g, P f → Q g → R (f * g))
    {g} (hf : c.Mood n P f) (hg : c.Mood m Q g) : c.Mood d R (f * g) where
  good := fun b => (hf.good b).mul (hg.good b)
  reconstruct := funext fun b => funext fun y => congrArg₂ (· * ·)
    (congrFun (congrFun hf.reconstruct b) y) (congrFun (congrFun hg.reconstruct b) y)
  ground X := hm _ _ (hf.ground X) (hg.ground X)
  play b z :=
    let h := hf.play b z
    let k := hg.play b z
    ⟨fun X Y hY => congrArg₂ (· * ·) (h.per X Y hY) (k.per X Y hY),
     fun X => (h.hol X).mul (k.hol X),
     hdg.symm ▸ h.song.mul hd k.song⟩

/-! ## Differentiation in spacetime -/

open Filter

/-- A local family of plays differentiates pointwise into another play. -/
theorem play_difZ [ArcTheory]
    (hd : c.badge.Disjoint) {b : β} {z : Stage ρ}
    {F : K4 → Clock Key → KC} {x : K4}
    (hp : ∀ᶠ y in nhdsZ x, c.Play n b z (F y))
    (hf : ∀ X, HolAt (fun y => F y X) x)
    (v : K4) :
    c.Play n b z (fun X => difZ (fun y => F y X) x v) := by
  rw [play_iff hd]
  refine ⟨fun X Y hY => ?_, fun X g hg hm => ?_, fun r a w hw => ?_, fun hz X => ?_⟩
  · exact difZ_congr (hp.mono fun _ h => h.per X Y hY) v
  · refine arc_of_hasDifZ (fun t _ => (hf (g t)).hasDifZ v) ?_
    obtain ⟨s, hs⟩ := hp
    obtain ⟨q, hq⟩ := exists_price v
    refine ⟨s - q, fun t ht => ?_⟩
    apply (hs ?_).hol X hg hm
    simpa [disc] using (show High (s - q) t by simpa [disc] using ht).smul_price hq
  · have he := ((HasDifZ.const w).mul ((hf (roll r 0)).hasDifZ v)).difZ
    simp only [zero_mul, zero_add] at he
    exact (difZ_congr (hp.mono fun _ h => ((play_iff hd).mp h).2.2.1 r a w hw) v).trans he
  · exact difZ_congr (hp.mono fun _ h => h.song.mute hz X) v

/-- Transfer to another position after a phase translation. -/
theorem Play.translate (hd : c.badge.Disjoint) {b : β} {z z' : Stage ρ}
    {F : Clock Key → KC}
    (h : c.Play n b z' F) (U : Clock Key)
    (ha : z'.2 ∈ c.air (b, z'.1) → z.2 ∈ c.air (b, z.1))
    (hp : ∀ r j, Paid (c.scene z'.1) c.badge c.keys (c.charge n) z'.2 (r + U 0) j →
      Paid (c.scene z.1) c.badge c.keys (c.charge n) z.2 r j) :
    c.Play n b z (fun X => F (X + U)) := by
  rw [play_iff hd]
  refine ⟨fun X Y hY => ?_, fun X g hg hm => ?_, fun r a w hw => ?_, fun hz X => ?_⟩
  · dsimp only
    rw [add_right_comm, h.per _ _ hY]
  · refine h.hol (X + U) (hg.add (.const U)) fun _ hu => ?_
    simpa [disc] using hm hu
  · have he (y) : roll r y + U = roll (r + U 0) (y + back U) := by rw [roll_add, roll_back]
    rw [he a, he 0, zero_add]
    exact (h.song.morph _).shift a w (fun j hj => hw _ (hp r j hj)) _
  · exact (h.song.mute (mt ha hz) _).trans (h.song.mute (mt ha hz) _).symm

/-- Simple sufficient hypotheses on the modulation change of variables.

`r` is the entry width (on the ground) and `w` the exit width (at physical
shifts in the new grammar). Also includes local transfer of paid carrier
labels and of quiet off-air. -/
structure Charts (c : Film t σ β ρ ι) (r w : ℝ) : Prop where
  disjoint : c.badge.Disjoint
  le : r ≤ w
  clock_le : c.page.s 135000 ≤ w
  shift : UniformZ w c.shift
  maps (z) : Set.MapsTo c.shift (disc w z) (disc (c.page.s 135000) (c.shift z))
  move (n b v x) :
    ∀ᶠ y in nhdsZ x,
      (y ∈ c.air (b, v) → x ∈ c.air (b, v)) ∧
      ∀ r j, Paid (c.scene v) c.badge c.keys (c.charge n) y
        (r + (c.shift (v, y) - c.shift (v, x)) 0) j →
        Paid (c.scene v) c.badge c.keys (c.charge n) x r j

variable {r w : ℝ}

namespace Mood

variable [ArcTheory]

theorem uniform (h : c.Mood n P f) (hs : c.Charts r w)
    (b : β) (hr : ∀ g, P g → UniformZ r (g b)) :
    UniformZ w (f b) := by
  refine ⟨h.good b, fun y => ?_⟩
  rw [← h.reconstruct]
  intro g hg hm
  have hz : Set.MapsTo (fun t => (g t).2) delta (disc w y.2) :=
    fun _ ht => High.snd (hm ht)
  have hX : Arc (fun t => c.total (g t)) :=
    (hg.fst.apply c.note).add (hs.shift.hol _ hg.snd hz)
  have hw := h.hol b (fun g' h' => (hr g' h').hol y.2) (c.total y)
  refine hw (g := fun t => (c.total (g t), (g t).2)) (hX.pair hg.snd)
    (fun t ht => ⟨?_, High.mono (hz ht) hs.le⟩)
  change High _ (c.total (g t) - c.total y)
  rw [total, total, add_sub_add_comm]
  exact ((High.fst (hm ht) |>.apply c.note).mono hs.clock_le).add (hs.maps _ (hz ht))

omit [Request] [Design] [Forecast] in
private theorem chain
    {F : Clock Key → K4 → KC} {g : K4 → Clock Key}
    {x v : K4} {X v' : Clock Key}
    (hg : HasDifZ g x v v') (hx : g x = X)
    (h : HolAt (Function.uncurry F) (X, x)) :
    difZ (fun y => F (g y) y) x v =
      difZ (F X) x v + ∑ j, v' j • difZ (fun Y => F Y x) X (Pi.single j 1) := by
  subst X
  refine ((hg.pair HasDifZ.id).comp h).difZ.trans ?_
  have e₁ : difZ (F (g x)) x v = difZ (Function.uncurry F) (g x, x) (0, v) :=
    (((HasDifZ.const (x := x) (v := v) (g x)).pair HasDifZ.id).comp h).difZ
  have e₂ (w) : difZ (fun Y => F Y x) (g x) w =
      difZ (Function.uncurry F) (g x, x) (w, 0) :=
    ((HasDifZ.id.pair (HasDifZ.const (x := g x) (v := w) x)).comp h).difZ
  have e : (v', v) = (0, v) + ∑ j, v' j • (Pi.single j 1, 0) := by
    apply Prod.ext
    · funext k
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  simp only [e, e₁, e₂, h.difZ_dir_add, h.difZ_dir_sum, h.difZ_dir_smul]

private theorem stage_hol (h : c.Mood n P f) (hs : c.Charts r w)
    (hr : ∀ g, P g → ∀ b, UniformZ r (g b))
    (X : Clock Key) (b : β) (v : ρ → K) (x : K4) :
    HolAt (fun p : Clock Key × K4 => c.demod f p.1 b (v, p.2)) (X, x) := by
  have eg := h.hol b (fun g hg => (hr g hg b).hol (v, x)) X
  refine ⟨w, ?_⟩
  let g (p : Clock Key × K4) := (p.1, v, p.2)
  refine eg.comp (f := g) (Hol.id.fst.pair ((Hol.const v).pair Hol.id.snd)) ?_
  intro y hy
  have h₁ := (High.fst hy).mono hs.clock_le
  have h₂ : High r (y.2 - x) := (High.snd hy).mono hs.le
  have h₃ : High r (v - v) := by rw [sub_self]; exact .zero
  exact ⟨h₁, h₃.pair h₂⟩

omit [ArcTheory] in
private theorem dx_demod (h : c.Mood n P f) (i : Fin 4)
    (X : Clock Key) (b : β) (z : Stage ρ) :
    c.demod (Sheet.dx i f) X b z =
    difZ (fun y => c.demod f (X + (c.shift (z.1, y) - c.shift z)) b (z.1, y))
      z.2 (Pi.single i 1) := by
  change difZ (fun y => f b ((c.reset X z).1, z.1, y)) _ _ = _
  refine congrArg (fun g : K4 → KC => difZ g z.2 (Pi.single i 1)) (funext fun y => ?_)
  rw [h.pair]
  simp only [reset, Pi.single_eq_same]
  rw [sub_add_eq_add_sub, add_sub_assoc]

variable [Finite ρ]

theorem dx_play (h : c.Mood n P f) (hs : c.Charts r w)
    (hr : ∀ g, P g → ∀ b, UniformZ r (g b))
    (i : Fin 4) (b : β) (z : Stage ρ) :
    c.Play n b z (fun X => c.demod (Sheet.dx i f) X b z) := by
  simp only [h.dx_demod]
  refine play_difZ hs.disjoint
    (F := fun y X => c.demod f (X + (c.shift (z.1, y) - c.shift z)) b (z.1, y)) ?_ ?_ _
  · filter_upwards [hs.move n b z.1 z.2] with y hy
    exact (h.play b (z.1, y)).translate hs.disjoint _ hy.1 hy.2
  · intro X
    have hw : HolAt c.shift z := ⟨w, hs.shift.hol _⟩
    refine (h.stage_hol hs hr _ b z.1 _).comp (f := fun y =>
      (X + (c.shift (z.1, y) - c.shift z), y)) ?_
    have hk := hw.comp (f := fun y => (z.1, y)) (x := z.2) ((HolAt.const z.1).pair HolAt.id)
    exact ((HolAt.const _).add (hk.sub (HolAt.const _))).pair HolAt.id

end Mood

/-- Chain-rule coefficient. -/
def speed (c : Film t σ β ρ ι) (i : Fin 4) (j : Key) : Ground β ρ :=
  fun _ z => difZ c.shift z (0, Pi.single i 1) j

namespace Mood

variable [ArcTheory] [HullTheory] [Finite ρ]

theorem dx_ground (h : c.Mood n P f) (hs : c.Charts r w)
    (hp : Stable P)
    (hr : ∀ g, P g → ∀ b, UniformZ r (g b))
    (hx : ∀ g, P g → ∀ i, P (Ground.dx i g))
    (hv : ∀ g, P g → ∀ i j, P (c.speed i j * g))
    (i : Fin 4) (X : Clock Key) : P (c.demod (Sheet.dx i f) X) := by
  let v (j : Key) : Ground β ρ := fun b z =>
    difZ (fun Y => c.demod f Y b z) X (Pi.single j 1)
  have hq := hp.add (hx _ (h.ground X) i) <|
    hp.sum (u := Finset.univ) (F := fun j => c.speed i j * v j) fun j _ =>
      hv _ (hp.hol_difZ (a := X) (fun Y _ => h.ground Y)
        (fun b z => (h.play b z).hol X) (Pi.single j 1)) i j
  refine (congrArg P (funext fun b => funext fun z => ?_)).mp hq
  symm
  rw [h.dx_demod]
  have hw : HolAt c.shift z := ⟨w, hs.shift.hol _⟩
  have hd : HasDifZ (fun x => X + (c.shift (z.1, x) - c.shift z))
      z.2 (Pi.single i 1) (difZ c.shift z (0, Pi.single i 1)) := by
    have hd := (((HasDifZ.const (x := z.2) (v := Pi.single i 1) z.1).pair HasDifZ.id).comp hw)
    simpa only [sub_zero, zero_add] using
      (HasDifZ.const X).add (hd.sub (.const (c.shift z)))
  refine (chain (F := fun Y y => c.demod f Y b (z.1, y)) hd (X := X) (by simp)
    (h.stage_hol hs hr X b z.1 z.2)).trans ?_
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => Algebra.smul_def ..)

theorem dx (h : c.Mood n P f) (hs : c.Charts r w)
    (hp : Stable P)
    (hr : ∀ g, P g → ∀ b, UniformZ r (g b))
    (hx : ∀ g, P g → ∀ i, P (Ground.dx i g))
    (hv : ∀ g, P g → ∀ i j, P (c.speed i j * g))
    (i : Fin 4) : c.Mood n P (Sheet.dx i f) := by
  refine ⟨?_, ?_, h.dx_ground hs hp hr hx hv i, h.dx_play hs hr i⟩
  · have ha (b) := h.uniform hs b (fun g hg => hr g hg b)
    let d : Site t.key ρ := (0, 0, Pi.single i 1)
    have e : Sheet.dx i f = fun b y => difZ (f b) y d := by
      funext b y
      have hg : HolAt (f b) y := ⟨w, (ha b).hol y⟩
      exact (((HasDifZ.const (x := y.2.2) (v := Pi.single i 1) y.1).pair
        ((HasDifZ.const y.2.1).pair HasDifZ.id)).comp hg).difZ
    rw [e]
    exact ((stable_uniform w).normalOn_difZ d (w := w) (fun _ hw => hw)).good ha
  · funext b y
    rw [modulate, h.dx_demod]
    change _ = difZ _ _ _
    refine congrArg (fun g : K4 → KC => difZ g _ _) (funext fun z => ?_)
    rw [h.pair, total]
    rw [add_assoc, add_sub_cancel]

end Mood

/-! ## Grading -/

variable {D : Set (MI σ)}

theorem charge_zero (hD : MI.Down D)
    (hadd : ∀ d e, d + e ∈ D → c.charge (d + e) = c.charge d + c.charge e) :
    c.charge 0 = 0 := by
  simpa using (hadd 0 0 (zero_add (0 : MI σ) |>.symm ▸ hD.zero)).symm

/-- The grammar before the packet is sound. -/
theorem hum_sound [HullTheory] [ArcTheory] [Finite ρ] {H : GroundGrammar σ β ρ}
    (hs : c.Charts r w)
    (hadd : ∀ d e, d + e ∈ D → c.charge (d + e) = c.charge d + c.charge e)
    (h : Alg D H)
    (hr : ∀ d ∈ D, ∀ g, H d g → ∀ b, UniformZ r (g b))
    (hx : ∀ d ∈ D, ∀ g, H d g → ∀ i, H d (Ground.dx i g))
    (hv : ∀ i j, H 0 (c.speed i j)) :
    Sound D c.seat.packet.pre (c.hum H) where
  down := h.down
  stable hd := mood_stable hs.disjoint hs.shift.lifts (h.stable hd)
  one := mood_inert (charge_zero h.down hadd) ((h.stable h.down.zero).good h.one) h.one
  mul hd hf hg := Mood.mul hs.disjoint (hadd _ _ hd) (fun _ _ => h.mul hd) hf hg
  cut := c.seat.packet.lower_pre
  free _ hf := hf.free
  dx hd hf := Mood.dx hf hs (h.stable hd) (hr _ hd) (hx _ hd)
    (fun _ hg i j => h.coeff_mul hd (hv i j) hg)

variable [HullTheory] [Finite ρ]

/-- The grammar after the packet is itself a ground theory. -/
theorem silent_ground {C : Type} [LinearOrder C] {N : ℕ}
    {p : C → Palette β ρ} {H : Ticket C N → GroundGrammar σ β ρ}
    (hadd : ∀ d e, d + e ∈ D → c.charge (d + e) = c.charge d + c.charge e)
    (h : GroundTheory D p H) :
    GroundTheory D p (fun a => c.silent (H a)) where
  alg a := {
    down := (h.alg a).down
    stable hd := ((h.alg a).stable hd).and_forall fun _ => stable_eq_zero
    one := ⟨(h.alg a).one, fun h0 => (h0 (charge_zero (h.alg a).down hadd)).elim⟩
    mul := by
      rintro d e f g hd ⟨hf, hf'⟩ ⟨hg, hg'⟩
      refine ⟨(h.alg a).mul hd hf hg, fun hde => ?_⟩
      by_cases hd' : c.charge d = 0
      · rw [hadd d e hd, hd', zero_add] at hde
        rw [hg' hde, mul_zero]
      rw [hf' hd', zero_mul] }
  dx hd hf i := ⟨h.dx hd hf.1 i, fun hn => by rw [hf.2 hn]; funext _ _; simp [Ground.dx]⟩
  mono hle hd hf := ⟨h.mono hle hd hf.1, hf.2⟩
  edge ht hm hd hf := ⟨h.edge ht hm hd hf.1, fun hn => by
    rw [hf.2 hn]
    funext _ _
    simp [Palette.act, Move.op, Chart.push, Move.onChart, Move.slope, ChirpPair.edge,
      integralZ_zero]⟩

end Film
end

section
open ZoomCalc DSL Hull

variable [Zoom]

/-! ## Mean and spectrum -/

theorem roll_reindex : Cart.Reindex (fun z : K × K4 => roll z.1 z.2) := by
  let e : (Σ _ : Key, Unit) ≃ Unit ⊕ (Σ _ : Fin 4, Unit) :=
    { toFun := fun p => Fin.cases (.inl ()) (fun i => .inr ⟨i, ()⟩) p.1
      invFun := Sum.elim (fun _ => ⟨0, ()⟩) (fun p => ⟨p.1.succ, ()⟩)
      left_inv := by
        rintro ⟨i, ⟨⟩⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · rfl
      right_inv := by
        rintro (⟨⟩ | ⟨i, ⟨⟩⟩)
        · rfl
        · rfl }
  refine ⟨e, fun x => ?_⟩
  rintro ⟨i, ⟨⟩⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem roll_pair (k : Clock Key) (r : K) (y : K4) :
    pairZ k (roll r y) = k 0 * r + pairZ (back k) y := by
  simp only [pairZ_pi, pairZ_k]
  rw [Fin.sum_univ_succ]
  simp only [roll_head, roll_succ]
  rfl

theorem roll_wave (k : Clock Key) (y : K4) :
    waveZ k (roll 0 y) = waveZ (back k) y := by
  rw [waveZ, roll_pair, mul_zero, zero_add]
  rfl

theorem roll_cartInt {r : K} {y : K4} :
    CartInt (roll r y) ↔ CartInt r ∧ CartInt y :=
  (roll_reindex.cartInt_iff (x := (r, y))).trans cartInt_prod

variable [IntegrationTheory]

theorem roll_integral {f : Clock Key → KC} (hf : Lifts f) :
    integralZ unitZ f = ∫ᶻ r, (∫ᶻ y, f (roll r y) ∂unitZ) ∂unitZ :=
  (unitZ_reindex roll_reindex (hf.restrict _)).symm.trans
    (unitZ_prod ((roll_reindex.lifts.post hf).restrict _))

variable {ι : Type}

/-- Nonzero full-clock Fourier coefficient requires matching carrier
at some mask phase. -/
theorem Song.paid {s : Scene} {b : Badge ι} {keys : Set ι} {q : ι → ℤ}
    {air x} {F : Clock Key → KC} (h : Song s b keys air q x F)
    (hp : PeriodicZ F) (hl : Lifts F)
    {k : Clock Key} (hk : CartInt k)
    (hn : fourierCoeffZ F k ≠ 0) :
    ∃ r, Paid s b keys q x r (back k) := by
  by_contra he
  let f (Y) := waveZ (-k) Y * F Y
  have f_l : Lifts f := ((LiftsOn.const _).pairZ LiftsOn.id).wave.mul hl
  have f_p : PeriodicZ f := fun Y u hu => by
    simp only [f]
    rw [periodicZ_waveZ hk.neg Y u hu, hp Y u hu]
  apply hn
  rw [fourierCoeffZ_apply]
  change integralZ unitZ f = 0
  rw [roll_integral f_l]
  have hi (r : K) : (∫ᶻ y, f (roll r y) ∂unitZ) = 0 := by
    rcases h.morph r with hz | ⟨j, hj, hF⟩
    · have hz' (y) : f (roll r y) = 0 := by dsimp [f]; rw [show F _ = 0 from congrFun hz y, mul_zero]
      simp only [hz', integralZ_zero]
    have hne : j ≠ back k := fun e => he ⟨r, e ▸ hj⟩
    obtain ⟨v, hv⟩ := exists_waveZ_neg_one (sub_ne_zero.mpr hne)
    let g (y) := f (roll r y)
    have hr (y z : K4) : roll r (y + z) = roll r y + roll 0 z :=
      (by rw [← roll_add, add_zero])
    have g_p : PeriodicZ g := by
      intro y z hz
      dsimp [g]
      rw [hr]
      exact f_p _ _ (roll_cartInt.mpr ⟨.zero, hz⟩)
    have g_l : Lifts g :=
      (((LiftsOn.const r).pair LiftsOn.id).post roll_reindex.lifts).post f_l
    have ge (y) : g (y + v) = -(g y) := by
      have h' (z) : F (roll r z) = waveZ j z * F (roll r 0) := hF z
      simp only [g, f]
      rw [h' (y + v), h' y, hr, waveZ_add_right, waveZ_add_right]
      rw [← neg_one_mul (_ * _), ← hv, sub_eq_add_neg, waveZ_add_left, roll_wave]
      change _ * waveZ (-back k) v * _ = _
      ring
    have e := unitZ_translate v g_p g_l
    simp only [ge, integralZ_neg] at e
    exact neg_eq_self.mp e
  simp only [hi, integralZ_zero]

theorem Song.mean_zero {s : Scene} {b : Badge ι} {keys : Set ι} {q : ι → ℤ}
    {air x} {F : Clock Key → KC} (h : Song s b keys air q x F)
    (hp : PeriodicZ F) (hl : Lifts F) (hq : q ≠ 0) :
    integralZ unitZ F = 0 := by
  by_contra hn
  have hv : fourierCoeffZ F 0 ≠ 0 := by
    simpa only [fourierCoeffZ_apply, neg_zero, waveZ_zero_left, one_smul] using hn
  obtain ⟨_, he⟩ := h.paid hp hl .zero hv
  exact hq (he.eq_zero_iff.mp rfl)

variable [Request] [Design] [Forecast]
variable {t : Tune} {σ β ρ : Type}

namespace Film

variable {c : Film t σ β ρ ι} {n : MI σ} {P : Ground β ρ → Prop}
  {f : Sheet β t.key ρ}

namespace Mood

omit [IntegrationTheory] in
theorem focus_eq (h : c.Mood n P f) (b : β) (θ : Clocks t.key)
    (X : Clock Key) (z : Stage ρ) :
    Clocks.focus c.note (f b) θ (X, z) = c.demod f (X + c.shift z) b z := by
  change f b (Function.update θ c.note X, z) = _
  rw [h.pair, Function.update_self]

omit [IntegrationTheory] in
theorem lifts_demod (h : c.Mood n P f) (hs : Lifts c.shift)
    (b : β) (z : Stage ρ) :
    Lifts (fun X => c.demod f X b z) :=
  (LiftsOn.id.pair (LiftsOn.const z)).post (h.lifts hs b)

omit [IntegrationTheory] in
theorem before_pre (h : c.Mood n P f) :
    Sheet.before c.seat.packet.pre f = f :=
  funext fun b => (h.free b).before_eq

theorem before_post (h : c.Mood n P f) (hs : Lifts c.shift)
    (b : β) (θ : Clocks t.key) (z : Stage ρ) :
    Sheet.before c.seat.packet.post f b (θ, z) =
      ∫ᶻ X, c.demod f X b z ∂unitZ := by
  rw [Sheet.before, c.seat.post_hum, Clocks.before_Iic, ← c.seat.pre_hum,
    (h.free b).before_eq, Clocks.mean, Clock.mean]
  have he := unitZ_translate (c.shift z) (h.play b z).per (h.lifts_demod hs b z)
  exact (integralZ_congr' (fun X _ => h.focus_eq b θ X z)).trans he

theorem silent_down {H} (hs : Lifts c.shift)
    (h : c.hum H n f) (hp : Stable (H n)) :
    (c.silent H).raise n (Sheet.before c.seat.packet.post f) := by
  refine ⟨bary unitZ (c.demod f), ⟨?_, ?_⟩, ?_⟩
  · exact hp.integral (fun b => (h.lifts hs b).restrict _) fun X _ => h.ground X
  · intro hq; funext b z
    exact (h.play b z).song.mean_zero (h.play b z).per (h.lifts_demod hs b z) hq
  · funext b y; exact (h.before_post hs b y.1 y.2).symm

/-- The spill from eliminating the tone packet is supported on air. -/
theorem spill (h : c.Mood n P f) (hs : Lifts c.shift)
    {b : β} {z : Stage ρ} (hz : z.2 ∉ c.air (b, z.1)) (θ : Clocks t.key) :
    Sheet.before c.seat.packet.post f b (θ, z) = f b (θ, z) := by
  let hsong := (h.play b z).song
  rw [h.before_post hs, h.pair]
  have he (X Y) : c.demod f X b z = c.demod f Y b z :=
    (hsong.mute hz X).trans (hsong.mute hz Y).symm
  exact (integralZ_congr' (fun X _ => he X _)).trans (by rw [integralZ_const, unitZ_mass, one_smul])

end Mood

variable [HullTheory] [Finite ρ] {D : Set (MI σ)} {H : GroundGrammar σ β ρ}

omit [IntegrationTheory] in
theorem silent_up (hd : c.badge.Disjoint) (hs : Lifts c.shift)
    (hp : Stable (H n)) (hf : (c.silent H).raise n f) : c.hum H n f := by
  obtain ⟨g, ⟨hg, hq⟩, rfl⟩ := hf
  by_cases h0 : c.charge n = 0
  · exact mood_inert h0 (hp.good hg) hg
  rw [hq h0]
  exact (mood_stable hd hs hp).zero

theorem link (hd : c.badge.Disjoint) (hs : Lifts c.shift)
    (hp : ∀ d ∈ D, Stable (H d)) :
    Link D c.seat.packet.pre c.seat.packet.post (c.hum H) (c.silent H).raise where
  sub := c.seat.packet.pre_post
  lift hn := silent_up hd hs (hp _ hn)
  lower hn hf := Mood.silent_down hs hf (hp _ hn)
  before := by
    intro u n f hu left right hn hf
    by_cases he : c.note ∈ u
    · have eq : u = c.seat.packet.post := by
        refine right.antisymm ?_
        rw [c.seat.post_hum]
        exact fun _ h => hu h he
      rw [eq]
      exact silent_up hd hs (hp _ hn) (Mood.silent_down hs hf (hp _ hn))
    · have eq : u = c.seat.packet.pre := by
        symm; refine left.antisymm ?_
        rw [c.seat.pre_hum]
        exact fun _ h => lt_of_not_ge fun ge => he (hu ge h)
      rw [eq, Mood.before_pre hf]
      exact hf

end Film
end

/-!
# Ray decomposition

We decompose sheets into stripes, individual rays. Precisely,
we show membership in the stable hull of sheets in the **same**
grammar which are each on a single ray. This allows reduction,
for multiplier and movement preservation, to single rays.

The decomposition is by Fourier inversion under a shift action.
The shifts are full shifts in the neutral case; in the charged
case they preserve the mask phase.
-/

section

open ZoomCalc DSL Hull Classical

variable [Zoom]

namespace Film

variable [Request] [Design] [Forecast] {t : Tune} {σ β ρ ι : Type}

section
variable (c : Film t σ β ρ ι) (n : MI σ)

def pan (Y : Label) : Label :=
  if c.charge n = 0 then Y else roll 0 (back Y)

def move (y : Site t.key ρ) (Y : Label) : Site t.key ρ :=
  (y.1 + Pi.single c.note (c.pan n Y), y.2)

def Stripe (j : Label) (f : Sheet β t.key ρ) : Prop :=
  ∀ Y b y, f b (c.move n y Y) = waveZ j Y * f b y

theorem pan_add (X Y : Label) : c.pan n (X + Y) = c.pan n X + c.pan n Y := by
  unfold pan
  split
  · rfl
  · rw [← roll_add, add_zero]; rfl

theorem move_zero (y : Site t.key ρ) : c.move n y 0 = y := by
  have h : c.pan n 0 = 0 := by unfold pan; split; rfl; exact roll_zero
  simp [move, h]

theorem move_move (y : Site t.key ρ) (X Y : Label) :
    c.move n (c.move n y Y) X = c.move n y (X + Y) := by
  simp only [move, pan_add, Pi.single_add]
  rw [add_right_comm, add_assoc]

theorem total_move (y : Site t.key ρ) (Y : Label) :
    c.total (c.move n y Y) = c.total y + c.pan n Y := by
  simp only [total, move, Pi.add_apply, Pi.single_eq_same]
  exact add_right_comm ..

theorem pan_cartInt {Y : Label} (h : CartInt Y) : CartInt (c.pan n Y) := by
  unfold pan
  split
  · exact h
  · rw [← roll_back Y, roll_cartInt] at h
    exact roll_cartInt.mpr ⟨.zero, h.2⟩

theorem wave_pan (X Y : Label) :
    waveZ X (c.pan n Y) = waveZ (c.pan n X) Y := by
  unfold pan
  split
  · rfl
  · simp only [waveZ]
    congr 1
    rw [roll_pair, mul_zero, zero_add, ← roll_back Y, roll_pair, roll_head, back_roll, back_roll,
      zero_mul, zero_add]

theorem lifts_pan : Lifts (c.pan n) := by
  unfold pan
  split
  · exact LiftsOn.id
  · refine LiftsOn.pi fun i => Fin.cases ?_ (fun j => ?_) i
    · exact LiftsOn.const 0
    simp only [roll_succ]
    exact LiftsOn.id.apply _

theorem lifts_move : Lifts (Function.uncurry (c.move n)) := by
  refine (LiftsOn.id.fst.fst.add ?_).pair LiftsOn.id.fst.snd
  refine LiftsOn.pi fun i => ?_
  by_cases hi : i = c.note
  · subst i; simp only [Pi.single_eq_same]
    exact LiftsOn.id.snd.post (c.lifts_pan n)
  simp only [Pi.single_eq_of_ne hi]
  exact LiftsOn.const _

theorem arc_pan {g : K → Label} (hg : Arc g) : Arc (fun t => c.pan n (g t)) := by
  unfold pan
  split
  · exact hg
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .const _
    simp only [roll_succ]; exact hg.apply _

theorem maps_pan {r : ℝ} (X : Label) :
    Set.MapsTo (c.pan n) (disc r X) (disc r (c.pan n X)) := by
  rintro Y ⟨v, hv, hp⟩
  refine ⟨v, hv, ?_⟩
  unfold pan
  split
  · exact hp
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    simp only [Pi.sub_apply, roll_succ]; exact hp _

theorem stable_stripe [HullTheory] [Finite ρ] {S : Sheet β t.key ρ → Prop} (hs : Stable S)
    (j : Label) :
    Stable (fun f => S f ∧ c.Stripe n j f) := by
  apply hs.forall_of_and; intro Y
  have h₁ : IsNormal (fun f : Sheet β t.key ρ => fun b y => f b (c.move n y Y)) :=
    normal_pull id fun _ => (LiftsOn.id.pair (LiftsOn.const Y)).post (c.lifts_move n)
  have h₂ : IsNormal (fun f : Sheet β t.key ρ => fun b y => waveZ j Y * f b y) :=
    normal_mul (g := fun _ _ => waveZ j Y) (fun _ => LiftsOn.const _)
  exact (hs.comap_eq (h₁.on hs) (h₂.on hs)).congr fun _ =>
    and_congr_right fun _ => by simp only [funext_iff]

end

variable {c : Film t σ β ρ ι} {n : MI σ} {P : Ground β ρ → Prop}
  {f : Sheet β t.key ρ} {j : Label}

namespace Mood

theorem value_move (h : c.Mood n P f) (b : β) (y : Site t.key ρ) (Y : Label) :
    f b (c.move n y Y) = c.demod f (c.total y + c.pan n Y) b y.2 := by
  rw [h.value, total_move]; rfl

theorem rotate (hd : c.badge.Disjoint) (h : c.Mood n P f) (Y : Label) :
    c.Mood n P (fun b y => f b (c.move n y Y)) := by
  have hg : Good (fun b y => f b (c.move n y Y)) :=
    fun b => ((LiftsOn.id.pair (LiftsOn.const Y)).post (c.lifts_move n)).post (h.good b)
  have eqn : (fun b y => f b (c.move n y Y)) =
      c.modulate (fun X => c.demod f (X + c.pan n Y)) :=
    funext fun _ => funext fun _ => h.value_move ..
  rw [eqn] at hg ⊢
  refine modulate_mem hg (fun X => h.ground _) fun b z => ?_
  refine (h.play b z).translate hd _ id fun r k => ?_
  by_cases hn : c.charge n = 0
  · rw [hn]
    intro hp
    rw [hp.eq_zero_iff.mpr rfl]; exact Paid.zero
  · simp only [pan, ite_eq_right hn, roll_head, add_zero]
    exact id

theorem periodic_move (h : c.Mood n P f) (b : β) (y : Site t.key ρ) :
    PeriodicZ (fun Y => f b (c.move n y Y)) := by
  intro Y U hU
  dsimp only
  rw [h.value_move, h.value_move, pan_add, ← add_assoc]
  exact (h.play b y.2).per _ _ (c.pan_cartInt n hU)

theorem hol_move (h : c.Mood n P f) (b : β) (y : Site t.key ρ) (X : Label) :
    Hol (fun Y => f b (c.move n y Y)) (disc (c.page.s 135000) X) := by
  simp only [h.value_move]
  intro g hg hm
  refine (h.play b y.2).hol (c.total y + c.pan n X) ((Arc.const _).add (c.arc_pan n hg)) ?_
  intro t ht
  simpa [disc] using c.maps_pan n X (hm ht)

end Mood

/-- Decompose into stripes **staying in the grammar**. -/
theorem stripe_hull [HullTheory] [SepTheory] [IntegrationTheory] [FourierTheory] [Finite ρ]
    (hd : c.badge.Disjoint) (hs : Lifts c.shift) (hp : Stable P) (h : c.Mood n P f) :
    Hull (fun g => c.Mood n P g ∧ ∃ j, c.Stripe n j g) f := by
  let F b y Y := f b (c.move n y Y)
  have hl b : Lifts (Function.uncurry (F b)) := (c.lifts_move n).post (h.good b)
  have hf b y : Lifts (F b y) := ((LiftsOn.const y).pair LiftsOn.id).post (hl b)
  have e : f = fun b y => ∫ᶻ j, fourierCoeffZ (F b y) j ∂gridZ := by
    funext b y
    have g := synthZ_fourierCoeffZ_of_hol (hf b y) (h.periodic_move b y) (h.hol_move b y)
    simpa [synthZ_apply, F, move_zero] using congrFun g.symm 0
  rw [e]
  refine stable.lattice (fun b => ?_) (fun b _ => ⟨-c.page.s 135000, fun y _ => ?_⟩) fun j hj => ?_
  · exact liftsOn_fourierCoeffZ (f := fun p => F b p.1)
      ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post (hl b)) LiftsOn.id.snd
  · exact (hol_iff_fourierCoeffZ (hf b y) (h.periodic_move b y)).mp (h.hol_move b y)
  · have mem : c.Mood n P (fun b y => fourierCoeffZ (F b y) j) := by
      have st := mood_stable (n := n) hd hs hp
      simp only [fourierCoeffZ_apply]
      refine st.integral (F := fun X b y => waveZ (-j) X • F b y X)
        (fun b => ?_) (fun X _ => st.smul _ (h.rotate hd X))
      exact ((LiftsOn.const _).pairZ LiftsOn.id.fst).wave.mul
        ((LiftsOn.id.snd.pair LiftsOn.id.fst).post (hl b))
    refine Hull.mem ⟨mem, j, fun Y b y => ?_⟩ mem.good
    simpa only [F, move_move, smul_eq_mul] using
      fourierCoeffZ_translate (hf b y) (h.periodic_move b y) Y hj

/-- Fourier coefficient at fixed stage after removing physical phase. -/
def coeff (c : Film t σ β ρ ι) (f : Sheet β t.key ρ) (b : β) (k : Label) (z : Stage ρ) : KC :=
  fourierCoeffZ (fun X => c.demod f X b z) k

namespace Stripe

theorem demod (hs : c.Stripe n j f) (h : c.Mood n P f) (b : β) (z : Stage ρ) (X Y : Label) :
    c.demod f (X + c.pan n Y) b z = waveZ j Y * c.demod f X b z := by
  have e := (h.value_move b (c.reset X z) Y).symm.trans (hs Y _ _)
  rw [total_reset] at e
  exact e

theorem ground_zero (hs : c.Stripe n 0 f) (h : c.Mood n P f) (b : β) (y : Site t.key ρ) :
    f b y = c.demod f 0 b y.2 := by
  by_cases hn : c.charge n = 0
  · rw [h.value]
    simpa only [pan, ite_eq_left hn, zero_add, waveZ_zero_left, one_mul]
      using hs.demod h b y.2 0 (c.total y)
  · have vanish (X) : c.demod f X b y.2 = 0 := by
      obtain ⟨r, z, rfl⟩ := roll_surj X
      have hm (u) : c.demod f (roll r u) b y.2 = c.demod f (roll r 0) b y.2 := by
        simpa only [pan, ite_eq_right hn, back_roll, waveZ_zero_left, one_mul, ← roll_add, add_zero,
          zero_add] using hs.demod h b y.2 (roll r 0) (roll 0 u)
      exact congrFun (((h.play b y.2).song.morph r).zero_of_const hm hn) z
    rw [h.value, vanish, vanish]

theorem inert_mul (hs : c.Stripe n j f) (g : Ground β ρ) :
    c.Stripe n j (g.inert * f) := by
  intro Y b y
  change g b y.2 * f b (c.move n y Y) = _ * (g b y.2 * f b y)
  rw [hs, mul_left_comm]

theorem dx [ArcTheory] [Finite ρ] (hs : c.Stripe n j f)
    (hf : ∀ b y, HolAt (f b) y) (i : Fin 4) :
    c.Stripe n j (Sheet.dx i f) := by
  rintro Y b ⟨θ, v, x⟩
  let g z := f b (θ, v, z)
  have hg : HolAt g x :=
    (hf b (θ, v, x)).comp (f := fun z => (θ, v, z))
      ((HolAt.const θ).pair ((HolAt.const v).pair HolAt.id))
  change difZ (fun z => f b (c.move n (θ, v, z) Y)) x _ = _
  simp only [hs Y]
  have e :=
    ((HasDifZ.const (waveZ j Y)).mul (hg.hasDifZ (Pi.single i 1))).difZ
  simpa [Sheet.dx, g] using e

end Stripe

variable {b : β} {k : Label} {z : Stage ρ} [FourierTheory]

namespace Mood

omit [FourierTheory] in
/-- Spectrum lies in the charge-prescribed carrier labels. -/
theorem paid [IntegrationTheory] (h : c.Mood n P f) (hl : Lifts c.shift)
    (hk : CartInt k) (hne : c.coeff f b k z ≠ 0) :
    ∃ r, Paid (c.scene z.1) c.badge c.keys (c.charge n) z.2 r (back k) :=
  (h.play b z).song.paid (h.play b z).per (h.lifts_demod hl b z) hk hne

theorem price (h : c.Mood n P f) (hl : Lifts c.shift)
    (hk : CartInt k) (hne : c.coeff f b k z ≠ 0) :
    Price (-c.page.s 135000) k :=
  (hol_iff_fourierCoeffZ (h.lifts_demod hl b z) (h.play b z).per).mp (h.play b z).hol k hk hne

theorem exists_mode (h : c.Mood n P f) (hl : Lifts c.shift)
    {y} (hne : f b y ≠ 0) :
    ∃ k, CartInt k ∧ c.coeff f b k y.2 ≠ 0 := by
  by_contra! hn
  apply hne
  rw [h.value]
  have he : (fun Y => c.demod f Y b y.2) = 0 := by
    apply fourierCoeffZ_inj (h.lifts_demod hl b _) (h.play b _).per
      (LiftsOn.const 0) (fun _ _ _ => rfl)
    intro k hk; rw [fourierCoeffZ_zero]; exact hn k hk
  exact congrFun he _

theorem mode (h : c.Mood n P f) (hl : Lifts c.shift)
    (B : Score.Cases β ρ) (θ : Clocks t.key) (hk : CartInt k) (x : K4) :
    Clock.mode (Clocks.focus c.note (f.slice B) θ) k x =
      (c.scene B.2).wave k x * c.coeff f B.1 k (B.2, x) := by
  change fourierCoeffZ (fun X => Clocks.focus c.note (f B.1) θ (X, B.2, x)) k = _
  simp only [h.focus_eq]
  exact fourierCoeffZ_translate (h.lifts_demod hl B.1 _) (h.play B.1 _).per _ hk

omit [FourierTheory] in
theorem periodic (h : c.Mood n P f)
    (B : Score.Cases β ρ) (θ : Clocks t.key) :
    Clock.Periodic (Clocks.focus c.note (f.slice B) θ) := by
  intro x X Y hY
  change Clocks.focus c.note (f B.1) θ (X + Y, B.2, x) =
    Clocks.focus c.note (f B.1) θ (X, B.2, x)
  rw [h.focus_eq, h.focus_eq, add_right_comm]
  exact (h.play B.1 (B.2, x)).per _ _ hY

end Mood

/-- All full labels of a stripe are on its ray. -/
theorem Stripe.eq_ray [IntegrationTheory] (hs : c.Stripe n j f)
    (h : c.Mood n P f) (hl : Lifts c.shift)
    (hk : CartInt k) (hne : c.coeff f b k z ≠ 0) : j = ray k := by
  have he (Y) : waveZ j Y = waveZ (c.pan n k) Y := by
    apply mul_right_cancel₀ hne
    rw [← wave_pan]
    let F X := c.demod f X b z
    change _ * fourierCoeffZ F k = _ * fourierCoeffZ F k
    rw [← smul_eq_mul, ← fourierCoeffZ_smul, ← smul_eq_mul (waveZ k _),
      ← fourierCoeffZ_translate (f := F) (h.lifts_demod hl b z) (h.play b z).per _ hk]
    congr 1
    funext X
    exact (hs.demod h b z X Y).symm
  obtain ⟨_, hp⟩ := h.paid hl hk hne
  suffices j = c.pan n k from by simpa only [ray, hp.eq_zero_iff, pan]
  by_contra hj
  obtain ⟨Y, hY⟩ := exists_waveZ_neg_one (sub_ne_zero.mpr hj)
  rw [sub_eq_add_neg, waveZ_add_left, waveZ_neg_left, he Y, mul_inv_cancel₀ (by simp)] at hY
  norm_num at hY

omit [FourierTheory] in
theorem Mood.coeff_ground [IntegrationTheory] (h : c.Mood n P f) (hl : Lifts c.shift)
    (hp : Stable P) (k : Label) : P (fun b => c.coeff f b k) := by
  change P (fun b z => c.coeff f b k z)
  simp only [coeff, fourierCoeffZ_apply]
  refine hp.integral (F := fun X b z => waveZ (-k) X • c.demod f X b z)
    (fun b => ?_) (fun X _ => hp.smul _ (h.ground X))
  exact ((LiftsOn.const _).pairZ LiftsOn.id.fst).wave.mul
    (LiftsOn.id.post (h.lifts hl b))

end Film
end

/-!
# Spectrum constraints, rays, frequency rates

By the charge selection rule and Fourier analysis, any label in use
is in range and on-face; moreover we know the *precise* timelike
aperture exponent from the degree.

We also prove elementary speed estimates (with `k` very close to
`p` in any allowed band).
-/

section

open ZoomCalc DSL Classical
open scoped Matrix

variable [Zoom]

/-! ## Collapsing to rays -/

section
variable (s : Scene) (j : Label) (x : K4)

@[simp] theorem back_ray : back (ray j) = back j := by
  unfold ray; split
  · rfl
  · exact back_roll ..

@[simp] theorem ray_ray : ray (ray j) = ray j := by
  unfold ray at *
  split
  · simp [*]
  · simp only [back_roll]; split <;> rfl

@[simp] theorem ray_zero : ray 0 = 0 := ite_eq_left rfl

@[simp] theorem ray_eq_zero : ray j = 0 ↔ j = 0 := by
  constructor
  · intro h
    have e : back j = 0 := by rw [← back_ray, h]; rfl
    rwa [ray, ite_eq_left e] at h
  · rintro rfl; exact ray_zero

theorem ray_cartInt {j : Label} (h : CartInt j) : CartInt (ray j) := by
  unfold ray; split
  · exact h
  rw [← roll_back j, roll_cartInt] at h
  exact roll_cartInt.mpr ⟨.zero, h.2⟩

namespace Scene

@[simp] theorem freq_ray : s.freq (ray j) = s.freq j := by
  unfold freq; rw [back_ray]; split
  · rename_i h; rw [ray, ite_eq_left h]
  · rfl

@[simp] theorem omega_ray : s.omega (ray j) = s.omega j := by simp [omega]

@[simp] theorem speed_ray : s.speed (ray j) = s.speed j := by simp [speed]

@[simp] theorem p_ray : s.p (ray j) = s.p j := by funext; simp [p]

@[simp] theorem sq_ray : s.sq (ray j) = s.sq j := by funext; simp [sq]

end Scene

variable [Request] [Design] [Forecast] (d : Page)

@[simp] theorem face_ray : OnFace d s (ray j) x ↔ OnFace d s j x := by
  constructor <;> rintro ⟨h, t, l⟩ <;> constructor <;>
    simp only [Scene.p_ray, Scene.sq_ray] at * <;> assumption

@[simp] theorem iq_ray : iq d s (ray j) = iq d s j := by funext; simp [iq]
@[simp] theorem v_ray : v d s (ray j) = v d s j := by funext; simp [v]
@[simp] theorem cut_ray : cut d s (ray j) = cut d s j := by funext; simp [cut]
@[simp] theorem virtual_ray : virtual d s (ray j) = virtual d s j := by funext; simp [virtual]

omit [Request] [Design] [Forecast] in
@[simp] theorem divisor_ray : divisor s (ray j) = divisor s j := by funext; simp [divisor]
@[simp] theorem response_ray : response d s (ray j) = response d s j := by funext; simp [response]

end

/-! ## Time covector and illuminated frequencies -/

theorem exact_time : ExactPrice 0 time := by
  constructor
  · intro i; simp only [time, Pi.single_apply]; split
    · exact Price.one
    · exact Price.zero
  intro h
  have h0 := h.apply 0
  rw [time, Pi.single_eq_same] at h0
  widthprice [h0]

namespace Scene

theorem lit_int {s : Scene} {ℓ : ℝ} {x k} (h : s.Lit ℓ x k) {n : ℤ} (hn : n ≠ 0) :
    s.Lit ℓ x (n • k) := by
  have ne : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
  have c : s.carrier x (n • k) = (n : K) • s.carrier x k := by
    rw [← Int.cast_smul_eq_zsmul K, carrier, carrier, Matrix.mulVec_smul, smul_comm]
  have q : s.quad x (s.carrier x (n • k)) = (n : K) ^ 2 * s.quad x (s.carrier x k) := by
    rw [c, quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, pow_two]
    rfl
  constructor
  · rw [c]; widthprice [ne, h.exact]
  · rw [q]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ne) h.timelike
  · rw [q]; widthprice [ne, h.price]

theorem quad_time (s : Scene) (x : K4) :
    s.quad x time = (s.nom x)⁻¹ 0 0 := by
  simp [quad, time]

end Scene

variable [Request] [Design] [Forecast] {d : Page} {s : Scene} {j : Label}

theorem face_time (x : K4) (hs : Healthy (s.nom x)) (h : back j = 0) :
    OnFace d s j x ∧ ExactPrice 0 (s.sq j x) := by
  have p : s.p j x = time := ite_eq_left h
  have e : s.sq j x = (s.nom x)⁻¹ 0 0 := by rw [Scene.sq, p, Scene.quad_time]
  exact ⟨⟨by rw [p]; exact exact_time, by rw [e]; exact hs.time_neg,
    by rw [e]; exact hs.time_low.mono (by widthprice [])⟩,
    by rw [e]; exact ⟨hs.inv_price 0 0, hs.time_low⟩⟩

theorem InRange.ray_mem (h : InRange d j) : InRange d (ray j) := by
  refine ⟨mt (ray_eq_zero j).mp h.ne, ?_, by rw [back_ray]; exact h.carrier⟩
  unfold ray; split
  · exact h.price
  intro i
  refine Fin.cases ?_ (fun a => ?_) i
  · exact Price.zero
  simp only [roll_succ]
  exact h.price _

namespace Film

variable {t : Tune} {σ β ρ ι : Type}

/-- Aperture exponent assigned to a degree (only matters for nonempty stripes). -/
def toll (c : Film t σ β ρ ι) (n : MI σ) : ℝ :=
  if h : ∃ i ∈ c.keys, c.charge n i ≠ 0 then c.badge.aperture h.choose else 0

variable {c : Film t σ β ρ ι} {n : MI σ} {D : Set (MI σ)}

theorem toll_cases :
    c.toll n = 0 ∨ ∃ i ∈ c.keys, c.toll n = c.badge.aperture i := by
  unfold toll; split
  · rename_i h
    exact .inr ⟨_, h.choose_spec.1, rfl⟩
  · exact .inl rfl

theorem toll_mark {i} (hi : i ∈ c.keys) {m} (hm : m ≠ (0 : ℤ)) (he : c.charge n = mark i m) :
    c.toll n = c.badge.aperture i := by
  have hex : ∃ i ∈ c.keys, c.charge n i ≠ 0 := ⟨i, hi, by rwa [he, mark_self]⟩
  rw [toll, dite_eq_left hex]
  congr 1
  by_contra h
  exact hex.choose_spec.2 ((congrFun he _).trans (Pi.single_eq_of_ne h _))

theorem Licensed.toll (h : c.Licensed D) (n : MI σ) :
    0 ≤ c.toll n ∧ c.toll n ≤ 2 * c.page.s 10000 := by
  rcases toll_cases (c := c) (n := n) with e|⟨i, _, e⟩
  · rw [e]; widthprice []
  · rw [e]; widthprice [h.badge.aperture i]

structure Clear (c : Film t σ β ρ ι) (n : MI σ) (j : Label) (z : Stage ρ) : Prop where
  range : InRange c.page j
  face : OnFace c.page (c.scene z.1) j z.2
  exact : ExactPrice (2 * c.toll n) ((c.scene z.1).sq j z.2)
  mask : back j = 0 ↔ c.charge n = 0

theorem Clear.to_ray {z} (h : c.Clear n j z) : c.Clear n (ray j) z :=
  ⟨h.range.ray_mem, (face_ray ..).mpr h.face, by rw [Scene.sq_ray]; exact h.exact,
    by rw [back_ray]; exact h.mask⟩

theorem clear (hc : c.Licensed D) {z : Stage ρ} {r} (hj : j ≠ 0)
    (hp : Price (-c.page.s 135000) j)
    (h : Paid (c.scene z.1) c.badge c.keys (c.charge n) z.2 r (back j)) :
    c.Clear n j z := by
  have iff := h.eq_zero_iff
  rcases h with ⟨h0, b⟩ | ⟨i, hi, m, ne, chg, k, hk, hl, e⟩
  · have ht : c.toll n = 0 := by simp [toll, h0]
    obtain ⟨fa, ex⟩ := face_time (d := c.page) z.2 (hc.suit.healthy z.1 z.2) b
    exact ⟨⟨hj, hp, by rw [b]; exact Price.zero⟩, fa, by rwa [ht, mul_zero], iff⟩
  · have b : back j ≠ 0 := mt iff.mp (by rw [chg]; exact mt mark_eq_zero.mp ne)
    have hl' := Scene.lit_int hl ne
    rw [← e, ← toll_mark hi ne chg] at hl'
    have ex : ExactPrice (2 * c.toll n) ((c.scene z.1).sq j z.2) := by
      rw [Scene.sq, Scene.p, ite_eq_right b]; exact hl'.price
    refine ⟨⟨hj, hp, ?_⟩, ?_, ex, iff⟩
    · rw [e, ← Int.cast_smul_eq_zsmul K]
      widthprice [hc.badge.price hk]
    · refine ⟨?_, ?_, ex.low.mono (by widthprice [hc.toll n])⟩
      · rw [Scene.p, ite_eq_right b]; exact hl'.exact
      · rw [Scene.sq, Scene.p, ite_eq_right b]; exact hl'.timelike

variable [IntegrationTheory] [FourierTheory] {P : Ground β ρ → Prop} {f : Sheet β t.key ρ}

theorem Mood.clear (h : c.Mood n P f) (hc : c.Licensed D) (hl : Lifts c.shift)
    (hj : j ≠ 0) (hj' : CartInt j) {b z} (hne : c.coeff f b j z ≠ 0) : c.Clear n j z := by
  obtain ⟨_, hp⟩ := h.paid hl hj' hne
  exact Film.clear hc hj (h.price hl hj' hne) hp

theorem Mood.clear_mode (h : c.Mood n P f) (hc : c.Licensed D) (hl : Lifts c.shift)
    (hj : j ≠ 0) (hj' : CartInt j) {B θ x}
    (hne : Clock.mode (Clocks.focus c.note (f.slice B) θ) j x ≠ 0) :
    c.Clear n j (B.2, x) := by
  rw [h.mode hl _ _ hj'] at hne
  exact h.clear hc hl hj hj' (right_ne_zero_of_mul hne)

theorem Stripe.clear (hs : c.Stripe n j f) (h : c.Mood n P f)
    (hc : c.Licensed D) (hl : Lifts c.shift) (hj : j ≠ 0)
    {b y} (hne : f b y ≠ 0) : CartInt j ∧ ray j = j ∧ c.Clear n j y.2 := by
  obtain ⟨k, hk, en⟩ := h.exists_mode hl hne
  have e := hs.eq_ray h hl hk en
  rw [e] at hj ⊢
  exact ⟨ray_cartInt hk, ray_ray _, (h.clear hc hl (by simpa using hj) hk en).to_ray⟩

end Film

/-! ## Speed at a label -/

omit [Request] [Design] [Forecast] in
theorem low_int {a : K} (ha : IntK a) (h : a ≠ 0) : Low 0 a := by
  have hp : 1 ≤ |a| := by
    rcases lt_or_gt_of_ne h with h|h
    · simpa [abs_of_neg h] using (IntK.zero.add_one_le ha.neg (neg_pos.mpr h))
    · simpa [abs_of_pos h] using (IntK.zero.add_one_le ha h)
  widthprice +sign [hp]

structure Fast (d : Page) (s : Scene) (j : Label) : Prop where
  freq : ExactPrice (-s.speed j) (s.freq j)
  ge : d.s 200000 ≤ s.speed j
  hard : back j ≠ 0 → d.s 400000 ≤ s.speed j
  le : s.speed j ≤ d.s 410000

theorem Fast.omega (h : Fast d s j) : ExactPrice (-s.speed j) (s.omega j) := by
  rw [Scene.omega]
  widthprice [h.freq]

theorem InRange.fast (h : InRange d j) (hj : CartInt j) (hs : s.scale.Good d.y d.j) :
    Fast d s j := by
  have ex : ∃ r, ExactPrice (-r) (s.freq j) ∧
      d.s 200000 ≤ r ∧ (back j ≠ 0 → d.s 400000 ≤ r) ∧ r ≤ d.s 410000 := by
    rw [Scene.freq]; split
    · rename_i e
      have ne : j 0 ≠ 0 := fun eqn => h.ne (by rw [← roll_back j, e, eqn, roll_zero])
      obtain ⟨q, hq⟩ := exists_exact ne
      have lo := low_int (cartInt_k.mp (cartInt_pi.mp hj 0)) ne
      refine ⟨-(-d.s 200000 + q), by rw [neg_neg]; exact hs.mask.mul hq, ?_⟩
      widthprice [hq, lo, e, h.price 0]
    · refine ⟨-(-d.s 400000 - d.s 100000), by rw [neg_neg]; exact hs.hard.div hs.delta, ?_⟩
      widthprice []
  obtain ⟨r, hr, g, e, l⟩ := ex
  have spe : s.speed j = r := by
    rw [Scene.speed]
    exact neg_eq_iff_eq_neg.mpr ((epsilon_spec (p := fun v => ExactPrice v (s.freq j))
      ⟨_, hr⟩).uniq hr)
  subst r
  exact ⟨hr, g, e, l⟩

theorem InRange.close (h : InRange d j) (hj : CartInt j) (hs : s.scale.Good d.y d.j) (x) :
    Price (d.s 300000) (s.k j x - s.p j x) := by
  rw [Scene.k, Scene.p]; split
  · rw [sub_self]; exact Price.zero
  · rename_i e
    rw [add_sub_cancel_left]
    have fast := h.fast hj hs
    widthprice [hs.mask, h.price 0, fast.freq, fast.hard e, exact_time]

end

/-!
# Regularity of the carrier map and clock shift

* Basic regularity of the scene, nominal metric and clock shift.
* Small movements preserve the face and the Lit condition.
* Charts assumptions of `Sound` are satisfied under license.
* Hard carrier stripping (at a particular slot), and stripping the
  leading phase of any stripe.
-/

open ZoomCalc DSL Classical
open scoped Matrix

variable [Zoom] [ArcTheory]

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {r : ℝ}

private theorem lifts_dif_real [HullTheory] {f : A → K} (h : UniformZ r f) (v : A) :
    Lifts (fun x => difZ f x v) := by
  let L := Algebra.linearMap K KC
  have h' : ∀ _ : Unit, UniformZ r (fun x => L (f x)) := fun _ =>
    ⟨h.lifts.linear L, fun x => (h.hol x).linear L⟩
  have g := ((Hull.stable_uniform r).normalOn_difZ v (w := r) (fun _ h => h)).good
    (f := fun (_ : Unit) x => L (f x)) h' ()
  have e : (fun x => difZ (fun x => L (f x)) x v) = (fun x => L (difZ f x v)) :=
    funext fun x => HolAt.difZ_linear ⟨_, h.hol x⟩ _ _
  have g' : Lifts (fun x => ((difZ f x v : K) : KC)) := (show Lifts _ from e ▸ g)
  simpa using g'.re

private theorem lifts_dif [HullTheory] {f : A → K4} (h : UniformZ r f) (v : A) :
    Lifts (fun x => difZ f x v) := by
  refine LiftsOn.pi fun i => ?_
  have e : (fun x => difZ (fun x => f x i) x v) = fun x => difZ f x v i :=
    funext fun x => HolAt.difZ_apply ⟨_, h.hol x⟩ _ _
  rw [← e]
  exact lifts_dif_real ⟨h.lifts.apply i, fun x => (h.hol x).apply i⟩ _

end

variable [Request] [Design] [Forecast] {ρ : Type} {d : Page}
  {m : (ρ → K) → Scene} {s : Scene}

section

variable [Finite ρ]

private theorem Suit.dif (h : Suit d m) (u x v) :
    difZ (m u).map x v = difZ (fun z : Stage ρ => (m z.1).map z.2) (u, x) (0, v) := by
  have hol : HolAt (fun z : Stage ρ => (m z.1).map z.2) (u, x) := ⟨_, h.map.hol _⟩
  exact (((HasDifZ.const (x := x) (v := v) u).pair HasDifZ.id).comp hol).difZ

theorem Suit.proper (h : Suit d m) (u) : Proper d (m u) where
  scale := h.scale u
  healthy := h.healthy u
  nom := {
    lifts := ((LiftsOn.const u).pair LiftsOn.id).post h.nom.lifts
    hol := fun x => (h.nom.hol (u, x)).comp ((Hol.const u).pair Hol.id) (by
      rw [disc_prod]; exact fun _ hy => ⟨mem_disc_self, hy⟩) }
  map := {
    lifts := ((LiftsOn.const u).pair LiftsOn.id).post h.map.lifts
    hol := fun x => (h.map.hol (u, x)).comp ((Hol.const u).pair Hol.id) (by
      rw [disc_prod]; exact fun _ hy => ⟨mem_disc_self, hy⟩) }
  fee x v hp := by rw [h.dif]; exact h.fee _ _ (Price.zero.pair hp)

omit [Finite ρ] in
theorem Proper.suit (h : Proper d s) : Suit d (fun _ : ρ → K => s) where
  fixed _ _ := rfl
  scale _ := h.scale
  healthy _ := h.healthy
  nom := ⟨LiftsOn.id.snd.post h.nom.lifts, fun _ =>
    (h.nom.hol _).comp Hol.id.snd (fun _ hy => hy.snd)⟩
  map := ⟨LiftsOn.id.snd.post h.map.lifts, fun _ =>
    (h.map.hol _).comp Hol.id.snd (fun _ hy => hy.snd)⟩
  fee z v hp := by
    have hol : HolAt s.map z.2 := ⟨_, h.map.hol _⟩
    rw [((HasDifZ.id (x := z) (v := v)).snd.comp hol).difZ]
    exact h.fee _ _ hp.snd

theorem Suit.jac [HullTheory] (h : Suit d m) :
    UniformZ (d.s 20) (fun z : Stage ρ => (m z.1).jac z.2) := by
  refine ⟨LiftsOn.pi fun a => LiftsOn.pi fun b => ?_, fun z g hg hm a b => ?_⟩
  · simp only [Scene.jac, Matrix.of_apply, h.dif]
    exact (lifts_dif h.map _).apply a
  · simp only [Scene.jac, Matrix.of_apply, h.dif]
    exact ((h.map.hol z).hol_difZ_const (.disc ..) _ hg hm).apply a

theorem Suit.map_high (h : Suit d m) {z z' : Stage ρ} {r : ℝ}
    (hr : d.s 20 ≤ r) (hp : High r (z' - z)) :
    High (-d.s 20 + r) ((m z'.1).map z'.2 - (m z.1).map z.2) :=
  (h.map.hol z).high_sub_of_difZ (fun y _ => h.fee y)
    (show z' ∈ _ from hp.mono hr) mem_disc_self hp

end

omit [ArcTheory] in
theorem Proper.jac_price (h : Proper d s) (x) : Price (-d.s 20) (s.jac x) := by
  intro a b
  simp only [Scene.jac, Matrix.of_apply]
  refine h.fee x _ (fun i => ?_) a
  rw [Pi.single_apply]; split
  · exact Price.one
  · exact Price.zero

/-! ## Nominal inverse -/

local notation "M" => Matrix (Fin 4) (Fin 4) K

section
omit [ArcTheory] [Request] [Design] [Forecast]

theorem det_price {g : M} (h : Price 0 g) : Price 0 g.det := by
  rw [Matrix.det_apply']
  refine Price.sum fun σ _ => ?_
  rw [show (0 : ℝ) = 0 + 0 from (zero_add _).symm]
  refine Price.mul (by widthprice []) ?_
  simpa only [Finset.sum_const_zero] using
    Price.prod (s := Finset.univ) (fun i _ => h (σ i) i)

end

theorem Suit.inv (h : Suit d m) :
    UniformZ (d.s 20) (fun a : Stage ρ => ((m a.1).nom a.2)⁻¹) :=
  h.nom.inv_matrix fun _ => ⟨det_price (h.healthy ..).price, (h.healthy ..).det_low⟩

section
variable [Finite ρ] [HullTheory]

/-! ## Model covector and square -/

namespace Suit

variable {j : Label}

theorem p (h : Suit d m) (j : Label) :
    UniformZ (d.s 20) (fun z : Stage ρ => (m z.1).p j z.2) := by
  unfold Scene.p
  split
  · exact ⟨LiftsOn.const _, fun _ => Hol.const _⟩
  let L : M →ₗ[K] K4 := {
    toFun := fun A => (m 0).scale.delta • (Aᵀ *ᵥ back j)
    map_add' := fun A B => by simp [Matrix.transpose_add, Matrix.add_mulVec, smul_add]
    map_smul' := fun c A => by
      rw [Matrix.transpose_smul, Matrix.smul_mulVec]
      exact smul_comm .. }
  have e : (fun z : Stage ρ => (m z.1).carrier z.2 (back j)) =
      fun z => L ((m z.1).jac z.2) := by
    funext z; rw [Scene.carrier, h.fixed z.1 0]; rfl
  rw [e]
  exact ⟨h.jac.lifts.linear _, fun z => (h.jac.hol z).linear _⟩

omit [HullTheory] in
theorem p_price (h : Suit d m) (hj : Price (-d.s 120000) (back j)) (u x) :
    Price (-d.s 121000) ((m u).p j x) := by
  rw [Scene.p]; split
  · widthprice [exact_time]
  · rw [Scene.carrier]
    widthprice [hj, (h.proper u).jac_price x, (h.scale u).delta]

theorem p_move (h : Suit d m) (hj : Price (-d.s 120000) (back j))
    {z z' : Stage ρ} {r} (hl : d.s 20 ≤ r) (hp : High r (z' - z)) :
    High (r - d.s 122000) ((m z'.1).p j z'.2 - (m z.1).p j z.2) :=
  (((h.p j).hol z).high_sub_disc (fun _ _ => h.p_price hj _ _)
    (show z' ∈ _ from hp.mono hl) mem_disc_self hp).mono (by widthprice [])

theorem sq_hol (h : Suit d m) (j : Label) (z) :
    Hol (fun a : Stage ρ => (m a.1).sq j a.2) (disc (d.s 20) z) := by
  intro g hg hm
  have hp := (h.p j).hol z hg hm
  have hu := h.inv.hol z hg hm
  simp only [Scene.sq, Scene.quad, dotProduct, Matrix.mulVec]
  exact Arc.sum fun i _ => (hp.apply _).mul
    (Arc.sum fun l _ => ((hu.apply _).apply _).mul (hp.apply _))

omit [HullTheory] in
theorem sq_price (h : Suit d m) (hj : Price (-d.s 120000) (back j)) (u x) :
    Price (-d.s 122000) ((m u).sq j x) := by
  rw [Scene.sq, Scene.quad]
  widthprice [h.p_price hj u x, (h.healthy u x).inv_price]

theorem sq_move (h : Suit d m) (hj : Price (-d.s 120000) (back j))
    {z z' : Stage ρ} {r} (hl : d.s 20 ≤ r) (hp : High r (z' - z)) :
    High (r - d.s 123000) ((m z'.1).sq j z'.2 - (m z.1).sq j z.2) :=
  ((h.sq_hol j z).high_sub_disc (fun _ _ => h.sq_price hj _ _)
    (show z' ∈ _ from hp.mono hl) mem_disc_self hp).mono (by widthprice [])

theorem face (h : Suit d m) (hj : Price (-d.s 120000) (back j))
    {z z' : Stage ρ} (hp : High (d.s 125000) (z' - z))
    (hf : OnFace d (m z.1) j z.2) : OnFace d (m z'.1) j z'.2 := by
  have p := h.p_move hj (by widthprice []) hp
  have q := h.sq_move hj (by widthprice []) hp
  constructor
  · widthprice [p, hf.exact]
  · widthprice +sign [q, hf.timelike, hf.low]
  · widthprice [q, hf.low]

theorem lit (h : Suit d m) {k : K4} (hk : Price (-d.s 120000) k)
    {ℓ} (hℓ : ℓ ≤ 2 * d.s 10000)
    {z z' : Stage ρ} (hp : High (d.s 125000) (z' - z))
    (hl : (m z.1).Lit ℓ z.2 k) : (m z'.1).Lit ℓ z'.2 k := by
  have hj : Price (-d.s 120000) (back (roll 0 k)) := by rwa [back_roll]
  have p := h.p_move hj (by widthprice []) hp
  have q := h.sq_move hj (by widthprice []) hp
  simp only [Scene.sq, Scene.p, back_roll, ite_eq_right hl.ne_zero] at p q
  constructor
  · widthprice [p, hl.exact]
  · widthprice +sign [q, hℓ, hl.price, hl.timelike]
  · widthprice [q, hℓ, hl.price]

end Suit
end

namespace Suit

/-! ## Clock shift -/

omit [ArcTheory] in
theorem shift (h : Suit d m) :
    UniformZ (d.s 20) (fun z : Stage ρ => (m z.1).shift z.2) := by
  unfold Scene.shift
  simp_rw [fun u => h.fixed u 0]
  refine ⟨LiftsOn.pi fun i => Fin.cases ?_ (fun j => ?_) i,
    fun z g hg hm i => Fin.cases ?_ (fun j => ?_) i⟩
  · simp only [roll_head]
    exact (LiftsOn.const _).mul (LiftsOn.id.snd.apply 0)
  · simp only [roll_succ]
    exact ((LiftsOn.const _).smul h.map.lifts).apply j
  · simp only [roll_head]
    exact (Arc.const _).mul (hg.snd.apply 0)
  · simp only [roll_succ]
    exact ((Arc.const _).smul (h.map.hol z hg hm)).apply j

omit [ArcTheory] in
theorem mask_move (h : Suit d m) {z z' : Stage ρ} (hp : High (d.s 300000) (z' - z)) :
    High (d.s 135000) ((m z'.1).shift z'.2 0 - (m z.1).shift z.2 0) := by
  simp only [Scene.shift, roll_head]
  rw [h.fixed z'.1 z.1, ← mul_sub]
  have hx : High (d.s 300000) (z'.2 0 - z.2 0) := hp.snd.apply 0
  widthprice [hx, (h.scale z.1).mask]

theorem shift_move [Finite ρ] (h : Suit d m) {z z' : Stage ρ}
    (hp : High (d.s 800000) (z' - z)) :
    High (d.s 135000) ((m z'.1).shift z'.2 - (m z.1).shift z.2) := by
  refine high_pi_iff.mpr (fun i => Fin.cases ?_ (fun j => ?_) i)
  · exact h.mask_move (hp.mono (by widthprice []))
  · simp only [Pi.sub_apply, Scene.shift, roll_succ]
    rw [h.fixed z'.1 z.1, ← Pi.sub_apply, ← smul_sub]
    apply High.apply
    widthprice [h.map_high (by widthprice []) hp, (h.scale z.1).hard]

variable [Finite ρ] [HullTheory]

theorem paid {ι : Type} {b : Badge ι} (h : Suit d m) (hb : b.Good d.y d.j)
    {z z' : Stage ρ} (hp : High (d.s 125000) (z' - z))
    {r r' : K} (hm : High (d.s 135000) (r' - r)) {q j keys}
    (a : Paid (m z.1) b keys q z.2 r j) :
    Paid (m z'.1) b keys q z'.2 r' j := by
  rcases a with ⟨rfl, rfl⟩ | ⟨i, hi, n, _, rfl, k, hk, hl, rfl⟩
  · exact .zero
  refine .slot hi n ?_ (h.lit (hb.price hk) (hb.aperture i).2 hp hl)
  exact (add_sub_cancel r r') ▸ hb.wide hk hm

end Suit

theorem Proper.motion [HullTheory] {ι : Type} {b : Badge ι}
    (h : Proper d s) (hb : b.Good d.y d.j)
    {x y} (hy : High (d.s 800000) (y - x)) :
    High (d.s 135000) (s.shift y - s.shift x) ∧
      (∀ {keys air tone F} {U : Clock Key}, (x ∉ air → y ∉ air) →
        High (d.s 135000) (U 0) → Song s b keys air tone y F →
        Song s b keys air tone x (fun X => F (X + U))) := by
  have hm : High (d.s 800000) (((0, y) : Stage Unit) - (0, x)) :=
    (show High _ (0 - 0 : Unit → K) by rw [sub_self]; exact High.zero).pair hy
  refine ⟨(h.suit (ρ := Unit)).shift_move (z := (0, x)) (z' := (0, y)) hm, ?_⟩
  intro keys air tone F U ha hu hf
  constructor
  · intro r
    rw [morph_iff hb.disjoint]
    intro a w hw
    have eqn (a) : roll r a + U = roll (r + U 0) (a + back U) := by rw [roll_add, roll_back]
    rw [eqn a, eqn 0, zero_add]
    exact (hf.morph _).shift _ _ (fun j hj => hw _ ((h.suit (ρ := Unit)).paid hb
      (z := (0, y)) (z' := (0, x)) (hm.sub_symm.mono (by widthprice [])) (by simpa using hu.neg) hj)) _
  · exact fun hz _ => (hf.mute (ha hz) _).trans (hf.mute (ha hz) _).symm

namespace Film.Licensed

variable {σ β ι : Type} {t : Tune} {c : Film t σ β ρ ι} {D : Set (MI σ)}

omit [ArcTheory] in
theorem lifts (h : c.Licensed D) : Lifts c.shift :=
  h.suit.shift.lifts

variable [Finite ρ] [HullTheory]

open Filter

theorem charts (h : c.Licensed D) : c.Charts (c.page.s 160000) (c.page.s 800000) where
  disjoint := h.badge.disjoint
  le := by widthprice []
  clock_le := by widthprice []
  shift := ⟨h.lifts, fun z => (h.suit.shift.hol z).mono
    (fun _ hy => (mem_disc.mp hy).mono (by widthprice []))⟩
  maps _ _ hp := h.suit.shift_move hp
  move n b v x := by
    apply Eventually.and
    · by_cases hx : x ∈ c.air (b, v)
      · exact Eventually.of_forall (fun _ _ => hx)
      · have hh : (c.air (b, v))ᶜ ∈ nhdsZ x := h.air (b, v) x hx
        exact eventually_of_mem hh (fun _ hy h => (hy h).elim)
    · filter_upwards [disc_mem_nhdsZ (c.page.s 300000)] with y hy
      have hp : High (c.page.s 300000) ((v, x) - (v, y)) :=
        (show High (c.page.s 300000) (v - v) by rw [sub_self]; exact High.zero).pair
          ((mem_disc.mp hy).sub_symm)
      intro r j
      refine h.suit.paid h.badge (hp.mono (by widthprice [])) ?_
      rw [sub_add_cancel_left, Pi.sub_apply, neg_sub]
      exact h.suit.mask_move hp

end Film.Licensed

/-! ## Stripping -/

namespace Film

variable {σ β ι : Type} {t : Tune} {c : Film t σ β ρ ι} {D : Set (MI σ)}
  {n : MI σ} {P : Ground β ρ → Prop} {f : Sheet β t.key ρ}

def track (c : Film t σ β ρ ι) (θ : Clocks t.key) (z : Stage ρ) : Label :=
  θ c.note + roll (c.shift z 0) 0

theorem Mood.tracks (h : c.Mood n P f) (hc : c.Licensed D)
    (θ) (b) (z : Stage ρ)
    (hp : ∀ g, P g → Hol (g b) (disc (c.page.s 300000) z)) :
    Hol (fun w => c.demod f (c.track θ w) b w) (disc (c.page.s 300000) z) := by
  have ha : Hol c.shift (disc (c.page.s 300000) z) :=
    (hc.suit.shift.hol z).mono (fun _ hw => (mem_disc.mp hw).mono (by widthprice []))
  refine (h.hol b hp (c.track θ z)).comp (f := fun w => (c.track θ w, w))
    ((Hol.add (Hol.const (θ c.note)) ?_).pair Hol.id) ?_
  · intro g hg hm i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [roll_head]
      exact (ha.apply 0) hg hm
    · simp only [roll_succ]; exact Arc.const _
  · intro w hw
    refine ⟨?_, hw⟩
    simp only [track, mem_disc, add_sub_add_left_eq_sub, ← roll_sub, sub_self]
    refine high_pi_iff.mpr fun i => Fin.cases ?_ (fun j => ?_) i
    · exact hc.suit.mask_move hw
    simp only [roll_succ]; exact High.zero

theorem Licensed.strip (hc : c.Licensed D) (h : c.Mood n P f) {i k}
    {θ : Clocks t.key} {z : Stage ρ}
    (ht : (c.total (θ, z)) 0 ∈ c.badge.slot i k)
    (b) (hp : ∀ g, P g → Hol (g b) (disc (c.page.s 300000) z)) :
    Hol (fun w => waveZ (-((c.charge n i) • k)) (back (c.shift w)) * f b (θ, w))
      (disc (c.page.s 300000) z) := by
  apply (h.tracks hc θ b z hp).congr
  intro w hw
  dsimp only
  rw [h.value]
  let X := c.total (θ, w)
  have ht' : X 0 ∈ c.badge.slot i k := by
    rw [← add_sub_cancel (c.total (θ, z) 0) (X 0)]
    refine hc.badge.wide ht ?_
    simp only [X, total, Pi.add_apply, add_sub_add_left_eq_sub]
    exact hc.suit.mask_move hw
  have he : roll (X 0) (-back (c.shift w) + back X) = c.track θ w := by
    change roll ((θ c.note) 0 + c.shift w 0)
      (-_ + (back (θ c.note) + back (c.shift w))) = _
    rw [add_left_comm, neg_add_cancel, roll_add, roll_back]
    rfl
  rw [← he]
  have eqn := ((h.play b w).song.morph (X 0)).shift (-back (c.shift w))
    (waveZ (-((c.charge n i) • k)) (back (c.shift w)))
    (fun _ hj => by rw [hj.on_slot hc.badge.disjoint ht', waveZ_neg_right, waveZ_neg_left])
    (back X)
  simpa only [roll_back] using eqn

theorem Stripe.weak {j} (hs : c.Stripe n j f)
    (h : c.Mood n P f) (hc : c.Licensed D) (θ : Clocks t.key) (b) (z : Stage ρ)
    (hp : ∀ g, P g → Hol (g b) (disc (c.page.s 300000) z))
    (hn : c.charge n ≠ 0) :
    Hol (fun w => waveZ (-j) (c.shift w) * f b (θ, w))
      (disc (c.page.s 300000) z) := by
  apply (h.tracks hc θ b z hp).congr
  intro w _
  dsimp only
  let X := c.shift w
  have e : θ c.note + X + c.pan n (-X) = c.track θ w := by
    rw [pan, ite_eq_right hn, add_assoc]
    unfold track
    rw [← roll_back X]
    simp only [show ∀ Y, back (-Y) = -back Y from fun _ => rfl, back_roll]
    congr 1
    exact (roll_add _ _ _ _).symm.trans (by rw [add_neg_cancel, add_zero])
  rw [← e, hs.demod h, h.pair, waveZ_neg_right, waveZ_neg_left]

omit [ArcTheory] in
theorem Stripe.soft {j} (hs : c.Stripe n j f)
    (h : c.Mood n P f) (θ : Clocks t.key) (b)
    {S : Set (Stage ρ)} (hp : ∀ g, P g → Hol (g b) S)
    (hn : c.charge n = 0) :
    Hol (fun w => waveZ (-j) (c.shift w) * f b (θ, w)) S := by
  apply (hp _ (h.ground (θ c.note))).congr
  intro w _
  dsimp only
  rw [h.pair]
  simpa only [pan, ite_eq_left hn, add_neg_cancel_right, waveZ_neg_right, waveZ_neg_left] using
    hs.demod h b w (θ c.note + c.shift w) (-c.shift w)

end Film

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning
