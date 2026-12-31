module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfPlay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Coord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Variations of played decks

For the radiation construction (BeamAPI) we need

* a linearization `poke` with respect to metric and scalar amplitude,
  continuously dependent,
* symbol estimates for it, and
* Taylor remainder estimates for going all the way to a played deck
  with these variations included.

This file builds these tools.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path

set_option autoImplicit false

open Roll
open scoped Accelerate
set_option synthInstance.maxSize 512 -- products of normed spaces

attribute [local instance] Run.curr
open Function Gauge
variable [Run]

variable {R : ℋ ℝ} {d : ℋ Deck}
variable {r : ℋ ℝ} {x : ℋ Aux} {p : ℋ Phase}

/-! ### Slight metric and amplitude variations

Vary g and a only. 'poke' is a total linear map agreeing, on smooth
variations, with the corresponding derivative of reel. We also give
regularity and symbol controls for the varied reel and corrector transport error.
-/

/-- Variation of metric and scalar amplitude. -/
abbrev Turn := Met × (Phase → ℝ)

def bend (d : Deck) (v : Turn) : Deck := { d with g := d.g + v.1, a := d.a + v.2 }

section
omit [Run]

lemma bend_zero (d : Deck) : bend d 0 = d := by simp [bend]

def pokeRaw [Trial] (d : Deck) (R ε : ℝ) (v : Turn) : Spool := fun p =>
  deriv (fun t : ℝ => (bend d (t • v)).reel R ε p) 0

def Allows (n : ℕ) (v : Turn) : Prop :=
  (∀ x, x ≠ 0 → CAt n v.1 x) ∧ (∀ p, CAt n v.2 p)

def IsLinearAt (n : ℕ) (f : Turn → Spool) : Prop :=
  ∀ v w, Allows n v → Allows n w → ∀ x y : ℝ,
    f (x • v + y • w) = x • f v + y • f w

/-- Linearization of the spool.

Arbitrary linear extension from variation directions with enough regularity.
"Enough" is defined here as the lowest regularity index on which the derivative
is linear (if any). This way we don't need an explicit finite regularity bound.
-/
def poke [Trial] (d : Deck) (R ε : ℝ) : Turn →ₗ[ℝ] Spool :=
  let f := pokeRaw d R ε
  Hamel.extend f (Allows (sInf {n | IsLinearAt n f}))

lemma Allows.lower {n k : ℕ} (h : k ≤ n) {v} (hv : Allows n v) : Allows k v :=
  ⟨fun x hx => (hv.1 x hx).lower (by exact_mod_cast h),
    fun p => (hv.2 p).lower (by exact_mod_cast h)⟩

lemma poke_agrees [Trial] (d : Deck) (R ε : ℝ) (n : ℕ)
    (hl : IsLinearAt n (pokeRaw d R ε)) (v : Turn) (hv : Allows n v) :
    poke d R ε v = pokeRaw d R ε v := by
  let s := {n | IsLinearAt n (pokeRaw d R ε)}
  have hl' : IsLinearAt (sInf s) (pokeRaw d R ε) := Nat.sInf_mem (s := s) ⟨n, hl⟩
  apply Hamel.extend_eq
  · exact ⟨fun _ _ => contDiffAt_const, fun _ => contDiffAt_const⟩
  · exact fun h k => ⟨fun x hx => (h.1 x hx).add (k.1 x hx), fun x => (h.2 x).add (k.2 x)⟩
  · exact fun c _ h => ⟨fun _ hx => (h.1 _ hx).const_smul c, fun _ => (h.2 _).const_smul c⟩
  · intro v w h k
    simpa using hl' v w h k 1 1
  · intro c v h
    simpa using hl' v v h h c 0
  · exact hv.lower (Nat.sInf_le (s := s) hl)

end

def SmoothTurn (v : ℋ Turn) : Prop := ∀ n, Ev (Allows n v)

variable {ε : ℋ ℝ}

def sweep (d : Deck) (v w : Turn) (x : Aux) := bend d (x.1 • v + x.2 • w)

section
variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A]
  {a : ℋ A}

structure JTurn (V : ℋ (A → Turn)) : Prop where
  g : JMet (fun a => (V a).1)
  amp : Pack (fun a => (V a).2)

omit [Run] in
lemma JTurn.smooth {V : ℋ (A → Turn)} (Vj : JTurn V) : SmoothTurn (V a) := by
  intro n
  evt [Vj.g n, Vj.amp n] with h k
  exact ⟨fun x hx => (h a x hx).contDiffAt, fun p => (k a p trivial).contDiffAt⟩

omit [Run] in
lemma joint_bend {A E H : Type} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ∞} {a : A} {x : E}
    {f v w : A → E → H} (hf : Joint n f a x) (hv : Joint n v a x) (hw : Joint n w a x) :
    Joint n (fun a y => f a y.2 + (y.1.1 • v a y.2 + y.1.2 • w a y.2)) a ((0 : Aux), x) := by
  have hi : Joint n (fun _ y => y) a ((0 : Aux), x) := joint_const_param contDiffAt_id
  exact (hf.comp (f := fun _ => Prod.snd) (x := _) hi.snd).add
    ((hi.fst.fst.smul (hv.comp hi.snd)).add (hi.fst.snd.smul (hw.comp hi.snd)))

lemma JDeck.sweep_joint {D : ℋ (A → Deck)} {V W : ℋ (A → Turn)}
    (h : JDeck D) (ha : Play R (D a)) (Vj : JTurn V) (Wj : JTurn W)
    (he : N.g.Dom ε 1) (n : ℕ) (p : ℋ Phase) :
    Ev (Joint n (fun a y => (sweep (D a) (V a) (W a) y.1).reel R ε y.2) a (0, p)) := by
  have H (hp : Active p) : Ready (still a p) (fun a => sweep (D a) (V a) (W a)) := by
    have hr := h.ready ha hp
    refine ⟨hp, ?_, hr.bg, ⟨?_, False.elim⟩, hr.mass, hr.spin⟩
    · refine centered_still hp.large ?_ fun n => ?_
      · simpa only [sweep, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, bend_zero] using ha.g
      evt [hp.large, h.g n, Vj.g n, Wj.g n] with hl hg hv hw
      exact joint_bend (hg _ _ hl.ne) (hv _ _ hl.ne) (hw _ _ hl.ne)
    · intro n
      evt [h.amp n, Vj.amp n, Wj.amp n] with hg hv hw
      exact joint_bend (hg _ _ trivial) (hv _ _ trivial) (hw _ _ trivial)
  exact (ha.radius.reel_ac (s := still a p) H he).joint n

end

omit [Run] in
lemma SmoothTurn.j {v : ℋ Turn} (hv : SmoothTurn v) : JTurn (A := Unit) (fun _ => v) :=
  ⟨fun n => (hv n).mono fun h _ x hx => joint_const_param (h.1 x hx),
    fun n => (hv n).mono fun h _ x _ => joint_const_param (h.2 x)⟩

lemma Cloud.j {g : ℋ Met} (hg : Cloud g) : JMet (A := Unit) (fun _ => g) := by
  intro n
  refine Ev.forall_iff.mpr fun _ => Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  exact ((hg.metric x hx).uc n le_top).mono fun h => joint_const_param h

lemma pack_damped {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Phase → E)} (hf : Damped f 1 1) : Pack (A := Unit) (fun _ => f) := by
  intro n
  refine Ev.forall_iff.mpr fun _ => Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun _ => ?_
  exact ((hf p).uc n le_top).mono fun h => joint_const_param h

lemma Play.jDeck (h : Play R d) : JDeck (A := Unit) (fun _ => d) :=
  ⟨h.bg.j, h.g.j, pack_damped h.amp, pack_damped h.mass, pack_damped h.spin⟩

/-- Given smooth directions `v` and `w`, `pokeRaw` is linear on their span.
Indeed, we already know smooth dependence on the variation parameter
on this plane (`sweep_joint`). -/
lemma Play.poke_linear (h : Play R d) (he : N.g.Dom ε 1)
    {v w : ℋ Turn} (hv : SmoothTurn v) (hw : SmoothTurn w) :
    Ev (∀ x y : ℝ,
      pokeRaw d R ε (x • v + y • w) =
        x • pokeRaw d R ε v + y • pokeRaw d R ε w) := by
  suffices Ev (∀ p, ∀ x y : ℝ,
      pokeRaw d R ε (x • v + y • w) p =
        x • pokeRaw d R ε v p + y • pokeRaw d R ε w p) from
    this.mono fun he x y => funext fun p => he p x y
  refine Ev.forall_iff.mpr fun p => ?_
  evt [h.jDeck.sweep_joint (a := ()) h hv.j hw.j he 1 p] with ht
  let f (x : Aux) := (sweep d v w x).reel R ε p
  have hf : DifferentiableAt ℝ f 0 :=
    ((ht.contDiffAt.differentiableAt (by simp)).comp
      (f := fun x => (x, p)) 0 (differentiableAt_id.prodMk (differentiableAt_const _)))
  have hxy (x y : ℝ) : pokeRaw d R ε (x • v + y • w) p = fderiv ℝ f 0 (x, y) := by
    rw [← hf.lineDeriv_eq_fderiv]
    simp only [pokeRaw, lineDeriv, zero_add, f, sweep, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, smul_add, smul_smul]
  have h1 := hxy 1 0
  have h2 := hxy 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at h1 h2
  intro x y
  rw [hxy, h1, h2, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- `poke` is the correct derivative on smooth variations. -/
lemma Play.poke_eq (h : Play R d) (he : N.g.Dom ε 1)
    {v : ℋ Turn} (hv : SmoothTurn v) :
    Ev (poke d R ε v = pokeRaw d R ε v) := by
  -- At an infinite regularity level, pokeRaw must be linear on *all*
  -- allowed directions (by transfer, using regularity to all finite
  -- orders). Apply this with a level where v itself is still allowed.
  obtain ⟨n, hn⟩ := Sat.compact_ev_nat (X := ℕ) (fun k => fun n => k ≤ n ∧ Allows n v)
    fun k => ⟨k, fun _ hik => (hv k).mono fun h => ⟨hik, h⟩⟩
  have ht (w : ℋ Turn) (hw : Ev (Allows n w)) : SmoothTurn w := by
    intro k
    evt [hw, hn k] with hw hle
    exact hw.lower hle.1
  have hl : Ev (IsLinearAt n (pokeRaw d R ε)) :=
    Ev.forall_iff.mpr fun v => Ev.forall_iff.mpr fun w =>
      Ev.imp_iff.mpr fun hv => Ev.imp_iff.mpr fun hw =>
        h.poke_linear he (ht _ hv) (ht _ hw)
  evt [hn 0, hl] with hn hl
  exact poke_agrees _ _ _ _ hl v hn.2

/-- Joint regularity of the spool linearization (no need for symbol
bounds on the direction of variation). -/
lemma JDeck.poke {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]
    {D : ℋ (A → Deck)} {V : ℋ (A → Turn)}
    (h : JDeck D) (hd : ∀ a : ℋ A, Play R (D a))
    (hv : JTurn V) (he : N.g.Dom ε 1) :
    Pack (fun a => poke (D a) R ε (V a)) := by
  have heq : Ev (∀ a, Path.poke (D a) R ε (V a) = pokeRaw (D a) R ε (V a)) :=
    Ev.forall_dep.mpr fun a => (hd a).poke_eq he hv.smooth
  intro n
  refine Ev.forall_dep.mpr fun a => Ev.forall_iff.mpr fun p => ?_
  evt [heq, h.sweep_joint (hd a) hv hv he (n+1) p] with heq hj
  intro _
  rw [funext heq]
  have hi : Joint (n+1 : ℕ) (fun _ y => y) a (p, (0 : ℝ)) :=
    joint_const_param contDiffAt_id
  have hk : Joint (n+1 : ℕ)
      (fun a y => (bend (D a) (y.2 • V a)).reel R ε y.1) a (p, (0 : ℝ)) := by
    simpa only [sweep, zero_smul, add_zero] using! hj.comp (x := (p, (0:ℝ)))
      (f := fun _ y => ((y.2, 0), y.1)) ((hi.snd.prodMk joint_const).prodMk hi.fst)
  exact (joint_pd_side (f := fun a p t => (bend (D a) (t • V a)).reel R ε p)
    (x := (p, (0:ℝ))) hk ()).comp (f := fun _ p => (p, 0)) (x := p)
      (joint_const_param (contDiffAt_id.prodMk contDiffAt_const))

/-! ### Symbolic variations -/

/-- Direction controlled at size `r`. -/
structure Gust (r : ℋ ℝ) (v : ℋ Turn) : Prop where
  ne : Ev (r ≠ 0)
  metric (x : ℋ (X 4)) : Ev (x ≠ 0) → N.g.Sym ⊤ v.1 x (fun _ => (len x)⁻¹) r
  amp : Damped v.2 1 r

lemma Gust.smooth {v : ℋ Turn} (h : Gust r v) : SmoothTurn v := by
  intro n
  apply Ev.and_iff.mpr
  constructor
  · exact Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => (h.metric x hx).uc n le_top
  · exact Ev.forall_iff.mpr fun p => (h.amp p).uc n le_top

section
open scoped Dominance
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma vary {ι : Type} [Axes E ι] [Fintype ι] {c : ℋ (ι → ℝ)}
    {y : ℋ E} {φ : ℋ ℝ} {f v : ℋ (E → G)} (hn : Ev (r ≠ 0))
    (hx : N.g.Dom x.1 r⁻¹)
    (hf : N.g.Sym ⊤ f y c φ)
    (hv : N.g.Sym ⊤ v y c (φ*r)) :
    N.g.Sym ⊤ (fun z => f z.2 + z.1.1 • v z.2) (x, y)
      (Sum.elim (fun _ => r) c) φ := by
  have hu : N.g.Sym ⊤ Prod.fst x (fun _ => r) r⁻¹ := by
    apply Drift.sym _ hx
    change N.g.Drift _ (fun y => Axes.coord (.inl ()) y) x _ _
    exact Drift.coord_self (Sum.inl ()) (by dominance only [hn])
  have h2 := fits_second (x := (x, y)) (c := Sum.elim (fun _ => r) c)
  have h1 := fits_first (x := (x, y)) (c := Sum.elim (fun _ => r) c)
  exact (hf.comp (x := (x, y)) (f := Prod.snd) h2).add
    (((hu.comp (x := (x, y)) (f := Prod.fst) h1).smul
      (hv.comp (x := (x, y)) (f := Prod.snd) h2)).mono (by dominance only [hn]))

end

def planeTurn (d : Deck) (v : Turn) (x : Aux) := bend d (x.1 • v)

lemma Play.vary (h : Play R d) {v : ℋ Turn} (hv : Gust r v)
    (hx : N.g.Dom x.1 r⁻¹)
    (hg : Cloud (planeTurn d v x).g)
    (hp : Active p) :
    Ready (windy r x p) (fun _ => planeTurn d v) := by
  have hn := hp.large.mono fun h => h.ne
  refine ⟨hp, centered_wind hp.large (hg.bank _ hn) ?_, h.bg.centered hp.large, ?_,
    ac_damped h.mass _, ac_damped h.spin _⟩
  · exact Path.vary hv.ne hx (h.g.metric _ hn) (by simpa using! hv.metric _ hn)
  · apply Ac.ofWind
    exact Path.vary hv.ne hx (by simpa using! h.amp p) (hv.amp p)

def lineCost (r : ℝ) : Unit ⊕ IP → ℝ :=
  Sum.elim (fun _ => r) (fun _ => 1)

/-- On a line of variation: a symbol that gains `r` per line derivative. -/
abbrev Breeze {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r t : ℋ ℝ) (p : ℋ Phase) (f : ℋ (ℝ → Phase → E)) :=
  N.g.Sym ⊤ (uncurry f) (t, p) (lineCost r) 1

lemma Ac.line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Aux → Phase → E)} {t : ℋ ℝ} {b : Bool}
    (hf : Ac (windy r (t, 0) p) b (fun _ => f)) :
    Breeze r t p (fun t => f (t, 0)) := by
  have hh := (hf.weaken (show false ≤ b by cases b <;> decide)).sym trivial
  have hfit := (((fits_first (x := (t, p)) (c := lineCost r)).prodMk
      (.const (d := fun _ : Unit => r) (0 : ℋ ℝ))).prodMk fits_second)
  have eq : (fun [Cur] => Sum.elim
      (Sum.elim (fun i => lineCost r (.inl i)) (fun _ : Unit => r))
      (fun i => lineCost r (.inr i))) =
      (fun [Cur] => costs (windy r (t, 0) p).rate) := by
    funext _ i
    rcases i with (_|_)|_ <;> rfl
  rw [eq] at hfit
  exact hh.comp (x := (t, p)) (f := fun y => ((y.1, 0), y.2)) hfit

/-- Symbols along a line segment through the deck (assuming metric
control). With variation size bound `r`, each derivative in the variation
parameter also gains `r`. -/
lemma Play.line (h : Play R d) {v : ℋ Turn} {t : ℋ ℝ} (hv : Gust r v)
    (ht : N.g.Dom t r⁻¹) (hg : Cloud (bend d (t • v)).g)
    (he : N.g.Dom ε 1) (p : ℋ Phase) :
    Breeze r t p (fun t => (bend d (t • v)).reel R ε) ∧
    (Active p → Breeze r t p (fun t => (bend d (t • v)).bad2)) := by
  have k := h.vary (x := (t, 0)) (p := p) hv ht hg
  exact ⟨(h.radius.reel_ac (s := windy r (t, 0) p) k he).line,
    fun hp => (k hp).bad_ac.line⟩

lemma Play.poke_support (h : Play R d) {v : ℋ Turn} (he : N.g.Dom ε 1)
    (hv : SmoothTurn v) :
    Ev (tsupport (poke d R ε v) ⊆ tsupport (Deck.curtain R)) := by
  evt [h.poke_eq he hv] with h
  rw [h]
  apply closure_mono
  intro p hp hc
  apply hp
  simp [pokeRaw, Deck.reel, hc]

/-! ### Estimates for path remainders -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (ℝ → Phase → E)}

def OnLine (r : ℋ ℝ) (f : ℋ (ℝ → Phase → E)) (p : ℋ Phase) : Prop :=
  ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc 0 1) → Breeze r t p f

private lemma Breeze.coeff {t : ℋ ℝ} (hf : Breeze r t p f) (n : ℕ) :
    Air p (r^n) (fun x => pathCoeff n (fun y => f y x) t) := by
  let w := List.ofFn fun _ : Fin n => ()
  have hd := (hf.pds (w.map Sum.inl) le_top).comp (k := ⊤) (m := ⊤)
    (x := p) (f := fun x => (t, x)) ((Fits.const _).prodMk Fits.id)
  have hz : (fun [Cur] =>
      1 * ((w.map Sum.inl).map (lineCost r)).prod) =
      (fun [Cur] => r^n) := by
    funext _
    simp [w, lineCost, List.ofFn_const]
  rw [hz] at hd
  apply hd.congr
  evt [hf.uc w.length le_top] with h
  have hs : Continuous (fun x : Phase => (t, x)) := continuous_const.prodMk continuous_id'
  filter_upwards [hs.continuousAt.eventually h.ev_nat] with x hx using pds_left w hx

private lemma OnLine.rem (hf : OnLine r f p) (n : ℕ) :
    Air p (r^n) (fun x => pathRem n (fun t => f t x)) := by
  refine sym_path (g := id) (H := fun y => f y.2 y.1)
    (UCAt.of_ev (Ev.all contDiffAt_id)) (fun t ht k _ => ?_) (fun t ht => ?_)
  · exact ((hf t ht).uc k le_top).mono fun h =>
      h.chain (x := (p, t)) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst)
  · exact (hf t ht).coeff n

lemma OnLine.first (hf : OnLine r f p) : Air p r (f 1 - f 0) := by
  simpa [pathRem, pathCoeff] using! hf.rem 1

lemma OnLine.second (hf : OnLine r f p) :
    Air p (r^2) (f 1 - (f 0 + (fun x => deriv (fun t => f t x) 0))) := by
  simpa [pathRem, pathCoeff, Finset.sum_range_succ] using! hf.rem 2

end

lemma Play.poke_sym (h : Play R d) {v : ℋ Turn} (he : N.g.Dom ε 1) (hv : Gust r v)
    (p : ℋ Phase) :
    Air p r (poke d R ε v) := by
  have hl := (h.line (t := 0) hv Dom.zero (by simpa [bend_zero] using h.g) he p).1
  have hd : Air p r (pokeRaw d R ε v) := by simpa only [pow_one] using! hl.coeff 1
  exact hd.repl ((h.poke_eq he hv.smooth).mono fun h => h.symm)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path
