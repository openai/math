module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicMessage

/-!
# Row operation in Logic

Single cubic job row with link. Three inputs (`Trio`),
in slot order; pared action `act` (bare positive
fundamental through actual wire with gain). The three
sharp estimates (`screen` with chirp; `base` with no
concentration gain; `thin` with filter gain) reduce
purity to scalar calculations.

* Shift lemma `twist` and hence `travels`.
* Coupling (local homogeneity, time causality) reduces to
  testing local vanishing on differences in one slot (`probe`).
  Footprint on nonvanishing by `contact`, `spot`.
* Ticket for comparison with actual execution (`test`).

We write the bare cubic on fundamental inputs. In particular
this is a mixed (one-per-leaf) calculation, not the full
nonlinear row action.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open Scale
open Ep (K RefTime)
open Relay (topCap Light)
open scoped Relay

variable [Epoch]

namespace Job
open scoped EvRW Price
open Relay (dt)

def scene (j : Job) (a : Addr) : Collision 3 :=
  j.shape.collision j.label a

/-- Physical input label at ideal incidence. -/
def atLeaf (j : Job) (a : Addr) (i : Fin 3) (p : X 4) : X 3 :=
  ((j.scene a).leaf i).proj.mv p

/-- Physical output-ray label, pre-link. -/
def atRay (j : Job) (a : Addr) (p : X 4) : X 3 :=
  (j.scene a).out.proj.mv p

abbrev Trio := Fin 3 → Profile

/-- Input trilinear factor. -/
def cubic (z : Fin 3 → ℂ) := z 0 * z 1 * star (z 2)

omit [Epoch] in
theorem cubic_bd {u : ℋ (Fin 3 → ℂ)} (hu : ∀ i : Fin 3, K.Bd 0 (u i)) :
    K.Bd 0 (cubic u) :=
  (((hu 0).mul (hu 1)).mul (Relay.Tracks.bd_conj (hu 2))).mono (by simp)

def bundle (j : Job) (a : Addr) (u : Fin 3 → Scalar) (p : X 4) : ℂ :=
  cubic (fun i => u i (j.atLeaf a i p))

section
variable [Cur] (j : Job) (a : Addr)

def sample (x : Trio) (i : Fin 3) : Scalar :=
  (j.src a i).pos (x i)

/-- Positive-helicity leading operation, integral version. -/
def ray (x : Trio) : Scalar :=
  j.gate.scalar a (fun _ => j.gate.hue a) (j.gate.readPos (j.pack a x))

/-- Positive-helicity screen version (χ/2 compensation). -/
def spot (x : Trio) : Scalar :=
  j.gate.spot a dt (fun _ => j.gate.hue a) (j.gate.readPos (j.pack a x))

def density (u : Fin 3 → Scalar) (p : X 4) : ℂ :=
  hue (j.scene a) j.tx * Complex.exp (Complex.I * j.gate.mismatch a p) * j.bundle a u p

theorem factors (x : Trio) (p : X 4) :
    j.gate.factors a (j.gate.readPos (j.pack a x)) p = j.bundle a (j.sample a x) p := by
  change (∏ i : Fin 3, Far.signAct i ((j.src a i).pos
    (j.pack a x (j.leaf a i)) (j.atLeaf a i p))) = _
  simp only [pack_leaf, Fin.prod_univ_three]
  rfl

theorem ray_eq (x : Trio) (y : X 3) :
    j.ray a x y =
      ∫ t, j.density a (j.sample a x) ((j.scene a).out.rayAt (j.tx.back y) t) := by
  simp only [ray, Gate.scalar, Gate.integrand, density, factors]
  rfl

theorem spot_eq (x : Trio) (y : X 3) :
    j.spot a x y = (j.scene a).out.screenCoeff dt *
      j.density a (j.sample a x) (((j.scene a).out.screen dt).mv (j.tx.back y)) := by
  simp only [spot, Gate.spot, Gate.integrand, density, factors]
  rfl

end

variable {A : Audience} {E : Mode} {w : ℝ} {j : ℋ Job} {a b : ℋ Addr}
  {x y z : ℋ Trio} {f : ℋ LF}

/-! ## Sharp estimates -/

def Ready (E : Mode) (w : ℝ) (j : ℋ Job) (a : ℋ Addr) (x : ℋ Trio) :=
  ∀ i : Fin 3, Ball E w (j.src a i) (x i)

/-- Slots 0 and 1 have extra polarization purity. -/
def Bright (E : Mode) (j : ℋ Job) (a : ℋ Addr) (x : ℋ Trio) :=
  K.Pays (bonus + E.sh) ((j.src a 0).neg (x 0)) ∧
    K.Pays (bonus + E.sh) ((j.src a 1).neg (x 1))

derive_ev Ready, Bright

namespace Ready

theorem mono (h : Ready E w j a x) {w' : ℝ} (h' : w ≤ w') :
    Ready E w' j a x := fun i => (h i).mono h' le_rfl

theorem leaf (h : Ready E w j a x) (hb : Ev (b ∈ (j.raw a).inputs)) :
    Ball E w (j.gate.consumes b) (j.pack a x b) := by
  obtain ⟨i, e⟩ := leaf_cases hb
  evrw [e]
  simp only [pack_leaf]
  exact h i

theorem ok (h : Ready E w j a x) : Ep.LeafOK j.gate a w (j.pack a x) :=
  fun _ hb => ⟨_, (h.leaf hb).rapid⟩

theorem top (h : Ready E w j a x) (hw : w ≤ topCap) :
    Ep.LeafOK j.gate a topCap (j.pack a x) :=
  (h.mono hw).ok

theorem cost (h : Ready E w j a x) :
    RowCost (j.raw a) 0
      (fun b p => Fit (j.gate.consumes b) E.sh w p (j.pack a x b)) :=
  .zero fun _ hb => h.leaf hb

theorem color [Ladder] [Shop] (h : Ready E w j a x) (hb : Bright E j a x) :
    ColorInput (j.raw a) 0 w (bonus + E.sh) (j.gate.reads (j.pack a x)) := by
  refine .zero fun b hm => ⟨?_, ?_⟩
  · refine Relay.rapid_amp fun i => ?_
    cases i
    · exact (h.leaf hm).rapid_pos
    · exact (h.leaf hm).rapid_neg.mono le_rfl (le_add_of_nonneg_right E.shift.1)
  obtain ⟨i, e⟩ := leaf_cases hm
  evrw [e]
  simp only [Gate.reads, pack_leaf, tone, mul_one, zero_add]
  intro hi
  fin_cases i
  · exact hb.1
  · exact hb.2
  · have hl : (0 : ℤ) < -1 := Ev.const_iff.mp hi
    omega

end Ready

variable [Ladder] [Shop]

namespace Key
variable (H : Key A j a)
include H

omit [Shop] in
theorem phase_eq : Ev (j.gate.mismatch a = (j.phase a).eval) := by
  evt [H.mismatch, H.mem] with h m
  exact h _ m

omit [Ladder] [Shop] in
theorem gain_exp {g : ℝ} (h : Ev (j.targetGain = g)) :
    Ev (j.gate.gainExp a = g) := by
  evt [H.warm, H.mem, h] with w hm h
  exact (w.gain _ hm).1.trans h

omit [Ladder] in
theorem bare_twist (k : ℋ ℤ) : Ep.BareLaws false j.gate a Ep.a
    j.tx.A.mv j.tx.back (fun f => j.gate.bare f k a) :=
  Ep.BareTwist.bare H.board H.mem k (.link (link H.out))

theorem rapid (hw : E.v ≤ w) (ht : w ≤ topCap) (hf : GoodLF E f)
    (gl : GlideRow w j.gate a dt)
    (k : ℋ ℤ) (hx : Ready E w j a x) :
    ∃ c : ℝ, K.Rapid w c (j.act a f k x) := by
  have rough := H.law.bare.rough hf.coarse k
    (RowCost.four (p := -runBudget) (by price) (fun _ hb => (hx.leaf hb).top ht))
  have t := (H.bare_twist k).cap
    (y := w + Ep.a)
    ⟨le_add_of_nonneg_left (E.vlo.trans hw), le_sub_iff_add_le.mp ht⟩
    (τ := dt)
  rw [add_sub_cancel_right] at t
  exact ⟨_, (t gl (hf.light.weaken hw).bare hx.ok rough).smul H.gain⟩

end Key

/-- The split and purity bounds obtained from row comparison;
`φ` is the priced scalar color (from positive slot reads only). -/
structure Status (E : Mode) (w : ℝ) (j : ℋ Job) (a : ℋ Addr)
    (x : ℋ Trio) (v : ℋ Profile) (φ : ℋ Scalar) : Prop where
  ball : Ball E w (j.dst a) v
  color : Bright E j a x → Split (j.dst a) E.sh bonus (v - (j.dst a).liftPos φ)

derive_ev Status

omit [Ladder] [Shop] in
theorem Status.pure {v : ℋ Profile} {φ : ℋ Scalar}
    (h : Status E w j a x v φ) (hb : Bright E j a x)
    (F : ℋ (Mat 3)) :
    Pure E w ⟨j.dst a, F⟩ v (fun y => φ (F.mv y)) :=
  .of_split h.ball (h.color hb) F

namespace Key
variable (H : Key A j a)
include H

/-- Apply the price gain to both row comparisons (true-versus-central,
TT-versus-scalar). Combine an a priori cap with the sharp split size to
renew. -/
private theorem status {g err : ℝ} {k : ℋ ℤ}
    {weighted central : ℋ (X 3 → Amp)} {φ : ℋ Scalar} {v : ℋ Profile}
    (hw : E.v ≤ w) (ht : w ≤ topCap) (hf : GoodLF E f)
    (gl : GlideRow w j.gate a dt)
    (hx : Ready E w j a x)
    (ev : Ev (j.act a f k x = K.val ^ g • v))
    (rc : RowComparison (j.dst a) E.sh g err v weighted central)
    (sc : Bright E j a x → ScalarComparison g (bonus+E.sh) central φ) :
    Status E w j a x (j.act a f k x) (K.val ^ g • φ) := by
  obtain ⟨_, hr⟩ := H.rapid hw ht hf gl k hx
  evrw [ev] at hr
  evrw [ev]
  have hg := (K.pow_mag g).bd
  have s := rc.split.smul hg
  rw [sub_self] at s
  refine ⟨.of_split s E.shift.1 hr, fun hb => ?_⟩
  have h : Split (j.dst a) E.sh (g + bonus) (v - (j.dst a).liftPos φ) := by
    refine Relay.split_triangle
      (rc.central.mono_cost (add_le_add_right (by price) _)) ?_
    simp only [Socket.liftPos, ← map_sub]
    have t := (sc hb).2
    rw [← add_assoc] at t
    refine .mount (Pays.mono ?_ (le_add_of_nonneg_right E.shift.1)) ?_
    · exact fun y => (t y).coord .pos
    · exact fun y => (t y).coord .neg
  simpa only [add_sub_cancel_left, smul_sub, Socket.liftPos_smul] using h.smul hg

theorem screen (hf : GoodLF E f)
    (hg : Ev (j.targetGain = Ep.χ/2))
    (hs : SingleScreen E.d j.gate a dt)
    (k : ℋ ℤ) (hx : Ready E E.d j a x) :
    Status E E.d j a x (j.act a f k x) (j.spot a x) := by
  have rc := H.law.screen (E.sharp E.relax) E.screen (hs.mono E.screen) hf.light.bare k hx.cost
  have t := H.status (φ := j.spot a x) E.lag E.dtop hf hs.glideRow hx
    (by evt [H.gain_exp hg] with hg; rw [act, Gate.gain, hg, Real.rpow_zero, one_smul])
    rc (fun hb => H.law.color_onScreen H.toValid.screen (hx.color hb))
  simpa only [Real.rpow_zero, one_smul] using t

theorem base (hf : GoodLF E f)
    (hg : Ev (j.targetGain = 0)) (gl : GlideRow E.d j.gate a dt)
    (k : ℋ ℤ) (hx : Ready E E.d j a x) :
    Status E E.d j a x (j.act a f k x) (j.ray a x) := by
  have rc := H.law.sharp (E.sharp E.relax) hf.light.bare k hx.cost
  have t := H.status (φ := j.ray a x) E.lag E.dtop hf gl hx
    (by evt [H.gain_exp hg] with hg; rw [act, Gate.gain, hg])
    rc (fun hb => H.law.color_central (hx.color hb))
  simpa only [Real.rpow_zero, one_smul] using t

theorem thin (hf : GoodLF E f)
    (hg : Ev (j.targetGain = E.d))
    (gl : GlideRow E.w j.gate a dt)
    (k : ℋ ℤ) (hx : Ready E E.w j a x)
    (ht : RowThin j.gate a E.d (j.pack a x)) :
    Status E E.w j a x (j.act a f k x) (K.val ^ E.d • j.ray a x) := by
  have rc := H.law.sharp_thin (E.sharp le_rfl) (E.le.trans (by price)) hf.light.bare k hx.cost ht
  rw [zero_add] at rc
  refine H.status (E.lag.trans E.relax) E.top hf gl hx
    (by evt [H.gain_exp hg] with hg; rw [act, Gate.gain, hg]) rc ?_
  intro hb
  obtain ⟨b, hm, l, hl, h⟩ := ht
  have sc := (H.law.color_thin (m := E.d) (hx.color hb)
    ⟨b, hm, l, hl, fun y hy => Socket.read_negl _ (h y hy)⟩).2
  rw [zero_add] at sc
  exact sc

end Key

/-! ## Event shifts

An exact phase slope for our chosen shift, as a function of
output label. -/

def Slope (j : ℋ Job) (a : ℋ Addr) (d : ℋ (X 4)) (ω : ℋ (X 3 → ℝ)) :=
  Ev (∀ p : X 4, ∀ t : ℝ,
    (j.phase a).eval (p + t • d) - (j.phase a).eval p = t * ω (j.atRay a p))

def frequencies (j : Job) (a : Addr) (ω : X 3 → ℝ) (b : Addr) : X 3 → ℝ :=
  if b = j.shape.out a then ω else 0

omit [Epoch] [Ladder] [Shop] in
@[simp] theorem frequencies_leaf (j : Job) (a : Addr) (ω : X 3 → ℝ) (i : Fin 3) :
    j.frequencies a ω (j.leaf a i) = 0 :=
  ite_eq_right j.shape.leaf_ne_out

namespace Key
variable (H : Key A j a)
include H

variable {d : ℋ (X 4)} {ω : ℋ (X 3 → ℝ)}

omit [Shop] in
private theorem incident (h : K.StableFreq ω) (hs : Slope j a d ω) :
    ShiftRow j.gate a d (j.frequencies a ω) where
  twist p _ t _ := by
    apply Fine.zero.congr
    evt [H.phase_eq, hs] with e hs
    change 0 = (j.gate.mismatch a _ - j.gate.mismatch a _) +
      t * ((∑ i : Fin 3, Far.sign i • j.frequencies a ω (j.leaf a i) (j.atLeaf a i p)) -
        j.frequencies a ω (j.shape.out a) (j.atRay a p))
    rw [e, hs]
    simp only [frequencies_leaf, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
    simp [frequencies]
  stable {b} _ := by
    by_cases he : Ev (b = j.shape.out a)
    · exact h.congr (by evt [he]; simp [he, frequencies])
    · exact StableFreq.zero.congr ((Ev.not_iff.mpr he).mono fun he => (ite_eq_right he).symm)

variable {c : ℋ (ℝ → Trio)}

theorem twist (hw : w ≤ topCap) (hd : K.Fine E.v d)
    (h : K.StableFreq ω) (hs : Slope j a d ω)
    {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → GoodLF E (f t)) (hp : Ep.lfView.Plot .arc f)
    (k : ℋ ℤ)
    (hc : ∀ t : ℋ ℝ, K.Bd 0 t → Ready E w j a (c t))
    (hi : ∀ i : Fin 3, Travels .arc (j.atLeaf a i d) (fun t => c t i)) :
    K.Twists (j.tx.A.mv (j.atRay a d)) (fun y => ω (j.tx.back y))
      (fun t => j.act a (f t) k (c t)) := by
  have hd' : K.Fine (E.v + Ep.a - Ep.a) d := by rwa [add_sub_cancel_right]
  have t := (H.bare_twist k).twist
    (u := fun t => j.pack a (c t))
    ⟨le_add_of_nonneg_left E.vlo, le_sub_iff_add_le.mp E.vtop⟩
    (fun t ht => (hf t ht).light.bare) hp
    hd' (H.incident h hs) (fun t ht => (hc t ht).top hw)
  refine Twists.smul ((t ?_).freq ?_) H.gain.modt
  · intro b hb
    obtain ⟨i, e⟩ := leaf_cases hb
    evrw [e]
    simp only [Ep.leafFreq, Bool.false_eq_true, ite_false, frequencies_leaf, pack_leaf]
    exact twists_plain.mpr (hi i)
  · evt []
    funext y
    change j.frequencies a ω (j.shape.out a) _ = _
    rw [frequencies, ite_eq_left rfl]

variable {T : Trail E} {v : ℋ (X 3)}

theorem traveling (hw : w ≤ topCap)
    (hd : Velocity T.kind E.v d)
    (out : Ev (j.tx.A.mv (j.atRay a d) = v))
    {tone : ℋ (X 3)} (ht : K.Modt (tone ⬝ᵥ v))
    (hs : Slope j a d (fun _ => tone ⬝ᵥ v))
    (k : ℋ ℤ)
    (hc : ∀ t : ℋ ℝ, K.PlotDom T.kind t → Ready E w j a (c t))
    (hi : ∀ i : Fin 3, Travels T.kind (j.atLeaf a i d) (fun t => c t i)) :
    Travels T.kind v (fun t => spin (-tone) (j.act a (T.f t) k (c t))) := by
  by_cases hm : T.kind = .arc
  · have g := T.good
    have p := T.plot
    rw [hm] at g p hc hi ⊢
    exact untwist ((H.twist hw hd.fine (StableFreq.const ht) hs g p k hc hi).vel out)
  · have hv : Ev (v = 0) := by
      evt [out, hd.stop hm] with out e
      rw [← out, e, atRay, Mat.mv_zero, Mat.mv_zero]
    refine (travels_zero hv).mpr (plot_spin _ (Plots.smul ?_ (Plot.const H.gain.modt)))
    refine H.law.bare.plots (fun t h => (T.good t h).coarse) k
      (fun t h _ hb => ((hc t h).leaf hb).top hw) T.plot ?_
    intro b hb
    obtain ⟨i, e⟩ := leaf_cases hb
    evrw [e]
    simp only [pack_leaf]
    exact (travels_zero ((hd.stop hm).mono fun e => by rw [e, atLeaf, Mat.mv_zero])).mp (hi i)

theorem travels (hw : w ≤ topCap)
    (hd : Velocity T.kind E.v d)
    (out : Ev (j.tx.A.mv (j.atRay a d) = v))
    (hs : Slope j a d 0)
    (k : ℋ ℤ)
    (hx : ∀ i : Fin 3, Flight T w (j.src a i) (j.atLeaf a i d) (fun t => c t i)) :
    Travels T.kind v (fun t => j.act a (T.f t) k (c t)) := by
  have t := H.traveling hw hd out (tone := 0)
    (by simp only [zero_dotProduct]; exact (K.const_bd _).modt)
    (by simp only [zero_dotProduct]; exact hs) k
    (fun t ht i => (hx i).ball t ht) (fun i => (hx i).travels)
  simpa only [neg_zero, spin_zero] using t

end Key

/-! ## Multilinearity and coupling -/

namespace Key
variable (H : Key A j a) {P : Pairing E} {k k' : ℋ ℤ}
include H

theorem sync (hw : w ≤ topCap)
    (hs : Shift P k k') (hk : P.τ.has (Ep.mark (k+δ)))
    (hx : Ready E w j a x) (hy : Ready E w j a y)
    (hh : ∀ i : Fin 3, K.Similar (x i) (y i)) :
    K.Similar (j.act a P.f k x) (j.act a P.g k' y) := by
  unfold Shift at hs
  evrw [hs]
  refine Similar.smul (H.law.bare.sync P.left.coarse P.right.coarse k (hx.top hw)
    (hy.top hw) hk (Relay.root_agrees P.agrees _ k) ?_) H.gain.modt
  intro b hb
  obtain ⟨i, e⟩ := leaf_cases hb
  evrw [e]
  simp only [pack_leaf]
  exact hh i

private theorem add (hw : w ≤ topCap) (hf : GoodLF E f) (k : ℋ ℤ)
    (hx : Ready E w j a x) (hy : Ready E w j a y) (hz : Ready E w j a z)
    (i : Fin 3) (hi : K.Similar (z i) (x i + y i))
    (hn : ∀ m : Fin 3, m ≠ i → K.Similar (z m) (x m) ∧ K.Similar (z m) (y m)) :
    K.Similar (j.act a f k z) (j.act a f k x + j.act a f k y) := by
  simp only [act, ← smul_add]
  refine Similar.smul
    (H.law.bare.add hf.coarse k (hz.top hw) (hx.top hw) (hy.top hw)
      (Ev.all (j.leaf_mem a i)) (by simp only [pack_leaf]; exact hi) ?_) H.gain.modt
  intro b hb hne
  obtain ⟨m, e⟩ := leaf_cases hb
  have hm : m ≠ i := by
    rintro rfl
    exact Ev.not_iff.mp hne e
  evrw [e]
  simp only [pack_leaf]
  exact hn m hm

omit H [Ladder] [Shop] in
private theorem cubic_eq [Cur] (j : Job) (a : Addr) (u : Fin 3 → ℂ) :
    (∏ b ∈ (j.gate.recipe.row a).inputs, j.gate.inputScalar true a b (j.pack a u b)) =
      cubic u := by
  change (∏ b ∈ Finset.univ.image (j.leaf a),
    if true && (j.raw a).tone 1 b < 0 then star (j.pack a u b) else j.pack a u b) = _
  rw [Finset.prod_image (j.leaf_inj a).injOn]
  simp only [pack_leaf, tone, mul_one, Fin.prod_univ_three]
  rfl

variable {u : ℋ (Fin 3 → ℂ)}

private theorem scaled (hw : w ≤ topCap) (hf : GoodLF E f) (k : ℋ ℤ)
    (hx : Ready E w j a x) (hy : Ready E w j a y)
    (hu : ∀ i : Fin 3, K.Bd 0 (u i))
    (h : ∀ i : Fin 3, K.Similar (x i) (u i • y i)) :
    K.Similar (j.act a f k x) (cubic u • j.act a f k y) := by
  have e := H.law.bare.smul_all hf.coarse k (hx.top hw) (hy.top hw)
    (z := j.pack a u) (fun b hb => by
      obtain ⟨i, t⟩ := leaf_cases hb
      have bd : K.Bd 0 (j.pack a u b) := by
        evrw [t]; simp only [pack_leaf]; exact hu i
      exact bd.modt)
    (fun b hb => by
      obtain ⟨i, t⟩ := leaf_cases hb
      evrw [t]; simp only [pack_leaf]; exact h i)
  simp only [cubic_eq] at e
  refine (e.smul H.gain.modt).congr (Ev.all rfl) ?_
  evt []
  rw [smul_comm]
  rfl

/-- Testing one-slot differences to get a local coupling.
`slots` are locally compared; the others differ by a factor
globally, and can be kept unchanged in all tests (e.g. a thin
signal). -/
theorem probe
    (hw : w ≤ topCap)
    (hs : Shift P k k') (hk : P.τ.has (Ep.mark (k+δ)))
    (hx : Ready E w j a x) (hy : Ready E w j a y)
    (hu : ∀ i : Fin 3, K.Bd 0 (u i))
    (slots : Finset (Fin 3))
    (hn : ∀ i ∉ slots, K.Similar (x i) (u i • y i))
    (p : ℋ (X 3))
    (test : ∀ i ∈ slots, ∀ z : ℋ Trio, Ready E w j a z →
      Ev (z i = x i - u i • y i) → (∀ m ∉ slots, Ev (z m = x m)) →
      K.Negl (j.act a P.f k z p)) :
    K.Negl (j.act a P.f k x p - cubic u • j.act a P.g k' y p) := by
  -- Working back from x, replace one input at a time (in any order).
  -- Addition in that slot shows that the test hypothesis makes
  -- the change negligible at p. Once all slots have changed,
  -- scaling and time agreement suffice.
  induction slots using Finset.induction_on generalizing x with
  | empty =>
    exact ((H.scaled hw P.left k hx hy hu (fun i => hn i (Finset.notMem_empty i))).trans
      ((H.sync hw hs hk hy hy (fun _ => .refl)).smul (cubic_bd hu).modt)) p
  | @insert i s hi ih =>
    have change_slot {v : ℋ Profile} (h : Ball E w (j.src a i) v) :
        Ready E w j a (Function.update x i v) := by
      intro m
      by_cases e : m = i
      · subst m; simpa only [Function.update_self] using h
      · simpa only [Function.update_of_ne e] using hx m
    have pay := (hy i).smul_zero (hu i)
    have hx' := change_slot pay
    have hd := change_slot ((hx i).sub pay)
    simp only [Finset.mem_insert, not_or] at hn test
    have err := test i (.inl rfl) _ hd (Ev.all (Function.update_self ..))
      (fun _ hm => Ev.all (Function.update_of_ne hm.1 ..))
    have plus := H.add hw P.left k hd hx' hx i
      (by simp only [Function.update_self, sub_add_cancel]; exact .refl)
      (fun _ n => by simp only [Function.update_of_ne n]; exact ⟨.refl, .refl⟩)
    apply (((plus p).add err).add (ih hx' ?_ ?_)).congr
    · evt []
      simp only [Pi.sub_apply, Pi.add_apply]
      abel
    -- Induction starts with slot i already changed.
    · intro m hm
      by_cases n : m = i
      · subst m; simp only [Function.update_self]; exact .refl
      · simpa only [Function.update_of_ne n] using hn m ⟨n, hm⟩
    · intro m hm z hz d fixed
      exact test m (.inr hm) z hz
        (by simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hm hi)] using d)
        (fun l hl => by simpa only [Function.update_of_ne hl.1] using fixed l hl.2)

/-! ## Incidence footprints -/

variable {p : ℋ (X 3)}

omit [Ladder] in
private theorem raw_hit (hp : ¬ K.Negl (j.act a f k x p)) :
    ¬ K.Negl (j.gate.bare f k a (j.pack a x) p) :=
  fun h => hp fun _ => (H.gain.smul (h _)).mono (add_sub_cancel ..).le

theorem contact (hw : w ≤ topCap) (hf : GoodLF E f) (hx : Ready E w j a x)
    (hp : ¬ K.Negl (j.act a f k x p)) :
    ∃ q : ℋ (X 4), K.Bd (-0.5) (j.tx.back p - j.atRay a q) ∧
      ∀ i : Fin 3, ∃ v : ℋ (X 3), K.Bd (-0.5) (v - j.atLeaf a i q) ∧
        ¬ K.Negl (x i v) := by
  obtain ⟨q, _, hq, h⟩ :=
    (H.bare_twist k).contact hf.coarse (hx.top hw) (H.raw_hit hp)
  refine ⟨q, hq, fun i => ?_⟩
  have e := h _ (Ev.all (j.leaf_mem a i))
  simp only [pack_leaf] at e
  exact e

theorem spot (hf : GoodLF E f) (hs : SingleScreen E.d j.gate a dt)
    (hx : Ready E E.d j a x)
    (hp : ¬ K.Negl (j.act a f k x p)) (i : Fin 3) :
    ∃ v : ℋ (X 3),
      K.Bd (-E.d) (v - j.atLeaf a i (((j.scene a).out.screen dt).mv (j.tx.back p))) ∧
      ¬ K.Negl (x i v) := by
  have h : Ep.LFGood (Ep.a + Ep.χ/4) 1.001 f := by
    rw [add_comm]; exact hf.screen.bare
  obtain ⟨v, hv, hn⟩ := (H.bare_twist k).screen (hs.mono E.screen) h
    (hx.mono E.screen).ok (H.raw_hit hp) (Ev.all (j.leaf_mem a i))
  exact ⟨v, hv.mono (neg_le_neg (E.le.trans (by price))), by simpa only [pack_leaf] using hn⟩

/-! ## Actual -/

theorem test (hw : w ≤ topCap)
    (hp : ∃ i : Fin 3, Ev (j.leaf a i ∈ j.pumps))
    {R : Performance E A}
    (hx : ∀ i : Fin 3, Seen R w (j.src a i) k (x i)) :
    Ticket j R.r k a (j.act a R.r.lf k x) := by
  obtain ⟨i, hp⟩ := hp
  exact H.ticket R.plays k hp (fun l => (hx l).ball.top hw) (fun l => (hx l).head)

end Key
end Job

/-! ### Utilities for a single row -/

namespace Job

variable {A : Audience} {j : ℋ Job} {a : ℋ Addr}

theorem Armed.mono_key (H : Armed A j)
    (h : Ev (j.shape.keys = {[]}) := by exact Ev.all rfl) :
    Key A j [] :=
  ⟨H, by evt [h]; rw [h]; exact Finset.mem_singleton_self _⟩

theorem Key.pumps (H : Key A j a) (i : Fin 3)
    (h : Ev ((j.feed (j.leaf a i)).driven = true) := by exact Ev.all rfl) :
    Ev (j.leaf a i ∈ j.pumps) := by
  evt [h, H.ins i] with h hi
  exact Finset.mem_filter.mpr ⟨hi, h⟩

theorem mono_only
    (h : Ev (j.shape.keys = {a}) := by exact Ev.all rfl) :
    Ev (j.gate.rowsFor (j.shape.out a) = {a}) := by
  evt [h]
  change {k ∈ j.shape.keys | j.shape.out k = j.shape.out a} = _
  simp [h]

end Job

omit [Epoch] in
theorem single_scene (r : Addr) (x y z : Feed) (o : Socket) (p : Quad4) (g : ℝ) (t : Tx) :
    (single r x y z o p g t).scene [] = Relay.model :=
  Relay.basic.collision

omit [Epoch] in
theorem straight_back (y : X 3) : straight.back y = y := by
  simp [straight, linear, Tx.back, unit]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
