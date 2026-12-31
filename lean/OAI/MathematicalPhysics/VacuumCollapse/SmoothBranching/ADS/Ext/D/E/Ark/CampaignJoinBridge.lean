module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinString
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Estimates for the aperture jet in a meridian frame

Estimate the finite sampling, using the null-frame identity to
identify the Picard fixed point operation at leading order.
For the direct estimates, every calculation in forming this jet
is algebraic on the relevant samples.

For recovery from these jets we additionally require analyticity
on a slit; see `Tilt.compare`. This uses the reconstruction bounds
from `RootTheorem` and price improvement in Picard.

See ADS `dann` and F D7.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {s : Slip} {b : Ann K} {u : KV 4}

theorem Slant.plain {p : Momentum} (hp : Slant s b u p) (h : Setting b u) : Plain s p := by
  let M := (Geo.mer b u false)ᵀ
  let v := M *ᵥ p
  obtain ⟨e, a, b', c⟩ := hp
  change v 0 = -1 at e
  have vm : Price 0 M := fun i j => h.staff.price.entry j i
  have vmi : Price 0 M⁻¹ := by
    unfold M
    rw [← Matrix.transpose_nonsing_inv]
    exact fun i j => (h.staff.price_inv h.price).entry j i
  have vmv : Price (-3 * pitchCost s) v := by
    have h₁ : 0 < pitchCost s := pitch_pos s
    have h₂ := stop_pos s
    intro i
    fin_cases i
    · change Price _ (v 0)
      rw [e]; exact Price.one.neg.mono (by linarith)
    · exact a.price.mono (by linarith)
    · exact b'.price.mono (by linarith)
    · exact c.price.mono (by linarith)
  constructor
  · have u : IsUnit M.det := by simpa [M] using h.staff.det
    have pc := vmi.mulVec vmv
    unfold v at pc
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ u, Matrix.one_mulVec, zero_add] at pc
  · intro hhi
    have po := (vm.mulVec hhi.price).apply 0
    change Price _ (v 0) at po
    rw [e] at po
    exact ExactPrice.one.neg.low (po.high (by linarith [pitch_pos s]))

omit [Request] [Design] [Forecast] in
private theorem exact_two : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (show (2:ℝ) ≠ 0 by norm_num)

namespace Setting
variable {x y z : K}

theorem mer_draw (h : Setting b u) (s : Slip) (x y z : K) :
    (Geo.mer b u false)ᵀ *ᵥ (string s b u).draw x y z =
    -![1, ((x^2 + y^2) / 2 + z) / s.nextDial.pi ^ 2, x/s.nextDial.pi, y/s.nextDial.pi] := by
  rw [← neg_eq_iff_eq_neg, ← Matrix.neg_mulVec, ← Matrix.transpose_neg]
  change (string s b u).axesᵀ *ᵥ _ = _
  rw [Bow.draw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv, Matrix.one_mulVec]
  · rfl
  · simp [string, Matrix.det_neg, h.staff.det]

theorem draw_slant (h : Setting b u)
    (hx : High (stop s) x) (hy : High (stop s) y) (hz : High (stop s) z) :
    Slant s b u ((string s b u).draw x y z) := by
  unfold Slant
  rw [h.mer_draw]
  have a : High (stop s) ((x^2 + y^2) / 2) := by
    apply (((hx.pow (n := 2) (by decide)).add (hy.pow (by decide))).div exact_two.low).mono
    push_cast
    linarith [stop_pos s]
  refine ⟨rfl, ?_, (hx.div (pitch_price s).low).neg, (hy.div (pitch_price s).low).neg⟩
  have c := ((a.add hz).div ((pitch_price s).pow 2).low).neg
  push_cast at c
  exact c

theorem draw_plain (h : Setting b u)
    (hx : High (stop s) x) (hy : High (stop s) y) (hz : High (stop s) z) :
    Plain s ((string s b u).draw x y z) :=
  (h.draw_slant hx hy hz).plain h

theorem quad_draw (h : Setting b u) (s : Slip) (x y z : K) :
    (s.nextDial.pi^2 / 2) *
      quadForm (b.gCart (b.pocketChart u)) ((string s b u).draw x y z) =
    -z := by
  rw [quadForm, h.staff.g_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.mer_draw,
    Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  simp [Geo.Meridian.nullGram, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hp : s.nextDial.pi ≠ 0 := (pitch_price s).ne_zero
  field_simp
  ring

end Setting

theorem amp_exact (s : Slip) :
    ExactPrice (2 * pitchCost s) (s.nextDial.pi ^ 2 / 2) := by
  simpa using ((pitch_price s).pow 2).div exact_two

theorem amp_price (s : Slip) : Price 0 (s.nextDial.pi ^ 2 / 2) :=
  (amp_exact s).price.mono (by linarith [pitch_pos s])

variable {f g : Square} {a q : ℝ} {x y z : K}

theorem Tone.mono (h : Tone s b u f a) (hq : q ≤ a) :
    Tone s b u f q := fun p hp => (h p hp).mono hq

theorem Tone.pull_price (hf : Tone s b u f a) (h : Setting b u)
    (hx : High (stop s) x) (hy : High (stop s) y) (hz : High (stop s) z) :
    Price a ((string s b u).pull f x y z) := by
  have p := (amp_price s).smul (hf _ (h.draw_plain hx hy hz))
  have he (x y : K) : x • (y : KC) = ((x * y : K) : KC) := by ext <;> simp
  rw [zero_add, smul_sub, he, h.quad_draw, KC.ofK_neg, sub_neg_eq_add, add_comm] at p
  exact p

theorem pull_sub : (string s b u).pull f x y z - (string s b u).pull g x y z =
    (s.nextDial.pi ^ 2 / 2) • (f ((string s b u).draw x y z) - g ((string s b u).draw x y z)) := by
  rw [Bow.pull, Bow.pull, add_sub_add_left_eq_sub, smul_sub]
  rfl

theorem RealOn.bow (hf : RealOn s f) (h : Setting b u) :
    (string s b u).Real f (stop s) := by
  intro x y z hx hy hz
  simp [Bow.pull, hf _ (h.draw_plain hx hy hz)]

section Sampling
variable [RootTheorem]

theorem node_high (s : Slip) (i : (grid s).Index) :
    High (stop s) ((grid s).node i) :=
  ((grid_valid s).law.price_node i).high (stop_lt_step s)

theorem Tone.node (hf : Tone s b u f a) (h : Setting b u)
    (i j k : (grid s).Index) :
    Price a ((string s b u).pull f ((grid s).node i) ((grid s).node j) ((grid s).node k)) :=
  hf.pull_price h (node_high s _) (node_high s _) (node_high s _)

theorem Tone.price_root (hf : Tone s b u f a) (h : Setting b u) (ha : step s ≤ a)
    (hx : High (stop s) x) (hy : High (stop s) y) :
    Price a ((string s b u).root f x y) :=
  (grid_valid s).law.price_iterate ha (fun _ => hf.pull_price h hx hy (node_high s _)) _

/-- Estimating coefficients of the aperture jet. -/
theorem Tone.price_note (hf : Tone s b u f a) (h : Setting b u) (ha : step s ≤ a) :
    Price (a - cut s) (note s b u f) := by
  have hpc : Price (a - length s * step s) (note s b u f) :=
    (grid_valid s).law.price_jet (fun _ _ =>
      hf.price_root h ha (node_high s _) (node_high s _)) _
  exact hpc.mono (by linarith [weights_lt_cut s, step_pos s])

theorem price_straight (h : Setting b u) (hf : ∀ p, Plain s p → Price a (f p)) :
    Price (a - cut s) (straight s b u f) := by
  have hpc : Price (a - length s * step s) (straight s b u f) := by
    apply (grid_valid s).law.price_jet
    intro i j
    simpa only [zero_add] using
      (amp_price s).smul (hf _ (h.draw_plain (node_high s i) (node_high s j) High.zero))
  exact hpc.mono (by linarith [weights_lt_cut s, step_pos s])

/-- Price Lipschitz and linearized Lipschitz estimates. No regularity needed. -/
theorem Tone.pair (hf : Tone s b u f a) (hg : Tone s b u g a) (h : Setting b u)
    (ha : step s ≤ a) (hq : ∀ p, Plain s p → Price q (f p - g p)) :
    Price (q - cut s) (note s b u f - note s b u g) ∧
      Price (q + a - cut s) (note s b u f - note s b u g - straight s b u (f - g)) := by
  obtain ⟨h₁, h₂⟩ := (string s b u).price_jet_pair (q := q) (grid_valid s) ha
    (hf.node h) (hg.node h) (by
      intro i j k
      rw [pull_sub]
      exact ((amp_price s).smul (hq _
        (h.draw_plain (node_high s _) (node_high s _) (node_high s _)))).mono (zero_add _).symm.le)
    (length s)
  simp only [pull_sub] at h₂
  exact ⟨h₁.mono (by linarith [weights_lt_cut s, step_pos s]),
    h₂.mono (by linarith [weights_lt_cut s])⟩

theorem RealOn.im_root (hf : RealOn s f) (h : Setting b u)
    (hx : High (stop s) x) (hy : High (stop s) y) :
    ((string s b u).root f x y).im = 0 :=
  ((string s b u).analysis (grid_valid s)).real_root (stop_lt_step s) (hf.bow h) hx hy

theorem RealOn.im_note (hf : RealOn s f) (h : Setting b u) (i : Spot (length s)) :
    (note s b u f i).im = 0 := by
  change ((grid s).jet _ ((string s b u).root f) i).im = 0
  simp [Grid.jet, Grid.double, Grid.sample, hf.im_root h (node_high s _) (node_high s _)]

end Sampling

theorem straight_sub : straight s b u (f - g) = straight s b u f - straight s b u g := by
  simp only [straight, Pi.sub_apply, smul_sub, Grid.jet_sub]

section Equivariance

omit [Request] [Design] [Forecast] in
theorem Grid.sample_congr_node (g : Grid) {f f' : K → KC}
    (h : ∀ i, f (g.node i) = f' (g.node i)) (n : ℕ) : g.sample f n = g.sample f' n := by
  simp only [sample, h]

omit [Request] [Design] [Forecast] in
theorem Grid.iterate_congr_node (g : Grid) {f f' : K → KC}
    (h : ∀ i, f (g.node i) = f' (g.node i)) (n : ℕ) : g.iterate n f = g.iterate n f' := by
  induction n with
  | zero => rw [iterate_zero, iterate_zero]
  | succ n ih => simp only [iterate_succ, ih, interp, sample_congr_node g h]

omit [Request] [Design] [Forecast] in
theorem Grid.jet_congr_node (g : Grid) {f f' : K → K → KC}
    (h : ∀ i j, f (g.node i) (g.node j) = f' (g.node i) (g.node j)) (n : ℕ) :
    g.jet n f = g.jet n f' := by
  funext i
  simp only [jet, double, sample, h]

variable {b' : Ann K} {u' : KV 4}

theorem note_eq_of_draw [RootTheorem]
    (h : ∀ {x y z}, High (stop s) x → High (stop s) y → High (stop s) z →
      f ((string s b u).draw x y z) = g ((string s b' u').draw x y z)) :
    note s b u f = note s b' u' g := by
  unfold note Bow.jet
  apply (grid s).jet_congr_node
  intro i j
  unfold Bow.root
  apply (grid s).iterate_congr_node
  intro k
  rw [Bow.pull, Bow.pull, h (node_high s _) (node_high s _) (node_high s _)]
  rfl

theorem note_congr [RootTheorem] (h : Setting b u)
    (hf : ∀ p, Plain s p → f p = g p) :
    note s b u f = note s b u g :=
  note_eq_of_draw fun hx hy hz => hf _ (h.draw_plain hx hy hz)

/-- Frame change. `A` takes momenta at u to momenta at u'. -/
theorem draw_change (h : Setting b u) (h' : Setting b' u')
    {A : Matrix (Fin 4) (Fin 4) K} (hA : Aᵀ * Geo.mer b' u' false = Geo.mer b u false)
    (s : Slip) (x y z : K) :
    A *ᵥ (string s b u).draw x y z = (string s b' u').draw x y z := by
  apply Matrix.mulVec_injective_of_isUnit (A := (Geo.mer b' u' false)ᵀ)
  · simpa [Matrix.isUnit_iff_isUnit_det] using h'.staff.det
  rw [h'.mer_draw, ← h.mer_draw, Matrix.mulVec_mulVec, ← hA,
    Matrix.transpose_mul, Matrix.transpose_transpose]

theorem note_change [RootTheorem] (h : Setting b u) (h' : Setting b' u')
    {A : Matrix (Fin 4) (Fin 4) K} (hA : Aᵀ * Geo.mer b' u' false = Geo.mer b u false)
    (hf : ∀ p, Plain s p → Slant s b u p → f p = g (A *ᵥ p)) :
    note s b u f = note s b' u' g := by
  apply note_eq_of_draw
  intro x y z hx hy hz
  rw [← draw_change h h' hA]
  exact hf _ (h.draw_plain hx hy hz) (h.draw_slant hx hy hz)

theorem note_eq_mer (hm : Geo.mer b u false = Geo.mer b' u' false) (s : Slip) (f : Square) :
    note s b u f = note s b' u' f := by
  simp only [note, string, hm]

end Equivariance

/-! ## Regularity of sampling

Liftability can use the full `Plain` range; arc estimates can use
only paths in `Slant`. No analyticity in arbitrary momenta through
`Plain` is needed.
-/

theorem axes_exact (s : Slip) (h : Setting b u) :
    ExactPrice 0 ((string s b u).axesᵀ).det := by
  rw [Matrix.det_transpose]
  simp only [string, Matrix.det_neg, Fintype.card_fin]
  norm_num
  refine ⟨by simpa using h.staff.price.detZ, ?_⟩
  have hp := (h.staff.price_inv h.price).detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hp
  simpa using hp.inv (inv_ne_zero h.staff.det)

section
variable [ArcTheory] {u : K → KV 4} {f : K → Square}

theorem draw_arc (s : Slip) (h : ∀ t ∈ delta, Setting b (u t))
    (hm : Arc (fun t => Geo.mer b (u t) false))
    {x y z : K → K} (hx : Arc x) (hy : Arc y) (hz : Arc z) :
    Arc (fun t => (string s b (u t)).draw (x t) (y t) (z t)) := by
  unfold Bow.draw
  apply Arc.mulVecZ
  · apply Arc.matrix_invZ (p := 0)
    · exact hm.neg.transposeZ
    · exact fun t ht => (axes_exact s (h t ht)).price
    · exact (axes_exact s (h 0 zero_mem_delta)).low
  · simp only [string, div_eq_mul_inv]
    intro i
    fin_cases i
    · exact Arc.const 1
    · exact ((((hx.pow 2).add (hy.pow 2)).mul (.const _)).add hz).mul (.const _)
    · exact hx.mul (.const _)
    · exact hy.mul (.const _)

theorem pull_arc (h : ∀ t ∈ delta, Setting b (u t))
    (hm : Arc (fun t => Geo.mer b (u t) false))
    (hf : ∀ p : K → Momentum, Arc p → (∀ t ∈ delta, Slant s b (u t) (p t)) →
      Arc (fun t => f t (p t)))
    {x y z : K → K} (hx : Arc x) (hy : Arc y) (hz : Arc z)
    (hxyz : ∀ t ∈ delta, High (stop s) (x t) ∧ High (stop s) (y t) ∧ High (stop s) (z t)) :
    Arc (fun t => (string s b (u t)).pull (f t) (x t) (y t) (z t)) := by
  have d := draw_arc s h hm hx hy hz
  unfold Bow.pull
  apply hz.ofK.add
  apply Arc.smul (.const (s.nextDial.pi ^ 2 / 2))
  apply hf _ d
  intro t ht
  obtain ⟨a, a', a''⟩ := hxyz t ht
  exact (h t ht).draw_slant a a' a''

theorem note_arc [RootTheorem] (h : ∀ t ∈ delta, Setting b (u t))
    (hm : Arc (fun t => Geo.mer b (u t) false))
    (hf : ∀ p : K → Momentum, Arc p → (∀ t ∈ delta, Slant s b (u t) (p t)) →
      Arc (fun t => f t (p t))) :
    Arc (fun t => note s b (u t) (f t)) := by
  intro i
  change Arc (fun t => (grid s).jet _ ((string s b (u t)).root (f t)) i)
  unfold Grid.jet Grid.double Grid.sample
  refine Arc.sum fun p _ => Arc.smul (.const _) (Arc.sum fun q _ => Arc.smul (.const _) ?_)
  unfold Bow.root
  apply (grid_valid s).law.arc_iterate
  intro k
  exact pull_arc h hm hf (.const _) (.const _) (.const _)
    (fun _ _ => ⟨node_high s p, node_high s q, node_high s k⟩)

end

section
variable {A R : Type} [Reps A R] {U : Set A}

omit [Request] [Design] [Forecast] in
theorem Grid.sample_lifts_node (g : Grid) {f : A → K → KC}
    (h : ∀ i, LiftsOn (fun a => f a (g.node i)) U) (n : ℕ) :
    LiftsOn (fun a => g.sample (f a) n) U :=
  LiftsOn.sum fun _ _ => LiftsOn.smul (.const _) (h _)

omit [Request] [Design] [Forecast] in
theorem Grid.iterate_lifts_node (g : Grid) {f : A → K → KC}
    (h : ∀ i, LiftsOn (fun a => f a (g.node i)) U) (n : ℕ) :
    LiftsOn (fun a => g.iterate n (f a)) U := by
  induction n with
  | zero =>
    simp only [iterate_zero]
    exact .const _
  | succ n ih =>
    simp only [iterate_succ, interp]
    exact LiftsOn.sum fun _ _ => (ih.pow _).mul (g.sample_lifts_node h _)

variable {u : A → KV 4} {f : A → Square}

theorem draw_lifts_const (s : Slip) (h : ∀ a ∈ U, Setting b (u a))
    (hm : LiftsOn (fun a => Geo.mer b (u a) false) U) (x y z : K) :
    LiftsOn (fun a => (string s b (u a)).draw x y z) U := by
  have d : LiftsOn (fun a => (string s b (u a)).axesᵀ) U :=
    .matrix fun i j => (hm.entry j i).neg
  unfold Bow.draw
  apply LiftsOn.mulVec
  · exact ⟨fun x => (d.model x)⁻¹, fun _ ha _ hx =>
      (d.models ha hx).inv_mat (axes_exact s (h _ ha)).ne_zero⟩
  · simp only [string]
    exact .const _

theorem note_liftsOn [RootTheorem] (h : ∀ a ∈ U, Setting b (u a))
    (hm : LiftsOn (fun a => Geo.mer b (u a) false) U)
    (hf : ∀ p : A → Momentum, LiftsOn p U → (∀ a ∈ U, Plain s (p a)) →
      LiftsOn (fun a => f a (p a)) U) :
    LiftsOn (fun a => note s b (u a) (f a)) U := by
  apply LiftsOn.pi
  intro i
  change LiftsOn (fun a => (grid s).jet _ ((string s b (u a)).root (f a)) i) U
  unfold Grid.jet Grid.double
  apply (grid s).sample_lifts_node
  intro p
  apply (grid s).sample_lifts_node
  intro q
  unfold Bow.root
  apply (grid s).iterate_lifts_node
  intro k
  unfold Bow.pull
  apply LiftsOn.add (.const _)
  apply LiftsOn.smul (.const (s.nextDial.pi ^ 2 / 2))
  exact hf _ (draw_lifts_const s h hm _ _ _) fun a ha =>
    (h a ha).draw_plain (node_high s p) (node_high s q) (node_high s k)

end

/-! ## Tilt and recovery

Under the additional slit analyticity hypothesis, two Hamiltonians
whose aperture jets agree to high price can be compared on shell,
once one has normalized the meridian momentum. More precisely,
in each frame we can test a common normalized direction; if first is
on shell, second is on shell to the corresponding price (losing
twice the pitch cost from the scaling in forming the jet).
-/

/-- Conditions on a Hamiltonian sufficient to use its aperture jet. -/
structure Tilt (s : Slip) (b : Ann K) (u : KV 4) (f : Square) : Prop where
  slit : (string s b u).Slit f (stop s) (step s)
  real : (string s b u).Real f (stop s)

theorem Tone.tilt [ArcTheory] (hf : Tone s b u f a) (h : Setting b u) (ha : step s ≤ a)
    (hr : RealOn s f)
    (hm : ∀ p : K → Momentum, Arc p → (∀ t ∈ delta, Slant s b u (p t)) →
      Arc (fun t => f (p t))) : Tilt s b u f where
  real := hr.bow h
  slit := {
    hol := by
      intro d hd he
      exact pull_arc (u := fun _ => u) (f := fun _ => f)
        (fun _ _ => h) (.const _) hm hd.fst hd.snd.fst hd.snd.snd (fun _ ht => he ht)
    price := fun _ _ _ hx hy hz => (hf.pull_price h hx hy hz).mono ha }

/-- Cap on recovery comparison prices here. -/
abbrev crest (s : Slip) : ℝ := s.f * (s.page.v 240.8 : ℝ)

theorem crest_edge (s : Slip) : crest s ≤ step s + (grid s).d * (step s - stop s) :=
  (edge s).le.trans (le_add_of_nonneg_left (step_pos s).le)

theorem crest_pitch (s : Slip) :
    crest s ≤ step s + (length s + 1 : ℝ) * (pitchCost s - stop s) :=
  (length_gain s).le.trans (le_add_of_nonneg_left (step_pos s).le)

omit [Request] [Design] [Forecast] in
private theorem contraction {F : K → KC} {r z : K} {q : ℝ}
    (hr : Price q (F r - (r : KC)))
    (hd : ∀ t, Price t ((z : KC) - r) → High t (F z - F r)) :
    Price q (F z - (z : KC)) ↔ Price q ((z : KC) - r) := by
  constructor
  · intro hz
    by_contra h
    have hne : (z : KC) - r ≠ 0 := by
      intro e
      exact h (e.symm ▸ Price.zero)
    obtain ⟨t, ht⟩ := exists_exact hne
    have e : t < q := lt_of_not_ge (fun g => h (ht.price.mono g))
    exact ht.low (((hz.sub_symm.high e).sub_trans (hd t ht.price)).sub_trans (hr.high e))
  · exact fun h => (((hd q h).price.sub_trans hr).sub_trans h.sub_symm)

namespace Tilt
variable [RootTheorem]

theorem root_hol (hf : Tilt s b u f) :
    Hol (fun xy => (string s b u).root f xy.1 xy.2)
      ({x | High (stop s) x} ×ˢ {y | High (stop s) y}) :=
  ((string s b u).analysis (grid_valid s)).hol_root (stop_lt_step s) hf.slit

theorem root_price (hf : Tilt s b u f) (hx : High (stop s) x) (hy : High (stop s) y) :
    Price (step s) ((string s b u).root f x y) :=
  ((string s b u).analysis (grid_valid s)).price_root (stop_lt_step s) le_rfl hf.slit hx hy

variable {b' : Ann K} {u' : KV 4}

theorem recover (hf : Tilt s b u f) (hg : Tilt s b' u' g) (hq : q ≤ crest s)
    (h : Price q (note s b u f - note s b' u' g))
    (hx : Price (pitchCost s) x) (hy : Price (pitchCost s) y) :
    Price q ((string s b u).root f x y - (string s b' u').root g x y) := by
  have hj : Price q ((grid s).jet (length s)
      (fun x y => (string s b u).root f x y - (string s b' u').root g x y)) := by
    rw [Grid.jet_sub]
    exact h
  exact (grid_valid s).analysis.recover (stop_lt_step s)
    (hf.root_hol.sub hg.root_hol)
    (fun _ _ a b => (hf.root_price a b).sub (hg.root_price a b)) hj
    (step_lt_pitch s).le hx hy (hq.trans (crest_edge s)) (hq.trans (crest_pitch s))

variable [ArcTheory]

omit [RootTheorem] in
theorem pull_gain (hf : Tilt s b u f) (hx : High (stop s) x) (hy : High (stop s) y)
    {z r : K} (hz : High (stop s) z) (hr : High (stop s) r)
    (hd : Price q (z - r)) :
    High q ((string s b u).pull f x y z - (string s b u).pull f x y r) := by
  have mem_disc_zero {w : K} : w ∈ disc (stop s) 0 ↔ High (stop s) w := by simp [disc]
  have h : Hol ((string s b u).pull f x y) (disc (stop s) 0) := by
    exact hf.slit.hol.comp ((Hol.const x).pair ((Hol.const y).pair Hol.id))
      (fun _ hw => ⟨hx, hy, mem_disc_zero.mp hw⟩)
  exact (h.price_sub_disc (fun _ hw => hf.slit.price _ _ _ hx hy (mem_disc_zero.mp hw))
    (mem_disc_zero.mpr hz) (mem_disc_zero.mpr hr) hd).high (by linarith [stop_lt_step s])

/-- The scaled residual at any trial z has the price of the distance
to the Picard root, up to the stated accuracy. -/
theorem residual_iff (hf : Tilt s b u f) (hq : q ≤ crest s)
    (hx : High (stop s) x) (hy : High (stop s) y) (hz : High (stop s) z) :
    Price q ((s.nextDial.pi ^ 2 / 2) • f ((string s b u).draw x y z)) ↔
      Price q ((z : KC) - (string s b u).root f x y) := by
  have ba := (string s b u).analysis (grid_valid s)
  let r := ((string s b u).root f x y).re
  have e : (r : KC) = (string s b u).root f x y := by
    ext
    · simp [r]
    · simpa using (ba.real_root (stop_lt_step s) hf.real hx hy).symm
  have hr : High (stop s) r := (hf.root_price hx hy).re.high (stop_lt_step s)
  have er (z) : (s.nextDial.pi ^ 2 / 2) • f ((string s b u).draw x y z) =
      (string s b u).pull f x y z - z := by rw [Bow.pull, add_sub_cancel_left]; rfl
  rw [er, ← e]
  apply contraction
  · rw [← er]
    exact (ba.shell (stop_lt_step s) le_rfl hf.slit hf.real hx hy).mono (hq.trans (crest_edge s))
  · intro t hd
    exact hf.pull_gain hx hy hz hr (by simpa using hd.re)

theorem draw_compare (hf : Tilt s b u f) (hg : Tilt s b' u' g) (hq : q ≤ crest s)
    (h : Price q (note s b u f - note s b' u' g))
    (hx : Price (pitchCost s) x) (hy : Price (pitchCost s) y) (hz : High (stop s) z)
    (h0 : f ((string s b u).draw x y z) = 0) :
    Price (q - 2 * pitchCost s) (g ((string s b' u').draw x y z)) := by
  have a := hf.recover hg hq h hx hy
  have w := (stop_lt_step s).trans (step_lt_pitch s)
  have b := (hf.residual_iff hq (hx.high w) (hy.high w) hz).mp
    (by rw [h0, smul_zero]; exact Price.zero)
  have c := (hg.residual_iff hq (hx.high w) (hy.high w) hz).mpr (b.sub_trans a)
  have d := (amp_exact s).inv.price.smul c
  rwa [inv_smul_smul₀ (amp_exact s).ne_zero, add_comm, ← sub_eq_add_neg] at d

end Tilt

namespace Setting

/-- Going the other way in draw coordinates, for a bounded test
normalized in the meridian direction. -/
theorem exists_draw (s : Slip) (h : Setting b u) {p : Momentum} (hp : Price 0 p)
    (hn : ((Geo.mer b u false)ᵀ *ᵥ p) 0 = -1) :
    ∃ x y z : K, Price (pitchCost s) x ∧ Price (pitchCost s) y ∧ High (stop s) z ∧
      (string s b u).draw x y z = p := by
  let v := -((Geo.mer b u false)ᵀ *ᵥ p)
  let π := s.nextDial.pi
  let x := v 2 * π
  let y := v 3 * π
  let z := v 1 * π ^ 2 - (x ^ 2 + y ^ 2) / 2
  have pv : Price 0 v := by
    have pm : Price 0 (Geo.mer b u false)ᵀ := fun i j => h.staff.price.entry j i
    simpa only [add_zero] using (pm.mulVec hp).neg
  have pπ := (pitch_price s).price
  have px : Price (pitchCost s) x := by
    simpa only [zero_add] using (pv.apply 2).mul pπ
  have py : Price (pitchCost s) y := by
    simpa only [zero_add] using (pv.apply 3).mul pπ
  refine ⟨x, y, z, px, py, ?_, ?_⟩
  · have h₁ := (pv.apply 1).mul (pπ.pow 2)
    have h₂ := ((px.pow 2).add (py.pow 2)).div exact_two.low
    rw [zero_add] at h₁
    rw [sub_zero] at h₂
    apply (h₁.sub h₂).high
    push_cast
    linarith [stop_lt_step s, step_lt_pitch s, pitch_pos s]
  · apply Matrix.mulVec_injective_of_isUnit (A := (Geo.mer b u false)ᵀ)
    · simpa [Matrix.isUnit_iff_isUnit_det] using h.staff.det
    rw [h.mer_draw, neg_eq_iff_eq_neg]
    change ![1, ((x^2 + y^2) / 2 + z) / π^2, x/π, y/π] = v
    have hπ : π ≠ 0 := (pitch_price s).ne_zero
    funext i
    fin_cases i
    · change 1 = -(((Geo.mer b u false)ᵀ *ᵥ p) 0)
      rw [hn, neg_neg]
    · change ((x^2 + y^2) / 2 + z) / π^2 = v 1
      rw [div_eq_iff (pow_ne_zero _ hπ)]
      exact add_sub_cancel _ _
    · exact mul_div_cancel_right₀ (v 2) hπ
    · exact mul_div_cancel_right₀ (v 3) hπ

end Setting

/-- The aperture comparison on normalized momenta. Only the two lists of frame
components need to match (meridian component is the normalization
`-1`; here we match also screen and the remaining null component). -/
theorem Tilt.compare [RootTheorem] [ArcTheory] {b' : Ann K} {u' : KV 4}
    (hf : Tilt s b u f) (hg : Tilt s b' u' g)
    (hu : Setting b u) (hu' : Setting b' u')
    (hq : q ≤ crest s) (h : Price q (note s b u f - note s b' u' g))
    {p p' : Momentum} (hp : Price 0 p) (hn : ((Geo.mer b u false)ᵀ *ᵥ p) 0 = -1)
    (h0 : f p = 0)
    (he : (Geo.mer b' u' false)ᵀ *ᵥ p' = (Geo.mer b u false)ᵀ *ᵥ p) :
    Price (q - 2 * pitchCost s) (g p') := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hu.exists_draw s hp hn
  have e : p' = (string s b' u').draw x y z := by
    apply Matrix.mulVec_injective_of_isUnit (A := (Geo.mer b' u' false)ᵀ)
    · simpa [Matrix.isUnit_iff_isUnit_det] using hu'.staff.det
    rw [he, hu.mer_draw, hu'.mer_draw]
  rw [e]
  exact hf.draw_compare hg hq h hx hy hz h0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
