module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.LongTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Spot

/-!
# Reading and pairing packet signals

More tools for wave-front control in the stationary argument.

* `Pole.Read`, defined in `WF.Spot`, allows us to read the symbol
  of an operator on a packet. We give general rules, and apply this
  calculus to the two-jet.
* Ellipticity on the light slice. A hard field seen off the characteristic
  set has to show up in the restricted linearized equation, two powers
  more expensively. As needed for the station estimate on long words,
  we guarantee this detection exactly in cost, phase-space center
  (residue), and chart.
* The second variation on slow and fast fields has a wave front no
  bigger than that of the fast field.
* The zero-frequency lemma for section integrals, giving an overlap
  principle for pairings.
* Dual propagation. We will use it where ellipticity doesn't apply.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set
section

open scoped Matrix

variable [Zoom]
variable {N M : ℝ} {X k : X4} {f g : X4 → KC} {p q : ℝ}

/-! ## Leading symbols -/

namespace Pole.Read

variable {P : Pole N X k} {z z' : P.Index → KC}

theorem scale (hf : P.Read p f z) {c : KC} (hc : Price q c) :
    P.Read (q+p) (fun x => c * f x) (fun a => c * z a) where
  screen := (Screen.of_uniform (.const _) _).times hf.screen
  price := by rw [signal_mul]; exact hc.smul hf.price
  high := by
    change High _ (_ - c • z)
    rw [signal_mul, ← smul_sub]
    exact hc.smul_high hf.high

theorem rscale (hf : P.Read p f z) {c : K} (hc : Price q c) :
    P.Read (q+p) (fun x => c • f x) (fun a => c • z a) := by
  simp_rw [Algebra.smul_def]
  exact hf.scale hc.ofK

theorem tiny (hf : P.Read p f z) {c : K} (hc : High 0 c) :
    P.Read p (fun x => c • f x) 0 := by
  have h := hf.rscale hc.price
  rw [zero_add] at h
  refine h.congr ?_
  change High p (c • z - 0)
  simpa only [sub_zero, zero_add] using hc.smul_price hf.value_price

theorem sub (hf : P.Read p f z) (hg : P.Read p g z') :
    P.Read p (fun x => f x - g x) (fun a => z a - z' a) := by
  convert hf.add (hg.const_mul Price.one.neg) using 1
  · funext; simp [sub_eq_add_neg]
  · funext; simp [sub_eq_add_neg]

theorem annihilate (hf : P.Read p f z) (he : ∀ x ∈ disc 0 X, f x = 0) :
    High p z :=
  hf.value_high (by rw [P.signal_congr (g := fun _ => 0) (fun x hx => he x hx), signal_zero]
                    exact High.zero)

/-- Transfer vanishing from a principal term which is a multiple
of a nonvanishing packet signal. -/
theorem char_root {c : KC} (hz : Low p z)
    (h : High p (fun a => c * z a)) :
    High 0 c := by
  by_contra hn
  change Low 0 c at hn
  change High p (c • z) at h
  exact hz (by simpa only [neg_zero, zero_add, inv_smul_smul₀ hn.ne_zero]
    using hn.inv.smul_high h)

variable [ArcTheory] [FilterTheory] [TransferTheory] [FourierTheory]

theorem D (hf : P.Read p f z) (i) :
    P.Read p (fun x => mon N • Cal.D i f x) (fun a => (KC.I * (k i : KC)) * z a) := by
  have hv : Price 0 (Pi.single i 1 : X4) := by
    intro j; by_cases h : j = i <;> simp [h, Price.one]
  have h := hf.der hv
  rw [dotProduct_single, mul_one] at h
  exact h

theorem DD (hf : P.Read p f z) (i j) :
    P.Read p (fun x => mon (N+N) • Cal.D i (Cal.D j f) x)
      (fun a => (KC.I * (k i : KC)) * ((KC.I * (k j : KC)) * z a)) := by
  have h := (hf.D j).rscale (ExactPrice.mon N).inv.price
  simp only [inv_smul_smul₀ (ExactPrice.mon _).ne_zero] at h
  have h := (h.D i).rscale (Price.mon N)
  rw [← add_assoc, add_neg_cancel, zero_add] at h
  convert h using 1
  · simp only [mon_add, smul_smul]
  · funext; rw [← mul_smul_comm, smul_inv_smul₀ (ExactPrice.mon _).ne_zero]

end Pole.Read

namespace Pole

variable (P : Pole N X k)

/-- Matrix signal, by entries (first index here is still the spot). -/
def signalM (u : MF) (a : P.Index) : SW.Mat KC :=
  Matrix.of fun i j => P.signal (fun x => u x i j) a

variable {u : MF}

/-- Matrix signal has a leading price if a component is seen. -/
theorem leadingM [IntegrationTheory] [GenericTheory] [FourierTheory]
    (h : GrabM N u X k p) (su : ScreenM N u X) :
    ∃ (P : Pole N X k), ∃ q < p, ExactPrice q (P.signalM u) := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨P, bad⟩ := find h (su i j)
  choose cost hp using fun ij : Fin 4 × Fin 4 => P.bounded (su ij.1 ij.2)
  obtain ⟨ij, _, min⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  have bound : Price (cost ij) (P.signalM u) :=
    fun a i j => (hp (i, j) a).mono (min _ (Finset.mem_univ _))
  have np : ¬Price p (P.signalM u) := fun h => bad fun a => h a i j
  have low : Low p (P.signalM u) := fun h => np h.price
  obtain ⟨q, hq⟩ := between bound low
  exact ⟨P, q, lt_of_not_ge (fun h => np (hq.price.mono h)), hq⟩

theorem clamp {i} (hu : Pinned i u) (a : P.Index) :
    Clamp i (P.signalM u a) := by
  constructor
  · refine Matrix.IsSymm.ext fun j k => ?_
    exact congrFun (P.signal_congr (fun x _ => (hu.1 x).apply j k)) a
  · intro j
    change P.signal (fun x => u x i j) a = 0
    rw [P.signal_congr (g := fun _ => 0) (fun x _ => hu.2 x j), P.signal_zero]
    rfl

end Pole

/-- Covector in complex notation. -/
def cov (k : X4) (i : Fin 4) : KC := k i

/-- Jet with just second derivatives (what we read on the signal
after rescaling by two orders). -/
def pureJet (k : X4) (h : SW.Mat KC) : Invoice.Jet KC
  | .v .. => 0
  | .d .. => 0
  | .dd i j m n => EE.plane (cov k) h i j m n

variable {G : Rest}

theorem matrix_ok (hg : G.Valid) (x : X4) :
    (G.gc x).IsSymm ∧ (G.gc x).det ≠ 0 := by
  refine ⟨(hg.sym x).map _, ?_⟩
  rw [Rest.gc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).mpr (hg.neg x).ne

theorem pureJet_symbol (hg : G.Valid) (x : X4)
    {h : SW.Mat KC} (hh : h.IsSymm) (k : X4) :
    Invoice.L (G.base x) (pureJet k h) =
      G.mu x • EE.symbol (G.gc x) (G.gc x)⁻¹ (cov k) h := by
  obtain ⟨hs, hd⟩ := matrix_ok hg x
  refine (Invoice.L_eq (g := jet4 G.gc x) (inv_mul_cancel₀ hd) hs).trans ?_
  exact EE.linDensity_plane _ _ _ hs.inv _ _ _ hh

namespace Pole

variable {P : Pole N X k} {u : MF}
variable [ArcTheory] [FilterTheory] [TransferTheory] [FourierTheory]

theorem read_jet
    (su : ScreenM N u X) (hp : Price p (P.signalM u)) (d) :
    P.Read p (fun x => mon (N+N) • jet4 u x d)
      (fun a => pureJet k (P.signalM u a) d) := by
  have r i j := P.read (su i j) (p := p) (fun a => hp a i j)
  cases d with
  | v i j => exact (r i j).tiny ((Price.mon _).high (add_pos P.pos P.pos))
  | d l i j =>
    simp only [mon_add, mul_smul]
    exact ((r i j).D l).tiny ((Price.mon _).high P.pos)
  | dd l m i j =>
    convert (r i j).DD l m using 1
    · rfl
    · funext a
      change -((k l : KC) * (k m : KC)) * P.signal (fun x => u x i j) a = _
      rw [← mul_assoc (_ * _) (_ * _), mul_mul_mul_comm KC.I, KC.I_mul_I, neg_one_mul]

end Pole

/-! ### Reading the Jacobi operator -/

/-- Local regularity of a background to read its symbol. -/
structure Backdrop (M : ℝ) (G : Rest) (X : X4) : Prop where
  valid : G.Valid
  screen (a) : Screen M (fun x => G.base x a) X
  base (x) (hx : x ∈ disc 0 X) : Price 0 (G.base x)

theorem coeff_screen {d n : ℕ} {F : Invoice.Base KC → KC} (hf : Invoice.Coeff d n F)
    (bg : Backdrop M G X) : Screen M (fun x => F (G.base x)) X := by
  induction hf with
  | atom => exact bg.screen _
  | zero | one | half => exact Screen.of_uniform (.const _) _
  | mono _ _ ih => exact ih
  | neg _ ih =>
    simpa only [neg_one_mul] using (Screen.of_uniform (.const (-1)) X).times ih
  | add _ _ i j => exact i.plus j
  | mul _ _ i j => exact i.times j

namespace Pole

variable [ArcTheory] [FilterTheory] [TransferTheory] [FourierTheory]
variable {P : Pole N X k} {u : MF}

theorem read_L
    (bg : Backdrop M G X) (lo : 0 ≤ M) (hi : M < P.w)
    (su : ScreenM N u X) (hp : Price p (P.signalM u)) (i j : Fin 4) :
    P.Read p (fun x => mon (N+N) • G.L u x i j)
      (fun a => Invoice.L (G.base P.y) (pureJet k (P.signalM u a)) i j) := by
  simp_rw [bg.valid.expand_L, Finset.smul_sum, ← mul_smul_comm, Invoice.expand_L]
  refine Read.sum fun d _ => ?_
  have recp := (Invoice.kernel_L (R := KC) d i j).recipe
  exact (read_jet su hp d).mul (coeff_screen recp bg) lo hi fun x hx => by
    simpa only [mul_zero] using recp.price le_rfl (bg.base x hx)

/-- A lower packet bound can be used contrapositively, via readings. -/
theorem symbol_high
    (bg : Backdrop M G X) (lo : 0 ≤ M) (hi : M < P.w)
    (su : ScreenM N u X) (hp : Price p (P.signalM u))
    {r : Fin 4} (pin : Pinned r u)
    (higher : p < q)
    (quiet : ¬GrabM N (keepOff r (G.L u)) X k (q - 2*N)) (i j) :
    High p (fun a => G.mu P.y * offMat r (EE.symbol (G.gc P.y)
      (G.gc P.y)⁻¹ (cov k) (P.signalM u a)) i j) := by
  by_cases h : i = r ∨ j = r
  · simp only [offMat, Matrix.of_apply, ite_eq_left h, mul_zero]
    exact High.zero
  simp only [offMat, Matrix.of_apply, ite_eq_right h]
  have pr : Price (q - 2*N) (P.signal (fun x => G.L u x i j)) := by
    by_contra bad
    apply quiet
    refine ⟨i, j, ?_⟩
    simpa only [keepOff, Matrix.of_apply, ite_eq_right h] using P.grab bad
  have pr' : Price q (P.signal (fun x => mon (N+N) • G.L u x i j)) := by
    rw [signal_scale, scale_price (.mon _), ← two_mul]
    exact pr
  convert (read_L bg lo hi su hp i j).value_high (pr'.high higher) using 1
  funext a
  rw [pureJet_symbol bg.valid _ (P.clamp pin a).1]
  rfl

end Pole

/-- Algebraic data needed for ellipticity at an actual center. -/
structure Elliptic (G : Rest) (x k : X4) : Prop where
  g : Price 0 (G.gc x)
  mu : Low 0 (G.mu x)
  low : Low 0 (SW.sq (G.gc x)⁻¹ (cov k))

/-- The linear algebra works at the leading signal price, not
requiring that it is attained by any one spot. -/
theorem invert_high [SW.Theory]
    {x : X4} (hg : G.Valid) (ell : Elliptic G x k)
    {r : Fin 4} (axis : Low 0 (k r)) (pk : Price 0 k)
    {ι : Type} (F : ι → SW.Mat KC) (pin : ∀ a, Clamp r (F a))
    (high : ∀ i j, High p (fun a => G.mu x * offMat r
      (EE.symbol (G.gc x) (G.gc x)⁻¹ (cov k) (F a)) i j)) :
    High p F := by
  let H a := offMat r (EE.symbol (G.gc x) (G.gc x)⁻¹ (cov k) (F a))
  obtain ⟨q, hq, pr⟩ : High p (fun i j a => G.mu x * H a i j) :=
    high_pi_iff.mpr fun i => high_pi_iff.mpr (high i)
  obtain ⟨hs, hd⟩ := matrix_ok hg x
  have hr : Low 0 (cov k r) := axis.ofK
  have pc : Price 0 (cov k) := fun i => (pk.apply i).ofK
  refine ⟨q, hq, fun a => ?_⟩
  rw [← offInv_symbol hs (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd))
    hr.ne_zero ell.low.ne_zero (pin a)]
  refine offInv_price ell.g pc hr ell.low (fun i j => ?_)
  have t : Price q (G.mu x * H a i j) := pr i j a
  simpa only [inv_mul_cancel_left₀ ell.mu.ne_zero, neg_zero, zero_add] using ell.mu.inv.mul t

/-- Ellipticity at exact packet price for the restricted Jacobi equation. -/
theorem elliptic [ArcTheory] [FilterTheory] [TransferTheory] [FourierTheory]
    [IntegrationTheory] [GenericTheory] [SW.Theory]
    (bg : Backdrop M G X) (lo : 0 ≤ M) (hi : M ≤ N/2)
    {r : Fin 4} (axis : Low 0 (k r))
    (ell : Price 0 k → ∀ x ∈ disc 0 X, Elliptic G x k)
    {u : MF} (su : ScreenM N u X) (pin : Pinned r u)
    (h : GrabM N u X k p) :
    GrabM N (keepOff r (G.L u)) X k (p - 2*N) := by
  by_contra quiet
  obtain ⟨P, q, hq, lead⟩ := Pole.leadingM h su
  exact lead.low (invert_high bg.valid (ell P.price _ P.center) axis P.price _
    (P.clamp pin) (Pole.symbol_high bg lo (hi.trans_lt P.width.1) su lead.price pin hq quiet))

/-! ### The second variation with one slow insertion -/

variable [PacketTheory]

theorem jet_screen {u : MF} (hn : 0 ≤ N) (su : ScreenM N u X) (d) :
    Screen N (fun x => jet4 u x d) X := by
  cases d with
  | v i j => exact su i j
  | d l i j => exact (su i j).der hn (Pi.single l 1)
  | dd l m i j => exact ((su i j).der hn (Pi.single m 1)).der hn (Pi.single l 1)

theorem jet_grab {u : MF} (hn : 0 ≤ N) (su : ScreenM N u X) {d}
    (h : Grab N (fun x => jet4 u x d) X k p) : ∃ q, GrabM N u X k q := by
  have pr i : Price 0 (Pi.single i 1 : X4) := by
    intro j; by_cases h : j = i <;> simp [h, Price.one]
  cases d with
  | v i j => exact ⟨_, i, j, h⟩
  | d l i j => exact ⟨_, i, j, PacketTheory.der h (su i j) (pr l)⟩
  | dd l m i j =>
    exact ⟨_, i, j, PacketTheory.der
      (PacketTheory.der h ((su i j).der hn (Pi.single m 1)) (pr l)) (su i j) (pr m)⟩

theorem grab_D2 (bg : Backdrop M G X) (lo : 0 ≤ M) (hi : M < N)
    {u v : MF} (su : ScreenM M u X) (sv : ScreenM N v X)
    (h : GrabM N (G.D2 u v) X k p) :
    ∃ q, GrabM N v X k q := by
  obtain ⟨i, j, h⟩ := h
  simp_rw [G.expand_D2] at h
  obtain ⟨a, _, h⟩ := Grab.sum h
  obtain ⟨b, _, h⟩ := Grab.sum h
  have hn := lo.trans hi.le
  have sf := (coeff_screen (Invoice.kernel_B a b i j).recipe bg).times (jet_screen lo su a)
  obtain ⟨_, _, _, _, rfl, _, hf, hg⟩ := h.mul (sf.mono hi.le) (jet_screen hn sv b)
  refine jet_grab hn sv (hg.shift ?_)
  rw [mem_disc, add_sub_cancel_right]
  exact hf.slow sf hi

end

section

/-! ## Zero frequency

A complementary packet tool. A nonzero invariant section integral
forces detection at zero frequency. We also give exact price control.
-/

variable [Zoom] [GenericTheory] [IntegrationTheory]

theorem pave_volume
    {F : X4 → X4 → KC} (hl : Lifts (Function.uncurry F))
    {S : Set X4} (hc : CompactZ S)
    (hs : ∀ x y, F x y ≠ 0 → y ∈ S) (hf : Short F) :
    pave (fun x => ∫ᶻ y, F x y) = ∫ᶻ y, pave (fun x => F x y) := by
  obtain ⟨T, ht, hT⟩ := hf.compact
  let f (s : K) y x := F (section4 x (2*K.pi*s)) y
  have n (s y x) (hn : f s y x ≠ 0) : x ∈ T ∧ y ∈ S :=
    ⟨hT _ (fun e => hn (congrFun e y)), hs _ _ hn⟩
  have hx (s) : (∫ᶻ x, ∫ᶻ y, f s y x) = ∫ᶻ y, ∫ᶻ x, f s y x := by
    refine integralZ_swap (f := fun x y => f s y x) ?_ ?_
    · exact ((liftsOn_section (.fst .id) (.const _)).pair (.snd .id)).post hl
    · exact ⟨_, ht.prod hc, fun _ _ => ⟨trivial, trivial⟩, fun _ _ hn => n _ _ _ hn⟩
  change (∫ᶻ s, (∫ᶻ x, ∫ᶻ y, f s y x) ∂unitZ) =
    ∫ᶻ y, ∫ᶻ s, (∫ᶻ x, f s y x) ∂unitZ
  simp_rw [hx]
  refine integralZ_swap (f := fun s y => ∫ᶻ x, f s y x) ?_ ?_
  · change LiftsOn (fun t : K × X4 => ∫ᶻ x, f t.1 t.2 x) _
    refine LiftsOn.integralZ (f := fun (t : K × X4) x => f t.1 t.2 x) (μ := volumeZ) ?_ ?_
    · exact ((liftsOn_section (.snd .id) (.mul (.const _) (.fst (.fst .id)))).pair
        (.snd (.fst .id))).post hl
    · exact ⟨_, ht, subset_univ _, fun _ _ _ _ hn => (n _ _ _ hn).1⟩
  · refine SupportFamilyZ.uncurry_of_compact ⟨_, hc, subset_univ _, fun s _ y _ hn => ?_⟩
      unitZ.compact_set
    by_contra h
    apply hn
    have e (x) : f s y x = 0 := by_contra fun h' => h (n _ _ _ h').2
    simp only [e, integralZ_zero]

variable [FourierTheory] [ElemTheory]

theorem zero_frequency
    {N : ℝ} (pos : 0 < N) {f : X4 → KC} (hf : Profile 0 f)
    {R : ℝ} (hr : 0 ≤ R) (support : ∀ X, f X ≠ 0 → Price (-R) (X 2))
    {p : ℝ} (bad : ¬Price p (pave f)) :
    ∃ X, Grab N f X 0 (p + R) := by
  obtain ⟨w, w1, w2⟩ := exists_between (show N/2 < N by linarith)
  obtain ⟨q, hq, lo⟩ := not_price_iff.mp bad
  obtain ⟨t, t1, t2⟩ := exists_between (show 4*w < p+4*w-q by linarith)
  obtain ⟨a0, a1, ha0, ha1, ma⟩ := double_spot w t1
  let a := fun x => a1 x * a0 x
  have ha : Spot w 0 a := ha1.mul ha0 le_rfl
  obtain ⟨S, hc, -, haS⟩ := hasCompactSupportZ_iff_bound.mpr (Spot.bounded ha.support)
  let F := fun x y => a y * f (x + y)
  have hl : Lifts (Function.uncurry F) :=
    (LiftsOn.id.snd.post ha.lifts).mul ((LiftsOn.id.fst.add LiftsOn.id.snd).post hf.reg.lifts)
  have hs : ∀ x y, F x y ≠ 0 → y ∈ S :=
    fun _ _ h => haS _ trivial (left_ne_zero_of_mul h)
  have hs' (x) (h : F x ≠ 0) : Price (-R) (x 2) := by
    obtain ⟨y, hy⟩ : ∃ y, F x y ≠ 0 := by
      by_contra! hn
      exact h (funext hn)
    have py := ha.support _ (left_ne_zero_of_mul hy)
    rw [sub_zero] at py
    simpa only [Pi.add_apply, add_sub_cancel_right] using
      (support _ (right_ne_zero_of_mul hy)).sub ((py.apply 2).mono (by linarith))
  let G := fun x => ∫ᶻ y, F x y
  have eq : pave G = pave f * ∫ᶻ y, a y := by
    rw [pave_volume hl hc hs ⟨_, hs'⟩, mul_integral]
    exact integralZ_congr (fun y _ => by
      simp only [F, pave_const_mul, pave_translate hf.reg.lifts hf.short hf.flo.still y]; exact mul_comm ..)
  have ng : ¬Price (p+R+4*w) G := by
    intro hp
    have l : Lifts G :=
      LiftsOn.integralZ (f := F) (μ:=volumeZ) (hl.mono (subset_univ _))
        ⟨_, hc, subset_univ _, fun _ _ _ _ => hs _ _⟩
    have ss x (h : G x ≠ 0) : Price (-R) (x 2) := by
      apply hs'
      intro e
      apply h
      change integralZ _ (F x) = 0
      rw [e]; exact integralZ_zero _
    have h := price_pave l hp ss
    rw [eq] at h
    exact (lo.mul ma) (h.high (by linarith))
  obtain ⟨x, hx⟩ := not_forall.mp ng
  refine ⟨x, w, ⟨w1, w2⟩, x, mem_disc_self, 0, mem_disc_self, _, ha.move x, ?_⟩
  rw [response, scale_price (.mon _), sub_neg_eq_add]
  simp only [smul_zero, zero_dotProduct, neg_zero, KC.phase_zero, mul_one]
  have it : IntegrableZ (F x) volumeZ :=
    ⟨((LiftsOn.const x).pair LiftsOn.id).post hl,
      _, hc, subset_univ _, fun _ _ => hs x _⟩
  have ex : (∫ᶻ y, a (y-x) * f y) = integralZ volumeZ (F x) := by
    refine Eq.trans ?_ (volumeZ_translate (-x) it)
    simp only [F, ← sub_eq_add_neg, add_sub_cancel]
  rwa [ex]

theorem zero_frequency'
    {N : ℝ} (pos : 0 < N) {f : X4 → KC} (hf : Profile 0 f)
    (hne : pave f ≠ 0) :
    ∃ X p, Grab N f X 0 p := by
  obtain ⟨r, hr⟩ := hf.short
  obtain ⟨p, hp⟩ : ∃ p, ¬Price p (pave f) := by
    by_contra! h
    exact hne (zero_of_price h)
  obtain ⟨X, g⟩ := zero_frequency pos hf (le_max_left 0 (-r))
    (fun x hx => (hr x hx).mono (by simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-r)))) hp
  exact ⟨X, _, g⟩

end

section
open scoped ComplexConjugate

/-! ## Dual propagation

A principle for *nonlocal* propagation statements, by duality against
a family of test modes. This will be used

* for characteristic detection in the hard transit (choosing
  characteristic probes, using ellipticity on noncharacteristic grabs);
* to keep the wave front on one oval in the applications with insertions.

Work at a fixed hard slot, already in a site frame. "Tone" includes
a unit support box and width. A response here is pinned with observation
goal zero, solving against another tone, called the source.

We formulate the principle for an arbitrary ray predicate on packets. We
need to detect any grab with a probe:

* a tone with all grabs on the same side of the predicate,
* with a large pairing with the given response,
* itself admitting a controlled response; moreover this response
  has only grabs on-ray if detecting an on-ray grab.

Then an on-ray grab of a response traces back to an on-ray grab of its
source (one link). And pure on-ray sources have pure on-ray responses
(by applying this link also to a response of a probe).
-/

variable [Zoom]

variable {N p q : ℝ} {X k : X4} {u v : MF}

theorem GrabM.mono (h : GrabM N u X k p) (hle : p ≤ q) : GrabM N u X k q :=
  let ⟨i, j, h⟩ := h
  ⟨i, j, h.mono hle⟩

theorem GrabM.zero (h : GrabM N 0 X k p) : False :=
  let ⟨_, _, h⟩ := h; h.zero

theorem GrabM.add (h : GrabM N (u+v) X k p) :
    GrabM N u X k p ∨ GrabM N v X k p := by
  obtain ⟨i, j, h⟩ := h
  simp only [Pi.add_apply, Matrix.add_apply] at h
  exact h.add.imp (fun h => ⟨i, j, h⟩) (fun h => ⟨i, j, h⟩)

theorem GrabM.smul {c : KC} (h : GrabM N (c • u) X k p) (hc : Price q c) :
    GrabM N u X k (p-q) := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨i, j, Grab.scalar h hc⟩

theorem GrabM.neg (h : GrabM N (-u) X k p) : GrabM N u X k p := by
  rw [← neg_one_smul KC u] at h
  simpa only [sub_zero] using h.smul Price.one.neg

theorem GrabM.of_keep {i} (h : GrabM N (keepOff i u) X k p) :
    GrabM N u X k p := by
  obtain ⟨j, l, h⟩ := h
  by_cases e : j = i ∨ l = i
  · simp only [keepOff, Matrix.of_apply, ite_eq_left e] at h
    exact h.zero.elim
  simp only [keepOff, Matrix.of_apply, ite_eq_right e] at h
  exact ⟨j, l, h⟩

def Pure (N : ℝ) (R : X4 → X4 → Prop) (u : MF) : Prop :=
  ∀ {X k p}, Price 0 (X 2) → GrabM N u X k p → R X k

structure Tone {A R : Type} [Zero A] [Arcs A] [Reps A R] [SMul KC A]
    (N : ℝ) (l : Label) (u : X4 → A) : Prop extends Profile l u where
  width : UniformZ N u
  support : ∀ X, u X ≠ 0 → Price 0 (X 2)

/-- Fixed equation in the site frame. -/
structure Port where
  N : ℝ
  l : Label
  G : Rest
  pin : MF

namespace Port
variable (P : Port)

/-- Response `u` to `f`. -/
structure Response (f u : MF) : Prop where
  source : Tone P.N P.l f
  tone : Tone P.N P.l u
  light : Light u
  obs : listen P.pin u = 0
  eqn : ∃ s : KC, keepOff 1 (P.G.L u + f) = s • P.pin

/-- The probe condition, with losses `d` for detection and `e` for
response (`d + e` total). Use any probe and response that work.
Cost on the latter is simply a price for that response field. -/
def Detects (d e : ℝ) (R : X4 → X4 → Prop) : Prop :=
  ∀ ⦃u X k p⦄, Tone P.N P.l u → Light u → Price 0 (X 2) → GrabM P.N u X k p →
    ∃ T v : MF, ¬Price (p+d) (listen T u) ∧
      P.Response T v ∧ Price (-e) v ∧
      Pure P.N (fun Y j => (R Y j ↔ R X k)) T ∧
      (R X k → Pure P.N R v)

variable {P} {f g : MF}

/-- The essential Green identity. -/
theorem swap (law : P.G.CurrentLaw) (hu : P.Response f u) (hv : P.Response g v) :
    listen g u = listen v f := by
  obtain ⟨s, es⟩ := hu.eqn
  obtain ⟨t, et⟩ := hv.eqn
  apply add_left_cancel (a := listen (P.G.L v) u)
  calc
    _ = (0:KC) := by
      rw [← listen_add_left, ← hu.light.listen_keepOff_left, et,
        listen_smul_left, hu.obs, mul_zero]
    _ = _ := by
      rw [← law.listen_L hv.tone.toProfile hu.tone.toProfile hv.light.sym hu.light.sym,
        ← listen_add_right, ← hv.light.listen_keepOff_right, es,
        listen_smul_right, ← conj_listen P.pin v, hv.obs, map_zero, mul_zero]

end Port

variable {l : Label}

theorem Tone.screen (hu : Tone N l u) (X) : ScreenM N u X :=
  fun i j => Screen.of_uniform (hu.width.entry i j) _

theorem Screen.conj {f : X4 → KC} (hf : Screen N f X) :
    Screen N (fun x => conj (f x)) X := by
  let L : KC →ₗ[K] KC := {
    toFun := conj
    map_add' := map_add _
    map_smul' := by intro r x; change star (r • x) = r • star x; rw [star_smul, star_trivial]
  }
  exact ⟨hf.lifts.conj, fun x h => (hf.hol x h).linear L⟩

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [FourierTheory] [PacketTheory]

/-- An expensive pairing forces a matched pair of grabs. -/
theorem overlap
    (pos : 0 < N) (hu : Tone N l u) (hv : Tone N l v)
    (pr : Price q u) (bad : ¬Price p (listen u v)) :
    ∃ X k r, Price 0 (X 2) ∧ GrabM N u X k r ∧ GrabM N v X k (p-q) := by
  have prof : Profile 0 (fun x => EE.pair (bar u x) (v x)) := by
    simpa only [neg_add_cancel] using hu.toProfile.bar.eePair hv.toProfile
  have supp x (h : EE.pair (bar u x) (v x) ≠ 0) : Price (-0) (x 2) := by
    rw [neg_zero]
    exact hv.support x (fun e => h (by rw [e]; simp [EE.pair]))
  obtain ⟨X, h⟩ := zero_frequency pos prof le_rfl supp bad
  rw [add_zero] at h
  obtain ⟨i, _, h⟩ := Grab.sum (show Grab N (fun x => ∑ i, ∑ j,
    conj (u x i j) * v x i j) X 0 p from h)
  obtain ⟨j, _, h⟩ := h.sum
  obtain ⟨k, k', r, s, ek, rfl, a, b⟩ :=
    h.mul (hu.screen X i j).conj (hv.screen X i j)
  have c := a.star
  obtain ⟨Y, hy, hn⟩ := c.point (hu.screen X i j)
  have nz : u Y ≠ 0 := fun h => hn (by rw [h]; exact Price.zero)
  have lt : q < r := lt_of_not_ge fun le => hn ((pr Y i j).mono le)
  obtain rfl : k' = -k := eq_neg_of_add_eq_zero_right ek
  exact ⟨Y, _, _, hu.support Y nz, ⟨i, j, c.rebase hy⟩,
    i, j, (b.rebase hy).mono (by linarith)⟩

namespace Port.Detects

variable {P : Port} {d e : ℝ} {f : MF} {R : X4 → X4 → Prop}

theorem trace (dec : P.Detects d e R) (pos : 0 < P.N) (law : P.G.CurrentLaw)
    (hu : P.Response f u) (hx : Price 0 (X 2))
    (h : GrabM P.N u X k p) (ray : R X k) :
    ∃ Y j, Price 0 (Y 2) ∧ R Y j ∧ GrabM P.N f Y j (p + d + e) := by
  obtain ⟨T, v, bad, hv, pr, -, pure⟩ := dec hu.tone hu.light hx h
  rw [swap law hu hv] at bad
  obtain ⟨Y, j, r, hy, a, b⟩ := overlap pos hv.tone hu.source pr bad
  rw [sub_neg_eq_add] at b
  exact ⟨_, _, hy, pure ray hy a, b⟩

theorem preserves (dec : P.Detects d e R) (pos : 0 < P.N) (law : P.G.CurrentLaw)
    (hu : P.Response f u) (hf : Pure P.N R f) :
    Pure P.N R u := by
  intro X k p hx h
  obtain ⟨T, v, bad, hv, pr, side, -⟩ := dec hu.tone hu.light hx h
  rw [swap law hu hv] at bad
  obtain ⟨Y, j, r, hy, a, b⟩ := overlap pos hv.tone hu.source pr bad
  obtain ⟨Z, l, hz, ray, c⟩ := dec.trace pos law hv hy a (hf hy b)
  exact (side hz c).mp ray

end Port.Detects

end

section

variable [Zoom]
variable {N : ℝ} {l : Label} {p : ℝ} {X k : X4}

theorem Grab.toric [PacketTheory] [ElemTheory] {f : X4 → KC}
    (h : Grab N f X k p) (sf : Screen N f X) (flo : Flo l f) :
    High 0 (k 0 - mon N * l.b) ∧ High 0 (k 1 - mon N * l.q) := by
  have step (i : Fin 4) (c : K)
      (e : ∀ x, Cal.D i f x = (KC.I * (c : KC)) • f x) :
      High 0 (k i - mon N * c) := by
    have pr : Price 0 (Pi.single i 1 : X4) := by
      intro j; by_cases h : j = i <;> simp [h, Price.one]
    rw [← mul_one (k i), ← dotProduct_single]
    refine h.tangent sf pr fun y _ => ?_
    rw [Algebra.smul_def, ← mul_assoc, mul_comm _ KC.I]
    exact e y
  exact ⟨step _ _ flo.D_Y, step _ _ flo.D_U⟩

theorem Tone.axis [PacketTheory] [ElemTheory] {u : MF}
    (hu : Tone N l u) (h : GrabM N u X k p) (low : Low (-N) l.q) :
    Low 0 (k 1) := by
  obtain ⟨i, j, h⟩ := h
  have hk := (h.toric (hu.screen X i j) (hu.flo.entry i j)).2
  intro hi
  have l := (ExactPrice.mon N).low.mul low
  rw [add_neg_cancel] at l
  exact l (by simpa only [sub_sub_cancel] using hi.sub hk)

namespace Port

variable {P : Port} {f u : MF}

/-- Off a cone containing the pin, packets in the restricted
equation must be present in the source. -/
theorem Response.off {R : X4 → X4 → Prop}
    (hu : P.Response f u) (pin : Pure P.N R P.pin) (hx : Price 0 (X 2))
    (h : GrabM P.N (keepOff 1 (P.G.L u)) X k p) (not_ray : ¬R X k) :
    GrabM P.N f X k p := by
  obtain ⟨s, e⟩ := hu.eqn
  rw [keepOff_add] at e
  rw [eq_sub_of_add_eq e, sub_eq_add_neg] at h
  obtain h|h := h.add
  · obtain ⟨q, hq⟩ := exists_price s
    exact (not_ray (pin hx (h.smul hq))).elim
  exact h.neg.of_keep

/-- Port of a solver, after moving to a site. -/
def atSite (N : ℝ) (p : Plane) (y : K) (l : Label) (G : Rest) (Y : MF) : Port where
  N := N
  l := p.retune y l
  G := G.site p y
  pin := keepOff 1 (p.siteDen y Y)

theorem response_site
    {w : ℝ} {p : Plane} (hp : p.Valid w) (law : SiteLaw p)
    {G : Rest} (cov : G.CovarianceLaw) {Y : MF} (pin : Profile l Y)
    {s : KC} (sol : G.Solution l Y f 0 u s) {y : K}
    (source : Tone N (p.retune y l) (p.siteDen y f))
    (target : Tone N (p.retune y l) (p.siteF y u)) :
    (atSite N p y l G Y).Response (p.siteDen y f) (p.siteF y u) := by
  have h := law.light_siteF sol.light y
  refine ⟨source, target, h, ?_, s, ?_⟩
  · change listen (keepOff 1 (p.siteDen y Y)) _ = 0
    rw [h.listen_keepOff_left, ← conj_listen, law.listen_site sol.profile pin, conj_listen,
      sol.obs]
  · change keepOff 1 ((G.site p y).L _ + _) = s • keepOff 1 (p.siteDen y Y)
    have add : p.siteDen y (G.L u + f) = p.siteDen y (G.L u) + p.siteDen y f := by
      funext; simp [Plane.siteDen, mul_add, add_mul]
    have smul : p.siteDen y (s • Y) = s • p.siteDen y Y := by
      funext; simp [Plane.siteDen]
    rw [cov.L_site hp y sol.profile.reg sol.light.sym, ← add,
      ← law.keepOff_siteDen, sol.eqn, smul, keepOff_smul]

end Port

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
