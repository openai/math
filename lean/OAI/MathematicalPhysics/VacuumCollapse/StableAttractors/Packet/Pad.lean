module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRescale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.ThirdPacketLimit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear

/-!
# Buffered symbol boxes as a line calculus

A pad is a testing region with differential costs attached, possibly thinner
than the reciprocal of the costs. We put a line structure on moderate symbols:
there is a uniform growth estimate in the symbol class, plus plot tested
pointwise (all parameter estimates are on the exponent-zero disk). This
keeps the Lipschitz gains in the symbol class even on thin pads.

Here we develop generic tools, including a Picard principle successively
improving symbols on the pad by internal iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance EvRW Price

open Filter Topology

-- Uniform hypotheses for this API (notably [Fintype ι]).

set_option linter.unusedSectionVars false

/-- A region (external) with differential costs by axis.
`thick`: has interior on some power scale at each of its points. -/
structure Pad (K : Scale) (X ι : Type) [NormedAddCommGroup X] where
  cap : ι → ℝ
  cell : ℋ X → Prop
  thick : ∃ d : ℝ, ∀ x y : ℋ X, cell x → K.Bd (-d) (y - x) → cell y

namespace Pad
open scoped Est

variable {K : Scale} {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Axes X ι] [Fintype ι] (R : Pad K X ι)
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Symbol estimates with growth exponent `m`, throughout the pad. -/
@[estimate f -m]
def OK (m : ℝ) (f : ℋ (X → E)) : Prop :=
  ∀ x : ℋ X, R.cell x → K.ASym R.cap m f x

/-- Just the size estimate. -/
@[estimate f -m]
def Cost (m : ℝ) (f : ℋ (X → E)) : Prop :=
  ∀ x : ℋ X, R.cell x → K.Bd m (f x)

def Negl (f : ℋ (X → E)) : Prop :=
  ∀ x : ℋ X, R.cell x → K.Negl (f x)

/-- Moderate in symbol estimates. -/
@[estimate f]
def Modt (f : ℋ (X → E)) : Prop :=
  ∃ m, R.OK m f

/-- Line of symbols, plotting pointwise. -/
@[estimate a -m]
structure Line (m : ℝ) (a : ℋ (ℝ → X → E)) : Prop where
  ok : ∀ t : ℋ ℝ, K.Bd 0 t → R.OK m (a t)
  plot : ∀ x : ℋ X, R.cell x → K.Plot .arc (fun t => a t x)

variable {R} {m n d : ℝ} {f g : ℋ (X → E)} {a b : ℋ (ℝ → X → E)} {x : ℋ X}

theorem nhds (hx : R.cell x) {p : ℋ (X → Prop)}
    (h : ∀ y : ℋ X, R.cell y → Ev (p y)) :
    Ev (∀ᶠ y in 𝓝 x, p y) := by
  obtain ⟨d, hR⟩ := R.thick
  exact Patch.ev_nhds fun y hy => h y (hR x y hx hy)

theorem OK.cost (hf : R.OK m f) : R.Cost m f :=
  fun x hx => by dominance [(hf x hx).val]

theorem OK.modt (hf : R.OK m f) : R.Modt f := ⟨_, hf⟩

@[est_weaken]
theorem OK.mono (hf : R.OK m f) (h : m ≤ n) : R.OK n f :=
  fun x hx => (hf x hx).mono (by dominance)

@[est_weaken]
theorem Cost.mono (hf : R.Cost m f) (h : m ≤ n) : R.Cost n f :=
  fun x hx => (hf x hx).mono h

@[est_weaken]
theorem Line.mono (ha : R.Line m a) (h : m ≤ n) : R.Line n a :=
  ⟨fun t ht => (ha.ok t ht).mono h, ha.plot⟩

theorem OK.congr (hf : R.OK m f)
    (h : ∀ x : ℋ X, R.cell x → Ev (g x = f x)) : R.OK m g :=
  fun x hx => (hf x hx).congr (nhds hx h)

theorem Line.congr (ha : R.Line m a)
    (h : ∀ t : ℋ ℝ, K.Bd 0 t → ∀ x : ℋ X, R.cell x → Ev (b t x = a t x)) :
    R.Line m b :=
  ⟨fun t ht => (ha.ok t ht).congr (h t ht),
   fun x hx => (ha.plot x hx).congr fun t ht => by evt [h t ht x hx] with hh; exact hh.symm⟩

theorem OK.line (hf : R.OK m f) : R.Line m (fun _ => f) :=
  ⟨fun _ _ => hf, fun x hx => .const ⟨_, hf.cost x hx⟩⟩

theorem OK.const {v : ℋ E} (hv : K.Bd m v) : R.OK m (fun _ => v) :=
  fun _ _ => .const (by dominance)

theorem OK.zero : R.OK m (fun _ => (0 : E)) := fun _ _ => .zero
theorem Line.zero : R.Line m (fun _ _ => (0 : E)) := OK.zero.line

theorem Line.scalar {v : ℋ (ℝ → E)}
    (hv : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd m (v t))
    (hp : K.Plot .arc v) : R.Line m (fun t _ => v t) :=
  ⟨fun t ht => .const (hv t ht), fun _ _ => hp⟩

theorem Line.param : R.Line 0 (fun t _ => t) :=
  Line.scalar (fun _ ht => ht) (K.plot_id .arc)

/-! ## Algebra of symbols; algebra of lines -/

namespace OK

variable {u v : ℋ (X → E)}

@[est]
theorem neg (hu : R.OK m u) : R.OK m (fun x => -u x) :=
  fun x hx => (hu x hx).neg

theorem add (hu : R.OK m u) (hv : R.OK m v) : R.OK m (fun x => u x + v x) :=
  fun x hx => (hu x hx).add (hv x hx)

@[est]
theorem addMax (hu : R.OK m u) (hv : R.OK n v) : R.OK (max m n) (fun x => u x + v x) :=
  (hu.mono (le_max_left _ _)).add (hv.mono (le_max_right _ _))

theorem sub (hu : R.OK m u) (hv : R.OK m v) : R.OK m (fun x => u x - v x) :=
  fun x hx => (hu x hx).sub (hv x hx)

@[est]
theorem subMax (hu : R.OK m u) (hv : R.OK n v) : R.OK (max m n) (fun x => u x - v x) :=
  (hu.mono (le_max_left _ _)).sub (hv.mono (le_max_right _ _))

theorem prodMk {v : ℋ (X → F)} (hu : R.OK m u) (hv : R.OK m v) :
    R.OK m (fun x => (u x, v x)) :=
  fun x hx => (hu x hx).prodMk (hv x hx)

@[est]
theorem prodMkMax {v : ℋ (X → F)} (hu : R.OK m u) (hv : R.OK n v) :
    R.OK (max m n) (fun x => (u x, v x)) :=
  (hu.mono (le_max_left _ _)).prodMk (hv.mono (le_max_right _ _))

@[est]
theorem smul {u : ℋ (X → ℝ)} {v : ℋ (X → E)} (hu : R.OK m u) (hv : R.OK n v) :
    R.OK (m + n) (fun x => u x • v x) :=
  fun x hx => ((hu x hx).smul (hv x hx)).mono (by dominance)

@[est]
theorem clm (hu : R.OK m u) (A : E →L[ℝ] F) : R.OK m (fun x => A (u x)) :=
  fun x hx => (hu x hx).clm A

@[est]
theorem bilinear {v : ℋ (X → F)} (hu : R.OK m u) (hv : R.OK n v) (A : E →L[ℝ] F →L[ℝ] G) :
    R.OK (m + n) (fun x => A (u x) (v x)) :=
  fun x hx => ((hu x hx).bilinear (hv x hx) A).mono (by dominance)

end OK

namespace Line

variable {u v : ℋ (ℝ → X → E)}

@[est]
theorem neg (hu : R.Line m u) : R.Line m (fun t x => -u t x) :=
  ⟨fun t ht => (hu.ok t ht).neg,
   fun x hx => (hu.plot x hx).neg⟩

theorem add (hu : R.Line m u) (hv : R.Line m v) : R.Line m (fun t x => u t x + v t x) :=
  ⟨fun t ht => (hu.ok t ht).add (hv.ok t ht),
   fun x hx => (hu.plot x hx).add (hv.plot x hx)⟩

@[est]
theorem addMax (hu : R.Line m u) (hv : R.Line n v) :
    R.Line (max m n) (fun t x => u t x + v t x) :=
  (hu.mono (le_max_left _ _)).add (hv.mono (le_max_right _ _))

theorem sub (hu : R.Line m u) (hv : R.Line m v) : R.Line m (fun t x => u t x - v t x) :=
  ⟨fun t ht => (hu.ok t ht).sub (hv.ok t ht),
   fun x hx => (hu.plot x hx).sub (hv.plot x hx)⟩

@[est]
theorem subMax (hu : R.Line m u) (hv : R.Line n v) :
    R.Line (max m n) (fun t x => u t x - v t x) :=
  (hu.mono (le_max_left _ _)).sub (hv.mono (le_max_right _ _))

theorem prodMk {v : ℋ (ℝ → X → F)} (hu : R.Line m u) (hv : R.Line m v) :
    R.Line m (fun t x => (u t x, v t x)) :=
  ⟨fun t ht => (hu.ok t ht).prodMk (hv.ok t ht),
   fun x hx => (hu.plot x hx).prodMk (hv.plot x hx)⟩

@[est]
theorem prodMkMax {v : ℋ (ℝ → X → F)} (hu : R.Line m u) (hv : R.Line n v) :
    R.Line (max m n) (fun t x => (u t x, v t x)) :=
  (hu.mono (le_max_left _ _)).prodMk (hv.mono (le_max_right _ _))

@[est]
theorem smul {u : ℋ (ℝ → X → ℝ)} {v : ℋ (ℝ → X → E)} (hu : R.Line m u) (hv : R.Line n v) :
    R.Line (m + n) (fun t x => u t x • v t x) :=
  ⟨fun t ht => (hu.ok t ht).smul (hv.ok t ht),
   fun x hx => (hu.plot x hx).smul (hv.plot x hx)⟩

@[est]
theorem clm (hu : R.Line m u) (A : E →L[ℝ] F) : R.Line m (fun t x => A (u t x)) :=
  ⟨fun t ht => (hu.ok t ht).clm A,
   fun x hx => (hu.plot x hx).clm (L := fun [Cur] => A) (by dominance)⟩

@[est]
theorem bilinear {v : ℋ (ℝ → X → F)} (hu : R.Line m u) (hv : R.Line n v) (A : E →L[ℝ] F →L[ℝ] G) :
    R.Line (m + n) (fun t x => A (u t x) (v t x)) :=
  ⟨fun t ht => (hu.ok t ht).bilinear (hv.ok t ht) A,
   fun x hx => (hu.plot x hx).bilinear (hv.plot x hx) (L := fun [Cur] => A) (by dominance)⟩

end Line

/-! ## Differential bounds; Lipschitz along lines -/

theorem upper (R : Pad K X ι) : ∃ d, ∀ i, R.cap i ≤ d := by
  obtain ⟨d, hd⟩ := (Set.finite_range R.cap).bddAbove
  exact ⟨d, fun i => hd (Set.mem_range_self i)⟩

theorem OK.rough (h : R.OK m f) (hx : R.cell x) (hd : ∀ i, R.cap i ≤ d) :
    K.Sym d m f x :=
  (h x hx).cost (fun i => by dominance [hd i])

/-- Coordinate derivatives still plot: use thickness and interpolation. -/
theorem Line.plot_pds (ha : R.Line m a) (hx : R.cell x) (w : List ι) :
    K.Plot .arc (fun t => pds w (a t) x) := by
  obtain ⟨d, hR⟩ := R.thick
  obtain ⟨d', hd⟩ := R.upper
  apply Scale.plot_local_pds (d := d) (d₀ := d') (b₀ := m)
  · exact fun t ht y hy => (ha.ok t ht).rough (hR x y hx hy.bd) hd
  · exact fun y hy => ha.plot y (hR x y hx hy.bd)

@[est]
theorem OK.pd (hf : R.OK m f) (i : ι) : R.OK (m + R.cap i) (pd i f) :=
  fun x hx => ((hf x hx).pd i le_top).mono (by dominance)

@[est]
theorem Line.pd (ha : R.Line m a) (i : ι) :
    R.Line (m + R.cap i) (fun t => pd i (a t)) :=
  ⟨fun t ht => (ha.ok t ht).pd i, fun _ hx => ha.plot_pds hx [i]⟩

lemma cap_rpow (K : Scale) [Cur] (c : ι → ℝ) (w : List ι) :
    (w.map (fun i => K.val ^ c i)).prod = K.val ^ (w.map c).sum := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, Real.rpow_add K.pos]

theorem OK.bd (hf : R.OK m f) (hx : R.cell x) (w : List ι) :
    K.Bd (m + (w.map R.cap).sum) (pds w f x) := by
  have h := (hf x hx).bound w le_top
  simp only [cap_rpow] at h
  dominance

theorem ok_of_bd (hu : ∀ x : ℋ X, R.cell x → UCAt ⊤ f x)
    (h : ∀ x : ℋ X, R.cell x → ∀ w : List ι,
      K.Bd (m + (w.map R.cap).sum) (pds w f x)) : R.OK m f := by
  intro x hx
  refine ⟨hu x hx, fun w _ _ => ?_⟩
  simp only [cap_rpow]
  dominance [h x hx w]

theorem OK.d_sub (hf : R.OK m f) (hg : R.OK n g) (hx : R.cell x) (w : List ι) :
    Ev (pds w (fun y => f y - g y) x = pds w f x - pds w g x) := by
  evt [(hf x hx).uc w.length le_top, (hg x hx).uc w.length le_top] with h₁ h₂
  exact pds_sub w h₁ h₂

/-- Lipschitz *in symbol estimates* (including on thin pads). -/
theorem Line.lip {s t : ℋ ℝ} (ha : R.Line m a)
    (hs : K.Bd 0 s) (ht : K.Bd 0 t) (h : K.Bd d (s - t)) :
    R.OK (m + d) (fun x => a s x - a t x) := by
  have hu := (ha.ok s hs).sub (ha.ok t ht)
  refine ok_of_bd (fun x hx => (hu x hx).uc) ?_
  intro x hx w
  evrw [(ha.ok s hs).d_sub (ha.ok t ht) hx w]
  rw [add_right_comm]
  exact (ha.plot_pds hx w).lip (fun r hr => (ha.ok r hr).bd hx w) hs ht h

theorem Line.lip_zero {s : ℋ ℝ} (ha : R.Line m a)
    (hs : K.Bd d s) (hd : d ≤ 0) :
    R.OK (m + d) (fun x => a s x - a 0 x) :=
  ha.lip (hs.mono hd) (by dominance) (by simpa)

/-! ## Upgrading growth and cost -/

/-- The pad contains the test box generated by its own cap. -/
def Round (R : Pad K X ι) : Prop :=
  ∀ x y : ℋ X, R.cell x → K.FineBox R.cap (y - x) → R.cell y

/-- If the pad is wide enough, smallness at the level of values implies smallness
in symbol estimates. -/
theorem Cost.renew (hf : R.Cost m f) (hr : R.Round) (h : R.Modt f) :
    R.OK m f := by
  obtain ⟨d, hd⟩ := R.upper
  obtain ⟨n, hn⟩ := h
  intro x hx
  refine Scale.asym_of_plot (fun y hy => hn.rough (hr x y hx hy) hd)
    (fun y hy => hf y (hr x y hx hy)) ?_
  intro y v hy hv
  exact Scale.plot_shift_box (fun z hz => hn z (hr y z (hr x y hx hy) hz)) hv

def tune (R : Pad K X ι) (c : ι → ℝ) : Pad K X ι := { R with cap := c }

theorem OK.tune (hf : R.OK m f) {c : ι → ℝ} (hc : ∀ i, R.cap i ≤ c i) :
    (R.tune c).OK m f := by
  intro x hx
  change K.ASym c m f x
  exact (hf x hx).cost (fun i => by dominance [hc i])

/-- Very rough symbol estimate. -/
def Rough (R : Pad K X ι) (f : ℋ (X → E)) : Prop :=
  ∃ c, (R.tune c).Modt f

theorem Modt.rough (hf : R.Modt f) : R.Rough f := ⟨R.cap, hf⟩

/-- If we can approximate by symbols with good bounds, with arbitrary accuracy
at value level, we solve for the same bounds. For each derivative, get the estimate
via one close enough approximant: control the error using `Cost.renew` at rough
slope `d` (ensuring a round pad). -/
theorem Rough.of_approx (hf : R.Rough f)
    (h : ∀ e, ∃ g : ℋ (X → E), R.OK m g ∧ R.Cost e (fun x => f x - g x)) :
    R.OK m f := by
  obtain ⟨c, n, hf⟩ := hf
  obtain ⟨d₁, hd₁⟩ := (R.tune c).upper
  obtain ⟨d₂, hd₂⟩ := R.upper
  obtain ⟨d₃, hd₃⟩ := R.thick
  let d := max d₁ (max d₂ d₃)
  let Q := R.tune (fun _ => d)
  have hf' : Q.OK n f := hf.tune (fun i => le_trans (hd₁ i) (le_max_left _ _))
  have hr : Q.Round := by
    intro x y hx hy
    change K.FineBox (fun _ => d) _ at hy
    exact hd₃ x y hx (hy.fine.bd.mono (by dsimp [d]; price))
  refine ok_of_bd (fun x hx => (hf x hx).uc) ?_
  intro x hx w
  let s := m + (w.map R.cap).sum
  obtain ⟨g, hg, he⟩ := h (s - (w.map Q.cap).sum)
  have hg' : Q.OK m g := hg.tune (fun i => le_trans (hd₂ i) (by dsimp [d]; price))
  have hm := (hf'.subMax hg').modt
  change Q.Cost (s - (w.map Q.cap).sum) (fun x => f x - g x) at he
  have hb := (Cost.renew (R := Q) he hr hm).bd hx w
  rw [sub_add_cancel] at hb
  evrw [hf'.d_sub hg' hx w] at hb
  simpa only [sub_add_cancel] using hb.add (hg.bd hx w)

theorem Rough.of_negl (hf : R.Rough f) (h : R.Negl f) : R.OK m f := by
  refine hf.of_approx fun e => ⟨_, .zero, ?_⟩
  intro x hx
  simpa only [sub_zero] using (h x hx e)

theorem Modt.of_negl (hf : R.Modt f) (h : R.Negl f) : R.OK m f :=
  hf.rough.of_negl h

/-! ## A smooth limit operation

For a succession of improvements with a prescribed linear rate. The reconstruction
length is set by an a priori upper bound on pad thickness exponent and cap. All
ingredients of the operation are internal (the rate, like the length, has to be
fixed in advance).
-/

/-- Conditions for reconstruction at scale `k = K ^ s`: slope at most `s`,
pad thick on that scale. (Reconstruction takes place on *much* finer scale.) -/
structure Width (R : Pad K X ι) (s : ℝ) : Prop where
  cap : ∀ i, R.cap i ≤ s
  thick : ∀ x y : ℋ X, R.cell x → K.Bd (-s) (y - x) → R.cell y

variable {k : Scale} {s : ℝ}

theorem asym_power (hp : K.Powers s k) (c : ι → ℝ) :
    k.ASym (fun i => c i / s) (m / s) f x ↔ K.ASym c m f x := by
  have he [Cur] (v : ℝ) : k.val ^ (v / s) = K.val ^ v := by
    rw [hp.pow, mul_div_cancel₀ _ hp.pos.ne']
  constructor
  · intro h
    refine ⟨h.uc, fun w hw _ => ?_⟩
    simpa only [he] using hp.dom.mp (h.bound w hw)
  · intro h
    refine ⟨h.uc, fun w hw _ => hp.dom.mpr ?_⟩
    simpa only [he] using h.bound w hw

section
variable [CompleteSpace E]

theorem Width.recon (hw : R.Width s) (hp : K.Powers s k)
    (h : ∀ e, ∃ g : ℋ (X → E), R.OK m g ∧ R.Cost e (fun x => f x - g x)) :
    R.OK m (k.recon f) ∧ R.Negl (fun x => k.recon f x - f x) := by
  suffices ∀ x : ℋ X, R.cell x → K.ASym R.cap m (k.recon f) x ∧
      K.Negl (k.recon f x - f x) from
    ⟨fun x hx => (this x hx).1, fun x hx => (this x hx).2⟩
  intro x hx
  rw [← hp.negl, ← asym_power hp]
  apply Scale.recon_of_approx_box _ (by norm_num : (1 : ℝ) < 10000)
  · intro a
    obtain ⟨g, hg, he⟩ := h (s * a)
    refine ⟨g, fun y hy => ?_⟩
    have hy' := hw.thick x y hx (by simpa using hp.bd.mp hy.bd)
    exact ⟨(asym_power hp _).mpr (hg y hy'), hp.bd.mpr (he y hy')⟩
  · exact fun i => (div_lt_iff₀ hp.pos).mpr (by price [hp.pos, hw.cap i])

/-- Internal limit (in powers) of symbols, assuming sufficiently fast convergence. -/
def limit (K k : Scale) (M d : ℝ) [Cur] (u : ℕ → X → E) : X → E :=
  k.recon (fun x => K.iterLim (fun i => M - d * i) (fun i => u i x))

lemma late (M a : ℝ) (hd : 0 < d) (i : ℕ) : ∃ j ≥ i, M - d * j ≤ a := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - a) / d)
  exact ⟨i + n, Nat.le_add_right _ _, by push_cast; price⟩

structure Stair (R : Pad K X ι) (m d : ℝ) (u : ℋ (ℕ → X → E)) : Prop where
  pos : 0 < d
  ok (i : ℕ) : R.OK m (u i)
  step (i : ℕ) : R.OK (m - d * i) (fun x => u (i + 1) x - u i x)

variable {u : ℋ (ℕ → X → E)} {M : ℝ}

theorem Stair.pair (h : R.Stair m d u) {i j : ℕ} (hij : i ≤ j) :
    R.OK (m - d * i) (fun x => u j x - u i x) := by
  induction j, hij using Nat.le_induction with
  | base => simp only [sub_self]; exact .zero
  | succ j hj ih =>
    have hij : m - d * j ≤ m - d * i :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) h.pos.le) _
    simpa only [sub_add_sub_cancel] using ((h.step j).mono hij).add ih

theorem Stair.limit_ok (h : R.Stair m d u) (hM : m ≤ M) (hw : R.Width s) (hp : K.Powers s k) :
    R.OK m (limit K k M d u) ∧
    ∀ i : ℕ, R.OK (m - d * i) (fun x => limit K k M d u x - u i x) := by
  let v : ℋ (X → E) := fun x => K.iterLim (fun i => M - d * i) (fun i => u i x)
  have hv (i : ℕ) : R.Cost (M - d * i) (fun x => v x - u i x) :=
    fun x hx => K.iterLim_linear (f := fun j => u j x) M h.pos
      (fun j => ((h.step j).cost x hx).mono (by price)) i
  obtain ⟨ok, neg⟩ := hw.recon hp (m := m) (f := v) (fun e => by
    obtain ⟨i, _, hi⟩ := late M e h.pos 0
    exact ⟨_, h.ok i, (hv i).mono hi⟩)
  refine ⟨ok, fun i => ((ok.sub (h.ok i)).modt.rough).of_approx ?_⟩
  intro e
  obtain ⟨j, hij, hj⟩ := late M e h.pos i
  refine ⟨_, h.pair hij, fun x hx => ?_⟩
  simpa only [sub_sub_sub_cancel_right, sub_add_sub_cancel] using
    (neg x hx e).add ((hv j).mono hj x hx)

end

/-! ## Line-preserving operations are Lipschitz; Picard -/

/-- An operation taking lines to lines, with output growth bound `n` for
input bound `m`. -/
def Works (R : Pad K X ι) (m n : ℝ) (T : ℋ ((X → E) → X → F)) : Prop :=
  ∀ a : ℋ (ℝ → X → E), R.Line m a → R.Line n (fun t => T (a t))

section
variable {T : ℋ ((X → E) → X → F)}

theorem Works.ok (h : R.Works m n T) (hf : R.OK m f) : R.OK n (T f) :=
  (h _ hf.line).ok 0 (by dominance)

theorem Works.lip (h : R.Works m n T)
    (hf : R.OK m f) (hg : R.OK (m + d) (fun x => g x - f x)) (hd : d ≤ 0) :
    R.OK (n + d) (fun x => T g x - T f x) := by
  let a : ℋ (ℝ → X → E) :=
    fun t x => f x + t • (K.val ^ d)⁻¹ • (g x - f x)
  have ha : R.Line m a := hf.line.add <|
    (Line.param.smul ((OK.const (m := -d) (by dominance)).smul hg).line).mono (by price)
  have hs : K.Bd d (K.val ^ d) := by dominance
  have e [Cur] : a (K.val ^ d) = g := by
    funext x
    simp [a, smul_smul, (Real.rpow_pos_of_pos K.pos d).ne']
  have z [Cur] : a 0 = f := by funext x; simp [a]
  simpa only [e, z] using (h a ha).lip_zero hs hd

end

def iter (T : (X → E) → X → E) : ℕ → X → E
  | 0 => fun _ => 0
  | n + 1 => T (iter T n)

variable {T : ℋ ((X → E) → X → E)}

theorem Works.iter_stair (h : R.Works (m + d) m T) (hd : 0 < d) :
    R.Stair m d (iter T) := by
  have hu (i : ℕ) : R.OK m (iter T i) := by
    induction i with
    | zero => exact OK.zero
    | succ i ih => exact h.ok (ih.mono (by price))
  refine ⟨hd, hu, fun i => ?_⟩
  induction i with
  | zero => simpa using (hu 1).sub (hu 0)
  | succ i ih =>
    let r := -d - d * i
    have hr : r ≤ 0 := by dsimp [r]; price
    exact (h.lip ((hu i).mono (by price))
      (ih.mono (by dsimp [r]; price)) hr).mono (by dsimp [r]; push_cast; price)

variable [CompleteSpace E] {M : ℝ}

/-- Picard solution for `Works` with `n < m`. -/
def solve (K k : Scale) (M d : ℝ) [Cur] (T : (X → E) → X → E) : X → E :=
  limit K k M d (iter T)

theorem Works.solve_eq (h : R.Works (m + d) m T) (hd : 0 < d)
    (hM : m ≤ M) (hw : R.Width s) (hp : K.Powers s k) :
    R.Negl (fun x => solve K k M d T x - T (solve K k M d T) x) := by
  let u : ℋ (X → E) := solve K k M d T
  intro x hx e
  obtain ⟨i, _, hi⟩ := late m e hd 0
  have hu := h.iter_stair hd
  obtain ⟨_, rate⟩ := hu.limit_ok hM hw hp
  have e₁ : K.Bd e (u x - iter T (i + 1) x) :=
    ((rate (i + 1)).cost x hx).mono (by push_cast; price)
  have e₂ : K.Bd e (T u x - iter T (i + 1) x) :=
    ((h.lip (d := -(d * i)) ((hu.ok i).mono (by price))
      ((rate i).mono (by price)) (by price)).cost x hx).mono (by price)
  simpa only [sub_sub_sub_cancel_right] using e₁.sub e₂

end Pad

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℝ}

/-! ## Taylor through first order -/

namespace Pad

variable {K : Scale} {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Axes X ι] [Fintype ι] {R : Pad K X ι}
    {a : ℋ (ℝ → X → E)} {s : ℋ ℝ} {e : ℝ}

variable {f g : ℋ (X → E)}

theorem Modt.sub (hf : R.Modt f) (hg : R.Modt g) : R.Modt (fun x => f x - g x) := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  exact (hf.subMax hg).modt

theorem OK.like (hf : R.OK m f) (hg : R.Modt g)
    (h : R.Negl (fun x => f x - g x)) : R.OK m g := by
  simpa only [sub_sub_cancel] using hf.sub ((hf.modt.sub hg).of_negl h)

theorem Line.coeff (ha : R.Line m a) (j : ℤ) : R.OK m (K.pcoeff .arc a j) :=
  fun x hx => Scale.sym_pcoeff (K := K) (m := .arc) (fun t ht => ha.ok t ht x hx) j

theorem Line.linear (ha : R.Line m a) (hs : K.Bd e s) (he : e ≤ 0) :
    R.OK (m + 2 * e) (fun x => a s x - a 0 x - s • K.pcoeff .arc a 1 x) := by
  have u := ha.ok s (hs.mono he)
  have v := ha.ok 0 (by dominance)
  have r := ha.coeff 1
  have b := (OK.const hs).smul r
  refine ok_of_bd (fun x hx => ((u.sub v).subMax b x hx).uc) ?_
  intro x hx w
  have e₁ : Ev (pds w (fun y => s • K.pcoeff .arc a 1 y) x =
      s • pds w (K.pcoeff .arc a 1) x) := by
    evt [(r x hx).uc w.length le_top] with hr
    exact pds_clm (s • ContinuousLinearMap.id ℝ E) w hr
  have e₂ := Scale.pds_pcoeff (K := K) (m := .arc) (fun t ht => (ha.ok t ht x hx).uc) 1 w le_top
  evrw [(u.sub v).d_sub b hx w, u.d_sub v hx w, e₁, e₂]
  rw [add_right_comm]
  exact (ha.plot_pds hx w).linear (fun t ht => (ha.ok t ht).bd hx w) hs he

/-- Line of symbols, but on the disk of radius exponent `L`. -/
def Disk (R : Pad K X ι) (L m : ℝ) (a : ℋ (ℝ → X → E)) : Prop :=
  ∀ u : ℋ ℝ, K.Bd L u → R.Line m (fun t => a (t * u))

namespace Disk

variable {L : ℝ} (ha : R.Disk L m a)

include ha

theorem line (hL : 0 ≤ L) : R.Line m a := by simpa using ha 1 (by dominance)

theorem mono (hm : m ≤ n) : R.Disk L n a := fun u hu => (ha u hu).mono hm

theorem ok (hs : K.Bd L s) : R.OK m (a s) := by simpa using (ha s hs).ok 1 (by dominance)

theorem large : R.Line m (fun t => a (t * (K.val ^ L))) := ha _ (by dominance)

theorem lip (hs : K.Bd e s) (he : e ≤ L) :
    R.OK (m + (e - L)) (fun x => a s x - a 0 x) := by
  have hv : K.Bd (e - L) (s / K.val ^ L) := by dominance
  have hn [Cur] : K.val ^ L ≠ 0 := (Real.rpow_pos_of_pos K.pos L).ne'
  simpa [hn] using ha.large.lip_zero hv (by price)

theorem slope (hL : 0 ≤ L) :
    ∃ q : ℋ (X → E), R.OK (m - L) q ∧
    R.Negl (fun x => K.pcoeff .arc a 1 x - q x) ∧
    ∀ {e : ℝ} {s : ℋ ℝ}, K.Bd e s → e ≤ L →
      R.OK (m + 2 * (e - L)) (fun x => a s x - a 0 x - s • q x) := by
  have hn [Cur] : K.val ^ L ≠ 0 := (Real.rpow_pos_of_pos K.pos L).ne'
  have hb : K.Bd (-L) (K.val ^ L)⁻¹ := by dominance
  refine ⟨_, ((OK.const hb).smul (ha.large.coeff 1)).mono (by price), ?_, ?_⟩
  · intro x hx
    have hc := (ha.large.plot x hx).pcoeff_comp_mul (hb.mono (by price)) 1
    have he [Cur] (t : ℝ) : ((K.val ^ L)⁻¹ * t) * (K.val ^ L) = t := by
      rw [mul_right_comm, inv_mul_cancel₀ hn, one_mul]
    simpa only [he, zpow_one, Scale.pcoeff_apply] using hc
  · intro e s hs he
    have hv : K.Bd (e - L) (s / K.val ^ L) := by dominance
    simpa [smul_smul, ← div_eq_mul_inv, hn] using
      ha.large.linear hv (by price)

theorem coeff_one (hL : 0 ≤ L) : R.OK (m - L) (K.pcoeff .arc a 1) := by
  obtain ⟨q, hq, hn, _⟩ := ha.slope hL
  apply hq.like ((ha.line hL).coeff 1).modt
  intro x hx e
  simpa using (hn x hx e).neg

theorem linear (hL : 0 ≤ L) (hs : K.Bd e s) (he : e ≤ L) :
    R.OK (m + 2 * (e - L)) (fun x => a s x - a 0 x - s • K.pcoeff .arc a 1 x) := by
  obtain ⟨q, hq, hn, h⟩ := ha.slope hL
  have h₁ := ((ha.coeff_one hL).modt.sub hq.modt).of_negl (m := m + 2 * (e - L) - e) hn
  have h₂ := ((OK.const hs).smul h₁).mono (show e + _ ≤ m + 2 * (e - L) by price)
  simpa only [smul_sub, sub_sub_sub_cancel_right] using (h hs he).sub h₂

end Disk
end Pad

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
