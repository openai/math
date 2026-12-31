module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp.Warp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore

/-!
# Prices, tariffs and periodic envelopes for Warp

The vocabulary setting up both the graph construction (`WarpMotor`)
and the transformed estimates (`WarpSharp`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp

set_option autoImplicit false

open scoped Dominance EO PD Price
open scoped Accelerate FastAdditive

open Gauge Set Filter Topology

/-! ## Symbol helpers -/

/-- Difference of compositions for a shift parallel to one axis. -/
lemma comp_gap {G : Gauge} {k : ℕ∞} {E I D J : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I] [Fintype I]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D J] [Fintype J]
    {x : ℋ E} {c : ℋ (I → ℝ)} {d : ℋ (J → ℝ)} {r s u : ℋ ℝ}
    {f : ℋ (D → ℝ)} {a b : ℋ (E → D)} {φ : ℋ (E → ℝ)}
    (ha : G.Fits k a x c d) (hb : G.Fits k b x c d)
    (i : J) (hφ : G.Sym k φ x c u) (hi : ∀ [Cur] z, a z - b z = φ z • axis D i)
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      G.Sym (k+1) f (b x + t • (a x - b x)) d s)
    (hs : G.Dom (u * (s * d i)) r) :
    G.Sym k (fun z => f (a z) - f (b z)) x c r := by
  classical
  refine sym_comp_sub (s := s) (e := fun j => if j = i then u else 0) ?_ ha hb ?_ ?_
  · intro y hy
    simp only [segment_eq_image', mem_image] at hy
    obtain ⟨t, ht⟩ := Ev.exists_iff.mp hy
    have h := (hf t (ht.mono And.left)).drift
    refine ⟨fun n hn => ?_, fun w hn hw hm => (h.bound w hn hw hm).congr ?_⟩
    · evt [ht, h.uc n hn] with ht h; rwa [← ht.2]
    · evt [ht] with ht; rw [ht.2]
  · intro j
    by_cases hj : j = i
    · simpa [hi, Axes.coord_axis, hj] using hφ
    · simp only [hi, map_smul, Axes.coord_axis, hj, ↓reduceIte, smul_eq_mul, mul_zero]
      exact .const .zero
  · intro j
    by_cases hj : j = i
    · simpa [hj] using hs
    · simp only [hj, ↓reduceIte, zero_mul]
      exact .zero

/-- Buy size for positive-order derivatives by increasing costs. -/
lemma sharpen {G : Gauge} {k : ℕ∞} {E I F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E → F)} {x : ℋ E} {c d : ℋ (I → ℝ)} {a b : ℋ ℝ}
    (hf : G.Sym k f x c a)
    (hx : G.Dom (f x) b)
    (hd : ∀ i, G.Dom (c i) (d i) ∧ G.Dom (a * c i) (b * d i)) :
    G.Sym k f x d b := by
  refine Drift.sym ⟨hf.uc, ?_⟩ hx
  rintro (_ | ⟨i, w⟩) hw hn -
  · exact (hw rfl).elim
  refine (hf.drift.bound _ hw hn).trans ?_
  simpa [← mul_assoc] using (hd i).2.mul (Dom.list_prod w fun i _ => (hd i).1)

/-! ## Panel arithmetic -/

open Opt.Frame

variable {K : Scale} {p : ℋ Panel} {k : ℕ∞} {x : ℋ (X 4)}

/-- Our sharp hypotheses; k denotes the final output order throughout.
Currency for arithmetic below will grow from `Margin` (no dependence on x)
to `Wallet` (with basepoint x), then further in `WarpMotor`. -/
structure Setup (K : Scale) (p : ℋ Panel) (k : ℕ∞) : Prop
    extends Ready K p (k+8) where
  first : 1 ≤ k
  margin : K.g.Dom (p.R ^ 1000 * p.ℓ) 1

lemma Valid.self_service {p : Panel} (h : Valid p) {x} (hx : x ∈ p.target) :
    x ∈ service p x := by
  have : 0 < p.R := lt_of_lt_of_le zero_lt_one h.pos.2.2.1
  exact ⟨⟨(h.start x hx).le, le_rfl⟩, by simpa using this.le, by simpa using this.le⟩

lemma Valid.sub {p : Panel} (h : Valid p) : p.target ⊆ p.dom :=
  fun x hx => h.fits x hx (h.self_service hx)

lemma Valid.open_dom {p : Panel} (h : Valid p) : IsOpen p.dom := h.act.open_dom

namespace Setup

abbrev Margin (K : Scale) (p : ℋ Panel) :=
  Ev (0 < p.ℓ) ∧ Ev (0 < p.R) ∧ ¬ K.g.Dom p.R 1 ∧
    K.g.Dom (p.R ^ 1000 * p.ℓ) 1

variable (h : Setup K p k)
include h

lemma dom (hx : Ev (x ∈ p.target)) : Ev (x ∈ p.dom) := by
  evt [h.valid, hx] with hv hx; exact hv.sub hx

lemma limits : Margin K p :=
  ⟨h.valid.mono fun hv => hv.pos.1,
    h.valid.mono fun hv => lt_of_lt_of_le zero_lt_one hv.pos.2.2.1,
    h.r, h.margin⟩

abbrev Wallet (K : Scale) (p : ℋ Panel) (x : ℋ (X 4)) :=
  Margin K p ∧ Ev (0 < p.d x) ∧ K.g.Dom (p.d x) 1 ∧
    Ev (0 < b p x) ∧ Ev (p.ℓ ≤ b p x) ∧ Ev (b p x ≤ 1)

lemma wallet (hx : Ev (x ∈ p.dom)) : Wallet K p x :=
  ⟨h.limits, by evt [h.valid, hx] with hv hx; exact (hv.scales x hx).2.2,
    (h.gain x hx).1,
    h.valid.mono fun hv => by unfold b; price! [hv.pos],
    h.valid.mono fun hv => by unfold b; price! [hv.pos],
    h.valid.mono fun _ => min_le_left _ _⟩

lemma cash (hx : Ev (x ∈ p.target)) : Wallet K p x := h.wallet (h.dom hx)

end Setup

lemma unit_u (p : Pack) : unit p 0 = fun _ => 1 := rfl
lemma unit_t (p : Pack) : unit p 1 = fun _ => 1 := rfl
lemma unit_y (p : Pack) (i) : unit p (screen i) = fun x => p.T (x 1) i := by
  funext x; simp [screen.eq_succ, unit]

lemma Setup.unit_val (h : Setup K p k) (hx : Ev (x ∈ p.dom)) (i) :
    Ev (0 < Frame.unit p i x) ∧ K.g.Dom (Frame.unit p i x) 1 := by
  cases i using Axial.frameCases with
  | e i =>
    simp only [unit_y]
    refine ⟨?_, ((h.gain x hx).2 i).2.2⟩
    evt [h.valid, hx] with hv hx; exact (hv.scales x hx).2.1 i
  | _ => exact ⟨by evt []; exact zero_lt_one, .refl⟩

lemma continuous_b (p : Pack) : Continuous (b p) := by
  unfold b
  fun_prop

@[price_unfold] def ycost (p : Panel) (x : X 4) := p.R ^ 3 / b p x

abbrev Wide := X 4 × ℝ

/-- Prices (reciprocal widths). Same prices on both parts of all
envelopes. Larger than the input costs by a factor R². -/
def price (p : Panel) (x : X 4) (i : Fin 4) :=
  if i.val < 2 then p.R ^ 3 else ycost p x

abbrev broad (p : Panel) (x : X 4) : Fin 4 ⊕ Unit → ℝ :=
  Sum.elim (price p x) fun _ => p.R ^ 3

lemma price_u (p : Panel) (x) : price p x 0 = p.R ^ 3 := rfl
lemma price_t (p : Panel) (x) : price p x 1 = p.R ^ 3 := rfl
lemma price_y (p : Panel) (x) (i) : price p x (screen i) = ycost p x := by
  fin_cases i <;> rfl

/-! ## Single-envelope control on the input domain -/

/-- Ordinary, not split, symbols at our prices; only used with s = R or s = 1. -/
def Quiet (K : Scale) (p : ℋ Panel) (k : ℕ∞) (f : ℋ (X 4 → ℝ)) (s : ℋ ℝ) :=
  ∀ x : ℋ (X 4), Ev (x ∈ p.dom) → K.g.Sym (k+8) f x (price p x) s

namespace Setup

variable (h : Setup K p k)
include h

lemma price_val (hx : Ev (x ∈ p.dom)) (i) :
    Ev (0 < price p x i) ∧ K.g.Dom (p.R ^ 3) (price p x i) ∧
      K.g.Dom (price p x i) (ycost p x) := by
  have hr : Ev (0 < p.R ^ 3) := h.limits.2.1.mono fun _ => by positivity
  have hy : Ev (0 < ycost p x) := by
    evt [hr, (h.wallet hx).2.2.2.1] with hr hb
    exact div_pos hr hb
  have hm : K.g.Dom (p.R ^ 3) (ycost p x) := by dominance only [h.wallet hx]
  unfold Warp.price
  split
  · exact ⟨hr, .refl, hm⟩
  · exact ⟨hy, hm, .refl⟩

lemma slow_quiet {f} (hf : Slow K p (k+8) f) : Quiet K p k f p.R := by
  intro x hx
  refine (hf x hx).cost fun i => ?_
  dominance only [h.price_val hx i, h.limits]

lemma sharpen_slow {f} (hf : Slow K p (k+8) f)
    (hv : ∀ x : ℋ (X 4), Ev (x ∈ p.dom) → K.g.Dom (f x) 1) : Quiet K p k f 1 :=
  fun x hx => sharpen (hf x hx) (hv x hx)
    (fun i => by constructor <;> dominance only [h.limits, h.price_val hx i])

lemma quiet_m (i j) : Quiet K p k (m p p.host i j) 1 :=
  h.sharpen_slow (h.m_host i j) fun x hx => ((h.mild x hx).metric i j).val

lemma quiet_unit (i) : Quiet K p k (Frame.unit p i) 1 :=
  h.sharpen_slow (fun x hx => (h.unit i x hx).mono (by dominance only [h.unit_val hx i]))
    fun _ hx => (h.unit_val hx i).2

end Setup

/-! ## Periodic envelopes

Here we set up vocabulary for the rest of the construction. All at
the same prices (above). Our list of tariffs matches the sizes in
`Ready`; the graph itself also needs a special tariff (`SplitGraph`).
-/

def SplitAt (p : Panel) (S : Set (X 4)) (cutoff : ℝ)
    (f g : X 4 → ℝ) (l : Wide → ℝ) : Prop :=
  ∀ x ∈ S, f x = g x + l (x, p.Ω * x 0) ∧
    (∀ θ, l (x, θ + 2 * Real.pi) = l (x, θ)) ∧
    (cutoff < b p x → ∀ θ, l (x, θ) = 0)

/-- Envelope split and bounds, phase parameter adjoined only for
the carrier component. `lo` and `hi` are sizes. -/
structure Bands (K : Scale) (p : ℋ Panel) (n : ℕ∞) (S : ℋ (Set (X 4))) (cutoff : ℋ ℝ)
    (lo hi f g : ℋ (X 4 → ℝ)) (l : ℋ (Wide → ℝ)) : Prop where
  exactness : Ev (SplitAt p S cutoff f g l)
  small (x : ℋ (X 4)) : Ev (x ∈ S) →
    K.g.Sym n g x (price p x) (lo x) ∧
    ∀ θ : ℋ ℝ, K.g.Sym n l (x, θ) (broad p x) (hi x)

/-- Tariffs of perturbations, from strongest to weakest. For instance in the input:

* deep (two time indices)
* trace (one time and one screen index; trace)
* strong (at least one index different from 0)
* standard
* differentiated-field scale. -/
inductive Tariff where
  | deep
  | trace
  | strong
  | std
  | wave

def Tariff.edge : Tariff → Panel → X 4 → ℝ
  | .deep => fun p x => p.ℓ * b p x ^ 2
  | .trace | .strong => fun p x => p.ℓ * b p x
  | .std => fun p _ => p.ℓ
  | .wave => fun p x => p.ℓ / b p x

def Tariff.carrier : Tariff → Panel → ℝ
  | .deep => fun p => p.ℓ ^ 3 * Real.sqrt p.ℓ
  | .trace => fun p => p.ℓ ^ 2 * Real.sqrt p.ℓ
  | .strong | .std => fun p => p.ℓ * Real.sqrt p.ℓ
  | .wave => fun p => (Real.sqrt p.ℓ)⁻¹

/-- Envelopes as supplied by the inputs, but differentiated at our prices. -/
abbrev Supply (K : Scale) (p : ℋ Panel) (k : ℕ∞) (t : Tariff) :=
  Bands K p (k+8) p.dom (p.R * p.ℓ)
    (fun x => p.R * p.d x ^ 2 * t.edge p x)
    (fun x => p.R * p.d x ^ 2 * t.carrier p)

lemma Setup.acquire (h : Setup K p k) (t : Tariff)
    {f} (hf : Edge K p (k+8) f (t.edge p) (t.carrier p)) :
    ∃ g l, Supply K p k t f g l := by
  obtain ⟨g, l, he, hs⟩ := hf
  refine ⟨g, l, he, fun x hx => ?_⟩
  have hc (i) : K.g.Dom (cap p x i) (price p x i) := by
    simp only [cap, price]
    split <;> dominance only [h.limits]
  obtain ⟨ha, hl⟩ := hs x hx
  refine ⟨ha.cost hc, fun θ => (hl θ).cost ?_⟩
  rintro (i | _)
  · exact hc _
  · simp only [broad, Sum.elim_inr]
    dominance only [h.limits]

variable {f g : ℋ (X 4 → ℝ)}

/-! ## Algebra on the target -/

/-- Envelope certification. Here (on the target) we enlarge the
carrier support slightly, by a factor of 3. -/
def Bill (K : Scale) (p : ℋ Panel) (k : ℕ∞) (lo hi f : ℋ (X 4 → ℝ)) : Prop :=
  ∃ g l, Bands K p k p.target (3 * p.R * p.ℓ) lo hi f g l

lemma SplitAt.far {p : Panel} {f g l} (he : SplitAt p p.target (3 * p.R * p.ℓ) f g l) (hv : Valid p)
    {x : X 4} (hx : x ∈ p.target) (h : 3 * p.R * p.ℓ < b p x) (θ : ℝ) :
    l =ᶠ[𝓝 (x, θ)] fun _ => 0 := by
  filter_upwards [
    continuousAt_fst.eventually (hv.open_target.mem_nhds hx),
    ((continuous_b p).continuousAt.comp continuousAt_fst).eventually (lt_mem_nhds h)]
    with z hz hb
  exact (he _ hz).2.2 hb _

namespace Bill

variable {lo hi lo' hi' : ℋ (X 4 → ℝ)}

/-- It suffices to check periodic bounds in the core. -/
lemma core (h : Setup K p k) (g : ℋ (X 4 → ℝ)) (l : ℋ (Wide → ℝ))
    (he : Ev (SplitAt p p.target (3 * p.R * p.ℓ) f g l))
    (hs : ∀ x : ℋ (X 4), Ev (x ∈ p.target) →
      K.g.Sym k g x (price p x) (lo x) ∧
      (Ev (b p x ≤ 3 * p.R * p.ℓ) →
       ∀ θ : ℋ ℝ, K.g.Sym k l (x, θ) (broad p x) (hi x))) :
    Bill K p k lo hi f := by
  refine ⟨g, l, he, fun x hx => ⟨(hs x hx).1, fun θ => ?_⟩⟩
  by_cases hb : Ev (b p x ≤ 3 * p.R * p.ℓ)
  · exact (hs x hx).2 hb θ
  · apply Sym.zero.congr
    evt [he, h.valid, hx, Ev.not_iff.mpr hb] with he hv hx hb
    exact he.far hv hx (not_le.mp hb) θ

lemma congr (hf : Bill K p k lo hi f) (he : Ev (∀ x ∈ p.target, g x = f x)) :
    Bill K p k lo hi g := by
  obtain ⟨a, l, ha, hs⟩ := hf
  refine ⟨a, l, ?_, hs⟩
  evt [ha, he] with ha he
  intro x hx
  rw [he x hx]
  exact ha x hx

lemma mono (hf : Bill K p k lo hi f)
    (hm : ∀ x : ℋ (X 4), Ev (x ∈ p.target) →
      K.g.Dom (lo x) (lo' x) ∧ K.g.Dom (hi x) (hi' x)) :
    Bill K p k lo' hi' f := by
  obtain ⟨a, l, he, hs⟩ := hf
  exact ⟨a, l, he, fun x hx => ⟨(hs x hx).1.mono (hm x hx).1,
    fun θ => ((hs x hx).2 θ).mono (hm x hx).2⟩⟩

lemma pure (hf : ∀ x : ℋ (X 4), Ev (x ∈ p.target) → K.g.Sym k f x (price p x) (lo x)) :
    Bill K p k lo hi f :=
  ⟨f, fun _ => 0, by evt []; simp [SplitAt], fun x hx => ⟨hf x hx, fun _ => .zero⟩⟩

lemma neg (hf : Bill K p k lo hi f) : Bill K p k lo hi (fun x => - f x) := by
  obtain ⟨a, l, he, hs⟩ := hf
  refine ⟨fun x => -a x, fun z => -l z, ?_,
    fun x hx => ⟨(hs x hx).1.neg, fun θ => ((hs x hx).2 θ).neg⟩⟩
  evt [he] with he
  intro x hx
  obtain ⟨ha, hp, hb⟩ := he x hx
  dsimp only
  refine ⟨by rw [ha]; ring, fun _ => by rw [hp], fun h θ => by rw [hb h, neg_zero]⟩

lemma add (hf : Bill K p k lo hi f) (hg : Bill K p k lo hi g) :
    Bill K p k lo hi (fun x => f x + g x) := by
  obtain ⟨a, l, he, hs⟩ := hf
  obtain ⟨a', l', he', hs'⟩ := hg
  refine ⟨fun x => a x + a' x, fun z => l z + l' z, ?_,
    fun x hx => ⟨(hs x hx).1.add (hs' x hx).1,
      fun θ => ((hs x hx).2 θ).add ((hs' x hx).2 θ)⟩⟩
  evt [he, he'] with he he'
  intro x hx
  obtain ⟨ha, hp, hb⟩ := he x hx
  obtain ⟨ha', hp', hb'⟩ := he' x hx
  dsimp only
  refine ⟨by rw [ha, ha']; ring, fun _ => by rw [hp, hp'],
    fun h θ => by rw [hb h, hb' h, add_zero]⟩

lemma sum {ι : Type} [Fintype ι] {f : ℋ (ι → X 4 → ℝ)}
    (hf : ∀ i : ι, Bill K p k lo hi (f i)) :
    Bill K p k lo hi (fun x => ∑ i, f i x) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .pure fun _ _ => .zero
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (hf i).add ih

end Bill

/-- Like `Supply` but paying extra at amplitudes, for output perturbations. -/
abbrev Pert (K : Scale) (p : ℋ Panel) (k : ℕ∞) (t : Tariff) :=
  Bill K p k (fun x => p.R ^ 16 * p.d x ^ 2 * t.edge p x)
             (fun x => p.R ^ 16 * p.d x ^ 2 * t.carrier p)

/-- Multiplier class: don't require a small low part; do require
a decently small carrier (ℓ) to act on all tariffs. -/
abbrev Mult (K : Scale) (p : ℋ Panel) (k : ℕ∞) :=
  Bill K p k (fun _ => 1) (fun _ => p.ℓ)

variable {t : Tariff}

namespace Setup

variable (h : Setup K p k)
include h

lemma relax (hf : Pert K p k .deep f) : Pert K p k t f := by
  refine hf.mono fun x hx => ?_
  cases t <;> simp only [Tariff.edge, Tariff.carrier] <;> constructor <;>
    dominance only [h.cash hx]

lemma strong (hf : Pert K p k .trace f) : Pert K p k .strong f := by
  refine hf.mono fun x hx => ?_
  simp only [Tariff.edge, Tariff.carrier]
  exact ⟨.refl, by dominance only [h.cash hx]⟩

lemma weaken (hf : Pert K p k .strong f) : Pert K p k .std f := by
  refine hf.mono fun x hx => ?_
  simp only [Tariff.edge, Tariff.carrier]
  exact ⟨by dominance only [h.cash hx], .refl⟩

lemma mult (hf : Pert K p k .std f) : Mult K p k f := by
  refine hf.mono fun x hx => ?_
  simp only [Tariff.edge, Tariff.carrier]
  constructor <;> dominance only [h.cash hx]

lemma quiet_mult (hf : Quiet K p k f 1) : Mult K p k f :=
  .pure fun x hx => (hf x (h.dom hx)).lower (by enat_omega)

lemma times (hf : Pert K p k t f) (hg : Mult K p k g) : Pert K p k t (fun x => f x * g x) := by
  obtain ⟨a, l, he, hs⟩ := hf
  obtain ⟨a', l', he', hs'⟩ := hg
  refine Bill.core h (fun x => a x * a' x)
    (fun z => a z.1 * l' z + l z * (a' z.1 + l' z)) ?_ ?_
  · evt [he, he'] with he he'
    intro x hx
    obtain ⟨ha, hp, hb⟩ := he x hx
    obtain ⟨ha', hp', hb'⟩ := he' x hx
    dsimp only
    refine ⟨by rw [ha, ha']; ring, fun _ => by rw [hp, hp'],
      fun h θ => by rw [hb h, hb' h]; ring⟩
  · intro x hx
    obtain ⟨ha, hl⟩ := hs x hx
    obtain ⟨ha', hl'⟩ := hs' x hx
    refine ⟨by simpa only [mul_one] using ha.mul ha', fun hb θ => ?_⟩
    have hs : K.g.Fits k Prod.fst (x, θ) (broad p x) (price p x) := Fits.id.fst
    refine Sym.add ?_ ?_
    · refine ((ha.comp (f := Prod.fst) hs).mul (hl' θ)).mono ?_
      cases t <;> simp only [Tariff.edge, Tariff.carrier] <;> dominance only [h.cash hx, hb]
    · have hh := (ha'.comp (f := Prod.fst) hs).add ((hl' θ).mono (by dominance only [h.limits]))
      simpa only [mul_one] using! (hl θ).mul hh

end Setup

/-! ## Differentiation of a pair -/

def phase (p : Panel) (i : Fin 4) := if i = 0 then p.Ω else 0

def highPD (p : Panel) (i : Fin 4) (l : Wide → ℝ) (z : Wide) :=
  pd (.inl i) l z + phase p i * pd (.inr ()) l z

lemma pd_pair (p : Panel) (i : Fin 4) {x : X 4} {f g : X 4 → ℝ} {l : Wide → ℝ}
    (he : f =ᶠ[𝓝 x] fun y => g y + l (y, p.Ω * y 0))
    (hg : CAt 1 g x) (hl : CAt 1 l (x, p.Ω * x 0)) :
    pd i f x = pd i g x + highPD p i l (x, p.Ω * x 0) := by
  rw [pd_congr i he]
  pdiff
  simp [highPD, Fintype.sum_sum_type, phase, show 0 = i ↔ i = 0 from eq_comm]

lemma SplitAt.pd_pairwise {p : Panel} {f g l}
    (he : SplitAt p p.target (3 * p.R * p.ℓ) f g l) (hv : Valid p)
    (hg : COn 1 g p.target) (hl : ∀ x ∈ p.target, ∀ θ, CAt 1 l (x, θ)) (i) :
    SplitAt p p.target (3 * p.R * p.ℓ) (pd i f) (pd i g) (highPD p i l) := by
  intro x hx
  refine ⟨pd_pair _ _ ?_ (hg _ hx) (hl _ hx _), ?_, ?_⟩
  · filter_upwards [hv.open_target.mem_nhds hx] with y hy using (he _ hy).1
  · intro θ
    have hp (j : Fin 4 ⊕ Unit) :
        pd j l (x, θ + 2 * Real.pi) = pd j l (x, θ) := by
      have e : (fun z : Wide => l (z + (0, 2 * Real.pi))) =ᶠ[𝓝 (x, θ)] l := by
        filter_upwards [continuousAt_fst.eventually (hv.open_target.mem_nhds hx)] with z hz
        obtain ⟨a, b⟩ := z
        simpa using (he _ hz).2.1 b
      rw [← pd_congr j e]
      simp only [pd, fderiv_comp_add_right, Prod.mk_add_mk, add_zero]
    rw [highPD, hp, hp, highPD]
  · intro hb θ
    have e := he.far hv hx hb θ
    rw [highPD, pd_congr _ e, pd_congr _ e, pd_const, pd_const, mul_zero, add_zero]

/-- Pointwise bound for a derivative of a pair. -/
lemma dom_pd {l : ℋ (Wide → ℝ)} {u v : ℋ ℝ} (hk : 1 ≤ k)
    (he : Ev (f =ᶠ[𝓝 x] fun y => g y + l (y, p.Ω * y 0)))
    (hg : K.g.Sym k g x (price p x) u)
    (hl : K.g.Sym k l (x, p.Ω * x 0) (broad p x) v)
    (i : Fin 4) (r : ℋ ℝ)
    (hu : K.g.Dom (u * price p x i) r)
    (hv : K.g.Dom (v * price p x i) r)
    (hp : K.g.Dom (phase p i * (v * p.R ^ 3)) r) :
    K.g.Dom (pd i f x) r := by
  have hn : 0 + 1 ≤ k := by enat_omega
  have hθ := (Dom.refl.mul (hl.pd (.inr ()) hn).val).trans hp
  have hi := ((hl.pd (.inl i) hn).val.trans hv).add hθ
  refine (((hg.pd i hn).val.trans hu).add hi).congr ?_
  evt [he, hg.uc 1 hk, hl.uc 1 hk] with he hg hl
  exact (pd_pair _ _ he hg hl).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp
