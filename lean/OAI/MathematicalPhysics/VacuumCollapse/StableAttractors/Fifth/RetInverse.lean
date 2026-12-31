module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Like
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.ThirdPacketLimit
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Transport on a crown

Part of the short retarded solution for an oscillatory forcing associated to
a `Front` (`Setup` bounds).

Here we solve transport, with estimates that localize to an arbitrary *crown*.
Key results `Setup.answer`, `total_first`, `total_approx`.
In Emit we'll see the wave calculation motivating the transport equations.

* Interior kernel on `Leaf`: coordinates `((x, a), η)`, oscillation relative to the
  main phase is `L η a`.
* Boundary density on `Edge`: coordinates `(x, η)`, relative phase `L η s(x)`.
* A crown is a subdomain closed under following rays towards the source and
  taking traces. Three crowns are needed: `whole`, `dark` (for support),
  `spine` (a single segment).
* First solve the simple transport and trace system (`T₀`, `B₀`) by `flow`.
  Then solve the all-orders system (`transOp`, `edgeOp`) by Neumann series
  (`total`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

noncomputable section

namespace Ret
open scoped Dominance Price

open Wave
open Ep (K l)
open Filter Topology
open scoped ContDiff Accelerate FastAdditive Like

@[expose] public section

variable {a b c d : ℝ}

abbrev Edge := X 4 × ℝ
abbrev Leaf := (X 4 × ℝ) × ℝ

variable {E F α : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A slope and growth bound on all jets in an external domain. -/
def Cap [NormedSpace ℝ E] [Axes E α] [NormedSpace ℝ F]
    (w : (ℋ E) → Prop) (d b : ℝ) (f : ℋ (E → F)) : Prop :=
  ∀ ⦃x : ℋ E⦄, w x → K.Sym d b f x

namespace Cap

variable [NormedSpace ℝ E] [Axes E α] [NormedSpace ℝ F]
  {w w' : (ℋ E) → Prop} {u v : ℋ (E → F)}

lemma mono (h : Cap w d a u) (hle : a ≤ b) : Cap w d b u :=
  fun _ hx => (h hx).kmono hle

lemma restrict (h : Cap w d a u) (hle : ∀ ⦃x : ℋ E⦄, w' x → w x) :
    Cap w' d a u := fun _ hx => h (hle hx)

lemma zero : Cap w d a (fun _ => (0 : F)) :=
  fun _ _ => .zero

lemma add (hu : Cap w d a u) (hv : Cap w d a v) : Cap w d a (fun y => u y + v y) :=
  fun _ hx => (hu hx).add (hv hx)

lemma sub (hu : Cap w d a u) (hv : Cap w d a v) : Cap w d a (fun y => u y - v y) :=
  fun _ hx => (hu hx).sub (hv hx)

lemma neg (hu : Cap w d a u) : Cap w d a (fun y => -u y) :=
  fun _ hx => (hu hx).neg

end Cap

def shade {E : Type} (w lit : (ℋ E) → Prop) (x : ℋ E) : Prop := w x ∧ ¬lit x

section
variable [NormedSpace ℝ E] [Axes E α] [NormedSpace ℝ F]

/-- A jet bound on a domain, negligible jets off the lit set. -/
structure Supported (w lit : (ℋ E) → Prop) (d b : ℝ) (u : ℋ (E → F)) : Prop where
  cap : Cap w d b u
  tail (c : ℝ) : Cap (shade w lit) d c u

namespace Supported
variable {w S : (ℋ E) → Prop} {u v : ℋ (E → F)}

lemma zero : Supported w S d a (fun _ => (0 : F)) :=
  ⟨.zero, fun _ => .zero⟩

lemma mono (h : Supported w S d a u) (hle : a ≤ b) : Supported w S d b u :=
  ⟨h.cap.mono hle, h.tail⟩

lemma add (ha : Supported w S d a u) (hb : Supported w S d a v) :
    Supported w S d a (fun y => u y + v y) :=
  ⟨ha.cap.add hb.cap, fun _ => (ha.tail _).add (hb.tail _)⟩

lemma lit (h : Supported w S d a u) {z : ℋ E} (hz : w z) (hn : ¬K.Negl (u z)) : S z := by
  by_contra hs
  exact hn (fun _ => (h.tail _ ⟨hz, hs⟩).kval)

end Supported
end

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Like.map {x y : ℋ E} [NormedSpace ℝ E] [Axes E α] [Fintype α] [NormedSpace ℝ F]
    {f : ℋ (E → F)} (h : x ≈ₖ y)
    (hf : ∀ z : ℋ E, z ≈ₖ y → K.Sym d a f z) :
    f x ≈ₖ f y := move_negl hf h

/-! ## Domains -/

/-- A domain for the estimates (see `Crown` for its laws). -/
structure Gates where
  edge : (ℋ Edge) → Prop
  leaf : (ℋ Leaf) → Prop

/-- Take trace: data on leaves induce data on the edge. -/
def diag (g : Front) (v : Edge) : Leaf := ((v.1, g.s v.1), v.2)

/-- Find point where density feeds this leaf. -/
def tip (g : Front) (z : Leaf) : Edge := (g.ray z.1, z.2)

def start (z : Leaf) : ℝ := z.1.2
def stop (g : Front) (z : Leaf) : ℝ := g.s z.1.1

/-- Leaf at an intermediate value of s. -/
def along (g : Front) (z : Leaf) (t : ℝ) : Leaf :=
  ((g.ray (z.1.1, t), z.1.2), z.2)

variable [Epoch]

structure AtEdge (v : ℋ Edge) : Prop where
  patch : Patch v.1
  freq : Freq v.2

structure AtLeaf (z : ℋ Leaf) : Prop where
  patch : Patch z.1.1
  small : Small z.1.2
  freq : Freq z.2

/-- A crown lies in the domain of our geometry and is closed under all
the relabelings along rays needed for transport. -/
structure Crown (g : ℋ Front) (W : Gates) : Prop where
  edge ⦃v : ℋ Edge⦄ : W.edge v → AtEdge v
  leaf ⦃z : ℋ Leaf⦄ : W.leaf z → AtLeaf z
  diag ⦃v : ℋ Edge⦄ : W.edge v → W.leaf (diag g v)
  tip ⦃z : ℋ Leaf⦄ : W.leaf z → W.edge (tip g z)
  along ⦃z : ℋ Leaf⦄ ⦃t : ℋ ℝ⦄ : W.leaf z →
    Ev (t ∈ Set.uIcc (start z) (stop g z)) → W.leaf (along g z t)

def whole : Gates := ⟨AtEdge, AtLeaf⟩

variable {ι : Type} [Fintype ι] {e : ℝ} {p : ℋ (LinearEq ι)} {g : ℋ Front}
variable {v : ℋ Edge} {z : ℋ Leaf} {x y : ℋ (X 4)} {s t : ℋ ℝ}

lemma AtEdge.near (h : AtEdge v) (hc : l ≤ c) {u : ℋ Edge}
    (h' : K.Bd (-c) (u-v)) : AtEdge u :=
  ⟨h.patch.near hc h'.fst, h.freq.near (lp.trans_le hc) h'.snd⟩

lemma AtLeaf.near (h : AtLeaf z) (hc : l ≤ c) {y : ℋ Leaf}
    (h' : K.Bd (-c) (y-z)) : AtLeaf y :=
  ⟨h.patch.near hc h'.fst.fst, h.small.near hc h'.fst.snd,
    h.freq.near (lp.trans_le hc) h'.snd⟩

namespace Setup

variable (hs : Setup e d p g)
include hs

lemma ep : 0 < e := hs.dp.trans_le hs.de

lemma small_stop (hz : AtLeaf z) : Small (stop g z) :=
  hs.small_s hz.patch

lemma small_along (hz : AtLeaf z) (ht : Ev (t ∈ Set.uIcc (start z) (stop g z))) :
    Small t := hz.small.between (hs.small_stop hz) ht

lemma whole_crown : Crown g whole where
  edge _ h := h
  leaf _ h := h
  diag _ h := ⟨h.patch, hs.small_s h.patch, h.freq⟩
  tip _ h := ⟨hs.patch_ray h.patch h.small, h.freq⟩
  along _ _ h ht := ⟨hs.patch_ray h.patch (hs.small_along h ht), h.small, h.freq⟩

lemma tip_diag (hv : AtEdge v) : tip g (diag g v) ≈ₖ v :=
  .prod (hs.ray_self _ hv.patch) .refl

lemma along_stop (hz : AtLeaf z) : along g z (stop g z) ≈ₖ z :=
  .prod (.prod (hs.ray_self _ hz.patch) .refl) .refl

lemma tip_along (hz : AtLeaf z) (ht : Small t) :
    tip g (along g z t) ≈ₖ tip g z :=
  .prod (hs.ray_comp _ hz.patch _ ht _ hz.small) .refl

lemma s_same (h : x ≈ₖ y) (hy : Patch y) : g.s x ≈ₖ g.s y :=
  h.map (fun _ hz => (hs.sreg _ (hy.near le_rfl (hz.negl _))).1)

lemma ray_same (h : x ≈ₖ y) (h' : s ≈ₖ t) (hy : Patch y) (ht : Small t) :
    g.ray (x, s) ≈ₖ g.ray (y, t) :=
  (h.prod h').map (fun _ hz => (hs.ray _ (hy.near le_rfl (hz.fst.negl _))
    _ (ht.near le_rfl (hz.snd.negl _))).2.1)

end Setup

/-! ## Support crown -/

omit [Epoch] in
/-- Closed frequency support, up to infinitesimals. -/
def Core (t : ℋ ℝ) : Prop := ∀ a : ℝ, 5 < a → Ev (|t| ≤ a)

/-- Feed spot on edge. -/
def Lit (g : ℋ Front) (v : ℋ Edge) : Prop :=
  Spot g v.1 ∧ Core v.2

/-- Outside the beam: off the rays meeting the density support. -/
def dark (g : ℋ Front) : Gates where
  edge := shade AtEdge (Lit g)
  leaf := shade AtLeaf (fun z => Lit g (tip g z))

omit [Epoch] in
lemma Core.near (ht : Core t) (hc : 0 < c) (hs : K.Bd (-c) (s-t)) : Core s := by
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  let δ := a-b
  have hd : 0 < δ := sub_pos.mpr hba
  have he : Ev (|s-t| ≤ δ) := by dominance only [hc, hs, hd]
  evt [he, ht _ hb] with he ht
  unfold δ at he
  price only [he, ht]

lemma Lit.near (h : Lit g v) {u : ℋ Edge} (hu : K.Bd (-2*l) (u-v)) : Lit g u := by
  refine ⟨nearby h.1 ?_ le_rfl, h.2.near (c := 2*l) (by price [lp]) ?_⟩
  · simp only [sub_sub_sub_cancel_right]; exact hu.fst
  · exact hu.snd.mono (by price)

lemma Lit.same (h : Lit g v) {u : ℋ Edge} (hu : v ≈ₖ u) : Lit g u :=
  h.near (hu.symm.negl _)

lemma Setup.dark_crown (hs : Setup e d p g) : Crown g (dark g) where
  edge _ h := h.1
  leaf _ h := h.1
  diag _ h := ⟨hs.whole_crown.diag h.1, fun e => h.2 (e.same (hs.tip_diag h.1))⟩
  tip _ h := ⟨hs.whole_crown.tip h.1, h.2⟩
  along _ _ h ht := ⟨hs.whole_crown.along h.1 ht,
    fun e => h.2 (e.same (hs.tip_along h.1 (hs.small_along h.1 ht)))⟩

/-! ## Segment crown -/

/-- Locality at one outgoing leaf (a = η = 0). This is a crown,
defined up to negligible errors to allow for the ray laws in powers. -/
def spine (g : ℋ Front) (x : ℋ (X 4)) : Gates where
  edge v := AtEdge v ∧ v ≈ₖ (g.screen x, 0)
  leaf z := AtLeaf z ∧ ∃ t : ℋ ℝ, Ev (t ∈ Set.uIcc 0 (g.s x)) ∧
    z ≈ₖ ((g.ray (x, t), 0), 0)

omit [Epoch] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Like.between {a a' b b' t : ℋ ℝ} (ha : a ≈ₖ a') (hb : b ≈ₖ b')
    (h : Ev (t ∈ Set.uIcc a b)) :
    ∃ t' : ℋ ℝ, Ev (t' ∈ Set.uIcc a' b') ∧ t ≈ₖ t' := by
  simp only [← segment_eq_uIcc, segment_eq_image', Set.mem_image] at h ⊢
  obtain ⟨s, hs⟩ := Ev.exists_iff.mp h
  obtain ⟨hs, he⟩ := Ev.and_iff.mp hs
  have hs' : K.Bd 0 s := (K.const_bd (1 : ℝ)).mono_left (hs.mono fun h => by
    rw [Real.norm_of_nonneg h.1, norm_one]; exact h.2)
  exact ⟨a' + s • (b' - a'), hs.mono (fun h => ⟨s, h, rfl⟩),
    (Like.of_eq he).symm.trans (ha.add ((hb.sub ha).smul hs'.modt))⟩

namespace Setup

variable (hs : Setup e d p g)
include hs

lemma spine_small (hx : Patch x) (ht : Ev (t ∈ Set.uIcc 0 (g.s x))) : Small t :=
  small_zero.between (hs.small_s hx) ht

lemma spine_crown (hx : Patch x) : Crown g (spine g x) where
  edge _ h := h.1
  leaf _ h := h.1
  diag v h := by
    refine ⟨hs.whole_crown.diag h.1, 0, .all Set.left_mem_uIcc, ?_⟩
    have he := hs.s_same h.2.fst (hs.patch_screen hx)
    exact .prod (.prod h.2.fst (he.trans (hs.ray_s _ hx _ small_zero))) h.2.snd
  tip z h := by
    obtain ⟨hz, t, ht, h⟩ := h
    have hts := hs.spine_small hx ht
    have he := hs.ray_same h.fst.fst h.fst.snd (hs.patch_ray hx hts) small_zero
    exact ⟨hs.whole_crown.tip hz, .prod (he.trans (hs.ray_comp _ hx _ hts _ small_zero)) h.snd⟩
  along z s h hv := by
    obtain ⟨hz, t, ht, h⟩ := h
    have hts := hs.spine_small hx ht
    have he := (hs.s_same h.fst.fst (hs.patch_ray hx hts)).trans (hs.ray_s _ hx _ hts)
    obtain ⟨s', hs', he'⟩ := h.fst.snd.between he hv
    have hs'' : Ev (s' ∈ Set.uIcc 0 (g.s x)) := by
      evt [hs', ht]
      exact Set.uIcc_subset_uIcc Set.left_mem_uIcc ht hs'
    have sm := hs.spine_small hx hs''
    have he1 := hs.ray_same h.fst.fst he' (hs.patch_ray hx hts) sm
    have he2 := he1.trans (hs.ray_comp _ hx _ hts _ sm)
    exact ⟨hs.whole_crown.along hz hv, s', hs'', .prod (.prod he2 h.fst.snd) h.snd⟩

lemma spine_ray (hx : Patch x) (ht : Ev (t ∈ Set.uIcc 0 (g.s x))) :
    (spine g x).leaf ((g.ray (x, t), 0), 0) :=
  ⟨⟨hs.patch_ray hx (hs.spine_small hx ht), small_zero, freq_zero⟩, t, ht, .refl⟩

lemma spine_leaf (hx : Patch x) : (spine g x).leaf ((x, 0), 0) :=
  ⟨⟨hx, small_zero, freq_zero⟩, g.s x, .all Set.right_mem_uIcc,
    .prod (.prod (Like.symm (hs.ray_self _ hx)) .refl) .refl⟩

lemma spine_edge (hx : Patch x) : (spine g x).edge (g.screen x, 0) :=
  ⟨⟨hs.patch_screen hx, freq_zero⟩, .refl⟩

end Setup

/-! ## Kernels and amplitudes -/

abbrev WaveLeaf (ι : Type) := Leaf → ι → ℂ

variable [NormedSpace ℝ E]

/-- Bound on a boundary density (including support; used also for the boundary
component of a source with interior part). -/
abbrev Amp (g : ℋ Front) (d b : ℝ) (F : ℋ (Edge → E)) :=
  Supported AtEdge (Lit g) d b F

/-- Bound on the interior kernel, supported where the ray goes through the spot. -/
abbrev Kernel (g : ℋ Front) (d b : ℝ) (J : ℋ (Leaf → E)) :=
  Supported AtLeaf (fun z => Lit g (tip g z)) d b J

/-- Joint data for the transport equations. -/
structure Pack (E : Type) where
  interior : Leaf → E
  rim : Edge → E

structure Packed (g : ℋ Front) (d b : ℝ) (P : ℋ (Pack E)) : Prop where
  kernel : Kernel g d b P.interior
  amp : Amp g d b P.rim

/-- Support as given promotes to jet bounds on the dark crown. -/
lemma Density.amp {F : ℋ (Edge → E)} (h : Density d b g F) (hd : 2*l ≤ d) :
    Amp g d b F := by
  have hcap : Cap AtEdge d b F := fun _ hv => h.sym _ hv.patch _ hv.freq
  refine ⟨hcap, ?_⟩
  intro c v hv
  have hl : l ≤ d := by price [lp]
  apply renew (fun _ hy => hcap (hv.1.near hl hy))
  intro y hy
  suffices hn : K.Negl (F y) from hn _
  by_contra hn
  have he := hv.1.near hl hy
  obtain ⟨hp, hf⟩ := h.support _ he.patch _ he.freq hn
  have hj : Lit g y := ⟨hp, fun _ ha => hf.mono fun h => h.trans ha.le⟩
  apply hv.2
  apply hj.near
  simpa only [neg_sub] using hy.neg.mono (by price)

lemma Amp.localize {F : ℋ (Edge → E)} (h : Amp g d b F)
    (hloc : K.Sym d a F (g.screen x, 0))
    (hx : Patch (g.screen x)) :
    Cap (spine g x).edge d a F := by
  have hv : AtEdge (g.screen x, 0) := ⟨hx, freq_zero⟩
  exact fun _ hy => move_sym (fun _ hw => h.cap (hv.near le_rfl (hw _))) hloc hy.2

/-! ## Transport -/

def divI (b : ℝ) : ℂ := -(Complex.I * (b⁻¹ : ℝ))

omit [Epoch] in
lemma divI_eq (b : ℝ) : divI b = (Complex.I * b)⁻¹ := by
  rw [divI, mul_inv, Complex.inv_I, Complex.ofReal_inv, neg_mul]

omit [Epoch] [NormedSpace ℝ E] in
lemma undo [NormedSpace ℂ E] {s : ℋ ℝ} (hb : K.Bd 0 s) (hl : K.Lo 0 s)
    {x y : ℋ E} (h : x ≈ₖ divI s • y) : (Complex.I * s) • x ≈ₖ y := by
  have hn : Ev (Complex.I * s ≠ 0) := by dominance only [hl]
  have hk : K.Bd 0 (Complex.I * s) := by dominance only [hb]
  refine (h.smul hk.modt).trans (Like.of_eq ?_)
  evt [hn]
  rw [divI_eq, smul_inv_smul₀ hn]

def trace (g : Front) (J : Leaf → E) (v : Edge) : E :=
  J (diag g v)

/-- Jump term in one differentiation. -/
def jump (g : Front) (J : Leaf → E) (i : Fin 4) (v : Edge) : E :=
  pd i g.s v.1 • trace g J v

def seed (g : Front) (F : Edge → E) (z : Leaf) : E :=
  F (tip g z)

def stream (g : Front) (R : Leaf → E) (z : Leaf) : E :=
  ∫ t in start z..stop g z, R (along g z t)

/-- Leaf x-partial derivative. -/
def dx (i : Fin 4) (J : Leaf → E) : Leaf → E :=
  pd (.inl (.inl i)) J

def rayD (g : Front) (J : Leaf → E) (z : Leaf) : E :=
  ∑ i : Fin 4, g.velocity z.1.1 i • dx i J z

section
variable [NormedSpace ℂ E]

def divF (g : Front) (F : Edge → E) (v : Edge) : E :=
  divI (g.divisor v.1 v.2) • F v

def divR (g : Front) (R : Leaf → E) (z : Leaf) : E :=
  divI (g.b z.1.1) • R z

/-- Simple transport solution: trace data at the tip plus integral for the source. -/
def flow (g : Front) (R : Leaf → E) (F : Edge → E) (z : Leaf) : E :=
  seed g (divF g F) z + stream g (divR g R) z

/-- Principal transport operator. -/
def T₀ (g : Front) (J : Leaf → E) (z : Leaf) : E :=
  (Complex.I * g.b z.1.1) • rayD g J z

/-- Principal boundary operator. -/
def B₀ (g : Front) (J : Leaf → E) (v : Edge) : E :=
  (Complex.I * g.divisor v.1 v.2) • trace g J v

end

omit [Epoch] in
lemma idW [Axes E α] (d : ℝ) (x : ℋ E) : K.Wander d (-d) (fun y => y) x :=
  .kid _

namespace Setup

variable (hs : Setup e d p g)
include hs

lemma diag_w (hv : AtEdge v) : K.Wander d (-d) (diag g) v := by
  have h := idW d v
  exact .prodMk (.prodMk h.fst
    (h.fst.kthenD ((hs.sreg _ hv.patch).wander hs.ld))) h.snd

lemma tip_w (hz : AtLeaf z) : K.Wander d (-d) (tip g) z := by
  have h := idW d z
  exact .prodMk (h.fst.kthenD ((hs.ray _ hz.patch _ hz.small).2.wander hs.ld)) h.snd

lemma along_w (hz : AtLeaf z) (ht : Small t) :
    K.Wander d (-d) (fun u => along g u.1 u.2) (z, t) := by
  have h := idW d (z, t)
  have r := (h.fst.fst.fst.prodMk h.snd).kthenD ((hs.ray _ hz.patch _ ht).2.wander hs.ld)
  exact .prodMk (.prodMk r h.fst.fst.snd) h.fst.snd

lemma jump_sym {J : ℋ (Leaf → E)}
    (hv : AtEdge v) (hj : K.Sym d b J (diag g v)) (i : Fin 4) :
    K.Sym d b (jump g J i) v :=
  (((idW d v).fst.kthen (hs.ds hv.patch)).apply i).ksmul₀ ((hs.diag_w hv).kthen hj)

lemma stop_w (hz : AtLeaf z) : K.Wander d (-d) (stop g) z :=
  (idW d z).fst.fst.kthenD ((hs.sreg _ hz.patch).wander hs.ld)

variable {W : Gates} {J R : ℋ (Leaf → E)} {G : ℋ (Edge → E)}

lemma seed_cap (hw : Crown g W) (hf : Cap W.edge d a G) :
    Cap W.leaf d a (seed g G) :=
  fun _ hz => (hs.tip_w (hw.leaf hz)).kthen (hf (hw.tip hz))

lemma span (hz : AtLeaf z) : K.Bd (-0.8*l) (stop g z - start z) :=
  (hs.small_stop hz).bd.sub hz.small.bd

lemma stream_cap [CompleteSpace E] (hw : Crown g W) (hr : Cap W.leaf d a R) :
    Cap W.leaf d (a - 0.8*l) (stream g R) := by
  intro z hz
  rw [show a - _ = -0.8*l + a by ring]
  have h := hw.leaf hz
  refine int_sym_var (s := start) (f := fun u => R (along g u.1 u.2))
    (idW d z).fst.snd (hs.stop_w h) ?_ (by price [hs.ld, lp]) (hs.span h)
  exact fun _ ht => (hs.along_w h (hs.small_along h ht)).kthen (hr (hw.along hz ht))

section

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

lemma divF_cap (hw : Crown g W) (hf : Cap W.edge d a G) :
    Cap W.edge d a (divF g G) := by
  intro v hv
  have h := hw.edge hv
  have hi := (hs.div_inv h.patch h.freq).clm Complex.ofRealCLM
  exact (((Gauge.Sym.kfixed Complex.I).kmul₀ hi).neg).ksmul₀ (hf hv)

lemma divR_cap (hw : Crown g W) (hr : Cap W.leaf d a R) :
    Cap W.leaf d a (divR g R) := by
  intro z hz
  have hi := ((idW d z).fst.fst.kthen
    (hs.b_inv (hw.leaf hz).patch)).clm Complex.ofRealCLM
  exact (((Gauge.Sym.kfixed Complex.I).kmul₀ hi).neg).ksmul₀ (hr hz)

/-- Local estimate; gains `0.8*l` in growth on the integral term. -/
lemma flow_gain [CompleteSpace E] (hw : Crown g W)
    (hr : Cap W.leaf d a R) (hf : Cap W.edge d b G) (h : a - 0.8*l ≤ b) :
    Cap W.leaf d b (flow g R G) :=
  (hs.seed_cap hw (hs.divF_cap hw hf)).add
    ((hs.stream_cap hw (hs.divR_cap hw hr)).mono h)

lemma flow_cap [CompleteSpace E] (hw : Crown g W)
    (hr : Cap W.leaf d a R) (hf : Cap W.edge d a G) :
    Cap W.leaf d a (flow g R G) :=
  hs.flow_gain hw hr hf (by price [lp])

end

end Setup

/-! ## Transport inversion

`flow_T`, `flow_B`: `flow` solves the simple system.
For the interior equation:

* Restrict to the ray (`track`). The integral along this ray up to a variable
  parameter (`route`) agrees with the `stream` evaluated there, by comparing
  evaluations modulo negligible.
* Ordinary differentiation along ray amounts to `rayD` (`track_deriv`).
* Apply to our solution (`rayD_lift`).
-/

lemma Cap.same_edge {u : ℋ (Edge → E)} (hf : Cap AtEdge d a u)
    (hv : AtEdge v) {w : ℋ Edge} (he : w ≈ₖ v) :
    u w ≈ₖ u v :=
  he.map fun _ hw => hf (hv.near le_rfl (hw.negl _))

lemma Cap.same_leaf {u : ℋ (Leaf → E)} (hf : Cap AtLeaf d a u)
    (hz : AtLeaf z) {y : ℋ Leaf} (he : y ≈ₖ z) :
    u y ≈ₖ u z :=
  he.map fun _ hw => hf (hz.near le_rfl (hw.negl _))

omit [Epoch] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Like.int {f g : ℋ (ℝ → E)}
    (hf : Ev (IntervalIntegrable f MeasureTheory.volume s t))
    (hg : Ev (IntervalIntegrable g MeasureTheory.volume s t))
    (h : K.Bd a (t - s))
    (he : ∀ v : ℋ ℝ, Ev (v ∈ Set.uIcc s t) → f v ≈ₖ g v) :
    (∫ v in s..t, f v) ≈ₖ (∫ v in s..t, g v) := by
  intro c
  refine (int_negl (f := fun v => f v - g v) he h c).congr ?_
  evt [hf, hg]
  exact intervalIntegral.integral_sub hf hg

omit [Epoch] in
lemma int_ok {f : ℋ (ℝ → E)}
    (hf : ∀ v : ℋ ℝ, Ev (v ∈ Set.uIcc s t) → K.Sym d a f v) :
    Ev (IntervalIntegrable f MeasureTheory.volume s t) := by
  suffices h : Ev (ContinuousOn f (Set.uIcc s t)) from h.mono fun hc => hc.intervalIntegrable
  exact Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hv =>
    ((hf _ hv).uc 0 le_top).mono fun hc => hc.continuousAt.continuousWithinAt

omit [Epoch] in
lemma int_deriv_ev [CompleteSpace E] {f : ℋ (ℝ → E)}
    (hf : ∀ v : ℋ ℝ, Ev (v ∈ Set.uIcc s t) → K.Sym d a f v) :
    Ev (HasDerivAt (fun r => ∫ v in s..r, f v) (f t) t) := by
  have hc : Ev (∀ v ∈ Set.uIcc s t, CAt 1 f v) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hv => (hf _ hv).uc 1 le_top
  exact hc.mono fun h => int_deriv h

def track (g : Front) (J : Leaf → E) (z : Leaf) (t : ℝ) : E :=
  J (along g z t)

def route (g : Front) (R : Leaf → E) (z : Leaf) (t : ℝ) : E :=
  ∫ s in start z..t, track g R z s

namespace Setup

variable (hs : Setup e d p g)
include hs

lemma along_ok (hz : AtLeaf z) (ht : Small t) : AtLeaf (along g z t) :=
  ⟨hs.patch_ray hz.patch ht, hz.small, hz.freq⟩

lemma stop_along (hz : AtLeaf z) (ht : Small t) :
    stop g (along g z t) ≈ₖ t :=
  hs.ray_s _ hz.patch _ ht

lemma along_along (hz : AtLeaf z) (ht : Small t) (hs' : Small s) :
    along g (along g z t) s ≈ₖ along g z s :=
  .prod (.prod (hs.ray_comp _ hz.patch _ ht _ hs') .refl) .refl

variable {J R : ℋ (Leaf → E)} {G : ℋ (Edge → E)}

lemma track_sym (hr : Cap AtLeaf d a R) (hz : AtLeaf z) (ht : Small t) :
    K.Sym d a (track g R z) t :=
  ((Gauge.Drift.const z).prodMk (idW d t)).kthen
    ((hs.along_w hz ht).kthen (hr (hs.along_ok hz ht)))

section
variable [CompleteSpace E]

lemma route_sym (hr : Cap AtLeaf d a R) (hz : AtLeaf z) (ht : Small t) :
    K.Sym d a (route g R z) t := by
  refine (int_sym_var (c := a) (f := fun z' : ℝ × ℝ => track g R z z'.2)
    (.const (start z)) (idW d t) ?_ ?_ (ht.bd.sub hz.small.bd)).kmono ?_
  · exact fun s hv => (idW d (t, s)).snd.kthen
      (hs.track_sym hr hz (hz.small.between ht hv))
  · price only [hs.ld, lp]
  · price only [lp]

lemma stream_along (hr : Cap AtLeaf d a R) (hz : AtLeaf z) (ht : Small t) :
    stream g R (along g z t) ≈ₖ route g R z t := by
  have h := hs.along_ok hz ht
  refine ((hs.stop_along hz ht).map (f := route g R (along g z t))
    (fun _ he => hs.route_sym hr h (he.bd ht.bd))).trans ?_
  apply Like.int _ _ (ht.bd.sub hz.small.bd)
  · intro s hv
    have sm := hz.small.between ht hv
    exact hr.same_leaf (hs.along_ok hz sm) (hs.along_along hz ht sm)
  · exact int_ok (fun _ hv => hs.track_sym hr h (hz.small.between ht hv))
  · exact int_ok (fun _ hv => hs.track_sym hr hz (hz.small.between ht hv))

end

omit hs [Epoch] in
private lemma deriv_track_aux (J : Leaf → E) (g : Front) (z : Leaf) (t : ℝ)
    (hj : DifferentiableAt ℝ J (along g z t)) (v : X 4)
    (hv : HasDerivAt (fun t => g.ray (z.1.1, t)) v t) :
    pd () (track g J z) t = ∑ i, v i • dx i J (along g z t) := by
  have h : HasDerivAt (along g z) ((v, 0), 0) t :=
    (hv.prodMk (hasDerivAt_const t z.1.2)).prodMk (hasDerivAt_const t z.2)
  refine (hj.hasFDerivAt.comp_hasDerivAt t h).deriv.trans ?_
  rw [fderiv_eq_sum]
  simp [Fintype.sum_sum_type, dx]

lemma track_deriv (hj : Cap AtLeaf d a J) (hz : AtLeaf z) (ht : Small t) :
    pd () (track g J z) t ≈ₖ rayD g J (along g z t) := by
  have h := hj (hs.along_ok hz ht)
  let v : ℋ (X 4) := pd (.inr ()) g.ray (z.1.1, t)
  have he : Ev (pd () (track g J z) t = ∑ i, v i • dx i J (along g z t)) := by
    evt [h.uc 1 le_top, hs.ray_deriv hz.patch ht] with h hv
    exact deriv_track_aux _ _ _ _ (h.diff le_rfl) _ hv
  apply (Like.of_eq he).trans
  refine Like.sum _ fun i _ => ?_
  simp only [Like, ← sub_smul]
  have hn : K.Negl (v i - g.velocity (along g z t).1.1 i) :=
    fun _ => (hs.ray_vel _ hz.patch _ ht _).coord i
  have hd : K.Bd (a+d) (dx i J (along g z t)) := (h.kpd _).kval
  dominance only [hn, hd]

lemma rayD_sym (hz : AtLeaf z) (hj : K.Sym d a J z) :
    K.Sym d (a+d) (rayD g J) z :=
  have hv := (idW d z).fst.fst.kthen (hs.vel_sym hz.patch)
  ksum fun i => (hv.apply i).ksmul₀ (hj.kpd _)

end Setup

namespace Setup
variable (hs : Setup e d p g)
include hs

variable {J R : ℋ (Leaf → E)} {G : ℋ (Edge → E)}

lemma rayD_of_track (hj : Cap AtLeaf d a J)
    (hr : Cap AtLeaf d b R) (hz : AtLeaf z)
    (h : pd () (track g J z) (stop g z) ≈ₖ R (along g z (stop g z))) :
    rayD g J z ≈ₖ R z := by
  have he := (hs.track_deriv hj hz (hs.small_stop hz)).symm.trans h
  have hc : Cap AtLeaf d (a+d) (rayD g J) := fun _ hy => hs.rayD_sym hy (hj hy)
  exact ((hc.same_leaf hz (hs.along_stop hz)).symm.trans he).trans
    (hr.same_leaf hz (hs.along_stop hz))

variable [CompleteSpace E]

lemma rayD_lift (hr : Cap AtLeaf d a R) (hf : Cap AtEdge d a G)
    (hz : AtLeaf z) :
    rayD g (fun y => seed g G y + stream g R y) z ≈ₖ R z := by
  have hs0 := hs.seed_cap hs.whole_crown hf
  have hj := hs0.add ((hs.stream_cap hs.whole_crown hr).mono (by price [lp]))
  apply hs.rayD_of_track hj hr hz
  let f : ℋ (ℝ → E) := fun t => seed g G z + route g R z t
  have ht := hs.small_stop hz
  refine Like.trans (y := pd () f (stop g z)) (same_pd (a := a) (b := a) (c := d) ?_ _) ?_
  · intro t hv
    have hy := ht.near hs.ld hv
    exact ⟨hs.track_sym hj hz hy,
      .add (.kconst (hs0 hz).kval) (hs.route_sym hr hz hy),
      (hf.same_edge (hs.whole_crown.tip hz) (hs.tip_along hz hy)).add
        (hs.stream_along hr hz hy)⟩
  · have hi := int_deriv_ev (fun _ hv => hs.track_sym hr hz (hz.small.between ht hv))
    exact Like.of_eq (hi.mono fun h => (h.const_add _).deriv)

omit [CompleteSpace E] in
lemma tr_lift (hf : Cap AtEdge d a G) (hv : AtEdge v) :
    trace g (fun y => seed g G y + stream g R y) v ≈ₖ G v := by
  simp only [trace, seed, stream, diag, start, stop, intervalIntegral.integral_same, add_zero]
  exact hf.same_edge hv (hs.tip_diag hv)

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

lemma flow_T (hr : Cap AtLeaf d a R) (hf : Cap AtEdge d a G)
    (hz : AtLeaf z) : T₀ g (flow g R G) z ≈ₖ R z :=
  undo (hs.b_sym hz.patch).kval (hs.b_lo hz.patch)
    (hs.rayD_lift (hs.divR_cap hs.whole_crown hr) (hs.divF_cap hs.whole_crown hf) hz)

omit [CompleteSpace E] in
lemma flow_B (hf : Cap AtEdge d a G) (hv : AtEdge v) :
    B₀ g (flow g R G) v ≈ₖ G v :=
  undo (hs.div_sym hv.patch hv.freq).kval (hs.root _ hv.patch _ hv.freq.le)
    (hs.tr_lift (R := divR g R) (hs.divF_cap hs.whole_crown hf) hv)

end Setup

end

/-!
# All-orders transport inverse

After the `flow` principal solve, iterate on the lower terms
`tErr`, `bErr`. On each crown one step gains the patch radius.
The lower terms are shared for the base equation and the coupling to its
variation. An operator descriptor carries the coefficients plus a bend
tensor (defect of the principal part from its nominal model).

For both kinds of operator:
* `Op.head` is zeroth order. The term from the eikonal defect
  has a factor L, important in the variation.
* The rest of tErr, and all of bErr, are weak: they gain almost
  one order in frequency.
-/

variable {ι : Type} [Fintype ι]

@[expose] public section

abbrev Val (ι : Type) := ι → ℂ
abbrev Low (ι : Type) := Option (Fin 4) → ι → ι → ℝ

structure Op (ι : Type) where
  H : X 4 → Mat 4
  low : X 4 → Low ι
  bend : X 4 → Mat 4

def baseOp (p : LinearEq ι) (g : Front) : Op ι where
  H x := (p x).p.ell
  low x := -(p x).low
  bend x := (p x).p.ell - (g.q x).ell

def average (h : Mat 4) : Mat 4 :=
  fun i j => (2 : ℝ)⁻¹ * (h i j + h j i)

def varOp (p : LinearEq ι) : Op ι where
  H x := varied (p x).p
  low x := -(p x).low
  bend x := average (varied (p x).p)

namespace Op

variable (o : Op ι)

/-- Differential operator on a jet. -/
def act (x : X 4) (v : Val ι) (d : Fin 4 → Val ι) (h : Fin 4 → Fin 4 → Val ι) : Val ι :=
  fun k =>
    (∑ i, ∑ j, o.H x i j • h i j k) +
    (∑ i, ∑ j, o.low x (some i) k j • d i j) +
    ∑ j, o.low x none k j • v j

/-- Eikonal part, with sign convention of discrepancy. -/
def shift (g : Front) (x : X 4) : ℝ :=
  g.L * (o.H x).bil (grad g.phase x) (grad g.phase x)

def drag (g : Front) (x : X 4) (v : Val ι) : Val ι :=
  Complex.I • o.act x 0 (fun i => pd i g.phase x • v)
    (fun i j => pd i (pd j g.phase) x • v)

def head (g : Front) (x : X 4) (v : Val ι) : Val ι :=
  o.drag g x v - o.shift g x • v

def push (g : Front) (x : X 4) (d : Fin 4 → Val ι) : Val ι :=
  Complex.I • ∑ i, (2 * (o.bend x).mv (grad g.phase x) i) • d i

def slip (g : Front) (v : Edge) : ℝ :=
  2 * (o.bend v.1).bil (grad g.phase v.1) (grad g.s v.1) +
  v.2 * (o.bend v.1).bil (grad g.s v.1) (grad g.s v.1)

end Op

section
variable (o : Op ι) (g : Front) (J : WaveLeaf ι)

def tWeak (z : Leaf) : Val ι :=
  o.push g z.1.1 (fun i => dx i J z) +
  g.L⁻¹ • o.act z.1.1 (J z) (fun i => dx i J z)
    (fun i j => dx i (dx j J) z)

def tErr (z : Leaf) : Val ι :=
  o.head g z.1.1 (J z) + tWeak o g J z

def bErr (v : Edge) : Val ι :=
  Complex.I • o.slip g v • trace g J v +
  g.L⁻¹ • o.act v.1 0 (fun i => jump g J i v)
    (fun i j => jump g (dx j J) i v + pd (.inl i) (jump g J j) v)

end

/-- Transport operator on kernels, with both the significant transport terms
and all lower-order corrections. -/
def transOp (p : LinearEq ι) (g : Front) (J : WaveLeaf ι) (z : Leaf) : Val ι :=
  T₀ g J z + tErr (baseOp p g) g J z

/-- Corresponding boundary operator. -/
def edgeOp (p : LinearEq ι) (g : Front) (J : WaveLeaf ι) (v : Edge) : Val ι :=
  B₀ g J v + bErr (baseOp p g) g J v

/-! ## Estimates -/

/-- Local pricing of operator coefficients. -/
structure Rate (o : ℋ (Op ι)) (g : ℋ Front) (e d c : ℝ) (x : ℋ (X 4)) : Prop where
  high : K.Sym d c o.H x
  low : K.Sym d c o.low x
  bend : K.Sym d (c-e) o.bend x
  shift : K.Sym d c (o.shift g) x

end

variable {a b c d e : ℝ} {p : ℋ (LinearEq ι)} {g : ℋ Front} {o : ℋ (Op ι)}
  {J : ℋ (WaveLeaf ι)} {z : ℋ Leaf}

lemma act_sym {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
    {X : ℋ (E → X 4)} {u : ℋ (E → Val ι)} {x : ℋ E}
    {D : ℋ (E → Fin 4 → Val ι)} {B : ℋ (E → Fin 4 → Fin 4 → Val ι)}
    (hX : K.Wander d (-d) X x)
    (hh : K.Sym d c o.H (X x)) (hl : K.Sym d c o.low (X x))
    (hu : K.Sym d b u x)
    (hd : ∀ i : Fin 4, K.Sym d b (fun y => D y i) x)
    (hb : ∀ i j : Fin 4, K.Sym d b (fun y => B y i j) x) :
    K.Sym d (c+b) (fun y => o.act (X y) (u y) (D y) (B y)) x := by
  unfold Op.act
  refine .pi fun k => .add (.add ?_ ?_) ?_
  · exact ksum fun i => ksum fun j =>
      (((hX.kthen hh).apply i).apply j).ksmul ((hb i j).apply k)
  · exact ksum fun i => ksum fun j =>
      ((((hX.kthen hl).apply (some i)).apply k).apply j).ksmul ((hd i).apply j)
  · exact ksum fun j => ((((hX.kthen hl).apply none).apply k).apply j).ksmul (hu.apply j)

lemma average_sym {h : ℋ (X 4 → Mat 4)} {x : ℋ (X 4)}
    (hh : K.Sym d c h x) : K.Sym d c (fun y => average (h y)) x := by
  unfold average
  exact .pi fun i => .pi fun j => (Gauge.Sym.kfixed (2 : ℝ)⁻¹).kmul₀
    (((hh.apply i).apply j).add ((hh.apply j).apply i))

variable [Epoch]
namespace Setup
variable (hs : Setup e d p g)
include hs

public lemma base_rate {x : ℋ (X 4)} (hx : Patch x) :
    Rate (baseOp p g) g e d 0 x :=
  ⟨hs.ell_p hx, (hs.p_sym hx).snd.neg,
    (hs.ell_diff hx).kmono (by price only [hs.cap]),
    ((Gauge.Sym.kconst hs.freq.bd).kmul (hs.eik_p hx)).kmono (by price only [hs.cap])⟩

public lemma variation_rate {x : ℋ (X 4)} (hx : Patch x) {dp : ℋ (LinearEq ι)}
    (hd : K.Sym d (c-e) dp x) :
    Rate (varOp dp) g e d c x := by
  have h := varied_sym hd.fst
  have hle : c-e ≤ c := by price only [hs.ep]
  exact ⟨h.kmono hle, hd.snd.neg.kmono hle, average_sym h,
    ((Gauge.Sym.kconst hs.freq.bd).kmul (bil_sym h (hs.dφ hx) (hs.dφ hx))).kmono (by price)⟩

public lemma T₀_sym (hz : AtLeaf z) (hj : K.Sym d b J z) :
    K.Sym d (b+d) (T₀ g J) z := by
  have hb := (idW d z).fst.fst.kthen (hs.b_sym hz.patch)
  exact ((Gauge.Sym.kfixed Complex.I).kmul₀ (hb.clm Complex.ofRealCLM)).ksmul₀
    (hs.rayD_sym hz hj)

lemma hess_sym {x : ℋ (X 4)} (hx : Patch x) (i j : Fin 4) :
    K.Sym d 0 (pd i (pd j g.phase)) x :=
  ((((hs.phase _ hx).2.wander hs.ld).apply j).kpd i).kmono (by price)

public lemma drag_sym (hz : AtLeaf z)
    (hh : K.Sym d c o.H z.1.1) (hl : K.Sym d c o.low z.1.1) (hj : K.Sym d b J z) :
    K.Sym d (c+b) (fun y => o.drag g y.1.1 (J y)) z := by
  have ix := (idW d z).fst.fst
  unfold Op.drag
  refine (Gauge.Sym.kfixed Complex.I).ksmul₀ (act_sym ix hh hl .zero ?_ ?_)
  · exact fun i => ((ix.kthen (hs.dφ hz.patch)).apply i).ksmul₀ hj
  · exact fun i j => (ix.kthen (hs.hess_sym hz.patch i j)).ksmul₀ hj

public lemma head_sym (hz : AtLeaf z) (ho : Rate o g e d c z.1.1) (hj : K.Sym d b J z) :
    K.Sym d (c+b) (fun y => o.head g y.1.1 (J y)) z := by
  have ix := (idW d z).fst.fst
  exact (hs.drag_sym hz ho.high ho.low hj).sub ((ix.kthen ho.shift).ksmul hj)

public lemma tWeak_sym (hz : AtLeaf z) (ho : Rate o g e d c z.1.1) (hj : K.Sym d b J z) :
    K.Sym d (c+b - 0.9*e) (tWeak o g J) z := by
  have ix := (idW d z).fst.fst
  have hv := ix.kthen (mv_sym ho.bend (hs.dφ hz.patch))
  have hi : K.Bd (-e) g.L⁻¹ := by dominance only [hs.freq]
  unfold tWeak Op.push
  apply Gauge.Sym.add
  · exact ((Gauge.Sym.kfixed Complex.I).ksmul₀
      (ksum fun i => ((Gauge.Sym.kfixed (2 : ℝ)).kmul₀ (hv.apply i)).ksmul
        (hj.kpd _))).kmono (by price only [hs.fast, hs.dp])
  · refine ((Gauge.Sym.kconst hi).ksmul
      (act_sym (b := b+d+d) ix ho.high ho.low ?_ ?_ ?_)).kmono (by price only [hs.fast, hs.dp])
    · exact hj.kmono (by price only [hs.dp])
    · exact fun _ => (hj.kpd _).kmono (by price only [hs.dp])
    · exact fun _ _ => (hj.kpd _).kpd _

public lemma tErr_sym (hz : AtLeaf z) (ho : Rate o g e d c z.1.1)
    (hj : K.Sym d b J z) :
    K.Sym d (c+b) (tErr o g J) z :=
  (hs.head_sym hz ho hj).add ((hs.tWeak_sym hz ho hj).kmono
    (by price only [hs.ep]))

variable {v : ℋ Edge}

public lemma B₀_sym (hv : AtEdge v) (hj : K.Sym d b J (diag g v)) :
    K.Sym d b (B₀ g J) v :=
  ((Gauge.Sym.kfixed Complex.I).kmul₀
    ((hs.div_sym hv.patch hv.freq).clm Complex.ofRealCLM)).ksmul₀ ((hs.diag_w hv).kthen hj)

lemma slip_sym (hv : AtEdge v) (ho : Rate o g e d c v.1) :
    K.Sym d (c-e) (o.slip g) v := by
  have h := idW d v
  have h1 := h.fst.kthen (bil_sym ho.bend (hs.dφ hv.patch) (hs.ds hv.patch))
  have h2 := h.fst.kthen (bil_sym ho.bend (hs.ds hv.patch) (hs.ds hv.patch))
  exact ((Gauge.Sym.kfixed (2 : ℝ)).kmul₀ h1).add
    (((h.snd.kmono (by price only [hs.dp])).ksym hv.freq.bd).kmul₀ h2)

public lemma bErr_sym (hv : AtEdge v) (ho : Rate o g e d c v.1)
    (hj : K.Sym d b J (diag g v)) :
    K.Sym d (c+b - 0.9*e) (bErr o g J) v := by
  have ix := (idW d v).fst
  have hi : K.Bd (-e) g.L⁻¹ := by dominance only [hs.freq]
  unfold bErr
  apply Gauge.Sym.add
  · exact ((Gauge.Sym.kfixed Complex.I).ksmul₀
      ((hs.slip_sym hv ho).ksmul ((hs.diag_w hv).kthen hj))).kmono
        (by price only [hs.ep])
  · refine ((Gauge.Sym.kconst hi).ksmul
      (act_sym (b := b+d) ix ho.high ho.low .zero ?_ ?_)).kmono (by price only [hs.fast, hs.dp])
    · exact fun i => (hs.jump_sym hv hj i).kmono (by price only [hs.dp])
    · exact fun i j => (hs.jump_sym hv (hj.kpd _) i).add ((hs.jump_sym hv hj j).kpd _)

public lemma trans_sym (hz : AtLeaf z) (hj : K.Sym d b J z) :
    K.Sym d (b+d) (transOp p g J) z :=
  (hs.T₀_sym hz hj).add ((hs.tErr_sym hz (hs.base_rate hz.patch) hj).kmono
    (by price only [hs.dp]))

public lemma edge_sym (hv : AtEdge v) (hj : K.Sym d b J (diag g v)) :
    K.Sym d b (edgeOp p g J) v :=
  (hs.B₀_sym hv hj).add ((hs.bErr_sym hv (hs.base_rate hv.patch) hj).kmono
    (by price only [hs.ep]))

end Setup

/-! ## Linearity at points of finite regularity -/

section
omit [Epoch]

public lemma Op.act_add (o : Op ι) (x : X 4) (u v : Val ι)
    (d d' : Fin 4 → Val ι) (h h' : Fin 4 → Fin 4 → Val ι) :
    o.act x (u+v) (fun i => d i + d' i) (fun i j => h i j + h' i j) =
      o.act x u d h + o.act x v d' h' := by
  funext k
  simp only [Op.act, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

public lemma Op.head_add (o : Op ι) (g : Front) (x : X 4) (u v : Val ι) :
    o.head g x (u+v) = o.head g x u + o.head g x v := by
  unfold Op.head Op.drag
  rw [sub_add_sub_comm, ← smul_add, ← Op.act_add]
  simp only [smul_add, zero_add]

public lemma Op.act_scale (o : Op ι) (x : X 4) (c : ℂ) (u : Val ι)
    (d : Fin 4 → Val ι) (h : Fin 4 → Fin 4 → Val ι) :
    o.act x (c • u) (fun i => c • d i) (fun i j => c • h i j) = c • o.act x u d h := by
  funext k
  simp only [Op.act, Pi.smul_apply, smul_add, Finset.smul_sum, smul_comm c]

public lemma Op.head_scale (o : Op ι) (g : Front) (x : X 4) (c : ℂ) (u : Val ι) :
    o.head g x (c • u) = c • o.head g x u := by
  unfold Op.head Op.drag
  rw [smul_sub, smul_comm c Complex.I, ← Op.act_scale _ _ c]
  simp only [smul_zero, smul_comm c]

lemma dx_add {u v : WaveLeaf ι} {z : Leaf} (hu : CAt 2 u z) (hv : CAt 2 v z) (i : Fin 4) :
    dx i (fun y => u y + v y) z = dx i u z + dx i v z :=
  pd_add _ (hu.diff (by norm_num)) (hv.diff (by norm_num))

lemma dx2_add {u v : WaveLeaf ι} {z : Leaf} (hu : CAt 2 u z) (hv : CAt 2 v z)
    (i j : Fin 4) :
    dx i (dx j (fun y => u y + v y)) z = dx i (dx j u) z + dx i (dx j v) z :=
  pds_add (ι := (Fin 4 ⊕ Unit) ⊕ Unit) [.inl (.inl i), .inl (.inl j)] hu hv

lemma trans_add {u v : WaveLeaf ι} {z : Leaf} (hu : CAt 2 u z) (hv : CAt 2 v z)
    (p : LinearEq ι) (g : Front) :
    transOp p g (fun y => u y + v y) z = transOp p g u z + transOp p g v z := by
  simp only [transOp, T₀, rayD, tErr, tWeak, Op.push, dx2_add hu hv, dx_add hu hv,
    Op.act_add, Op.head_add, smul_add, Finset.sum_add_distrib]
  abel

lemma edge_add (u v : WaveLeaf ι) (p : LinearEq ι) (g : Front) {z : Edge}
    (hu : CAt 2 u (diag g z)) (hv : CAt 2 v (diag g z))
    (ju : ∀ i : Fin 4, DifferentiableAt ℝ (jump g u i) z)
    (jv : ∀ i : Fin 4, DifferentiableAt ℝ (jump g v i) z) :
    edgeOp p g (fun y => u y + v y) z = edgeOp p g u z + edgeOp p g v z := by
  have e (i : Fin 4) : jump g (fun y => u y + v y) i = fun y => jump g u i y + jump g v i y :=
    funext fun _ => smul_add ..
  unfold edgeOp bErr
  conv_rhs =>
    rw [add_add_add_comm]
    rhs; rw [add_add_add_comm]
    rhs; rw [← smul_add, ← Op.act_add]
  simp only [e, pd_add _ (ju _) (jv _), B₀]
  simp only [jump, trace, dx_add hu hv, smul_add, zero_add]
  congr 4
  funext i j
  exact add_add_add_comm ..

lemma trans_add_ev {H : ℋ (WaveLeaf ι)} (hj : K.Sym d a J z) (hh : K.Sym d b H z) :
    Ev (transOp p g (fun y => J y + H y) z = transOp p g J z + transOp p g H z) := by
  evt [hj.uc 2 le_top, hh.uc 2 le_top] with hj hh
  exact trans_add hj hh _ _

end

lemma Setup.jump_diff (hs : Setup e d p g) {v : ℋ Edge} (hv : AtEdge v)
    (hj : K.Sym d a J (diag g v)) :
    Ev (∀ i : Fin 4, DifferentiableAt ℝ (jump g J i) v) :=
  eventually_all.mpr fun i => ((hs.jump_sym hv hj i).uc 1 le_top).mono fun h => h.diff le_rfl

lemma Setup.edge_add_ev (hs : Setup e d p g) {v : ℋ Edge} (hv : AtEdge v)
    {H : ℋ (WaveLeaf ι)}
    (hj : K.Sym d a J (diag g v)) (hh : K.Sym d b H (diag g v)) :
    Ev (edgeOp p g (fun y => J y + H y) v = edgeOp p g J v + edgeOp p g H v) := by
  evt [hj.uc 2 le_top, hh.uc 2 le_top, hs.jump_diff hv hj, hs.jump_diff hv hh] with hj hh hj' hh'
  exact edge_add _ _ _ _ hj hh hj' hh'

/-! ## Neumann series

`correction J`: feed back the errors. `term`: iterate this, starting with `flow`.
At local growth bound a (both inputs), get the same bound for `approx`, with
gain on higher terms. Global limit with smooth reconstruction (`total`),
for a given global input growth bound b. It then inherits both local estimates,
by taking sufficiently many terms.
-/

@[expose] public section

section
variable (p : LinearEq ι) (g : Front) (R : WaveLeaf ι) (F : WaveDensity ι)

def correction (J : WaveLeaf ι) : WaveLeaf ι :=
  flow g (fun z => -tErr (baseOp p g) g J z) (fun v => -bErr (baseOp p g) g J v)

def term : ℕ → WaveLeaf ι
  | 0 => flow g R F
  | n+1 => correction p g (term n)

/-- Partial sum through n inclusive. -/
def approx : ℕ → WaveLeaf ι
  | 0 => term p g R F 0
  | n+1 => fun z => approx n z + term p g R F (n+1) z

end

/-- Convergence gain per step. -/
def gain : ℝ := 0.8*l

lemma gain_pos : 0 < gain := by unfold gain; price [lp]

end

def roughTotal [Cur] (b : ℝ) (p : LinearEq ι) (g : Front) (R : WaveLeaf ι)
    (F : WaveDensity ι) (z : Leaf) : Val ι :=
  K.iterLim (fun n => b-gain*n) (fun n => approx p g R F n z)

/-- Solve the transport system at a fixed rough bound via
pointwise limits, smoothly reconstructed. -/
public def total [Cur] (b : ℝ) (p : LinearEq ι) (g : Front) (R : WaveLeaf ι)
    (F : WaveDensity ι) : WaveLeaf ι :=
  K.recon (roughTotal b p g R F)

public lemma gain_large (a b : ℝ) : ∃ n : ℕ, a - gain*n ≤ b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((a-b)/gain)
  have h := (div_lt_iff₀ gain_pos).mp hn
  exact ⟨n, by price only [h]⟩

namespace Setup
variable (hs : Setup e d p g)
include hs
variable {R : ℋ (WaveLeaf ι)} {F : ℋ (WaveDensity ι)} {W : Gates}

public lemma tErr_cap (hw : Crown g W) (hj : Cap W.leaf d a J) :
    Cap W.leaf d a (tErr (baseOp p g) g J) :=
  fun _ hz => (hs.tErr_sym (hw.leaf hz) (hs.base_rate (hw.leaf hz).patch)
    (hj hz)).kmono (by price)

public lemma bErr_cap (hw : Crown g W) (hj : Cap W.leaf d a J) :
    Cap W.edge d (a-gain) (bErr (baseOp p g) g J) :=
  fun _ hv => (hs.bErr_sym (hw.edge hv) (hs.base_rate (hw.edge hv).patch)
    (hj (hw.diag hv))).kmono (by unfold gain; price only [hs.le_fq, lp])

lemma correction_cap (hw : Crown g W) (hj : Cap W.leaf d a J) :
    Cap W.leaf d (a-gain) (correction p g J) :=
  hs.flow_gain hw (hs.tErr_cap hw hj).neg (hs.bErr_cap hw hj).neg le_rfl

public lemma term_cap (hw : Crown g W)
    (hr : Cap W.leaf d a R) (hf : Cap W.edge d a F) (n : ℕ) :
    Cap W.leaf d (a-gain*n) (term p g R F n) := by
  induction n with
  | zero => simpa only [term, Nat.cast_zero, mul_zero, sub_zero] using hs.flow_cap hw hr hf
  | succ n ih => exact (hs.correction_cap hw ih).mono (by price)

public lemma approx_cap (hw : Crown g W)
    (hr : Cap W.leaf d a R) (hf : Cap W.edge d a F) (n : ℕ) :
    Cap W.leaf d a (approx p g R F n) := by
  induction n with
  | zero => exact hs.flow_cap hw hr hf
  | succ n ih => exact ih.add ((hs.term_cap hw hr hf (n+1)).mono (by price [gain_pos]))

lemma approx_first (hw : Crown g W)
    (hr : Cap W.leaf d a R) (hf : Cap W.edge d a F) (n : ℕ) :
    Cap W.leaf d (a-gain) (fun z => approx p g R F n z - flow g R F z) := by
  induction n with
  | zero =>
    simp only [approx, term, sub_self]
    exact .zero
  | succ n ih =>
    simp only [approx, ← sub_add_eq_add_sub]
    exact ih.add ((hs.term_cap hw hr hf (n+1)).mono (by price [gain_pos]))

section
variable (hr : Cap AtLeaf d b R) (hf : Cap AtEdge d b F)
include hr hf

lemma rough_approx (hz : AtLeaf z) (n : ℕ) :
    K.Bd (b-gain*n) (roughTotal b p g R F z - approx p g R F n z) := by
  apply K.iterLim_linear _ gain_pos (f := fun n => approx p g R F n z) _ n
  intro i
  simp only [approx, add_sub_cancel_left]
  exact (hs.term_cap hs.whole_crown hr hf (i+1) hz).kval.mono (by price [gain_pos])

lemma rough_recon (hz : AtLeaf z) :
    K.Sym d b (total b p g R F) z ∧
    total b p g R F z ≈ₖ roughTotal b p g R F z := by
  have hd : d < 10000 := by price only [hs.de, hs.cap]
  apply Scale.recon_of_approx hd hd
  intro a
  obtain ⟨n, hn⟩ := gain_large b a
  refine ⟨approx p g R F n, fun y hy => ?_⟩
  have hw := hz.near hs.ld (by dominance only [hy] : K.Bd (-d) (y-z))
  exact ⟨hs.approx_cap hs.whole_crown hr hf n hw,
    (hs.rough_approx hr hf hw n).mono hn⟩

/-- Cut off the series at finite order. -/
public lemma total_approx (n : ℕ) :
    Cap AtLeaf d (b-gain*n) (fun y => total b p g R F y - approx p g R F n y) := by
  intro z hz
  apply renew (b := b)
  · intro y hy
    have hw := hz.near hs.ld hy
    exact (hs.rough_recon hr hf hw).1.sub (hs.approx_cap hs.whole_crown hr hf n hw)
  · intro y hy
    have hw := hz.near hs.ld hy
    exact ((hs.rough_recon hr hf hw).2.sub .refl).bd (hs.rough_approx hr hf hw n)

public lemma total_cap (hw : Crown g W)
    (hr' : Cap W.leaf d a R) (hf' : Cap W.edge d a F) :
    Cap W.leaf d a (total b p g R F) := by
  obtain ⟨n, hn⟩ := gain_large b a
  have h := (((hs.total_approx hr hf n).mono hn).restrict hw.leaf).add
    (hs.approx_cap hw hr' hf' n)
  simpa only [sub_add_cancel] using h

/-- Locally, taking only the first term suffices up to a gain. -/
public lemma total_first (hw : Crown g W)
    (hr' : Cap W.leaf d a R) (hf' : Cap W.edge d a F) :
    Cap W.leaf d (a-gain) (fun y => total b p g R F y - flow g R F y) := by
  obtain ⟨n, hn⟩ := gain_large b (a-gain)
  have h := (((hs.total_approx hr hf n).mono hn).restrict hw.leaf).add
    (hs.approx_first hw hr' hf' n)
  simpa only [sub_add_sub_cancel] using h

/-! ## Transport equations -/

/-- Both equations, proved together (evaluate at one point of each domain).
Linear telescoping to finite order; then use arbitrary decay of the error. -/
lemma equations {v : ℋ Edge} (hz : AtLeaf z) (hv : AtEdge v) :
    (transOp p g (total b p g R F) z, edgeOp p g (total b p g R F) v) ≈ₖ (R z, F v) := by
  let op : ℋ (WaveLeaf ι → Val ι × Val ι) := fun J => (transOp p g J z, edgeOp p g J v)
  let err : ℋ (WaveLeaf ι → Val ι × Val ι) :=
    fun J => (tErr (baseOp p g) g J z, bErr (baseOp p g) g J v)
  have w := hs.whole_crown
  have hy := w.diag hv
  have add {a b : ℝ} {J H : ℋ (WaveLeaf ι)}
      (hj : Cap AtLeaf d a J) (hh : Cap AtLeaf d b H) :
      op (fun y => J y + H y) ≈ₖ op J + op H :=
    .prod (.of_eq (trans_add_ev (hj hz) (hh hz))) (.of_eq (hs.edge_add_ev hv (hj hy) (hh hy)))
  have solve {a : ℝ} {R : ℋ (WaveLeaf ι)} {F : ℋ (WaveDensity ι)}
      (hr : Cap AtLeaf d a R) (hf : Cap AtEdge d a F) :
      op (flow g R F) ≈ₖ (R z, F v) + err (flow g R F) :=
    .prod ((hs.flow_T hr hf hz).add .refl) ((hs.flow_B (R := R) hf hv).add .refl)

  have tel (n : ℕ) : op (approx p g R F n) ≈ₖ (R z, F v) + err (term p g R F n) := by
    induction n with
    | zero => exact solve hr hf
    | succ n ih =>
      have hc := hs.term_cap w hr hf n
      have hs' : op (term p g R F (n+1)) ≈ₖ
          -err (term p g R F n) + err (term p g R F (n+1)) :=
        solve (hs.tErr_cap w hc).neg ((hs.bErr_cap w hc).neg.mono (by price only [gain_pos]))
      refine (add (hs.approx_cap w hr hf n) (hs.term_cap w hr hf (n+1))).trans ?_
      simpa only [← add_assoc, add_neg_cancel_right] using ih.add hs'

  intro c
  obtain ⟨n, hn⟩ := gain_large b (c-d)
  have ha := hs.total_approx hr hf n
  have he := (add ha (hs.approx_cap w hr hf n)).trans (.add .refl (tel n))
  simp only [sub_add_cancel] at he
  -- op(total) ~ op(total - approx) + (rhs + err(term)).
  apply (he.sub .refl).bd
  have hc := hs.term_cap w hr hf n
  simp only [show ∀ a b c : Val ι × Val ι, a + (b+c) - b = a+c by intros; abel]
  exact (.add
    (.prodMk ((hs.trans_sym hz (ha hz)).kval.mono (by price only [hn]))
      ((hs.edge_sym hv (ha hy)).kval.mono (by price only [hn, hs.dp])))
    (.prodMk ((hs.tErr_cap w hc hz).kval.mono (by price only [hn, hs.dp]))
      ((hs.bErr_cap w hc hv).kval.mono (by price only [hn, hs.dp, gain_pos]))))

end

end Setup

@[expose] public section

/-- Transport response with sources P. -/
structure Answer (d a : ℝ) (p : ℋ (LinearEq ι)) (g : ℋ Front)
    (P : ℋ (Pack (Val ι))) (J : ℋ (WaveLeaf ι)) : Prop where
  kernel : Kernel g d a J
  inherit_loc {W : Gates} {b : ℝ} (hw : Crown g W)
      (hi : Cap W.leaf d b P.interior) (hr : Cap W.edge d b P.rim) :
    Cap W.leaf d b J
  interior ⦃z : ℋ Leaf⦄ (hz : AtLeaf z) :
    transOp p g J z ≈ₖ P.interior z
  rim ⦃v : ℋ Edge⦄ (hv : AtEdge v) :
    edgeOp p g J v ≈ₖ P.rim v

end

/-- The transport solution, including inheritance of bounds on each crown. -/
public lemma Setup.answer (hs : Setup e d p g)
    {P : ℋ (Pack (Val ι))} (hp : Packed g d a P) :
    Answer d a p g P (total a p g P.interior P.rim) where
  kernel :=
    ⟨hs.total_cap hp.kernel.cap hp.amp.cap hs.whole_crown hp.kernel.cap hp.amp.cap,
      fun _ => hs.total_cap hp.kernel.cap hp.amp.cap hs.dark_crown
        (hp.kernel.tail _) (hp.amp.tail _)⟩
  inherit_loc := hs.total_cap hp.kernel.cap hp.amp.cap
  interior _ hz := (hs.equations hp.kernel.cap hp.amp.cap hz (hs.whole_crown.tip hz)).fst
  rim _ hv := (hs.equations hp.kernel.cap hp.amp.cap (hs.whole_crown.diag hv) hv).snd

end Ret

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
