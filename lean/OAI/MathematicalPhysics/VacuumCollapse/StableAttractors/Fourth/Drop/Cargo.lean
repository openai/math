module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Sound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Pull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroBoxCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroPatchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice

/-!
# Coefficient cargo for detachment (EDrop)

TRIP: three versions of fields, in cylinder coordinates:
* the actual version (through the work wedge),
* a host used on macro patches and in mild sectors,
* a regular extension, for the gate launch and comparisons in lower
  and deep regions.

`Cargo bill f` collects sector, macro/deck and band estimates. We can
build coefficients by algebra, spending a bill on coarse bounds
including shutter pairs. It's small **absolutely**, not necessarily
relative to the very precise wave budgets. (Diagonal transport will
have the sharper inputs it needs from the geometry.)

* Metric and diagonal coefficients are cargo. We capture the regular
  extension along with this data by a `Keel` and an `Anchored` hypothesis.
* Off-diagonal: take **any** coefficient cargo of small bill. The
  detacher can sail with it (with a K^(-0.4) prefactor).
* To supply such off-diagonal cargo in application, use a modified
  first variation. Only this last step involves clean responses.

Here: the interface (`Cargo` to `Anchored`); cost comparisons; cargo
algebra; and calculus for shifting fields (cylinder derivatives
through optical decks and on wide charts). File `Stores` will use
these tools to install diagonal cargo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance EvRW Price VDom

open scoped Accelerate
set_option synthInstance.maxSize 512

open Opt Opt.Mild Filter Topology
open Ep (K H p root)
open Ep (RI)
open Gauge

/-! ## Interface -/

inductive Version
  | act | host | reg

/-- Maps of the three versions. -/
abbrev Trip (E : Type) := Version → X 4 → E

variable [Epoch]

local notation "I" => Region.interior

/-- Mild test-deck, through short chart. -/
def Warm (D : ℋ Deck) : Prop :=
  ∃ w : ℋ Win, Win.Good w ∧ Win.MildSide w ∧ Short w.center w.s D

/-- The two types of test-deck: macro stage or mild. -/
def Ticket (D : ℋ Deck) : Prop :=
  (∃ δ S, Margin δ ∧ Deck.Stage I δ S false D) ∨ Warm D

/-- Fast cost in deep sectors. -/
def fast [Cur] : ℝ := H.val ^ Tip.B

/-- Exponent budget for WKB slab rates, mild window loss, etc. -/
@[price_unfold]
def funds : ℝ := Ep.a * Epoch.big 48_500_000

/-- Deep derivative cap: fast only in direction 0. -/
def cap [Cur] : Fin 4 → ℝ :=
  X.cons fast (fun _ => loss)

/-- Deep point on the wide chart. -/
structure Deep (w : ℋ Win) (y : ℋ (X 4)) : Prop where
  good : Win.Good w
  deep : Ev (w.d ≤ threshold)
  bounds : ordinary.Dom y 1
  through : Ev (|y 0| ≤ 0.47)

/-- Frozen region on the wedge (lower or very deep). -/
structure Frost (x : ℋ (X 4)) : Prop where
  near : Near x
  ice : Ice (ψ x)
  mem : Ev (x ∈ Ep.wedge 50)

/-- Off-ribbon test in the macro region. -/
structure AwayLit (x : ℋ (X 4)) : Prop where
  lit : Lit x
  away : Ev (Away (I).rulings (Ep.shutter ^ (0.8 : ℝ)) x)

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Soft-rate symbol of ordinary size. -/
structure Steady (f : ℋ (X 4 → E)) (x : ℋ (X 4)) : Prop where
  size : ordinary.Dom (f x) 1
  smooth : Ev (CAt ⊤ f x)
  high : K.g.Sym ⊤ f x (fun _ => loss) 1

/-- On the neck a steady regular version, compared to actual:
* On frost, agreement modulo negligible; exact away from flat.
* Through deep sectors, gain in depth, with fast cost allowed
  in direction 0. -/
structure Cold (f : ℋ (Trip E)) : Prop where
  reg (x : ℋ (X 4)) : Near x → Steady (f .reg) x
  frost (x : ℋ (X 4)) : Frost x → ¬ Flat (ψ x) → Ev (f .act x = f .reg x)
  frost' (x : ℋ (X 4)) : Frost x → K.Negl (f .act x - f .reg x)
  deep (w : ℋ Win) (y : ℋ (X 4)) : Deep w y →
    K.g.Sym ⊤ ((f .act - f .reg) ∘ w.event) y cap (w.d ^ ((root:ℝ)-150))

/-- Through mild and macro locations:
* On macro clearance: tame host (soft) and actual (coarse, with bill),
  agreeing off ribbon.
* Through optical charts (decks): a shutter pair (with bill).
* Through mild host charts: steady. -/
structure Coat (bill : ℝ) (f : ℋ (Trip E)) : Prop where
  lit (x : ℋ (X 4)) : Lit x →
    K.Tame x (I).soft 0 (f .host) ∧ K.Tame x coarse bill (f .act)
  off (x : ℋ (X 4)) : AwayLit x → Ev (f .act x = f .host x)
  pair (D : ℋ Deck) : Ticket D →
    Pair K D loss (K.val ^ bill) (f .host ∘ D.host.y) (f .act ∘ D.act.y)
  warm (D : ℋ Deck) : Warm D → ∀ y : ℋ (X 4), Ev (y ∈ D.dom) →
    Steady (f .host ∘ D.host.y) y

/-- Our three-version class including band estimate. -/
structure Cargo (bill : ℝ) (f : ℋ (Trip E)) : Prop
    extends Cold f, Coat bill f where
  smooth (x : ℋ (X 4)) : Ev (x ∈ Ep.wedge 50) → Ev (CAt ⊤ (f .act) x)
  band : (View.of K (Ep.wedge 50)).Band root (4*p) bill (f .act)

/-- The off-diagonal coefficients with their prefactor. -/
def off [Cur] {k : Shape} (f : Trip (Wave.Coeff k.Idx)) : Trip (Wave.Coeff k.Idx) :=
  (K.val ^ (-0.4 : ℝ)) • f

def coupler [Cur] {k : Shape} (f : Trip (Wave.Coeff k.Idx)) : Coupler k where
  host := off f .host
  actual := off f .act

/-- Sailing criterion, coupling-agnostic. -/
def CanSail : Prop :=
  ∀ (k : Shape) (f : ℋ (Trip (Wave.Coeff k.Idx))),
    Cargo 0.05 f → Sound (k := k) (coupler f)

/-! ## A regular anchor

We abstract out a regular metric extension to keep this step
independent of the details of the nominal clipping. `keel` selects
that extension; `Anchored` describes the availability of this data.
-/

section
open ER

/-- Regular extension through neck: `raw` exactly aligned via the
raw chart; `reg` used for coefficients and the launching phase. -/
structure Keel where
  reg : TenF
  raw : TenF

instance : Inhabited Keel := ⟨⟨0, 0⟩⟩

namespace Keel

def bed [Cur] (r : Keel) : Trip (Ten ℝ)
  | .reg => r.reg
  | .act => (I).actual
  | .host => (I).host

def diag [Cur] (r : Keel) (k : Shape) : Trip (Wave.Coeff k.Idx) :=
  fun i => k.wave (I).frozen (r.bed i)

/-- Required geometry of the keel and diagonal equations. -/
structure Anchors (r : ℋ Keel) : Prop where
  metric : Cargo 0.05 r.bed
  coef (k : Shape) : Cargo 0.05 (r.diag k)
  temporal : Ev (∀ i x, Temporal (tensor (r.bed i) x))
  size (x : ℋ (X 4)) : Near x →
    ordinary.Dom (temporalSize (tensor r.reg x)) 1
  reserve (x : ℋ (X 4)) : Near x →
    Reserve Ep.kHost RI r.reg x 1
  raw (x : ℋ (X 4)) : Near x → Reverb K r.reg x r.raw x
  align : Ev (∀ t, Wedge.skew Ep.cfg Ep.rates
    (fun z => pullMetric Ep.chart (tensor r.raw) (X.cons t z)) = 0)
  vacc {w : ℋ Win} {x : ℋ (X 4)} : Win.Foot w x →
    K.Negl ((I).frozen.C (I).actual x)
  vacf {w : ℋ Win} {x : ℋ (X 4)} : Win.Foot w x →
    K.Negl ((I).frozen.F (I).actual x)

end Keel

@[no_expose] def keel : ℋ Keel := Classical.epsilon (α := ℋ Keel) Keel.Anchors

class Anchored : Prop where
  ax : Keel.Anchors keel

lemma anchored_of_exists (h : ∃ r : ℋ Keel, Keel.Anchors r) : Anchored :=
  ⟨Classical.epsilon_spec h⟩

/-- Full coefficients for any of the three versions. -/
def twin {k : Shape} [Cur] (f : Trip (Wave.Coeff k.Idx)) : Version → Twin k.Idx :=
  fun i => Twin.of (keel.diag k i) (off f i)
end

/-! ## Some costs -/

lemma H_eq [Cur] (b : ℝ) : H.val ^ b = K.val ^ (Ep.a * b) :=
  (Real.rpow_mul K.pos.le _ _).symm

lemma price_mag : K.Mag (Ep.a * Epoch.big 47_200_000) Mild.price := by
  simp only [Mild.price, H_eq]; dominance

lemma one_loss :
    K.g.Dom (1 : ℋ ℝ) loss := by
  unfold loss
  dominance only [(I).soft_pos]

section
variable [Ladder]

lemma soft_hi : (I).soft ≤ Ep.a := by
  simp only [Region.soft, Region.mesh, Region.base]; price

lemma coarse_price :
    K.g.Dom (K.val ^ coarse) Mild.price := by
  dominance only [price_mag]

lemma loss_coarse :
    K.g.Dom loss (K.val ^ coarse) := by
  unfold loss
  dominance only [soft_hi]

lemma one_price :
    K.g.Dom (1 : ℋ ℝ) Mild.price := by
  dominance only [price_mag]

lemma loss_funds : K.Bd funds loss := by
  unfold loss; dominance only [soft_hi]

lemma loss_cost' : K.g.Dom ((RI^2)^2) loss := by
  simp only [RI, loss, Ep.σI, H_eq, Region.soft, Region.mesh, Region.base]
  dominance

lemma loss_cost : K.g.Dom (RI^2) loss := by
  dominance only [loss_cost', one_loss]

lemma fast_loss : K.g.Dom loss fast := by
  unfold loss fast Tip.B
  simp only [H_eq, Region.soft, Region.mesh, Region.base]
  dominance

lemma cap_loss (i : Fin 4) : K.g.Dom loss (cap i) := by
  cases i using Fin.cases
  · exact fast_loss
  · simp only [cap, X.cons_succ]; exact .refl

lemma cap_fast (i : Fin 4) : K.g.Dom (cap i) fast := by
  cases i using Fin.cases
  · exact Dom.refl
  · simp only [cap, X.cons_succ]
    exact fast_loss

end

variable {x : ℋ (X 4)}
variable {w : ℋ Win} {y : ℋ (X 4)}
open Win

section
variable [Ground]

lemma Deep.near (h : Deep w y) : Near (w.event y) :=
  (h.good.event h.bounds).near

lemma Deep.not_flat (h : Deep w y) : ¬ Flat (ψ (w.event y)) :=
  (h.good.event h.bounds).not_flat

lemma Deep.mem (h : Deep w y) : Ev (w.event y ∈ Ep.wedge 50) := by
  exact (h.good.event h.bounds).wedge ⟨by norm_num, by norm_num⟩
    (h.through.mono (fun a => (abs_le.mp a).2)) (by norm_num)

variable [Ladder]

lemma Deep.unit (h : Deep w y) :
    ordinary.Dom (w.d ^ ((root:ℝ)-150)) 1 := by
  have e : 0 < (root : ℝ)-150 := by price
  dominance only [e, h.good.thin, h.good.pos, small_tail]

omit [Ground] in
lemma Deep.speed (h : Deep w y) :
    ordinary.Dom (fast * w.d ^ (0.4:ℝ)) 1 := by
  have z := h.deep
  unfold fast Tip.B
  unfold threshold at z
  dominance only [z, h.good.pos]
end

/-! ## Algebra -/

section
variable {f : ℋ (X 4 → E)} {g : ℋ (X 4 → F)}

omit [Epoch] in
lemma smooth_add {g : ℋ (X 4 → E)}
    (hf : Ev (CAt ⊤ f x)) (hg : Ev (CAt ⊤ g x)) :
    Ev (CAt ⊤ (f+g) x) := by
  evt [hf, hg]
  exact hf.add hg

omit [Epoch] in
lemma smooth_bilin (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Ev (CAt ⊤ f x)) (hg : Ev (CAt ⊤ g x)) :
    Ev (CAt ⊤ (fun y => L (f y) (g y)) x) := by
  evt [hf, hg]
  exact (L.contDiff.comp_contDiffAt _ hf).clm_apply hg

lemma Steady.add {g : ℋ (X 4 → E)}
    (hf : Steady f x) (hg : Steady g x) : Steady (f+g) x where
  size := hf.size.add hg.size
  smooth := smooth_add hf.smooth hg.smooth
  high := hf.high.add hg.high

lemma Steady.bilin (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Steady f x) (hg : Steady g x) : Steady (fun y => L (f y) (g y)) x where
  size := by simpa only [mul_one] using hf.size.bilinear hg.size L
  smooth := smooth_bilin L hf.smooth hg.smooth
  high := by simpa only [mul_one] using hf.high.bilinear hg.high L

lemma Steady.const {v : ℋ E} (h : ordinary.Dom v 1) :
    Steady (fun _ => v) x :=
  ⟨h, Ev.all (CAt.const _), .const (by dominance only [h])⟩

lemma Steady.tame (hf : Steady f x) :
    K.Tame x (I).soft 0 f :=
  ⟨hf.smooth, by simpa only [Real.rpow_zero] using! hf.high⟩

lemma Steady.congr (hf : Steady f x) {g : ℋ (X 4 → E)} (he : Ev (g =ᶠ[𝓝 x] f)) :
    Steady g x where
  size := by
    evrw [he.mono fun h => h.eq_of_nhds]
    exact hf.size
  smooth := by
    evt [hf.smooth, he] with h he
    exact h.congr_of_eventuallyEq he
  high := hf.high.congr he

end

/-! ### Pair bounds -/

section

omit [Epoch]
variable {D : ℋ Deck} {a b r : ℋ ℝ}
  {f f' : ℋ (X 4 → E)} {g g' : ℋ (X 4 → F)}

lemma pair_mono (hf : Pair K D r a f f') (h : K.g.Dom a b) :
    Pair K D r b f f' where
  slow y hy := (hf.slow y hy).mono h
  env := by
    obtain ⟨v, hv, t⟩ := hf.env
    exact ⟨v, hv, fun y hy z => (t y hy z).mono h⟩
  off := hf.off

lemma pair_const {v : ℋ E} (hv : K.g.Dom v a) :
    Pair K D r a (fun _ => v) (fun _ => v) where
  slow _ _ := .const hv
  env := ⟨fun _ => v, by evt []; simp, fun _ _ _ => .const hv⟩
  off := by evt []; simp

private lemma pair_binary (hf : Pair K D r a f f') (hg : Pair K D r b g g')
    (L : E → F → G) {s : ℋ ℝ}
    (op : ∀ {A ι : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Axes A ι]
      {x : ℋ A} {c : ℋ (ι → ℝ)} {u : ℋ (A → E)} {v : ℋ (A → F)},
      K.g.Sym ⊤ u x c a → K.g.Sym ⊤ v x c b → K.g.Sym ⊤ (fun y => L (u y) (v y)) x c s) :
    Pair K D r s (fun y => L (f y) (g y)) (fun y => L (f' y) (g' y)) where
  slow y hy := op (hf.slow y hy) (hg.slow y hy)
  env := by
    obtain ⟨v, hv, t⟩ := hf.env
    obtain ⟨w, hw, u⟩ := hg.env
    refine ⟨fun z => L (v z) (w z), ?_, fun y hy z => op (t y hy z) (u y hy z)⟩
    evt [hv, hw]
    exact fun y hy => ⟨fun θ => congrArg₂ L ((hv y hy).1 θ) ((hw y hy).1 θ),
      congrArg₂ L (hv y hy).2 (hw y hy).2⟩
  off := by
    evt [hf.off, hg.off] with hf hg
    exact fun y hy e => congrArg₂ L (hf y hy e) (hg y hy e)

lemma pair_add {g g' : ℋ (X 4 → E)} (hf : Pair K D r a f f') (hg : Pair K D r a g g') :
    Pair K D r a (f+g) (f'+g') :=
  pair_binary hf hg (· + ·) Sym.add

lemma pair_bilin (hf : Pair K D r a f f') (hg : Pair K D r b g g') (L : E →L[ℝ] F →L[ℝ] G) :
    Pair K D r (a*b) (fun y => L (f y) (g y)) (fun y => L (f' y) (g' y)) :=
  pair_binary hf hg (fun x y => L x y) fun h₁ h₂ => h₁.bilinear h₂ L

lemma pair_clm (hf : Pair K D r a f f') (L : E →L[ℝ] F) :
    Pair K D r a (fun y => L (f y)) (fun y => L (f' y)) := by
  have u : K.g.Dom (fun [Cur] => L) 1 := by dominance
  simpa only [one_mul] using! pair_bilin (pair_const u) hf (.id ℝ _)

lemma pair_sum {ι : Type} (t : Finset ι) {s : ℋ ℝ}
    (u v : ℋ (ι → X 4 → E)) (g : ∀ i, Pair K D r s (u i) (v i)) :
    Pair K D r s (fun y => ∑ i ∈ t, u i y) (fun y => ∑ i ∈ t, v i y) := by
  rw [← sum_fn₂, ← sum_fn₂]
  exact sum_induction₂ _ pair_add (pair_const .zero) (fun i _ => g i)

lemma pair_pi {ι : Type} [Fintype ι] {f g : ℋ (X 4 → ι → E)}
    (h : ∀ i, Pair K D r a (fun y => f y i) (fun y => g y i)) :
    Pair K D r a f g := by
  classical
  simpa only [Finset.univ_sum_single] using pair_sum Finset.univ
    (fun i y => Pi.single i (f y i)) (fun i y => Pi.single i (g y i))
    (fun i => pair_clm (h i) (.single ℝ (fun _ => E) i))

end

/-! ### Sector bounds -/

variable {f : ℋ (Trip E)} {g : ℋ (Trip F)}

lemma Cold.add {g : ℋ (Trip E)} (hf : Cold f) (hg : Cold g) :
    Cold (f+g) where
  reg x hx := (hf.reg x hx).add (hg.reg x hx)
  frost x hx z := by
    evt [hf.frost x hx z, hg.frost x hx z] with a b
    exact congrArg₂ (· + ·) a b
  frost' x hx := by
    simp only [Pi.add_apply, add_sub_add_comm]
    exact (hf.frost' x hx).add (hg.frost' x hx)
  deep w y e := by
    simp only [Pi.add_apply, add_sub_add_comm]
    exact (hf.deep w y e).add (hg.deep w y e)

lemma Cold.same {u : ℋ (X 4 → E)} (h : ∀ x : ℋ (X 4), Steady u x) :
    Cold (fun _ => u) where
  reg _ _ := h _
  frost _ _ _ := Ev.all rfl
  frost' _ _ := by simp only [sub_self]; dominance
  deep _ _ _ := by
    simp only [sub_self]
    exact Gauge.Sym.const (a := (0 : ℋ E)) (by dominance)

lemma Cold.frozen (hf : Cold f) (h : Frost x) :
    ordinary.Dom (f .act x) 1 := by
  vdom [hf.frost' x h, (hf.reg _ h.near).size]

omit [Epoch] in
lemma bilinear_change (L : E →L[ℝ] F →L[ℝ] G) (a a' : E) (b b' : F) :
    L a b - L a' b' = L (a-a') b + L a' (b-b') := by
  rw [L.map_sub, sub_apply, (L a').map_sub, sub_add_sub_cancel]

section
variable [Ground] [Ladder]

lemma Cold.deep_reg (hf : Cold f) (h : Deep w y) :
    K.g.Sym ⊤ (f .reg ∘ w.event) y cap 1 :=
  ((hf.reg _ h.near).high.comp
    (h.good.event_fits h.bounds loss_cost)).cost cap_loss

lemma Cold.deep_act (hf : Cold f) (h : Deep w y) :
    K.g.Sym ⊤ (f .act ∘ w.event) y cap 1 := by
  have t : K.g.Sym ⊤ (f .act ∘ w.event - f .reg ∘ w.event) y cap 1 :=
    (hf.deep w y h).mono (by dominance only [h.unit])
  simpa only [Pi.sub_apply, sub_add_cancel] using t.add (hf.deep_reg h)

lemma Cold.bilin (hf : Cold f) (hg : Cold g) (L : E →L[ℝ] F →L[ℝ] G) :
    Cold (fun i x => L (f i x) (g i x)) where
  reg x hx := (hf.reg x hx).bilin L (hg.reg x hx)
  frost x hx z := by
    evt [hf.frost x hx z, hg.frost x hx z] with a b
    rw [a, b]
  frost' x hx := by
    simp only [bilinear_change]
    intro b
    apply Scale.Bd.of_dom
    apply Dom.add
    · have s : K.g.Dom (g .act x) 1 := by dominance only [hg.frozen hx]
      simpa only [mul_one] using (hf.frost' x hx b).dom.bilinear s L
    · have s : K.g.Dom (f .reg x) 1 := by dominance only [(hf.reg x hx.near).size]
      simpa only [one_mul] using s.bilinear (hg.frost' x hx b).dom L
  deep w y h := by
    have a := (hf.deep w y h).bilinear (hg.deep_act h) L
    have b := (hf.deep_reg h).bilinear (hg.deep w y h) L
    simp only [mul_one] at a
    simp only [one_mul] at b
    exact (a.add b).congr <| Ev.all <| Eventually.of_forall (fun _ => bilinear_change ..)

end

/-! ### Cargo -/

variable {a b : ℝ}

lemma Cargo.mono (hf : Cargo a f) (h : a ≤ b) : Cargo b f where
  toCold := hf.toCold
  lit x e := ⟨(hf.lit x e).1, .mono (hf.lit x e).2 h⟩
  off := hf.off
  pair D e := pair_mono (hf.pair D e) (by dominance only [h])
  warm := hf.warm
  smooth := hf.smooth
  band := hf.band.mono le_rfl le_rfl h

lemma Cargo.const {v : ℋ E} (h : ordinary.Dom v 1) (hb : K.Bd b v) :
    Cargo b (fun _ _ => v) where
  toCold := .same fun _ => .const h
  lit _ _ := ⟨.const (by dominance only [h]), .const hb⟩
  off _ _ := Ev.all rfl
  pair _ _ := pair_const hb.dom
  warm _ _ _ _ := .const h
  smooth _ _ := Ev.all (CAt.const _)
  band := (View.Band.const hb).restrict fun _ _ => ⟨trivial, Dom.refl⟩

lemma Cargo.add {g : ℋ (Trip E)} (hf : Cargo a f) (hg : Cargo a g) :
    Cargo a (f+g) where
  toCold := hf.toCold.add hg.toCold
  lit x e :=
    ⟨.add (hf.lit x e).1 (hg.lit x e).1,
     .add (hf.lit x e).2 (hg.lit x e).2⟩
  off x e := by
    evt [hf.off x e, hg.off x e] with u v
    exact congrArg₂ (· + ·) u v
  pair D e := pair_add (hf.pair D e) (hg.pair D e)
  warm D e y h := (hf.warm D e y h).add (hg.warm D e y h)
  smooth x h := smooth_add (hf.smooth x h) (hg.smooth x h)
  band := hf.band.add hg.band

lemma Cargo.bilin [Ground] [Ladder] (hf : Cargo a f) (hg : Cargo b g)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Cargo (a+b) (fun i x => L (f i x) (g i x)) where
  toCold := hf.toCold.bilin hg.toCold L
  lit x e :=
    ⟨by simpa only [zero_add] using (hf.lit x e).1.bilinear (hg.lit x e).1 L,
     (hf.lit x e).2.bilinear (hg.lit x e).2 L⟩
  off x e := by
    evt [hf.off x e, hg.off x e] with u v
    rw [u, v]
  pair D e := pair_mono (pair_bilin (hf.pair D e) (hg.pair D e) L) (by dominance)
  warm D e y h := (hf.warm D e y h).bilin L (hg.warm D e y h)
  smooth x h := smooth_bilin L (hf.smooth x h) (hg.smooth x h)
  band := hf.band.bilin hg.band L .left

lemma Cargo.congr {g : ℋ (Trip E)} (hf : Cargo a f) (he : Ev (f = g)) :
    Cargo a g := by evrw [← he]; exact hf

lemma Cargo.zero (a : ℝ) : Cargo a (0 : ℋ (Trip E)) :=
  Cargo.const (v := (0 : ℋ E)) (by dominance) (by dominance)

lemma Cargo.normal (v : E) : Cargo 0 (fun _ _ => v) :=
  .const (by dominance) (by dominance)

lemma Cargo.sum {ι : Type} (s : Finset ι) (f : ℋ (ι → Trip E))
    (hf : ∀ i, Cargo a (f i)) :
    Cargo a (fun j x => ∑ i ∈ s, f i j x) := by
  rw [← sum_fn₃]
  exact Finset.sum_induction _ _ (fun _ _ => Cargo.add) (.zero _) (fun i _ => hf i)

namespace Cargo
variable [Ground] [Ladder]

lemma clm (hf : Cargo a f) (L : E →L[ℝ] F) :
    Cargo a (fun i x => L (f i x)) := by
  simpa only [zero_add] using! (Cargo.normal L).bilin hf (.id ℝ _)

lemma smul {f : ℋ (Trip ℝ)} (hf : Cargo a f) (hg : Cargo b g) :
    Cargo (a+b) (fun i x => f i x • g i x) :=
  hf.bilin hg (.lsmul ℝ ℝ)

lemma pairUp (hf : Cargo a f) (hg : Cargo a g) :
    Cargo a (fun i x => (f i x, g i x)) := by
  apply ((hf.clm (.inl ℝ _ _)).add (hg.clm (.inr ℝ _ _))).congr
  evt []; funext i x
  exact Prod.ext (add_zero _) (zero_add _)

lemma pi {ι : Type} [Fintype ι] (f : ℋ (Trip (ι → E)))
    (h : ∀ i, Cargo a (fun j x => f j x i)) : Cargo a f := by
  classical
  simpa only [Finset.univ_sum_single] using
    Cargo.sum Finset.univ (fun i j x => Pi.single i (f j x i))
      (fun i => (h i).clm (.single ℝ (fun _ => E) i))

end Cargo

/-! ### Actual coupling -/

variable {k : Shape} {t : ℋ (Trip (Wave.Coeff k.Idx))}

section
variable [Ground] [Ladder]

lemma Cargo.discount (ht : Cargo 0.05 t) : Cargo (-0.35) (off t) := by
  have discount : Cargo (-0.4) (fun _ _ => K.val ^ (-0.4:ℝ)) :=
    .const (by dominance) (by dominance)
  exact (discount.smul ht).mono (by norm_num)

lemma Cargo.eligible (ht : Cargo 0.05 t) :
    Coupler.Good I (coupler t) where
  tame δ hδ x hx := by
    obtain ⟨a, b⟩ := ht.discount.lit x ⟨δ, hδ, hx⟩
    exact ⟨a, b.mono (by norm_num)⟩
  away δ hδ x hx away := ht.discount.off x ⟨⟨δ, hδ, hx⟩, away⟩
  fits {δ} hδ _ _ h := by
    apply pair_mono (ht.discount.pair _ (.inl ⟨δ, _, hδ, h⟩))
    simp only [H_eq]; dominance

end

lemma Cargo.twin_ready [Ground] [Ladder] [Anchored]
    (ht : Cargo 0.05 t) :
    Cargo 0.05 (twin (k := k) t) :=
  (Anchored.ax.coef k).pairUp (ht.discount.mono (by norm_num))

/-! ### Reciprocals -/

omit [Epoch] in
lemma sym_inv {c : ℋ (X 4)} {f : ℋ (X 4 → ℝ)} (h : K.g.Sym ⊤ f x c 1)
    (hl : ordinary.Dom (1 : ℋ ℝ) (f x)) :
    K.g.Sym ⊤ (fun y => (f y)⁻¹) x c 1 := by
  simpa only [inv_one] using h.inv (by dominance only [hl]) (by dominance only [hl])

lemma Steady.inv {f : ℋ (X 4 → ℝ)} (hf : Steady f x)
    (hl : ordinary.Dom (1 : ℋ ℝ) (f x)) :
    Steady (fun y => (f y)⁻¹) x := by
  have h : Ev (f x ≠ 0) := by dominance only [hl]
  refine ⟨by dominance only [hl], ?_, ?_⟩
  · evt [hf.smooth, h] with g h
    exact g.inv h
  · exact sym_inv hf.high hl

omit [Epoch] in
lemma tame_inv {f : ℋ (X 4 → ℝ)} (hf : K.Tame x a 0 f)
    (hl : ordinary.Dom (1 : ℋ ℝ) (f x)) :
    K.Tame x a 0 (fun y => (f y)⁻¹) := by
  simpa only [neg_zero] using hf.inv (by dominance only [hl])

/-- Lower bounds on a denominator. Require global nonvanishing, though
for regular version we need a uniform bound only near the axis. -/
structure Uniform (f : ℋ (Trip ℝ)) : Prop where
  lab (x : ℋ (X 4)) :
    ordinary.Dom (1 : ℋ ℝ) (f .act x)
  host (x : ℋ (X 4)) :
    ordinary.Dom (1 : ℋ ℝ) (f .host x)
  reg (x : ℋ (X 4)) :
    Near x → ordinary.Dom (1 : ℋ ℝ) (f .reg x)
  reg_ne : Ev (∀ x, f .reg x ≠ 0)

lemma Uniform.diff {f : ℋ (Trip ℝ)} (hu : Uniform f) :
    Ev (∀ x, (f .act x)⁻¹ - (f .reg x)⁻¹ =
      -(f .act x - f .reg x) * (f .act x)⁻¹ * (f .reg x)⁻¹) := by
  apply Ev.forall_iff.mpr
  intro x
  have h : Ev (f .act x ≠ 0) := by dominance only [hu.lab x]
  evt [h, hu.reg_ne] with h j
  rw [inv_sub_inv' h (j x), neg_sub, mul_comm (f .act x)⁻¹]

lemma Cold.inv [Ladder] [Ground] {f : ℋ (Trip ℝ)}
    (hf : Cold f) (hu : Uniform f) :
    Cold (fun i x => (f i x)⁻¹) where
  reg x hx := (hf.reg x hx).inv (hu.reg x hx)
  frost x h z := (hf.frost x h z).mono fun e => congrArg Inv.inv e
  frost' x h := by
    evrw [hu.diff.mono fun e => e x]
    dominance only [hf.frost' x h, hu.lab x, hu.reg x h.near]
  deep w y h := by
    have a := sym_inv (hf.deep_act h) (hu.lab _)
    have b := sym_inv (hf.deep_reg h) (hu.reg _ h.near)
    have d := ((hf.deep w y h).neg.mul a).mul b
    simp only [mul_one] at d
    apply d.congr
    evt [hu.diff] with h
    exact Eventually.of_forall fun _ => h _

/-- Pair bounds on tickets (parameterized by size, not bill). -/
def Decked (f : ℋ (Trip E)) (s : ℋ ℝ) : Prop :=
  ∀ D : ℋ Deck, Ticket D →
    Pair K D loss s (f .host ∘ D.host.y) (f .act ∘ D.act.y)

/-- Conditional reciprocal rule. Besides lower bounds we request
* coarse bounds at bill *zero* on the denominator on lit locations;
* pair and band bounds already for the reciprocal. -/
lemma Cargo.invert [Ladder] [Ground] {f : ℋ (Trip ℝ)}
    (hf : Cargo a f) (hu : Uniform f)
    (ht : ∀ x : ℋ (X 4), Lit x → K.Tame x coarse 0 (f .act))
    (hp : Decked (fun i x => (f i x)⁻¹) (K.val ^ b))
    (hb : (View.of K (Ep.wedge 50)).Band root (4*p) b (fun x => (f .act x)⁻¹))
    (h : 0 ≤ b) :
    Cargo b (fun i x => (f i x)⁻¹) where
  toCold := hf.toCold.inv hu
  lit x l := ⟨tame_inv (hf.lit x l).1 (hu.host x), .mono (tame_inv (ht x l) (hu.lab x)) h⟩
  off x e := (hf.off x e).mono fun e => congrArg Inv.inv e
  pair := hp
  warm D e y hy := (hf.warm D e y hy).inv (hu.host _)
  smooth x hx := by
    have he : Ev (f .act x ≠ 0) := by dominance only [hu.lab x]
    evt [hf.smooth x hx, he] with g he
    exact g.inv he
  band := hb

/-! ## Decks -/

variable {D : ℋ Deck}

def Seen (x : ℋ (X 4)) : Prop := Lit x ∨ ∃ w, Foot w x

namespace Ticket

lemma valid (h : Ticket D) : Ev D.Valid := by
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> exact h.valid

lemma opened (h : Ticket D) : Ev (IsOpen D.dom) :=
  h.valid.mono fun t => t.act.open_dom

lemma transfer_id (h : Ticket D) :
    (∃ l, Opt.Registered I l D) ∨ Mild.Registered D := by
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · exact .inl (h.registered (Ev.all rfl))
  · exact .inr h.registered

lemma match_geom (h : Ticket D) :
    Ev (D.host.g = (I).host ∧ D.act.g = (I).actual ∧
      D.host.a = (I).aux ∧ D.act.a = (I).aux) := by
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · evt [h.host, h.act] with u v
    exact ⟨u.1, (v rfl).1, u.2.1, (v rfl).2.1⟩
  · evt [h.host, h.act] with u v
    exact ⟨u.1, v.1, u.2.1, v.2.1⟩

lemma host (h : Ticket D) (hy : Ev (y ∈ D.dom)) :
    Ev (y ∈ D.host.dom) := by
  evt [h.valid, hy] with h hy
  rwa [h.same]

lemma seen [Ground] (h : Ticket D) (hy : Ev (y ∈ D.dom)) :
    Seen (D.host.y y) ∧ Seen (D.act.y y) := by
  have g := h.host hy
  rcases h with ⟨δ, _, m, h⟩ | ⟨w, hw, b, h⟩
  · have j : Margin (0.25*δ) := m.mul (by norm_num) (by norm_num)
    constructor
    · left; refine ⟨_, j, ?_⟩
      evt [g, h.safe] with g safe
      exact safe _ (.inl ⟨_, g, rfl⟩)
    · left; refine ⟨_, j, ?_⟩
      evt [hy, h.safe] with g safe
      exact safe _ (.inr ⟨_, g, rfl⟩)
  · exact ⟨.inr ⟨_, hw.foot b h.size_host g⟩, .inr ⟨_, hw.foot b h.size_act hy⟩⟩

lemma specs [Ladder] (h : Ticket D) :
    Fast D ∧ ∃ u, Table K D loss u ∧ K.g.Dom u Mild.price := by
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · refine ⟨h.toFast, _, h.toTable, ?_⟩
    unfold Mild.price; dominance
  · exact ⟨h.toFast, _, h.toTable, Dom.refl⟩
end Ticket

/-! ### Differentiating a pair

Differentiate the envelope through the substitution
`z ↦ (z, Ω*z₀)`. Price a chart derivative by coarse rate.
Then for a cylinder derivative, also pay for the inverse Jacobian.
-/

section
variable [Ladder]

namespace Ticket

lemma costs (h : Ticket D) :
    (∀ i, K.g.Dom (Opt.cap loss D.ℓ i) (K.val ^ coarse)) ∧
    K.g.Dom (loss * D.Ω) (K.val ^ coarse) := by
  obtain ⟨v, _, t, _⟩ := h.specs
  exact v.coarse_bounds I t

variable {s : ℋ ℝ}

lemma env (h : Ticket D) {v : ℋ (X 4 → E)} (hv : Envelope K D loss s v)
    (hy : Ev (y ∈ D.dom)) :
    K.g.Sym ⊤ v y (fun _ => K.val ^ coarse) s :=
  hv.sym h.opened hy _ h.costs.1 h.costs.2

end Ticket
end

private abbrev graph (Ω : ℝ) : X 4 →L[ℝ] X 4 × ℝ :=
  (ContinuousLinearMap.id ℝ _).prod (Ω • Axes.coord 0)

private def phaseDer (u : X 4 × ℝ → E) (Ω : ℝ) (i : Fin 4) (p : X 4 × ℝ) : E :=
  fderiv ℝ u p (graph Ω (axis (X 4) i))

omit [Epoch] in
private lemma phase_der (u : X 4 × ℝ → E) (Ω : ℝ) (i : Fin 4) :
    phaseDer u Ω i = fun p =>
      pd (.inl i) u p + (Ω * axis (X 4) i 0) • pd (.inr ()) u p := by
  funext p
  unfold phaseDer pd
  rw [← map_smul, ← map_add]
  congr 1
  let e := axis (X 4) i
  change (e, Ω * e 0) = (e, (0 : ℝ)) + (Ω * e 0) • (0, 1)
  simp

omit [Epoch] in
private lemma phase_period {d : Set (X 4)} (hd : IsOpen d)
    (u : X 4 × ℝ → E)
    (per : ∀ x ∈ d, ∀ θ, u (x, θ + 2*Real.pi) = u (x, θ))
    (Ω : ℝ) (i : Fin 4) (y : X 4) (hy : y ∈ d) (θ : ℝ) :
    phaseDer u Ω i (y, θ + 2*Real.pi) = phaseDer u Ω i (y, θ) := by
  have e : (fun z => u (z + (0, 2*Real.pi))) =ᶠ[𝓝 (y, θ)] u := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hd.mem_nhds hy)]
    rintro ⟨x, θ⟩ hx
    simpa using per x hx θ
  have g := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at g
  simp only [Prod.mk_add_mk, add_zero] at g
  unfold phaseDer
  rw [g]

namespace Ticket
variable [Ladder] {s : ℋ ℝ}

lemma env_pd (h : Ticket D) {v : ℋ (X 4 → E)} (hv : Envelope K D loss s v)
    (i : Fin 4) :
    Envelope K D loss (s * K.val ^ coarse) (pd i v) := by
  obtain ⟨u, he, hi⟩ := hv
  refine ⟨phaseDer u D.Ω i, ?_, ?_⟩
  · apply Ev.forall_iff.mpr
    intro y
    apply Ev.imp_iff.mpr
    intro hy
    have diff : Ev (CAt 1 u (graph D.Ω y)) := (hi y hy _).uc 1 le_top
    evt [h.opened, he, diff, hy] with op e g hy
    refine ⟨phase_period op u (fun x hx => (e _ hx).1) _ _ y hy, ?_⟩
    have eg : u ∘ graph D.Ω =ᶠ[𝓝 y] v :=
      eventually_of_mem (op.mem_nhds hy) fun _ hx => (e _ hx).2
    rw [← pd_congr i eg]
    exact (pd_of i (g.diff1.hasFDerivAt.comp y (graph D.Ω).hasFDerivAt)).symm
  · intro y hy θ
    simp only [phase_der]
    have g := hi y hy θ
    apply Gauge.Sym.add
    · exact (g.pd _ le_top).mono ((Dom.refl).mul (h.costs.1 i))
    · apply ((Gauge.Sym.const Dom.refl).smul (g.pd _ le_top)).mono
      change K.g.Dom ((D.Ω * axis (X 4) i 0) * (s * loss)) _
      dominance only [h.costs.2]

lemma through (h : Ticket D) {u v : ℋ (X 4 → E)}
    (hv : Pair K D loss s u v) (i : Fin 4) :
    Pair K D loss (s * K.val ^ coarse) (pd i u) (pd i v) where
  slow y hy := ((hv.slow y hy).pd i le_top).mono (Dom.refl.mul loss_coarse)
  env := h.env_pd hv.env i
  off := by
    evt [h.opened, hv.off] with ho e
    intro y hy hz
    exact pd_congr _ (eventually_of_mem
      (inter_mem (ho.mem_nhds hy)
        (((continuous_apply 0).abs).continuousAt.eventually (eventually_gt_nhds hz)))
      fun _ t => e _ t.1 t.2)
end Ticket

open Slab in
def mapBox (b : Box) : Map := ⟨b.y, b.inv⟩

omit [Epoch] in
lemma box_at {b : Box} {y : X 4} (h : b.Valid) (hy : y ∈ b.dom) :
    (mapBox b).At y where
  event := h.smooth_y y hy
  coord := h.smooth_inv _ ⟨y, hy, rfl⟩
  left := eventually_of_mem (h.open_dom.mem_nhds hy) fun _ hy => h.inv_y hy
  right := eventually_of_mem (h.open_patch.mem_nhds ⟨y, hy, rfl⟩) fun _ hy => (h.land hy).2

omit [Epoch] in
lemma inverse_box {b : Box} {y : X 4} (h : b.Valid) (hy : y ∈ b.dom) :
    jac (mapBox b).coord ((mapBox b).event y) = (b.J y).inv := by
  change jac b.inv (b.y y) = _
  rw [h.jac_inv ⟨_, hy, rfl⟩, h.inv_y hy]

omit [Epoch] in
lemma reverse_box {b : Box} {y : X 4} (h : b.Valid) (hy : y ∈ b.dom)
    {v : X 4 → E} (hv : CAt 1 (v ∘ b.y) y) (i : Fin 4) :
    (pd i v ∘ b.y) y =
      ∑ j : Fin 4, (b.J y).inv j i • pd j (v ∘ b.y) y := by
  simpa only [inverse_box h hy] using! (box_at h hy).reverse hv i

/-- Coordinate projection for nested matrices. -/
def entry (i j : Fin 4) : Mat 4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : X 4 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)

variable {s : ℋ ℝ}

lemma Ticket.of_eq (h : Ticket D) {u v u' v' : ℋ (X 4 → E)}
    (g : Pair K D loss s u v)
    (e : Ev (∀ y ∈ D.dom, u' y = u y ∧ v' y = v y)) :
    Pair K D loss s u' v' where
  slow y hy := by
    apply (g.slow y hy).congr
    evt [h.opened, e, hy] with op e hy
    exact eventually_of_mem (op.mem_nhds hy) fun _ hy => (e _ hy).1
  env := by
    obtain ⟨f, hf, t⟩ := g.env
    refine ⟨f, ?_, t⟩
    evt [hf, e]
    exact fun y hy => ⟨(hf _ hy).1, (hf _ hy).2.trans (e _ hy).2.symm⟩
  off := by
    evt [g.off, e] with a e
    exact fun y hy r => (e _ hy).2.trans ((a _ hy r).trans (e _ hy).1.symm)

namespace Ticket
variable [Ladder]

lemma pd_cyl (h : Ticket D) {u v : ℋ (X 4 → E)}
    (g : Pair K D loss s (u ∘ D.host.y) (v ∘ D.act.y)) (i : Fin 4) :
    Pair K D loss (s * Mild.price^2)
      (pd i u ∘ D.host.y) (pd i v ∘ D.act.y) := by
  obtain ⟨_, _, t, r⟩ := h.specs
  apply h.of_eq (pair_sum Finset.univ
    (fun j y => (D.host.J y).inv j i • pd j (u ∘ D.host.y) y)
    (fun j y => (D.act.J y).inv j i • pd j (v ∘ D.act.y) y)
    (fun j => pair_mono
      (pair_bilin (pair_clm t.jac_inv (entry j i)) (h.through g j) (.lsmul ℝ ℝ))
      (by dominance only [r, coarse_price])))
  apply Ev.forall_iff.mpr; intro y
  apply Ev.imp_iff.mpr; intro hy
  evt [hy, h.host hy, h.valid, (g.slow y hy).uc 1 le_top,
    (h.env g.env hy).uc 1 le_top] with hy hh a b c
  exact ⟨reverse_box a.host hh b i, reverse_box a.act hy c i⟩

end Ticket

lemma Decked.pd [Ladder] (h : Decked f s) (i : Fin 4) :
    Decked (fun b => pd i (f b)) (s * Mild.price^2) :=
  fun _ t => t.pd_cyl (h _ t) i

lemma Decked.mono (h : Decked f s) {r : ℋ ℝ} (m : K.g.Dom s r) :
    Decked f r :=
  fun _ t => pair_mono (h _ t) m

lemma Decked.pds [Ladder] (h : Decked f s) (w : List (Fin 4)) :
    Decked (fun b => pds w (f b)) (s * Mild.price^(2*w.length)) := by
  induction w with
  | nil =>
    simpa only [List.length_nil, Nat.mul_zero, pow_zero, mul_one] using! h
  | cons i w ih =>
    simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, pow_add, ← mul_assoc] using! ih.pd i

/-- Two shifts are enough to obtain the equation coefficients. -/
lemma Decked.shift [Ladder] (h : Decked f s) {w : List (Fin 4)} (hw : w.length ≤ 2) :
    Decked (fun b => StableAttractors.pds w (f b)) (s * Mild.price^4) := by
  apply (h.pds w).mono
  dominance only [price_mag, hw]

/-! ## Reversing derivatives more generally

Through a chart, estimate cylinder derivatives from chart
derivatives, paying also for the inverse Jacobian. Also yields
derivative bounds for the inverse map itself.
-/

open Slab (Map)
variable {m : ℋ Map}

/-- Price of a cylinder derivative in the chart. -/
structure Reversible (m : ℋ Map) (y : ℋ (X 4)) (c : ℋ (X 4)) (r : ℋ ℝ) : Prop where
  through : Ev (∀ᶠ z in 𝓝 y, m.At z)
  price : ∃ b : ℋ ℝ, K.g.Sym ⊤ (jac m.coord ∘ m.event) y c b ∧
    ∀ i : Fin 4, K.g.Dom (b * c i) r

namespace Reversible

omit [Epoch]

variable {c : ℋ (X 4)} {r : ℋ ℝ} {v : ℋ (X 4 → E)}
  (h : Reversible m y c r)
include h

lemma here : Ev (m.At y) :=
  h.through.mono fun e => e.self_of_nhds

lemma single (g : K.g.Sym ⊤ (v ∘ m.event) y c s) (i : Fin 4) :
    K.g.Sym ⊤ (pd i v ∘ m.event) y c (s * r) := by
  obtain ⟨b, q, d⟩ := h.price
  have a (j : Fin 4) : K.g.Sym ⊤
      (fun z => jac m.coord (m.event z) j i • pd j (v ∘ m.event) z) y c (s*r) :=
    ((q.clm (entry j i)).smul (g.pd j le_top)).mono (by dominance only [d j])
  apply (Sym.sum Finset.univ (fun j _ => a j)).congr
  evt [g.uc 1 le_top, h.through] with smooth rev
  filter_upwards [rev, smooth.ev (by decide)]
  intro z hz sm
  exact hz.reverse sm i

lemma many (g : K.g.Sym ⊤ (v ∘ m.event) y c s) (w : List (Fin 4)) :
    K.g.Sym ⊤ (pds w v ∘ m.event) y c (s * r ^ w.length) := by
  induction w with
  | nil => simpa only [List.length_nil, pow_zero, mul_one] using! g
  | cons i w ih =>
    simpa only [List.length_cons, pow_succ, ← mul_assoc] using! h.single ih i

lemma reverse (g : K.g.Sym ⊤ (v ∘ m.event) y c s) :
    K.g.Sym ⊤ v (m.event y) (fun _ => r) s where
  uc := by
    intro n hn
    evt [g.uc n hn, h.here] with vg e
    exact e.uncompose vg
  bound w _ _ := by
    simpa using (h.many g w).val

lemma coord (hy : K.Bd 0 y) (hc : ∀ i : Fin 4, K.g.Dom (1 : ℋ ℝ) (c i)) :
    K.g.Sym ⊤ m.coord (m.event y) (fun _ => r) 1 := by
  apply h.reverse
  have a : K.g.Sym ⊤ (fun z => z) y (fun _ => 1) 1 := by
    simpa only [Real.rpow_zero] using (Scale.Tame.id (σ := 0) hy (by norm_num)).sym
  exact (a.cost hc).congr (h.here.mono fun t => t.left)

end Reversible

/-! ### Application to optical decks -/

section

lemma map_surface {b : ℋ Box} (hb : Ev b.Valid) (hy : Ev (y ∈ b.dom))
    (h : K.g.Sym ⊤ (fun z => (b.J z).inv) y (fun _ => Mild.price) Mild.price) :
    Reversible (mapBox b) y (fun _ => Mild.price) (Mild.price * Mild.price) where
  through := by
    evt [hb, hy]
    exact eventually_of_mem (hb.open_dom.mem_nhds hy) fun _ => box_at hb
  price := by
    refine ⟨Mild.price, h.congr ?_, fun _ => Dom.refl⟩
    evt [hb, hy]
    exact eventually_of_mem (hb.open_dom.mem_nhds hy) fun _ => inverse_box hb

lemma map_mild {b : ℋ Box} (hb : Ev b.Valid) (hy : Ev (y ∈ b.dom))
    (h : K.g.Sym ⊤ b.J y (fun _ => Mild.price) Mild.price) :
    Reverb.Mild K b.y y := by
  have j : K.Sym (Ep.a * Epoch.big 47_200_000)
      (0 + Ep.a * Epoch.big 47_200_000) (jac b.y) y := by
    simpa only [zero_add, Scale.Sym, Mild.price, H_eq] using! h
  refine Reverb.mild_drift (j.kwander ?_) ?_ ?_
  · apply UCAt.of_ev; evt [hb, hy]; exact hb.smooth_y _ hy
  · dominance
  · intro; dominance

structure Surface (b : ℋ Box) (y : ℋ (X 4)) : Prop where
  rev : Reversible (mapBox b) y (fun _ => Mild.price) (Mild.price * Mild.price)
  mild : Reverb.Mild K b.y y

variable [Ladder]

lemma Ticket.surfaces (h : Ticket D) (hy : Ev (y ∈ D.dom)) :
    Surface D.host y ∧ Surface D.act y := by
  obtain ⟨_, _, t, p⟩ := h.specs
  constructor
  · have a := h.valid.mono fun u => u.host
    have b := h.host hy
    have cost := loss_coarse.trans coarse_price
    exact ⟨map_surface a b (((t.jac_inv.slow y hy).cost (fun _ => cost)).mono p),
      map_mild a b (((t.jac.slow y hy).cost (fun _ => cost)).mono p)⟩
  · have a := h.valid.mono fun u => u.act
    exact ⟨map_surface a hy (((h.env t.jac_inv.env hy).cost (fun _ => coarse_price)).mono p),
      map_mild a hy (((h.env t.jac.env hy).cost (fun _ => coarse_price)).mono p)⟩

lemma Surface.inv {b : ℋ Box} (h : Surface b y) (hy : K.Bd 0 y) :
    K.Tame (b.y y) funds 0 b.inv :=
  ⟨h.rev.here.mono fun a => a.coord, by
    simp only [Real.rpow_zero]
    exact (h.rev.coord hy (fun _ => one_price)).cost
      (fun _ => by dominance only [price_mag])⟩

variable [Ground]

/-- Restore pairs through a negligible adjustment, requiring exact
agreement off shutter also for the adjusted versions. -/
lemma Ticket.restore (h : Ticket D)
    (u v u' v' : ℋ (X 4 → E)) (hs : ¬K.Negl s)
    (hu : ∀ x : ℋ (X 4), Seen x → Reverb K u x u' x)
    (hv : ∀ x : ℋ (X 4), Seen x → Reverb K v x v' x)
    (g : Pair K D loss s (u ∘ D.host.y) (v ∘ D.act.y))
    (e : Ev (∀ y ∈ D.dom, D.w < |y 0| → v' (D.act.y y) = u' (D.host.y y))) :
    Pair K D loss s (u' ∘ D.host.y) (v' ∘ D.act.y) := by
  have p : Pair K D loss s (u' ∘ D.host.y - u ∘ D.host.y)
      (v' ∘ D.act.y - v ∘ D.act.y) := by
    have hn : ¬ K.Negl loss := by unfold loss; dominance
    refine ⟨fun y hy => ?_, Slow.envelope (fun y hy => ?_) ?_, ?_⟩
    · exact ((hu _ (h.seen hy).1).comp (h.surfaces hy).1.mild).symm.mute hs (fun _ => hn)
    · exact ((hv _ (h.seen hy).2).comp (h.surfaces hy).2.mild).symm.mute hs (fun _ => hn)
    · obtain ⟨_, _, t, _⟩ := h.specs
      exact t.scales.mono fun a => ⟨a.1, a.2.1⟩
    · evt [g.off, e] with a e
      exact fun _ t r => congrArg₂ (· - ·) (e _ t r) (a _ t r)
  simpa only [sub_add_cancel] using pair_add p g

end

/-! ### Application to wide charts, using the reserve -/

section
variable [Ground] [Ladder]

lemma Reserve.event {n : ℕ} {f : ℋ (X 4 → E)}
    (hf : Reserve n loss f (w.event y) s)
    (h : Good w) (hy : ordinary.Dom y 1) (hn : n ≤ Ep.kHost) :
    Reserve n loss (f ∘ w.event) y s where
  low := hf.low.comp ((h.event_fits_low hy).lower (by exact_mod_cast hn))
  high := hf.high.comp (h.event_fits hy loss_cost)

lemma Win.Good.wjac (h : Good w) (hy : ordinary.Dom y 1) :
    Reserve 4 loss (jac w.coord ∘ w.event) y w.z⁻¹ :=
  ((h.cjac hy).move (by decide) loss_cost).event h hy (by have := kHost_big; omega)

lemma Win.Good.whess (h : Good w) (hy : ordinary.Dom y 1) (i : Fin 4) :
    Reserve 4 loss (pd i (jac w.coord) ∘ w.event) y w.z⁻¹ :=
  ((h.cjac hy).pdList (by dominance only [ri_lo]) loss_cost' [i] (by norm_num)).event
    h hy (by have := kHost_big; omega)

def Win.map [Cur] (w : Win) : Map := ⟨w.event, w.coord⟩

omit [Ladder] in
lemma Win.Good.fullMap (h : Good w) :
    Ev (∀ y, w.map.At y) := by
  evt [h.left, h.right, coord_smooth w, event_smooth w] with l r c e
  exact fun _ => ⟨e _, c _, Eventually.of_forall l, Eventually.of_forall r⟩

lemma Deep.reverse (h : Deep w y) :
    Reversible w.map y cap (w.d ^ (-2 : ℝ)) where
  through := h.good.fullMap.mono fun t => Eventually.of_forall t
  price := by
    refine ⟨w.z⁻¹, (h.good.wjac h.bounds).high.cost cap_loss, fun i => ?_⟩
    unfold z
    dominance only [h.speed, h.good.pos, h.good.thin, small_tail, large, cap_fast i]

lemma Win.Good.reverse (h : Good w) (hy : ordinary.Dom y 1) :
    Reversible w.map y (fun _ => loss) (w.z⁻¹ * loss) where
  through := h.fullMap.mono fun t => Eventually.of_forall t
  price := ⟨_, (h.wjac hy).high, fun _ => Dom.refl⟩

lemma Win.Good.inv (h : Good w) (hy : ordinary.Dom y 1) (q : ℝ) (hq : K.Lo (-q) w.d) :
    K.Tame (w.event y) (q + funds) 0 w.coord := by
  refine ⟨(coord_smooth w).mono (fun a => a _), ?_⟩
  simp only [Real.rpow_zero]
  apply ((h.reverse hy).coord (by dominance only [hy]) (fun _ => one_loss)).cost
  intro i
  unfold z
  dominance only [large, hq, loss_funds]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
