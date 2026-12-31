module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinFormula
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonPrederiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinElementary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamFT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

/-!
# Symbol testing under changes of variables

A box is a context for `Sym`. Box maps pull `Sym` despite the squarefree mask.
Parameter labels control the mask. A box map respects them (`Tied`):
a labeled coordinate depends to first order (in a neighborhood) only on like-labeled ones.
There is also one marker (for inner reserve axes), allowed twice in the mask.
Base box: the testing parameter. `more` adjoins free variables
(e.g., integration variables).

The point is to express estimates for arbitrary families tilting within the
allowed scales, even through many levels of integration and varying arguments.
Applying an estimate in context then just needs pulling back some hypotheses
using box maps. A typical integral is estimated in the enlarged context with a
fresh integration variable (sometimes at a high derivative cost used only to
certify joint smoothness), giving both the justification for differentiating
and the desired estimate.

* `A.S` (Sym), `A.D` (Drift), `Map` (Fits respecting mask).
* `Still`: symbol with extra gain for positive derivatives.
* Integrals (including varying time intervals with slow endpoints).
* `A.Near`: germwise statement.
* `Tiny`: symbol of size negligible relative to a given size.
* `steady`: use Still algebra for regular symbols.
* Helpers for cutoffs, integrals on balls and isotropic Fourier bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

open scoped Dominance Est
open Filter Topology

/-- Parameter labels each used once; a reserve marker can be used twice. -/
def Labels {ι : Type} : Mask (ι ⊕ Unit) :=
  Mask.simple.pairMask (Mask.limit 2)

lemma memLabels {ι κ : Type} (l : κ → Option (ι ⊕ Unit)) (w : List κ) :
    w ∈ Labels.via l ↔
      w.filterMap (fun j ↦ (l j).bind (Sum.elim some (fun _ ↦ none))) ∈ Mask.simple ∧
      (w.filterMap (fun j ↦ (l j).bind (Sum.elim (fun _ ↦ none) some))).length ≤ 2 := by
  rw [← List.filterMap_filterMap, ← List.filterMap_filterMap]
  rfl

/-- Symbol context. Labels determine the mask; we carry an explicit mask too,
to ensure definitional matches (`simple` on `base`, `left` on `more`, etc.). -/
structure Box (K : Scale) (ι : Type) where
  E : Type
  J : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [axes : Axes E J]
  [finite : Fintype J]
  x : ℋ E
  c : ℋ (J → ℝ)
  lab : J → Option (ι ⊕ Unit)
  mask : Mask J
  tagged : mask = Labels.via lab

variable {K : Scale} {ι : Type} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s t : ℋ ℝ}
variable {A B C : Box K ι}

namespace Box
attribute [instance] group space axes finite

abbrev S (C : Box K ι) (f : ℋ (C.E → F)) (s : ℋ ℝ) :=
  K.g.Sym ⊤ f C.x C.c s C.mask

abbrev D (C : Box K ι) (f : ℋ (C.E → F)) (s : ℋ ℝ) :=
  K.g.Drift ⊤ f C.x C.c s C.mask

structure Map (A B : Box K ι) (φ : ℋ (A.E → B.E)) : Prop where
  pt : Ev (φ A.x = B.x)
  fits : K.g.Fits ⊤ φ A.x A.c B.c A.mask
  tied : Gauge.Tied A.lab B.lab φ A.x

namespace Map
open scoped EvRW
variable {φ : ℋ (A.E → B.E)}

theorem pullD (h : Map A B φ) {f : ℋ (B.E → F)} (hf : B.D f s) :
    A.D (fun y ↦ f (φ y)) s := by
  have hφ := h.fits
  unfold D at hf ⊢
  rw [B.tagged] at hf
  rw [A.tagged] at hφ ⊢
  evrw [← h.pt] at hf
  exact hf.comp_mask hφ h.tied

theorem pull (h : Map A B φ) {f : ℋ (B.E → F)} (hf : B.S f s) :
    A.S (fun y ↦ f (φ y)) s :=
  (h.pullD hf.drift).sym (by evrw [h.pt]; exact hf.val)

theorem pullFits {κ : Type} [Axes F κ] {d : ℋ (κ → ℝ)}
    (h : Map A B φ) {f : ℋ (B.E → F)} (hf : K.g.Fits ⊤ f B.x B.c d B.mask) :
    K.g.Fits ⊤ (fun y ↦ f (φ y)) A.x A.c d A.mask := by
  have hφ := h.fits
  rw [B.tagged] at hf
  rw [A.tagged] at hφ ⊢
  evrw [← h.pt] at hf
  exact hf.comp_mask hφ h.tied

theorem thenMap (h : Map A B φ) {ψ : ℋ (B.E → C.E)} (k : Map B C ψ) :
    Map A C (fun y ↦ ψ (φ y)) where
  pt := by evrw [h.pt]; exact k.pt
  fits := h.pullFits k.fits
  tied i j hj he := by
    have hu (b : B.J) : Ev (∀ᶠ y in 𝓝 A.x,
        Axes.coord b (pd i φ y) • Axes.coord j (pd b ψ (φ y)) = 0) := by
      by_cases e : B.lab b = C.lab j
      · exact (h.tied i b (e ▸ hj) (e ▸ he)).mono fun ht ↦
          ht.mono fun y hy ↦ by rw [hy, zero_smul]
      · evt [h.pt, h.fits.uc.continuous, k.tied b j hj e] with h₀ hc ht
        exact (hc.eventually (h₀ ▸ ht)).mono fun y hy ↦ by rw [hy, smul_zero]
    evt [h.pt, h.fits.uc.ev_one le_top, k.fits.uc.ev_one le_top,
      eventually_all.mpr hu] with h₀ hf hg ht
    rw [← h₀] at hg
    filter_upwards [hf.ev (by decide), hf.continuousAt.eventually (hg.ev (by decide)),
      eventually_all.mpr ht] with y hf hg ht
    rw [pd_comp _ hg.diff1 hf.diff1]
    simp only [map_sum, map_smul, ht, Finset.sum_const_zero]

end Map

theorem refl (A : Box K ι) : Map A A (fun y ↦ y) where
  pt := Ev.all rfl
  fits := .id
  tied := .id

abbrev base (K : Scale) [Axes F ι] [Fintype ι] (p : ℋ F) (c : ℋ (ι → ℝ)) :
    Box K ι where
  E := F
  J := ι
  x := p
  c := c
  lab := fun i ↦ some (.inl i)
  mask := Mask.simple
  tagged := by
    ext w
    simp [memLabels]

variable {Y κ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y κ] [Fintype κ]
  {y : ℋ Y} {d : ℋ (κ → ℝ)}

/-- Adjoin independent variables to the context. -/
abbrev more (A : Box K ι) (y : ℋ Y) (d : ℋ (κ → ℝ)) : Box K ι where
  E := A.E × Y
  J := A.J ⊕ κ
  x := (A.x, y)
  c := Sum.elim A.c d
  lab := Sum.elim A.lab (fun _ ↦ none)
  mask := A.mask.left
  tagged := by
    rw [A.tagged, Mask.via_left]

abbrev Fits (A : Box K ι) (f : ℋ (A.E → Y)) (d : ℋ (κ → ℝ)) :=
  K.g.Fits ⊤ f A.x A.c d A.mask

theorem Map.pair {φ : ℋ (A.E → B.E)} (h : Map A B φ) {g : ℋ (A.E → Y)}
    (pt : Ev (g A.x = y)) (hg : A.Fits g d) :
    Map A (B.more y d) (fun z ↦ (φ z, g z)) where
  pt := (h.pt.and pt).mono fun k ↦ Prod.ext k.1 k.2
  fits := h.fits.prodMk hg
  tied := h.tied.prodMk .untagged

theorem insert (A : Box K ι) (y : ℋ Y) (d : ℋ (κ → ℝ)) :
    Map A (A.more y d) (fun z ↦ (z, y)) :=
  A.refl.pair (Ev.all rfl) (Gauge.Fits.const y)

theorem drop (A : Box K ι) (y : ℋ Y) (d : ℋ (κ → ℝ)) :
    Map (A.more y d) A (fun z ↦ z.1) where
  pt := Ev.all rfl
  fits := Gauge.Fits.fst_proj
  tied := .fst

theorem fresh (A : Box K ι) (y : ℋ Y) (d : ℋ (κ → ℝ)) :
    (A.more y d).Fits (fun z ↦ z.2) d :=
  Gauge.Fits.snd_proj

theorem fresh_coord (A : Box K ι) (i : κ) (h : K.g.Dom (1 : ℋ ℝ) (s * d i)) :
    (A.more y d).D (fun z ↦ Axes.coord i z.2) s :=
  Gauge.Drift.coord_self (Sum.inr i) h

theorem fresh_d (A : Box K ι) (h : ∀ i, K.g.Dom (1 : ℋ ℝ) (s * d i)) :
    (A.more y d).D (fun z ↦ z.2) s :=
  Gauge.Drift.of_coord fun i ↦ fresh_coord A i (h i)

theorem pd_right (A : Box K ι) {f : ℋ (A.E × Y → F)}
    (h : (A.more y d).D f s) (i : κ) :
    (A.more y d).S (fun z ↦ pd i (fun y ↦ f (z.1, y)) z.2) (s * d i) :=
  Gauge.Drift.pd_fiber h i le_top

theorem Map.more {φ : ℋ (A.E → B.E)} (h : Map A B φ) (y : ℋ Y) (d : ℋ (κ → ℝ)) :
    Map (A.more y d) (B.more y d) (fun z ↦ (φ z.1, z.2)) :=
  ((A.drop y d).thenMap h).pair (Ev.all rfl) (A.fresh y d)

abbrev recost (A : Box K ι) (d : ℋ (A.J → ℝ)) : Box K ι := { A with c := d }

theorem pay (A : Box K ι) (d : ℋ (A.J → ℝ)) (h : ∀ i, K.g.Dom (A.c i) (d i)) :
    Map (A.recost d) A (fun z ↦ z) where
  pt := Ev.all rfl
  fits := A.refl.fits.cost_left h
  tied := .id

/-- Multiply costs. -/
abbrev up (A : Box K ι) (v : ℋ ℝ) := A.recost (fun i ↦ v * A.c i)

theorem pay_up (A : Box K ι) {v : ℋ ℝ} (h : K.g.Dom (1 : ℋ ℝ) v) :
    Map (A.up v) A (fun z ↦ z) :=
  pay A _ (fun _ ↦ by dominance only [h])

theorem drift_up {f : ℋ (A.E → F)} (hf : A.D f s) {v : ℋ ℝ}
    (h : K.g.Dom (1 : ℋ ℝ) v) (ht : K.g.Dom s (t*v)) :
    (A.up v).D f t := by
  dsimp only [D, up, recost]
  exact hf.reprice (fun _ ↦ by dominance only [h]) (fun _ ↦ by dominance only [ht])

/-- Decay to arbitrary order absorbs the loss from inflating costs. -/
theorem absorb (v : ℋ ℝ) {f : ℋ (A.E → F)}
    (hf : ∀ n : ℕ, (A.up v).S f (s / v^n)) :
    A.S f s := by
  dsimp only [S, up, recost] at hf
  refine ⟨(hf 0).uc, fun w hw hm ↦ ((hf w.length).bound w hw hm).trans ?_⟩
  simp only [List.prod_map_mul, List.map_const', List.prod_replicate]
  change K.g.Dom (s / v^w.length * (v^w.length * (w.map A.c).prod)) (s * (w.map A.c).prod)
  dominance only

theorem drift_smul {f : ℋ (A.E → F)} (hf : A.D f s) {a : ℋ ℝ}
    (h : K.g.Dom (a*s) t) : A.D (fun z ↦ a • f z) t := by
  let L : ℋ (F →L[ℝ] F) := a • ContinuousLinearMap.id ℝ _
  have k : K.g.Dom L a := by dominance +zeta only
  exact (hf.map k).mono h

/-! ## Symbols with a drift gain

The ratio δ is usually small, but δ=1 also useful for falling back to plain Sym.
Est rules synthesize the size, for fixed δ. -/

@[estimate f -s]
structure Still (A : Box K ι) (δ : ℋ ℝ) (f : ℋ (A.E → F)) (s : ℋ ℝ) : Prop where
  sym : A.S f s
  drift : A.D f (δ*s)

variable {G H : Type}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {δ : ℋ ℝ}

theorem Map.pullStill {φ : ℋ (A.E → B.E)} (h : Map A B φ)
    {f : ℋ (B.E → F)} (hf : B.Still δ f s) :
    A.Still δ (fun z ↦ f (φ z)) s :=
  ⟨h.pull hf.sym, h.pullD hf.drift⟩

namespace Still
variable {f g : ℋ (A.E → F)}

theorem val (h : A.Still δ f s) : K.g.Dom (f A.x) s := h.sym.val

@[est_weaken] theorem mono (h : A.Still δ f s) (hst : K.g.Dom s t) : A.Still δ f t :=
  ⟨h.sym.mono hst, h.drift.mono (by dominance only [hst])⟩

theorem congr (h : A.Still δ f s) (he : Ev (g =ᶠ[𝓝 A.x] f)) : A.Still δ g s :=
  ⟨h.sym.congr he, h.drift.congr he⟩

theorem create (hd : A.D f s) (h : K.g.Dom s (δ*t)) (v : K.g.Dom (f A.x) t)
    (hδ : K.g.Dom δ 1) : A.Still δ f t :=
  ⟨(hd.mono (by dominance only [h, hδ])).sym v, hd.mono h⟩

theorem of_S (h : A.S f s) : A.Still 1 f s :=
  ⟨h, by simpa using h.drift⟩

theorem const {v : ℋ F} (h : K.g.Dom v s) : A.Still δ (fun _ ↦ v) s :=
  ⟨.const h, .const v⟩

@[est 8000] theorem const_norm (v : ℋ F) : A.Still δ (fun _ ↦ v) ‖v‖ :=
  const .self_norm

theorem add (h : A.Still δ f s) (k : A.Still δ g s) :
    A.Still δ (fun z ↦ f z + g z) s :=
  ⟨h.sym.add k.sym, h.drift.add k.drift⟩

@[est] theorem neg (h : A.Still δ f s) : A.Still δ (fun z ↦ -f z) s :=
  ⟨h.sym.neg, h.drift.neg⟩

theorem sub (h : A.Still δ f s) (k : A.Still δ g s) :
    A.Still δ (fun z ↦ f z - g z) s :=
  ⟨h.sym.sub k.sym, h.drift.sub k.drift⟩

theorem pair {g : ℋ (A.E → G)} (h : A.Still δ f s) (k : A.Still δ g s) :
    A.Still δ (fun z ↦ (f z, g z)) s :=
  ⟨h.sym.prodMk k.sym, h.drift.prodMk k.drift⟩

@[est] theorem add_max (h : A.Still δ f s) (k : A.Still δ g t) :
    A.Still δ (fun z ↦ f z + g z) (max |s| |t|) :=
  add (h.mono (by dominance only)) (k.mono (by dominance only))

@[est] theorem sub_max (h : A.Still δ f s) (k : A.Still δ g t) :
    A.Still δ (fun z ↦ f z - g z) (max |s| |t|) :=
  sub (h.mono (by dominance only)) (k.mono (by dominance only))

@[est] theorem pair_max {g : ℋ (A.E → G)} (h : A.Still δ f s) (k : A.Still δ g t) :
    A.Still δ (fun z ↦ (f z, g z)) (max |s| |t|) :=
  pair (h.mono (by dominance only)) (k.mono (by dominance only))

theorem clm (h : A.Still δ f s) (L : F →L[ℝ] G) :
    A.Still δ (fun z ↦ L (f z)) s :=
  ⟨h.sym.clm L, h.drift.clm L⟩

@[est] theorem fst {f : ℋ (A.E → F × G)} (h : A.Still δ f s) :
    A.Still δ (fun z ↦ (f z).1) s :=
  ⟨h.sym.fst, h.drift.fst⟩

@[est] theorem snd {f : ℋ (A.E → F × G)} (h : A.Still δ f s) :
    A.Still δ (fun z ↦ (f z).2) s :=
  ⟨h.sym.snd, h.drift.snd⟩

@[est 10] theorem apply {f : ℋ (A.E → κ → F)} (h : A.Still δ f s) (i : κ) :
    A.Still δ (fun z ↦ f z i) s :=
  ⟨h.sym.apply i, h.drift.apply i⟩

theorem pi {f : ℋ (A.E → κ → F)}
    (h : ∀ i, A.Still δ (fun z ↦ f z i) s) : A.Still δ f s :=
  ⟨.pi (fun i ↦ (h i).sym), .pi (fun i ↦ (h i).drift)⟩

theorem bilinear {g : ℋ (A.E → G)} (h : A.Still δ f s) (k : A.Still δ g t)
    (L : F →L[ℝ] G →L[ℝ] H) : A.Still δ (fun z ↦ L (f z) (g z)) (s*t) := by
  refine ⟨h.sym.bilinear k.sym L, ?_⟩
  have h₁ := (h.drift.center.bilinear k.sym L).drift
  have h₂ := ((Gauge.Sym.const h.val).bilinear k.drift.center L).drift
  let c : ℋ H := L (f A.x) (g A.x)
  refine (((h₁.mono ?_).add (h₂.mono ?_)).add (.const c)).congr ?_
  · dominance only
  · dominance only
  · evt []
    filter_upwards with z
    simp [c]

@[est] theorem eval {l : ℋ (A.E → F →L[ℝ] G)} (h : A.Still δ l s) (k : A.Still δ f t) :
    A.Still δ (fun z ↦ l z (f z)) (s*t) :=
  h.bilinear k (.id ..)

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {a b : ℋ (A.E → R)}

@[est] theorem smul [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    (h : A.Still δ a s) (k : A.Still δ f t) : A.Still δ (fun z ↦ a z • f z) (s*t) :=
  h.bilinear k (.lsmul ..)

@[est] theorem mul (h : A.Still δ a s) (k : A.Still δ b t) :
    A.Still δ (fun z ↦ a z * b z) (s*t) :=
  h.bilinear k (.mul ..)
end

@[est] theorem ofReal {a : ℋ (A.E → ℝ)} (h : A.Still δ a s) :
    A.Still δ (fun z ↦ (a z : ℂ)) s :=
  h.clm Complex.ofRealCLM

theorem relax (h : A.Still δ f s) {η : ℋ ℝ} (hd : K.g.Dom δ η) :
    A.Still η f s :=
  ⟨h.sym, h.drift.mono (by dominance only [hd])⟩

theorem sum {f : ℋ (κ → A.E → F)} (h : ∀ i, A.Still δ (f i) s) :
    A.Still δ (fun z ↦ ∑ i, f i z) s :=
  ⟨.sum _ (fun i _ ↦ (h i).sym), .sum _ (fun i _ ↦ (h i).drift)⟩

variable {R : Type} [NormedField R] [NormedAlgebra ℝ R] {a : ℋ (A.E → R)}

@[est] theorem div_const (h : A.Still δ a s) (v : ℋ R) :
    A.Still δ (fun z ↦ a z / v) (s / ‖v‖) := by
  simp only [div_eq_mul_inv]
  exact (h.mul (const_norm v⁻¹)).mono (by dominance only)

@[est] theorem dot {x y : ℋ (A.E → κ → R)} (h : A.Still δ x s) (g : A.Still δ y t) :
    A.Still δ (fun z ↦ x z ⬝ᵥ y z) (s*t) :=
  sum (f := fun i z ↦ x z i * y z i) fun i ↦ (h.apply i).mul (g.apply i)

theorem inv [FiniteDimensional ℝ R] (h : A.Still δ a s)
    (hs : K.g.Dom s ‖a A.x‖) (hn : Ev (a A.x ≠ 0)) :
    A.Still δ (fun z ↦ (a z)⁻¹) (s⁻¹) := by
  have hi := h.sym.inv hs hn
  refine ⟨hi, ?_⟩
  have hd := ((hi.mul h.drift.center).mul (.const hi.val)).drift
  refine ((Gauge.Drift.const (a A.x)⁻¹).sub (hd.mono ?_)).congr ?_
  · dominance only
  · evt [hn, h.sym.uc.continuous] with hn hc
    filter_upwards [hc.eventually_ne hn] with z hz
    field_simp
    ring
end Still

open MeasureTheory Set

/-! ## Germ calculus -/

section
abbrev Near (A : Box K ι) (p : ℋ (A.E → Prop)) : Prop :=
  Ev (∀ᶠ z in 𝓝 A.x, p z)

variable {p q : ℋ (A.E → Prop)}

theorem Near.and (hp : A.Near p) (hq : A.Near q) :
    A.Near (fun z ↦ p z ∧ q z) :=
  (Ev.and hp hq).mono fun h ↦ h.1.and h.2

theorem Near.imp (hp : A.Near p) (h : Ev (∀ z, p z → q z)) : A.Near q :=
  (Ev.and hp h).mono fun k ↦ k.1.mono k.2

theorem Near.pt (hp : A.Near p) : Ev (p A.x) :=
  hp.mono fun h ↦ h.self_of_nhds

theorem Map.pullNear {φ : ℋ (B.E → A.E)} (m : Map B A φ) (h : A.Near p) :
    B.Near (fun z ↦ p (φ z)) := by
  evt [m.pt, m.fits.uc.continuous, h] with he hc h
  apply hc.eventually
  rwa [he]

theorem near_more (A : Box K ι) (y : ℋ Y) (c : ℋ (κ → ℝ)) {p : ℋ (A.E × Y → Prop)}
    (h : (A.more y c).Near p) :
    (A.more y c).Near (fun z ↦ ∀ᶠ v in 𝓝 z.2, p (z.1, v)) := by
  evt [h]
  filter_upwards [h.eventually_nhds] with z hz
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz

theorem near_compact (A : Box K ι) (c : ℋ (κ → ℝ)) {p : ℋ (A.E → Y → Prop)} {U : ℋ (Set Y)}
    (hc : Ev (IsCompact U))
    (h : ∀ y : ℋ Y, Ev (y ∈ U) → (A.more y c).Near (fun z ↦ p z.1 z.2)) :
    A.Near (fun z ↦ ∀ y ∈ U, p z y) := by
  have hp : Ev (∀ y ∈ U, ∀ᶠ z in 𝓝 (A.x, y), p z.1 z.2) :=
    Ev.forall_iff.mpr fun y ↦ Ev.imp_iff.mpr (h y)
  exact (hc.and hp).mono fun k ↦ eventually_all_compact k.1 k.2

theorem near_interval (A : Box K ι) (c : ℋ (Unit → ℝ))
    {p : ℋ (A.E → ℝ → Prop)} {r t : ℋ (A.E → ℝ)}
    (hr : Ev (ContinuousAt r A.x)) (ht : Ev (ContinuousAt t A.x))
    (h : ∀ y : ℋ ℝ, Ev (y ∈ uIcc (r A.x) (t A.x)) →
        (A.more y c).Near (fun z ↦ p z.1 z.2)) :
    A.Near (fun z ↦ ∀ y ∈ uIcc (r z) (t z), p z y) := by
  have hp : Ev (∀ y ∈ uIcc (r A.x) (t A.x), ∀ᶠ z in 𝓝 (A.x, y), p z.1 z.2) :=
    Ev.forall_iff.mpr fun y ↦ Ev.imp_iff.mpr (h y)
  evt [hp, hr, ht]
  exact eventually_all_uIcc hr ht hp

theorem near_CAt (A : Box K ι) (n : ℕ) {f : ℋ (A.E → F)}
    (h : UCAt ⊤ f A.x) : A.Near (CAt n f) :=
  (h n le_top).mono fun h ↦ h.eventually (by simp)

theorem near_slice (A : Box K ι) (n : ℕ) (c : ℋ (κ → ℝ))
    {y : ℋ Y} {f : ℋ (A.E × Y → F)}
    (h : UCAt ⊤ f (A.x, y)) :
    (A.more y c).Near (fun z ↦ CAt n (fun v ↦ f (z.1, v)) z.2) := by
  refine Near.imp ((A.more y c).near_CAt n h) ?_
  evt []
  intro z hz
  exact hz.comp _ (contDiffAt_const.prodMk contDiffAt_id)

end

/-! ## Integrals -/

section

/-- Internalize compact joint regularity for integration. -/
theorem uc_all (A : Box K ι) {f : ℋ (A.E × Y → F)} {D : ℋ (Set Y)}
    (h : ∀ y : ℋ Y, Ev (y ∈ D) → UCAt ⊤ f (A.x, y)) (n : ℕ) :
    Ev (∀ y ∈ D, CAt n f (A.x, y)) :=
  Ev.forall_iff.mpr fun y ↦ Ev.imp_iff.mpr fun hy ↦ h y hy n le_top

variable [CompleteSpace F]

private theorem still_avg (A : Box K ι) (d : ℋ (Unit → ℝ)) {f : ℋ (A.E × ℝ → F)}
    (h : ∀ y : ℋ ℝ, Ev (y ∈ uIcc 0 1) → (A.more y d).Still δ f s) :
    A.Still δ (fun z ↦ ∫ y in 0..1, f (z, y)) s := by
  let g : ℋ (A.E → ℝ → F) := fun z y ↦ f (z, y)
  have hu (y : ℋ ℝ) (hy : Ev (y ∈ uIcc 0 1)) := (h y hy).sym.uc
  have hs (y : ℋ ℝ) (hy : Ev (y ∈ uIcc 0 1)) := (A.insert y d).pullStill (h y hy)
  have hS : A.S (fun z ↦ ∫ y in 0..1, f (z, y)) s := by
    simpa [g] using Gauge.sym_intervalIntegral (f := g) (a := 0) (b := 1) hu
      (fun y hy ↦ (hs y hy).sym)
  refine ⟨hS, hS.uc, fun w hw hl hm ↦ ?_⟩
  have he : Ev (pds w (fun z ↦ ∫ y in 0..1, g z y) A.x =
      ∫ y in 0..1, pds w (fun z ↦ g z y) A.x) :=
    (A.uc_all (D := uIcc 0 1) (f := f) hu w.length).mono fun k ↦
      pds_intervalIntegral (f := g) k w le_rfl
  refine Gauge.Dom.congr ?_ (he.mono fun h ↦ h.symm)
  simpa only [sub_zero, one_mul] using Gauge.Dom.intervalIntegral (s := 0) (t := 1)
    (fun y hy ↦ (hs y hy).drift.bound w hw hl hm)

private theorem line_ok (a b : ℝ) {u : ℝ} (hu : u ∈ uIcc (0:ℝ) 1) :
    a + (b-a)*u ∈ uIcc a b := by
  rw [uIcc_of_le zero_le_one] at hu
  rw [mul_comm, ← segment_eq_uIcc, segment_eq_image']
  exact ⟨_, hu, rfl⟩

/-- Both endpoints may wiggle within costs at scale r⁻¹; the drift gain is
preserved if that's within the gain δ and if one can integrate even paying r
for interval derivatives. Reduce to fixed interval by pullback. -/
theorem still_interval (A : Box K ι) {r : ℋ ℝ} {a b : ℋ (A.E → ℝ)}
    {f : ℋ (A.E → ℝ → F)}
    (hr : K.g.Dom (1 : ℋ ℝ) r) (hr' : K.g.Dom r⁻¹ δ)
    (hab : K.g.Dom (b A.x - a A.x) 1)
    (ha : A.D a r⁻¹) (hb : A.D b r⁻¹)
    (h : ∀ y : ℋ ℝ, Ev (y ∈ uIcc (a A.x) (b A.x)) →
      (A.more y (fun _ ↦ r)).Still δ (fun z ↦ f z.1 z.2) s) :
    A.Still δ (fun z ↦ ∫ y in a z..b z, f z y) s := by
  have ht : A.Still r⁻¹ (fun z ↦ b z - a z) 1 :=
    .create (hb.sub ha) (by dominance only) hab (by dominance only [hr])
  let g : ℋ (A.E × ℝ → F) := fun z ↦ f z.1 (a z.1 + (b z.1 - a z.1) * z.2)
  have hav : A.Still δ (fun z ↦ ∫ u in 0..1, g (z, u)) s := by
    refine still_avg A (fun _ ↦ r) (f := g) fun u hu ↦ ?_
    have k := A.drop u (fun _ ↦ r)
    have hu1 : K.g.Dom u 1 := by
      apply Gauge.Dom.of_le
      evt [hu]; rw [uIcc_of_le zero_le_one] at hu
      rw [Real.norm_eq_abs, abs_of_nonneg hu.1, abs_one]; exact hu.2
    have hu' : (A.more u (fun _ ↦ r)).Still r⁻¹ (fun z ↦ z.2) 1 :=
      .create (s := r⁻¹) (A.fresh_d (by intro; dominance only [hr]))
        (by dominance only) hu1 (by dominance only [hr])
    have hl := (k.pullD ha).add (((k.pullStill ht).mul hu').drift.mono (by dominance only))
    have hp := k.pair (d := fun _ ↦ r) (Ev.all rfl)
      (hl.fits (by intro; dominance only))
    exact hp.pullStill (h _ (hu.mono fun k ↦ line_ok _ _ k))
  refine (((ht.relax hr').smul hav).mono (by dominance only)).congr ?_
  evt []
  filter_upwards with z
  dsimp only [g]
  rw [intervalIntegral.smul_integral_comp_add_mul]
  simp

theorem interval (A : Box K ι) {r : ℋ ℝ} {a b : ℋ (A.E → ℝ)}
    {f : ℋ (A.E → ℝ → F)}
    (hr : K.g.Dom (1 : ℋ ℝ) r) (hab : K.g.Dom (b A.x - a A.x) 1)
    (ha : A.D a r⁻¹) (hb : A.D b r⁻¹)
    (h : ∀ y : ℋ ℝ, Ev (y ∈ uIcc (a A.x) (b A.x)) →
      (A.more y (fun _ ↦ r)).S (fun z ↦ f z.1 z.2) s) :
    A.S (fun z ↦ ∫ y in a z..b z, f z y) s :=
  (A.still_interval (δ := 1) hr (by dominance only [hr]) hab ha hb
    (fun y hy ↦ .of_S (h y hy))).sym

variable [MeasureSpace Y] [BorelSpace Y]
  [IsFiniteMeasureOnCompacts (volume : Measure Y)]
  {U : ℋ (Set Y)}

theorem region (A : Box K ι) (d : ℋ (κ → ℝ)) {f : ℋ (A.E → Y → F)}
    (hc : Ev (IsCompact U))
    (h : ∀ y : ℋ Y, Ev (y ∈ U) → (A.more y d).S (fun z ↦ f z.1 z.2) s) :
    A.S (fun z ↦ ∫ y in U, f z y) (volume.real U * s) :=
  Gauge.sym_integral_compact hc (fun y hy ↦ (h y hy).uc)
    (fun y hy ↦ (A.insert y d).pull (h y hy))

theorem weighted (A : Box K ι) (d : ℋ (κ → ℝ)) {f : ℋ (A.E → Y → F)}
    (hc : Ev (IsCompact U))
    (hs : Ev (∀ᶠ z in 𝓝 A.x, Function.support (f z) ⊆ U))
    {a : ℋ (Y → ℝ)} (ha : K.g.MassDom volume a s)
    (h : ∀ y : ℋ Y, Ev (y ∈ U) → (A.more y d).S (fun z ↦ f z.1 z.2) (a y)) :
    A.S (fun z ↦ ∫ y, f z y) s := by
  refine Gauge.sym_integral_of_jet (fun n _ ↦ ?_) ha fun y ↦ ?_
  · have hu := A.uc_all (D := U) (f := fun z ↦ f z.1 z.2) (fun y k ↦ (h y k).uc) n
    evt [hc, hs, hu]
    exact intJet_compact_support hc hu hs
  · by_cases k : Ev (y ∈ U)
    · exact (A.insert y d).pull (h y k)
    · apply Gauge.Sym.zero.congr
      evt [hs, Ev.not_iff.mpr k] with h' k
      exact h'.mono fun z hz ↦ by_contra fun h ↦ k (hz h)

end

end Box

/-- Prove an `A.S` estimate via `Still 1`, given a list of `Sym` estimates.
Leaves side goals (usually one final `Dom` weakening). -/
scoped macro &"steady" box:term:max " [" facts:term,* "]" : tactic => do
  let extras ← facts.getElems.mapM fun f ↦ `(Box.Still.of_S (A := $box) $f)
  `(tactic| (apply Box.Still.sym (A := $box) (δ := 1);
             est_core [$extras,*]))

/-! ## Negligible symbols -/

theorem rapid (d : ℋ ℝ) (hd : ¬ K.g.Dom d 1) (v : ℋ ℝ) (hv : ¬ K.Negl v) :
    ∃ n : ℕ, K.g.Dom (d^n)⁻¹ v := by
  obtain ⟨a, ha, h₁⟩ := Scale.not_bd_iff.mp (show ¬ K.Bd 0 d by dominance only [hd])
  obtain ⟨b, h₂⟩ := Scale.not_negl_iff.mp hv
  obtain ⟨n, hn⟩ := exists_nat_gt (-b/a)
  rw [div_lt_iff₀ ha] at hn
  exact ⟨n, by dominance only [ha, h₁.pow n, h₂, hn]⟩

namespace Box

/-- With arbitrary power gain, relative to s (which need not itself be moderate). -/
def Tiny (A : Box K ι) (f : ℋ (A.E → F)) (s : ℋ ℝ) : Prop :=
  ∀ ε : ℋ ℝ, ¬ K.Negl ε → A.S f (s*ε)

theorem Map.pullTiny {φ : ℋ (C.E → A.E)} {f : ℋ (A.E → F)}
    (k : Map C A φ) (h : A.Tiny f s) :
    C.Tiny (fun z ↦ f (φ z)) s :=
  fun ε hε ↦ k.pull (h ε hε)

namespace Tiny

section
open scoped Sat.Tactic
variable {f : ℋ (A.E → F)}

theorem extract (h : A.Tiny f s) : ∃ ε : ℋ ℝ, K.Negl ε ∧ A.S f (s*ε) := by
  obtain ⟨ε, hε⟩ := Sat.compact_nat (P := fun n (ε : ℋ ℝ) ↦ K.Bd (-n) ε ∧ A.S f (s*ε))
    (fun n ↦ by sati)
    (fun n ↦ ⟨K.val ^ (-(n:ℝ)), fun i hi ↦
      ⟨by dominance only [hi], h _ (by dominance only)⟩⟩)
  refine ⟨ε, fun b ↦ ?_, (hε 0).2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  dominance only [hn, (hε n).1]

theorem decay (d : ℋ ℝ) (hd : ¬ K.g.Dom d 1) (h : ∀ n : ℕ, A.S f (s / d^n)) :
    A.Tiny f s := by
  intro ε he
  obtain ⟨n, hn⟩ := rapid d hd ε he
  exact (h n).mono (by dominance only [hn])

/-- Negligibility with costs inflated by a moderate factor suffices. -/
theorem down (v : ℋ ℝ) (hv : K.Modt v) (h : (A.up v).Tiny f s) : A.Tiny f s := by
  -- v can vanish; use 1+|v|
  obtain ⟨δ, hδ, k⟩ := h.extract
  intro ε hε
  refine absorb (1+|v|) fun n ↦ (k.cost ?_).mono ?_
  · intro i; dsimp only [up, recost]
    dominance only
  · dominance only [hv, hδ, hε]

variable {g : ℋ (A.E → F)}

theorem sub (h : A.Tiny f s) (k : A.Tiny g s) : A.Tiny (fun z ↦ f z - g z) s :=
  fun ε he ↦ (h ε he).sub (k ε he)

theorem add (h : A.Tiny f s) (k : A.Tiny g s) : A.Tiny (fun z ↦ f z + g z) s :=
  fun ε he ↦ (h ε he).add (k ε he)

theorem neg (h : A.Tiny f s) : A.Tiny (fun z ↦ -f z) s :=
  fun ε he ↦ (h ε he).neg

theorem congr (h : A.Tiny f s) (he : Ev (g =ᶠ[𝓝 A.x] f)) : A.Tiny g s :=
  fun ε hε ↦ (h ε hε).congr he

theorem mono (hf : A.Tiny f s) (h : K.g.Dom s t) : A.Tiny f t :=
  fun ε he ↦ (hf ε he).mono (by dominance only [h])

theorem relax (hf : A.Tiny f s) (m : ℋ ℝ) (hm : K.Modt m) (h : K.g.Dom s (t*m)) :
    A.Tiny f t := by
  obtain ⟨δ, hδ, k⟩ := hf.extract
  exact fun ε he ↦ k.mono (by dominance only [hm, h, hδ, he])

theorem sum {κ : Type} [Fintype κ] {f : ℋ (κ → A.E → F)} (h : ∀ i, A.Tiny (f i) s) :
    A.Tiny (fun z ↦ ∑ i, f i z) s :=
  fun ε he ↦ .sum _ (fun i _ ↦ h i ε he)

theorem smul (hf : A.Tiny f s) {a : ℋ (A.E → ℝ)} (ha : A.S a 1) :
    A.Tiny (fun z ↦ a z • f z) s :=
  fun ε he ↦ (ha.smul (hf ε he)).mono (by dominance only)
end

variable {d : ℕ} {f g : ℋ (A.E → ℂ)}

theorem mul_left (hf : A.Tiny f s) (hg : A.S g 1) :
    A.Tiny (fun z ↦ g z * f z) s :=
  fun ε he ↦ (hg.mul (hf ε he)).mono (by dominance only)

theorem wave (hf : A.Tiny f s)
    {x y : ℋ (A.E → X d)} {m : ℋ ℝ}
    (hm : K.Modt m) (lo : K.g.Dom (1 : ℋ ℝ) m)
    (hx : A.S x m) (hy : A.S y m) :
    A.Tiny (fun z ↦ Torus.wave (x z) (y z) * f z) s := by
  have p : A.S (fun z ↦ Complex.I * (x z ⬝ᵥ y z : ℝ)) (m^2) := by
    steady A [hx, hy]
    dominance only
  have hlo : K.g.Dom (1 : ℋ ℝ) (m^2) := by dominance only [lo]
  refine Tiny.down (m^2) (by dominance only [hm])
    (((A.pay_up hlo).pullTiny hf).mul_left
      ((drift_up p.drift hlo (by dominance only)).cexp ?_))
  refine .of_le ?_
  evt []
  simp [Complex.norm_exp]
end Tiny

/-! ## Integrals in Euclidean space -/

open MeasureTheory Set

variable {d : ℕ}

theorem br (K : Scale) (x : ℋ (X d)) :
    K.g.Dom (Torus.br x) (1+‖x‖) ∧ K.g.Dom (1+‖x‖) (Torus.br x) := by
  constructor
  · exact Gauge.dom_br_iff.mpr ⟨by dominance only, by dominance only⟩
  · dominance only [Gauge.dom_br_iff.mp (show K.g.Dom (Torus.br x) (Torus.br x) from .refl)]

theorem dom_integral {Y : Type} [MeasurableSpace Y]
    {μ : ℋ (Measure Y)} {a : ℋ (Y → ℝ)}
    {f : ℋ (Y → F)}
    (ha : K.g.MassDom μ a t)
    (hf : ∀ y : ℋ Y, K.g.Dom (f y) (s*a y)) :
    K.g.Dom (∫ y, f y ∂μ) (s*t) := by
  by_cases h : Ev (Integrable f μ)
  · refine (ha.scale s (h.mono fun h ↦ h.aestronglyMeasurable)
      (fun y ↦ (hf y).trans (by dominance only))).dom.trans ?_
    dominance only
  · refine Gauge.Dom.zero.congr ?_
    evt [Ev.not_iff.mpr h] with h
    exact (integral_undef h).symm

private theorem mass_br :
    K.g.MassDom volume (fun y : X d ↦ ((Torus.br y)^(d+1))⁻¹) 1 := by
  simpa only [div_one, Pi.one_apply, Finset.prod_const_one] using
    K.g.massDom_tail (1 : ℋ (X d)) (Ev.all (fun _ ↦ zero_lt_one))

private theorem dom_rapid {μ : ℋ (Measure (X d))} {f : ℋ (X d → F)}
    (ha : K.g.MassDom μ (fun y ↦ ((Torus.br y)^(d+1))⁻¹) 1)
    (hf : ∀ y : ℋ (X d), K.g.Dom (f y) (s / (1+‖y‖)^(d+1))) :
    K.g.Dom (∫ y, f y ∂μ) s :=
  (dom_integral (s := s) ha (fun y ↦ (hf y).trans (by dominance only [br K y]))).trans
    (by dominance only)

theorem dom_integral_rapid {f : ℋ (X d → F)}
    (hf : ∀ y : ℋ (X d), K.g.Dom (f y) (s / (1+‖y‖)^(d+1))) :
    K.g.Dom (∫ y, f y) s :=
  dom_rapid mass_br hf

theorem dom_region_rapid {U : ℋ (Set (X d))} {f : ℋ (X d → F)}
    (hf : ∀ y : ℋ (X d), K.g.Dom (f y) (s / (1+‖y‖)^(d+1))) :
    K.g.Dom (∫ y in U, f y) s :=
  dom_rapid (mass_br.restrict _) hf

theorem volume_ball (K : Scale) (d : ℕ) {r : ℋ ℝ} (hr : Ev (0 < r)) :
    K.g.Dom (volume.real (Metric.closedBall (0 : X d) r)) (r^d) := by
  have he : Ev (volume.real (Metric.closedBall (0 : X d) r) = (2*r)^d) := by
    evt [hr]
    rw [Measure.real, Real.volume_pi_closedBall _ hr.le, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  dominance only [he]

variable [CompleteSpace F] (A) (c : ℋ (X d)) {r : ℋ ℝ}
  {f : ℋ (A.E → X d → F)}

theorem ball_region (hr : Ev (0 < r))
    (h : ∀ y : ℋ (X d), Ev (‖y‖ ≤ r) → (A.more y c).S (fun z ↦ f z.1 z.2) s) :
    A.S (fun z ↦ ∫ y in Metric.closedBall 0 r, f z y) (r^d * s) :=
  (A.region c (f := f) (U := Metric.closedBall 0 r) (by evt []; exact isCompact_closedBall ..)
    (fun y hy ↦ h y (hy.mono fun h ↦ mem_closedBall_zero_iff.mp h))).mono
    (by dominance only [volume_ball K d hr])

theorem ball_supp (hr : Ev (0 < r))
    (hs : A.Near (fun z ↦ ∀ y, r < ‖y‖ → f z y = 0))
    (h : ∀ y : ℋ (X d), Ev (‖y‖ ≤ r) → (A.more y c).S (fun z ↦ f z.1 z.2) s) :
    A.S (fun z ↦ ∫ y, f z y) (r^d * s) := by
  refine (A.ball_region c (f := f) hr h).congr (Near.imp hs ?_)
  evt []
  intro z hz
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  simpa using hz

theorem tiny_ball_region (hr : Ev (0 < r)) (hm : K.Modt r)
    (h : ∀ y : ℋ (X d), Ev (‖y‖ ≤ r) → (A.more y c).Tiny (fun z ↦ f z.1 z.2) s) :
    A.Tiny (fun z ↦ ∫ y in Metric.closedBall 0 r, f z y) s :=
  fun ε he ↦
  (A.ball_region c (f := f) hr
    (fun y hy ↦ h y hy (ε / r^d) (by dominance only [hr, hm, he]))).mono
    (by dominance only)

theorem tiny_ball_supp (hr : Ev (0 < r)) (hm : K.Modt r)
    (hs : A.Near (fun z ↦ ∀ y, r < ‖y‖ → f z y = 0))
    (h : ∀ y : ℋ (X d), Ev (‖y‖ ≤ r) → (A.more y c).Tiny (fun z ↦ f z.1 z.2) s) :
    A.Tiny (fun z ↦ ∫ y, f z y) s :=
  fun ε he ↦
  (A.ball_supp c hr hs
    (fun y hy ↦ h y hy (ε / r^d) (by dominance only [hr, hm, he]))).mono
    (by dominance only)

end Box

/-! ## Cutoffs and elementary Fourier bounds -/

variable {d : ℕ}

theorem lowBall_sym {f : ℋ (A.E → X d)} (h : A.D f 1) :
    A.S (fun z ↦ lowBall (f z)) 1 := by
  by_cases hs : Ev (f A.x ∈ tsupport lowBall)
  · exact h.smooth (fun _ _ ↦ lowBall_smooth.contDiffAt) (.of_compact lowBall_support hs)
  refine Gauge.Sym.zero.congr ?_
  evt [Ev.not_iff.mpr hs, h.uc.continuous] with hs h
  exact h.eventually (notMem_tsupport_iff_eventuallyEq.mp hs)

theorem low_sym {f : ℋ (A.E → ℝ)} (h : A.D f 1) :
    A.S (fun z ↦ low (f z)) 1 :=
  (Gauge.Drift.sub (.const 2) h).smoothTransition

namespace Box

/-- Fresh vector at unit derivative cost. -/
abbrev wide (A : Box K ι) (x : ℋ (X d)) : Box K ι :=
  A.more x (fun _ ↦ 1)

theorem wide_d (A : Box K ι) (x : ℋ (X d)) :
    (A.wide x).D (fun z ↦ z.2) 1 :=
  A.fresh_d fun _ ↦ by dominance only

/-- A scalar profile with all derivatives controlled and support radius r. -/
structure Window (A : Box K ι) (r : ℋ ℝ) (f : ℋ (A.E → X d → ℂ)) (s : ℋ ℝ) : Prop where
  pos : Ev (0 < r)
  lo : K.g.Dom (1 : ℋ ℝ) r
  supp : A.Near (fun z ↦ ∀ y, f z y ≠ 0 → ‖y‖ ≤ r)
  sym (y : ℋ (X d)) : (A.wide y).S (fun z ↦ f z.1 z.2) s

namespace Window
variable {r : ℋ ℝ} {f : ℋ (A.E → X d → ℂ)} (p : A.Window r f s)
include p

theorem supp_coord : A.Near (fun z ↦ ∀ y, f z y ≠ 0 → ∀ i, |y i| ≤ r) :=
  p.supp.imp (Ev.all (fun _ h y hy i ↦ (norm_le_pi_norm y i).trans (h y hy)))

theorem ft (ξ : ℋ (X d)) (n : ℕ) :
    (A.more ξ (fun _ ↦ r)).S (fun z ↦ Torus.ft (f z.1) z.2)
      (s * r^d / (1+‖ξ‖)^n) := by
  refine (Torus.sym_param_ft (f := fun z ↦ f z.1 z.2) (fun _ ↦ r) 1
    (p.pos.mono fun h _ ↦ h) (Ev.all (fun _ ↦ zero_lt_one))
    (fun i ↦ ?_) p.supp_coord p.sym ξ n).mono ?_
  · simp only [Pi.one_apply, mul_one]
    exact p.lo
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_one]
    dominance only [(br K ξ).2]

theorem ft_at {b : ℋ (A.E → X d)} (db : A.D b r⁻¹) (n : ℕ) :
    A.S (fun z ↦ Torus.ft (f z) (b z)) (s * r^d / (1+‖b A.x‖)^n) :=
  (A.refl.pair (d := fun _ ↦ r) (Ev.all rfl)
    (db.fits (by intro; dominance only))).pull (p.ft _ n)

/-- Reconstruction with a finite cutoff, to negligible error. -/
theorem reconstruct {B : ℋ ℝ} (hB : Ev (0 < B)) (hw : ¬ K.g.Dom B 1)
    (hr : K.Modt r) (y : ℋ (X d)) :
    (A.wide y).Tiny (fun z ↦
      Torus.ift (fun ξ ↦ lowBall (B⁻¹ • ξ) * Torus.ft (f z.1) ξ) z.2 -
        f z.1 z.2) s := by
  let χ : ℋ (A.E × X d → ℂ) := fun z ↦ lowBall (B⁻¹ • z.2)
  have creg (ξ : ℋ (X d)) : UCAt ⊤ χ (A.x, ξ) := by
    apply UCAt.of_ev
    evt []
    apply CAt.clm _ Complex.ofRealCLM
    exact lowBall_smooth.contDiffAt.comp _ (by fun_prop)
  have csupp : Ev (∃ U, IsCompact U ∧ ∀ᶠ z in 𝓝 A.x, ∀ ξ, χ (z, ξ) ≠ 0 → ξ ∈ U) := by
    evt [hB]
    refine ⟨Metric.closedBall 0 (2*B), isCompact_closedBall ..,
      Eventually.of_forall fun z ξ h ↦ by_contra fun hg ↦ ?_⟩
    apply h
    dsimp only [χ]
    rw [lowBall_off hB hg, Complex.ofReal_zero]
  have csym (ξ : ℋ (X d)) : A.S (fun z ↦ χ (z, ξ)) 1 := by
    dsimp only [χ]
    refine Gauge.Sym.const (.of_le ?_)
    evt []
    rw [Complex.norm_real, Real.norm_eq_abs, abs_one]
    exact low_norm _
  obtain ⟨a, ha, ha'⟩ := lowBall_eq_one d
  have ce : Ev (∀ ξ : X d, (∀ i, |ξ i| ≤ a*B*(1 : X d) i) → ∀ᶠ z in 𝓝 A.x, χ (z, ξ) = 1) := by
    evt [hB]
    simp only [Pi.one_apply, mul_one]
    intro ξ h
    filter_upwards with z
    dsimp only [χ]
    rw [ha', Complex.ofReal_one]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB.le), inv_mul_le_iff₀ hB, mul_comm]
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg ha.le hB.le)).mpr h
  have neg : (A.wide y).Tiny
      (fun z ↦ f z.1 z.2 - Torus.ift (fun ξ ↦ χ (z.1, ξ) * Torus.ft (f z.1) ξ) z.2)
      (s * r^d) := by
    refine Tiny.decay (a*B) (by dominance only [ha, hw]) fun n ↦ ?_
    refine (Torus.sym_cut_ft_apply (f := fun z ↦ f z.1 z.2) (fun _ ↦ r) 1
      (p.pos.mono fun h _ ↦ h) (Ev.all (fun _ ↦ zero_lt_one))
      (fun i ↦ by simpa using p.lo) p.supp_coord p.sym
      (hB.mono fun h ↦ mul_pos ha h) creg csupp csym ce y n).mono ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.one_apply, one_pow]
    dominance only
  simpa only [neg_sub, χ] using
    neg.neg.relax (t := s) (r^d) (by dominance only [hr]) .refl

end Window

/-! ### Reconstruction from low frequencies -/

/-- If the FT is tiny at low frequencies, the original is tiny
(as a symbol, including spatial derivatives). -/
theorem Window.tiny {r : ℋ ℝ} {f : ℋ (A.E → X d → ℂ)}
    (w : A.Window r f s) (hw : ¬ K.g.Dom r 1) (hm : K.Modt r)
    (low : ∀ ξ : ℋ (X d), K.g.Dom ξ 1 →
      (A.more ξ (fun _ ↦ r)).Tiny (fun z ↦ Torus.ft (f z.1) z.2) s)
    {y : ℋ (A.E → X d)} (dy : A.D y 1) (hy : K.g.Dom (y A.x) r) :
    A.Tiny (fun z ↦ f z (y z)) s := by
  have err := (A.refl.pair (Ev.all rfl) dy.fits_one).pullTiny
    (w.reconstruct w.pos hw hm (y A.x))
  have tiny (ξ : ℋ (X d)) :
      (A.more ξ (fun _ ↦ r)).Tiny (fun z ↦ Torus.ft (f z.1) z.2) s := by
    by_cases h : K.g.Dom ξ 1
    · exact low ξ h
    · exact (Tiny.decay _ (by dominance only [h]) (w.ft ξ)).relax (r^d)
        (by dominance only [hm]) .refl
  suffices inv : A.Tiny (fun z ↦ Torus.ift
      (fun ξ ↦ lowBall (r⁻¹ • ξ) * Torus.ft (f z) ξ) (y z)) s by
    simpa only [sub_sub_cancel] using inv.sub err
  unfold Torus.ift
  refine (A.tiny_ball_supp (fun _ ↦ r)
    (w.pos.mono (fun h ↦ mul_pos zero_lt_two h)) (by dominance only [hm])
    ?_ ?_).smul (.fixed _)
  · evt [w.pos] with h
    filter_upwards with z ξ hx
    rw [lowBall_off h (mt mem_closedBall_zero_iff.mp hx.not_ge),
      Complex.ofReal_zero, zero_mul, mul_zero]
  · intro ξ hξ
    have dx : (A.more ξ (fun _ ↦ r)).D (fun z ↦ z.2) 1 :=
      A.fresh_d (by intro; dominance only [hw])
    exact ((tiny ξ).mul_left
      ((lowBall_sym (drift_smul dx (by dominance only [hw]))).clm Complex.ofRealCLM)).wave
        hm w.lo ((dx.mono w.lo).sym (show K.g.Dom ξ r by dominance only [hξ]))
        ((A.drop ξ _).pull ((dy.mono w.lo).sym hy))

end Box

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl
