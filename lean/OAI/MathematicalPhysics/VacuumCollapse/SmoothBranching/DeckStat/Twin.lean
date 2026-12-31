module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Axis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI

/-!
# Twin variant of the effective deck

For PRS, we want both legs to include their vertex (i.e. both past-shaped),
but we still distinguish past from future (for signs and charts). Thus
we vary the shape independently of the side; a plan as used for the main
branching theorem has the identity choice, and a plan for PRS has the
constant past choice.

The `Cache` and `TwinCache` contracts will be proved with one implementation,
using readiness for an arbitrary choice. See `Kit`, `TwinReady`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false

sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise
open Cartan Attach.Door Bichar

namespace Plan

variable (P : Plan)

/-- As `Works`, but for side i, shape j. -/
structure Fit (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow) (i j : Side) : Prop where
  effective {z} : z ∈ P.K j → ∀ᶠ x in 𝓝 z,
    (P.c i).Regular n 0 x ∧
    Radiant n (P.c i).g (P.f i) x ∧
    ((P.c i).Ω x ≠ 0 →
      Coord.einstein (P.c i).physical x =
        (P.c i).Ω x ^ 2 • Render.Gas.tensor ((P.c i).g x) (P.f i x))
  /-- Scri is on the outer side; also through the margin at the corner
  (at the past vertex, we only ask up through the vertex time). -/
  sign {z} : z ∈ P.K j → ∀ᶠ x in 𝓝 z, x 0 ∈ Icc 0 (P.finish j) →
    Real.sign ((P.c i).Ω x) = Real.sign (10 * P.R - x 0 - rad (sp x))
  one {y} : tx 0 y ∈ P.K j → rad y ≤ P.R →
    ∀ᶠ x in 𝓝 (tx 0 y), (P.c i).Ω x = 1
  static {y} : rad y ∈ Icc (P.R / 3) P.R →
    P.data i =ᶠ[𝓝 y] Data.schwarzschild P.m
  outer {y} : rad y ∈ Icc P.R (10 * P.R) → ∀ᶠ x in 𝓝 y,
    (P.c i).Ω (tx 0 x) = (Quiet.edge P.m P.R).Ω (tx 0 x) ∧
    ((P.c i).Ω (tx 0 x) ≠ 0 →
      P.data i x = Coord.sliceData (Quiet.edge P.m P.R).physical 0 x)
  dark {y} : rad y ∈ Icc (P.R / 4) (10 * P.R) →
    ∀ᶠ x in 𝓝 y, P.f i (tx 0 x) = 0

  slice {y} : y ∈ P.disk j →
    P.χ i ∘ tx 0 =ᶠ[𝓝 y] i.chart (P.pat 0) ∘ tx 0
  match_disk {y} : y ∈ P.disk j → ∀ᶠ x in 𝓝 (tx 0 y),
    P.χ i x ∈ interior zone ∧ ContDiffAt ℝ n (P.χ i) x ∧
    Render.Gas.Transfer (g (P.χ i x)) (jacmat (P.χ i) x) i.sign ((P.c i).g x) 1 ∧
    ∀ p, P.f i x p =
      b (P.χ i x) (Render.Gas.cross ((P.c i).g x) (jacmat (P.χ i) x) i.sign p)

/-- Content common to `Ready` and `TwinReady`. -/
structure Canvas (sh : Side → Side) (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow) :
    Prop where
  large : 2 < P.B
  mass : 0 < P.m
  room : 20 * P.D + 20000 * P.m + 100 < P.R
  radius : P.a ∈ Ioo 0 P.B

  upright : (P.pat 0).Upright g
  works (i) : P.Fit n zone g b i (sh i)

  common {y} : rad y ∈ Icc P.D P.R → ∀ᶠ x in 𝓝 y,
    P.data .future x = (P.data .past).flipK x ∧
    ∀ p, P.f .future (tx 0 x) p = P.f .past (tx 0 x) (-p)
  root : ∃ r : Glow, ∀ ⦃y⦄, rad y ∈ Icc (2 * P.D) (P.R / 3) →
    ∀ᶠ x in 𝓝 (tx 0 y), ∀ p, p ≠ 0 →
      ContDiffAt ℝ n (Function.uncurry r) (x, p) ∧ P.f .past x p = r x p ^ 2
  bright : ∃ y p, rad y ∈ Ioo (3 * P.D) (3.5 * P.D) ∧ 0 < P.f .past (tx 0 y) p

/-- Readiness of the effective deck for arbitrary shapes. -/
structure Kit (sh : Side → Side) (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow) :
    Prop extends Canvas P sh n zone g b where
  past (i) : sh i = .past → Quiet.PastShape (P.c i) (P.K .past) P.vertex
  future (i) : sh i = .future → Quiet.FutureShape 2 (P.c i) (P.K .future) P.h 0

/-- Readiness of the effective deck with twin past shapes. -/
structure TwinReady (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow) :
    Prop extends Canvas P (fun _ => .past) n zone g b where
  past (i) : Quiet.PastShape (P.c i) (P.K .past) P.vertex

variable {P} {n k : ℕ} {zone : Set (V 4)} {g : Met} {b : Glow} {i j : Side}
variable {sh : Side → Side} {x : V 3}

lemma Works.fit (h : P.Works n zone g b i) : P.Fit n zone g b i i :=
  { h with }

lemma Ready.kit (h : P.Ready n zone g b) : P.Kit id n zone g b :=
  { h with
    works := fun i => (h.works i).fit
    past := by rintro i (e : i = _); subst i; exact h.past
    future := by rintro i (e : i = _); subst i; exact h.future }

lemma TwinReady.kit (h : P.TwinReady n zone g b) : P.Kit (fun _ => .past) n zone g b :=
  ⟨h.toCanvas, fun i _ => h.past i, by simp⟩

lemma Fit.enters (h : P.Fit n zone g b i j) (hn : 2 ≤ n) {y} (hy : y ∈ P.disk j) :
    Enters g (P.χ i) i.sign (P.c i).g (tx 0 y) :=
  ⟨(h.match_disk hy).self_of_nhds.2.1.of_le (by exact_mod_cast hn),
    (h.match_disk hy).mono fun _ hx => hx.2.2.1⟩

lemma Fit.of_le (h : P.Fit n zone g b i j) (hk : k ≤ n) : P.Fit k zone g b i j :=
  have hle : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  { h with
    effective := fun hz => (h.effective hz).mono fun _ hx =>
      ⟨hx.1.of_le hle, hx.2.1.of_le hk, hx.2.2⟩
    match_disk := fun hy => (h.match_disk hy).mono fun _ hx =>
      ⟨hx.1, hx.2.1.of_le hle, hx.2.2⟩ }

lemma Canvas.of_le (h : P.Canvas sh n zone g b) (hk : k ≤ n) : P.Canvas sh k zone g b :=
  { h with
    works := fun i => (h.works i).of_le hk
    root := by
      obtain ⟨r, hr⟩ := h.root
      exact ⟨r, fun _ hy => (hr hy).mono fun _ hx p hp =>
        ⟨(hx p hp).1.of_le (by exact_mod_cast hk), (hx p hp).2⟩⟩ }

namespace Canvas

variable (h : P.Canvas sh n zone g b)
include h

lemma B_pos : 0 < P.B := (by norm_num : (0:ℝ) < 2).trans h.large

lemma D_pos : 0 < P.D := mul_pos (by norm_num) h.B_pos

lemma D_lt : 20 * P.D < P.R := by linarith only [h.room, h.mass]

lemma R_pos : 0 < P.R := (mul_pos (by norm_num) h.D_pos).trans h.D_lt

lemma a_lt : P.a < P.D := by
  unfold D
  linarith only [h.radius.2, h.B_pos]

lemma W_pos : 0 < P.W := P.W_pos h.R_pos

lemma finish_pos (i : Side) : 0 < P.finish i := by
  cases i <;> simp only [finish] <;> linarith only [h.R_pos, h.a_lt, h.D_lt]

lemma mem_disk : x ∈ P.disk i ↔
    rad x ≤ 5 * P.D ∧ (i = .future → P.a ≤ rad x) := by
  rw [disk, mem_ofPred_eq, tx_mem_K]
  exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx =>
    ⟨⟨hx.1.trans (by linarith only [h.D_pos, h.D_lt]), hx.2⟩, hx.1⟩⟩

lemma good : (P.pat 0).Good := P.pat_good h.large (by norm_num)

lemma clean (hg : Under n zone g b) : P.Clean n 0 g :=
  ⟨h.R_pos, h.good, h.upright, hg.sliced, hg.cd⟩

end Canvas

lemma Kit.of_le (h : P.Kit sh n zone g b) (hk : k ≤ n) : P.Kit sh k zone g b :=
  ⟨h.toCanvas.of_le hk, h.past, h.future⟩

lemma TwinReady.of_le (h : P.TwinReady n zone g b) (hk : k ≤ n) : P.TwinReady k zone g b :=
  ⟨h.toCanvas.of_le hk, h.past⟩

end Plan

structure TwinDraw where
  ℓ : ℝ
  legs : Legs

/-- The output includes both complete legs. -/
structure TwinDraw.Valid (d : TwinDraw) (k : ℕ) (P : Plan) (g : Met) (M : ℝ) :
    Prop where
  small : |d.ℓ| < M⁻¹
  mass : d.legs.m = P.m
  radius : d.legs.R = P.R
  clean : P.Clean 3 d.ℓ g
  common : Common (P.pat d.ℓ) d.legs
  past (i : Side) : ∃ c K v,
    Quiet.Past k P.m P.R (i.leg d.legs) c K v ∧ Quiet.AxisStar P.R c K v
  seam (i : Side) {y} : rad y ≤ 2 * P.D →
    i.leg d.legs =ᶠ[𝓝 y] Coord.sliceData (i.metric (P.pat d.ℓ) g) 0

lemma TwinDraw.Valid.of_le {d : TwinDraw} {k n : ℕ} {P : Plan} {g : Met} {M : ℝ}
    (h : d.Valid n P g M) (hk : k ≤ n) : d.Valid k P g M :=
  { h with
    past := by
      intro i
      obtain ⟨_, _, _, hp, star⟩ := h.past i
      exact ⟨_, _, _, hp.of_le (by exact_mod_cast hk), star⟩ }

open Geometry.Kernel

/-- Effective closure with twin past shapes.
For the compile field, use the original `Cache` contract directly. -/
class TwinCache : Prop where
  make {n P zone g b} (hn : 80 ≤ n)
    (c : Plan.Under (n + 20) zone g b)
    (h : Plan.TwinReady P (n + 20) zone g b) :
    ∃ δ F, Setup.Family F n P δ zone g b ∧
    ∀ M : ℝ, 2 ≤ M → ∃ τ ∈ Ioc 0 δ,
      ∀ ⦃ℓ w j g₁ k⦄, |ℓ| ≤ τ → 8 ≤ j →
      Weld.Good w j P ℓ (F ℓ) zone g₁ →
      ∀ (r : Side → Scale),
        (∀ i, ∃ u, ((F ℓ).slab i).Back (w.compile P (F ℓ) i) (k + 80) τ (r i) u) →
        ∃ d, TwinDraw.Valid d k P g₁ M

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat
