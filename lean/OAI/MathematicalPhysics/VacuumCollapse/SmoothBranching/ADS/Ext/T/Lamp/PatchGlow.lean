module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma.PatchAlchemy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The sharp class in a Cartesian frame

After compensating fiber phase we have a function with possible
unit-scale azimuthal dependence, e.g. from rotating frames. We
package this as `Glows`, and prove basic facts for both it and the
class `Shines` in Cartesian coordinates.

A field with discrete rotation symmetry of sufficiently high order
will have no such azimuthal dependence in an appropriate frame.

For role in the construction see ADS `tprivate`.

* `Glows.bend`: stability under small motion of viewpoint
  (meridian/azimuth/phase).
* `tiny_period`: unit-scale analyticity plus one tiny nonzero period
  implies constancy.
* `Shines`: elementary algebra and passing to pointwise limits.
* `Ready` collects assumptions for a geometrically valid lamp.
* `LitUp`: glow + width + lifting; `fixed_twist` kills explicit
  azimuth for invariant scalars, `param` changes a slow parameter.
* `jog_spec`: representing Cartesian increments.
* `Shines.shift`: stability under Cartesian translation inside the width.
* `Ready.of_prism`: realizing glow with width ensures Cartesian width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Lamp

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Luma Filter
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Block]
variable {l : Lamp} {w : KV 2} {D : Set (KV 2)} {Z : KV 2}

variable {A : Type} [AddCommGroup A] [Module K A] [Arcs A]
variable {B : Type} [AddCommGroup B] [Module K B] [Arcs B]
variable {C : Type} [AddCommGroup C] [Module K C] [Arcs C]

/-- A family of intrinsic classes depending slowly on azimuth. -/
structure Glows (wind : KV 2) (D : Set (KV 2)) (f : KV 2 → K → KV 2 → A) : Prop where
  slow {Z : KV 2} : Z ∈ D → ∀ u ψ, Hol (fun v => f Z v ψ) (disc 0 u)
  reg (u : K) : Luma.Reg wind D (fun Z => f Z u)

namespace Glows

variable {f g : KV 2 → K → KV 2 → A}

theorem congr (hf : Glows w D f) (e : Set.EqOn f g D) : Glows w D g :=
  ⟨fun hz => e hz ▸ hf.slow hz, fun u => (hf.reg u).congr (fun _ h => congrFun (e h) u)⟩

theorem mono (hf : Glows w D f) {D' : Set (KV 2)} (h : D' ⊆ D) : Glows w D' f :=
  ⟨fun hz => hf.slow (h hz), fun u => (hf.reg u).mono h⟩

theorem of_reg {g : KV 2 → KV 2 → A} (hg : Luma.Reg w D g) : Glows w D (fun Z _ => g Z) :=
  ⟨fun _ _ _ => .const _, fun _ => hg⟩

theorem zero : Glows w D (fun _ _ _ => (0 : A)) := of_reg .zero

theorem const [FourierTheory] (a : A) : Glows w D (fun _ _ _ => a) := of_reg (.const _)

theorem pair {g : KV 2 → K → KV 2 → B} (hf : Glows w D f) (hg : Glows w D g) :
    Glows w D (fun Z u ψ => (f Z u ψ, g Z u ψ)) :=
  ⟨fun h u ψ => (hf.slow h u ψ).pair (hg.slow h u ψ), fun u => (hf.reg u).pair (hg.reg u)⟩

theorem pi {ι : Type} [Finite ι]
    {A : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, Arcs (A i)]
    {f : KV 2 → K → KV 2 → ∀ i, A i} (h : ∀ i, Glows w D (fun Z u ψ => f Z u ψ i)) :
    Glows w D f :=
  ⟨fun hz u ψ => hol_pi_iff.mpr (fun i => (h i).slow hz u ψ),
    fun u => .pi (fun i => (h i).reg u)⟩

variable [Prices A] [Cart A] [Prices B] [Cart B] [Prices C] [Cart C]

theorem linear (hf : Glows w D f) (L : A →ₗ[K] B) :
    Glows w D (fun Z u ψ => L (f Z u ψ)) :=
  ⟨fun h u ψ => (hf.slow h u ψ).linear L, fun u => (hf.reg u).linear L⟩

theorem add (hf : Glows w D f) (hg : Glows w D g) :
    Glows w D (fun Z u ψ => f Z u ψ + g Z u ψ) :=
  ⟨fun h u ψ => (hf.slow h u ψ).add (hg.slow h u ψ), fun u => (hf.reg u).add (hg.reg u)⟩

theorem neg (hf : Glows w D f) : Glows w D (fun Z u ψ => -f Z u ψ) :=
  hf.linear (-LinearMap.id)

theorem sub (hf : Glows w D f) (hg : Glows w D g) :
    Glows w D (fun Z u ψ => f Z u ψ - g Z u ψ) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} {S : Finset ι} {f : ι → KV 2 → K → KV 2 → A}
    (h : ∀ i ∈ S, Glows w D (f i)) : Glows w D (fun Z u ψ => ∑ i ∈ S, f i Z u ψ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_coord (h : ∀ i, Glows w D (fun Z u ψ => Cart.coord (f Z u ψ) i)) : Glows w D f :=
  (pi h).linear Cart.coord.symm.toLinearMap |>.congr
    fun _ _ => funext (fun _ => funext (fun _ => Cart.coord.symm_apply_apply _))

variable [FourierTheory]

theorem bilinear {g : KV 2 → K → KV 2 → B} (hf : Glows w D f) (hg : Glows w D g)
    (L : A →ₗ[K] B →ₗ[K] C) : Glows w D (fun Z u ψ => L (f Z u ψ) (g Z u ψ)) :=
  ⟨fun h u ψ => (hf.slow h u ψ).bilinear (hg.slow h u ψ) L,
    fun u => (hf.reg u).bilinear (hg.reg u) L⟩

theorem smul {s : KV 2 → K → KV 2 → K} (hs : Glows w D s) (hf : Glows w D f) :
    Glows w D (fun Z u ψ => s Z u ψ • f Z u ψ) := hs.bilinear hf (LinearMap.lsmul K A)

theorem mul {f g : KV 2 → K → KV 2 → K} (hf : Glows w D f) (hg : Glows w D g) :
    Glows w D (fun Z u ψ => f Z u ψ * g Z u ψ) := hf.smul hg

variable [ArcTheory]

theorem post [IntegrationTheory] (hf : Glows w D f) {g : A → B} {a : A} {r : ℝ}
    (hg : Hol g (disc r a)) (h : ∀ Z ∈ D, ∀ u ψ, f Z u ψ ∈ disc r a) :
    Glows w D (fun Z u ψ => g (f Z u ψ)) :=
  ⟨fun hz u ψ => hg.comp (hf.slow hz u ψ) (fun _ _ => h _ hz _ ψ),
    fun u => (hf.reg u).post hg (fun _ hz => h _ hz u)⟩

theorem of_limZ [IntegrationTheory] {ι : Type} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → KV 2 → K → KV 2 → A} (h : ∀ᶠ i in l, Glows w D (f i))
    (hc : ∀ Z ∈ D, ∀ u ψ, LimZ l (fun i => f i Z u ψ) (g Z u ψ)) : Glows w D g where
  slow hz u ψ _ ha ma := arc_of_limZ (h.mono fun _ hi => hi.slow hz u ψ ha ma)
    (fun _ _ => hc _ hz _ ψ)
  reg u := .of_limZ (h.mono fun _ hi => hi.reg u) (fun _ hz => hc _ hz u)

theorem arc (hf : Glows w D f) {z} (hz : Curve z) (hm : Set.MapsTo z delta D)
    {b : K → K} {u} (hb : Arc b) (hu : Set.MapsTo b delta (disc 0 u))
    {ψ : K → KV 2} {c} (hψ : Arc ψ) (hc : Set.MapsTo ψ delta (disc 0 c)) :
    Arc (fun t => f (z t) (b t) (ψ t - turn w (z t))) :=
  arc_diag (fun t s => f (z t) (b s) (ψ t - turn w (z t)))
    (fun _ ht => hf.slow (hm ht) u _ hb hu)
    (fun _ _ => (hf.reg _).arc_joint hz hm hψ hc)

theorem hol (hf : Glows w D f) {Z : KV 2} {s : ℝ}
    (hD : disc s Z ⊆ D)
    (hw : ∀ u ψ, Hol (fun z => f z u ψ) (disc s Z)) (u : K) (ψ : KV 2) :
    Hol (fun a => f a.1 a.2.1 a.2.2) (disc s Z ×ˢ (disc 0 u ×ˢ disc 0 ψ)) := by
  intro p hp hm
  refine arc_diag (fun t r => f (p t).1 (p r).2.1 (p r).2.2)
    (fun t ht => ?_) (fun _ _ => hw _ _ hp.fst (fun _ ht => (hm ht).1))
  have hd := hD (hm ht).1
  exact arc_diag (fun i j => f (p t).1 (p i).2.1 (p j).2.2)
    (fun _ _ => ((hf.reg _).trig hd).hol ψ hp.snd.snd (fun _ h => (hm h).2.2))
    (fun _ _ => hf.slow hd u _ hp.snd.fst (fun _ h => (hm h).2.1))

end Glows

/-- Change of viewpoint depending on meridian and azimuth:
move meridian, change azimuth and translate phases. -/
structure Bend where
  z : KV 2 → K → KV 2
  u : KV 2 → K → K
  v : KV 2 → K → KV 2

/-- Small bend for which we can preserve glow; `s` the meridian
background width, in ring units. -/
structure Bend.Safe (b : Bend) (D : Set (KV 2)) (s : ℝ) : Prop where
  tiny {Z : KV 2} : Z ∈ D → ∀ u, b.z Z u ∈ disc s Z ∧
    High 0 (b.u Z u - u) ∧ High 0 (b.v Z u)
  yaw {Z : KV 2} : Z ∈ D → ∀ u,
    Hol (fun t => (b.z Z t, b.u Z t, b.v Z t)) (disc 0 u)
  sharp {z} : Curve z → Set.MapsTo z delta D → ∀ u,
    Arc (fun t => (b.z (z t) u, b.u (z t) u, b.v (z t) u))

theorem Glows.bend [ArcTheory] [ElemTheory] [FourierTheory] [Prices A] [Cart A]
    {f : KV 2 → K → KV 2 → A} (hf : Glows w D f) (iw : CartInt w)
    {s : ℝ} (hs : 2 * τVal ≤ s) (pw : Price (-s) w)
    (hD : ∀ Z ∈ D, disc s Z ⊆ D)
    (hw : ∀ Z ∈ D, ∀ u ψ, Hol (fun z => f z u ψ) (disc s Z))
    {b : Bend} (hb : b.Safe D s) :
    Glows w D (fun Z u ψ => f (b.z Z u) (b.u Z u) (ψ + b.v Z u)) := by
  have hd Z (h : Z ∈ D) u := hD Z h (hb.tiny h u).1
  constructor
  · intro Z h u ψ a ha ma
    have aa := hb.yaw h u ha ma
    refine hf.hol (hD _ h) (hw _ h) u ψ (aa.fst.pair
      (aa.snd.fst.pair ((Arc.const _).add aa.snd.snd))) (fun t ht => ?_)
    obtain ⟨hz, hu, hv⟩ := hb.tiny h (a t)
    exact ⟨hz, disc_subset (ma ht) hu, add_mem_disc hv⟩
  · intro u
    refine ⟨fun h => ((hf.reg _).trig (hd _ h u)).translate _, ?_, ?_⟩
    · intro Z h n ψ
      have nr := mt (ring_iff ((show High _ _ from (hb.tiny h u).1).mono hs)).mp n
      have e := (hf.reg (b.u Z u)).soft (hd _ h u) nr
      exact (e _).trans (e _).symm
    · intro z hz hm ψ
      simp only [sub_add_eq_add_sub]
      have aa := hb.sharp hz hm u
      apply arc_diag (fun t r => f (b.z (z t) u) (b.u (z r) u) (ψ + b.v (z t) u - turn w (z t)))
      · exact fun _ ht => hf.slow (hd _ (hm ht) _) u _ aa.snd.fst
          (fun _ h => (hb.tiny (hm h) _).2.1)
      · exact fun _ _ => (hf.reg _).arc_slide iw hs pw hz aa.fst
          (fun _ h => (hb.tiny (hm h) _).1) (fun _ h => hd _ (hm h) _)
          ((Arc.const ψ).add aa.snd.snd)
          (fun _ h => add_mem_disc (hb.tiny (hm h) _).2.2)

/-! ## Killing azimuth via discrete symmetry -/

section

variable [IntegrationTheory] [FourierTheory]

private theorem tiny_period_kc {f : K → KC} {p : K} (hp : High 0 p) (hn : p ≠ 0)
    (hl : Lifts f) (ha : ∀ x, Hol f (disc 0 x)) (h : ∀ x, f (x + p) = f x) (x : K) :
    f x = f 0 := by
  let g (t : K) := f (p*t)
  have hg : Lifts g := hl.comp ((LiftsOn.const p).mul .id) (fun _ _ => trivial)
  have hper : PeriodicZ g := by
    intro y z hz
    have e (a b) (ia : IntK a) (ib : IntK b) (hab : a ≤ b) : g (y+b) = g (y+a) := by
      have e := gridBoxZ_telescope ia ib hab
        (hg.comp ((LiftsOn.const y).add .id) (fun _ _ => trivial))
      simp only [← add_assoc, g, show ∀ s, p * (s + 1) = p*s+p from
        fun s => by rw [mul_add, mul_one], h, sub_self, integralZ_zero] at e
      exact sub_eq_zero.mp e.symm
    rcases le_total 0 z with hv|hv
    · simpa using e _ _ .zero (cartInt_k.mp hz) hv
    · simpa using (e _ _ (cartInt_k.mp hz) .zero hv).symm
  have hk : ∀ k, CartInt k → fourierCoeffZ g k ≠ 0 → k = 0 := by
    have hu (y) : Arc (fun t => g (y + t • p⁻¹)) := by
      simpa [g, mul_add, mul_left_comm p, mul_inv_cancel₀ hn] using
        (ha (p*y)).line Price.one
    intro k hi hz
    have hs := (arc_line_iff_fourierCoeffZ hg hper).mp hu _ hi hz
    have ht : High 0 k := by
      simpa [pairZ_k, mul_assoc, hn] using hs.mul_high hp
    simpa using ht.shadows.eq_intCast (cartInt_k.mp hi)
  have e (z) : (fun t => g (t + z)) = g := by
    refine fourierCoeffZ_inj (hg.comp (LiftsOn.id.add (.const z)) (fun _ _ => trivial))
      ?_ hg hper (fun k hi => ?_)
    · intro t k hi; beta_reduce
      rw [add_right_comm]; exact hper _ _ hi
    · rw [fourierCoeffZ_translate hg hper z hi]
      by_cases hz : fourierCoeffZ g k = 0
      · rw [hz, smul_zero]
      · rw [hk k hi hz, waveZ_zero_left, one_smul]
  simpa only [zero_add, g, mul_zero, mul_inv_cancel_left₀ hn] using congrFun (e (p⁻¹ * x)) 0

variable [Prices A] [Cart A]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Exact constancy, given discrete symmetry at a high but nonzero angle. -/
theorem tiny_period {f : K → A} {p : K} (hp : High 0 p) (hn : p ≠ 0)
    (hl : Lifts f) (ha : ∀ x, Hol f (disc 0 x)) (h : ∀ x, f (x + p) = f x) (x : K) :
    f x = f 0 := by
  refine Cart.coord.injective (funext (fun i => ?_))
  let L : A →ₗ[K] KC := Algebra.linearMap K KC ∘ₗ LinearMap.proj i ∘ₗ Cart.coord.toLinearMap
  exact KC.ofK_injective (tiny_period_kc hp hn (hl.linear L)
    (fun y => (ha y).linear L) (fun y => congrArg L (h y)) x)

end

/-! ## Cartesian fields -/

local notation "State" => KV 2 × KV 4

variable {f g : State → A}

theorem shines_of_glows {p : KV 2 → K → KV 2 → A} (h : Glows l.wind D p)
    (e : ∀ Z ∈ D, ∀ t u ψ, l.profile f Z t u ψ = p Z u ψ) :
    l.Shines D f := by
  have k : Glows l.wind D (fun Z => l.profile f Z 0) :=
    h.congr (fun _ hz => funext fun _ => funext fun _ => (e _ hz _ _ _).symm)
  exact ⟨fun hz _ _ _ => (e _ hz _ _ _).trans (e _ hz _ _ _).symm,
    fun hz => k.slow hz, k.reg⟩

namespace Shines

theorem glows (hf : l.Shines D f) : Glows l.wind D (fun Z => l.profile f Z 0) :=
  ⟨fun hz => hf.slow hz, hf.reg⟩

theorem congr (hf : l.Shines D f)
    (e : ∀ Z ∈ D, ∀ t u ψ, l.profile f Z t u ψ = l.profile g Z t u ψ) : l.Shines D g :=
  shines_of_glows hf.glows fun _ h _ _ _ => (e _ h _ _ _).symm.trans (hf.still h _ _ _)

theorem mono (hf : l.Shines D f) {D' : Set (KV 2)} (h : D' ⊆ D) : l.Shines D' f :=
  shines_of_glows (hf.glows.mono h) fun _ hz => hf.still (h hz)

theorem zero : l.Shines D (fun _ => (0 : A)) := shines_of_glows .zero (fun _ _ _ _ _ => rfl)

theorem const [FourierTheory] (a : A) : l.Shines D (fun _ => a) :=
  shines_of_glows (.const a) (fun _ _ _ _ _ => rfl)

theorem pair {g : State → B} (hf : l.Shines D f) (hg : l.Shines D g) :
    l.Shines D (fun x => (f x, g x)) :=
  shines_of_glows (hf.glows.pair hg.glows)
    (fun _ h _ _ _ => congrArg₂ _ (hf.still h _ _ _) (hg.still h _ _ _))

theorem pi {ι : Type} [Finite ι]
    {A : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, Arcs (A i)]
    {f : State → ∀ i, A i} (h : ∀ i, l.Shines D (fun x => f x i)) : l.Shines D f := by
  have hg : Glows l.wind D (fun Z => l.profile f Z 0) := .pi fun i => (h i).glows
  exact shines_of_glows hg (fun _ hz _ _ _ => funext fun i => (h i).still hz _ _ _)

variable [Prices A] [Cart A] [Prices B] [Cart B] [Prices C] [Cart C]

theorem linear (hf : l.Shines D f) (L : A →ₗ[K] B) :
    l.Shines D (fun x => L (f x)) :=
  shines_of_glows (hf.glows.linear L) (fun _ h _ _ _ => congrArg L (hf.still h _ _ _))

theorem add (hf : l.Shines D f) (hg : l.Shines D g) : l.Shines D (fun x => f x + g x) :=
  shines_of_glows (hf.glows.add hg.glows)
    (fun _ h _ _ _ => congrArg₂ _ (hf.still h _ _ _) (hg.still h _ _ _))

theorem neg (hf : l.Shines D f) : l.Shines D (fun x => -f x) := hf.linear (-LinearMap.id)

theorem sub (hf : l.Shines D f) (hg : l.Shines D g) : l.Shines D (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} {S : Finset ι} {f : ι → State → A}
    (h : ∀ i ∈ S, l.Shines D (f i)) : l.Shines D (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_coord (h : ∀ i, l.Shines D (fun x => Cart.coord (f x) i)) : l.Shines D f :=
  (pi h).linear Cart.coord.symm.toLinearMap |>.congr
    fun _ _ _ _ _ => Cart.coord.symm_apply_apply _

variable [FourierTheory]

theorem bilinear {g : State → B} (hf : l.Shines D f) (hg : l.Shines D g)
    (L : A →ₗ[K] B →ₗ[K] C) : l.Shines D (fun x => L (f x) (g x)) :=
  shines_of_glows (hf.glows.bilinear hg.glows L)
    (fun _ h _ _ _ => congrArg₂ (fun a b => L a b) (hf.still h _ _ _) (hg.still h _ _ _))

theorem smul {s : State → K} (hs : l.Shines D s) (hf : l.Shines D f) :
    l.Shines D (fun x => s x • f x) := hs.bilinear hf (LinearMap.lsmul K A)

theorem mul {f g : State → K} (hf : l.Shines D f) (hg : l.Shines D g) :
    l.Shines D (fun x => f x * g x) := hf.smul hg

theorem cmul {f g : State → KC} (hf : l.Shines D f) (hg : l.Shines D g) :
    l.Shines D (fun x => f x * g x) := hf.bilinear hg (LinearMap.mul K KC)

variable [ArcTheory] [IntegrationTheory]

theorem of_limZ {ι : Type} {F : Filter ι} [F.NeBot] [F.IsCountablyGenerated]
    {f : ι → State → A} (h : ∀ᶠ i in F, l.Shines D (f i))
    (hc : ∀ Z ∈ D, ∀ t u ψ, LimZ F (fun i => l.profile (f i) Z t u ψ) (l.profile g Z t u ψ)) :
    l.Shines D g :=
  shines_of_glows (.of_limZ (h.mono (fun _ hi => hi.glows)) (fun _ hz => hc _ hz 0))
    (fun _ hz _ _ _ => (hc _ hz _ _ _).uniq
      ((hc _ hz 0 _ _).congr (h.mono (fun _ hi => (hi.still hz _ _ _).symm))))

end Shines

/-! ## Lamp geometry -/

/-- Well-positioned lamp. Width `w` is in computational units.
In ring units the corresponding width is `w - rVal`. -/
structure Ready (l : Lamp) (D : Set (KV 2)) (w : ℝ) : Prop where
  size : l.size = rZ
  mer {Z : KV 2} : Z ∈ D → Shadows (l.mer Z) 0
  integral : CartInt l.wind
  width : 2 * τVal ≤ w - rVal
  wide {Z : KV 2} : Z ∈ D → disc (w - rVal) Z ⊆ D
  wind : Price (-(w - rVal)) l.wind
  freq : Price (-w) l.freq
  num : Price (-w) l.num

section

variable [ArcTheory] [ElemTheory]

theorem arc_X {z : K → KV 2} {t u : K → K} {c}
    (hz : Arc z) (hm : ∀ i ∈ delta, Shadows (l.mer (z i)) 0)
    (ht : Arc t) (hu : Arc u) (hc : Set.MapsTo u delta (disc 0 c)) :
    Arc (fun i => l.X (z i) (t i) (u i)) := by
  let q i := Atlas.mer (l.mer (z i))
  have aq : Arc q := Atlas.mer_hol ((Arc.const _).add ((Arc.const _).smul hz))
    (fun i hi => hm i hi)
  have b i (hi : i ∈ delta) : Price 0 (q i 1 - q 0 1) :=
    ((Atlas.mer_sh (hm i hi)).price.sub (Atlas.mer_sh (hm _ zero_mem_delta)).price).apply 1
  have v i (hi : i ∈ delta) : Price 0 (u i - u 0) := by
    have := hc hi
    rw [← disc_eq (hc zero_mem_delta)] at this
    exact (show High _ _ from this).price
  intro i; fin_cases i
  · exact ht
  · exact (aq.apply 0).mul (((aq.apply 1).cos b).mul (hu.cos v))
  · exact (aq.apply 0).mul (((aq.apply 1).cos b).mul (hu.sin v))
  · exact (aq.apply 0).mul ((aq.apply 1).sin b)

theorem arc_state {z : K → KV 2} {t u : K → K} {ψ : K → KV 2} {c}
    (hz : Arc z) (hm : ∀ i ∈ delta, Shadows (l.mer (z i)) 0)
    (ht : Arc t) (hu : Arc u) (hc : Set.MapsTo u delta (disc 0 c)) (hp : Arc ψ) :
    Arc (fun i => l.state (z i) (t i) (u i) (ψ i)) :=
  (hp.sub ((ht.smul (.const _)).add (hu.smul (.const _)))).pair (arc_X hz hm ht hu hc)

end

theorem price_X (hz : Shadows (l.mer Z) 0) {t} (ht : Price 0 t) (u : K) :
    Price 0 (l.X Z t u) := by
  have mul {a b : K} (h : Price 0 a) (k : Price 0 b) : Price 0 (a*b) := by simpa using h.mul k
  have a := (Atlas.mer_sh hz).price.apply 0
  intro i; fin_cases i
  · exact ht
  · exact mul a (mul (.cos _) (.cos _))
  · exact mul a (mul (.cos _) (.sin _))
  · exact mul a (.sin _)

theorem lifts_X {U : Type} {R : Type} [Reps U R] {V : Set U}
    {z : U → KV 2} {t u : U → K}
    (hz : LiftsOn z V) (hm : ∀ i ∈ V, Shadows (l.mer (z i)) 0)
    (ht : LiftsOn t V) (hu : LiftsOn u V) :
    LiftsOn (fun i => l.X (z i) (t i) (u i)) V := by
  have q := Atlas.mer_model.lifts.comp
    ((LiftsOn.const _).add ((LiftsOn.const _).smul hz)) (fun _ hi => hm _ hi)
  refine .pi (fun i => ?_)
  fin_cases i
  · exact ht
  · exact (q.apply 0).mul ((q.apply 1).cos.mul hu.cos)
  · exact (q.apply 0).mul ((q.apply 1).cos.mul hu.sin)
  · exact (q.apply 0).mul (q.apply 1).sin

theorem lifts_state {U : Type} {R : Type} [Reps U R] {V : Set U}
    {z : U → KV 2} {t u : U → K} {ψ : U → KV 2}
    (hz : LiftsOn z V) (hm : ∀ i ∈ V, Shadows (l.mer (z i)) 0)
    (ht : LiftsOn t V) (hu : LiftsOn u V) (hp : LiftsOn ψ V) :
    LiftsOn (fun i => l.state (z i) (t i) (u i) (ψ i)) V :=
  (hp.sub ((ht.smul (.const _)).add (hu.smul (.const _)))).pair (lifts_X hz hm ht hu)

namespace Ready

variable {w : ℝ} (h : l.Ready D w)
include h

theorem pos : 0 < w := by
  have h₁ := s_pos (q := 400) (by decide)
  have h₂ := s_pos (q := 300) (by decide)
  have h₃ := s_pos (q := 250) (by decide)
  have st : 0 < rVal := by unfold rVal DVal εVal hVal; positivity
  have tt : 0 < τVal := by unfold τVal; positivity
  linarith only [h.width, st, tt]

theorem mer_disc {p : ℝ} {Y : KV 2} (hy : Y ∈ disc (p - rVal) Z) : l.mer Y ∈ disc p (l.mer Z) := by
  show High p (_ - _)
  rw [Lamp.mer, Lamp.mer, add_sub_add_left_eq_sub, ← smul_sub, h.size]
  exact (Price.smul_high (.mon rVal) hy).mono (by simp)

theorem mer_sh (hz : Z ∈ D) {Y : KV 2} (hy : Y ∈ disc (0 - rVal) Z) :
    Shadows (l.mer Y) 0 := by
  simpa using ((show High 0 _ from h.mer_disc hy).shadows.add (h.mer hz))

variable [ArcTheory] [ElemTheory]

theorem X_disc (hz : Z ∈ D) {Y : KV 2} (hy : Y ∈ disc (w - rVal) Z) (u : K) :
    l.X Y 0 u ∈ disc w (l.X Z 0 u) := by
  have a : Hol (fun Y => l.X Y 0 u) (disc (0 - rVal) Z) :=
    fun _ ha ma => arc_X ha (fun _ hi => h.mer_sh hz (ma hi))
      (.const _) (.const _) (fun _ _ => mem_disc_self)
  change High _ _ at hy ⊢
  exact (a.high_sub_disc (fun _ k => price_X (h.mer_sh hz k) .zero _)
    (hy.mono (sub_le_sub_right h.pos.le _)) mem_disc_self hy).mono (by linarith only)

omit [AddCommGroup A] [Module K A] in
theorem profile_hol (hz : Z ∈ D)
    (hw : ∀ u ψ, Hol f (disc w (l.state Z 0 u ψ))) (u : K) (ψ : KV 2) :
    Hol (fun Y => l.profile f Y 0 u ψ) (disc (w - rVal) Z) :=
  (hw u ψ).comp (fun _ ha ma =>
    arc_state ha (fun _ hi => h.mer (h.wide hz (ma hi))) (.const _) (.const _)
      (fun _ _ => mem_disc_self) (.const _))
    (fun _ hy => High.pair mem_disc_self (h.X_disc hz hy u))

variable [FourierTheory] [Prices A] [Cart A]

theorem profile_joint (hz : Z ∈ D)
    (hf : l.Shines D f)
    (hw : ∀ u ψ, Hol f (disc w (l.state Z 0 u ψ))) (u : K) (ψ : KV 2) :
    Hol (fun a => l.profile f a.1 0 a.2.1 a.2.2)
      (disc (w - rVal) Z ×ˢ (disc 0 u ×ˢ disc 0 ψ)) :=
  hf.glows.hol (h.wide hz) (h.profile_hol hz hw) u ψ

end Ready

/-! ## Glow with liftability and width -/

variable {R : Type} [Reps A R] {S : Type} [Reps B S] {T : Type} [Reps C T]

/-- Liftability and width (specified in compact units) in addition to glowing. -/
structure LitUp (wind : KV 2) (D : Set (KV 2)) (s : ℝ) (f : KV 2 → K → KV 2 → A) :
    Prop extends Glows wind D f where
  width {Z : KV 2} : Z ∈ D → ∀ u ψ, Hol (fun z => f z u ψ) (disc (s - rVal) Z)
  lifts : LiftsOn (fun x : KV 2 × K × KV 2 => f x.1 x.2.1 x.2.2) (D ×ˢ Set.univ)

variable {s : ℝ}

theorem Ready.litUp [ArcTheory] [ElemTheory] (h : l.Ready D s)
    (hf : l.Shines D f) (hl : Lifts f)
    (hw : ∀ Z ∈ D, ∀ u ψ, Hol f (disc s (l.state Z 0 u ψ))) :
    LitUp l.wind D s (fun Z => l.profile f Z 0) where
  toGlows := hf.glows
  width hz := h.profile_hol hz (hw _ hz)
  lifts := hl.comp (lifts_state LiftsOn.id.fst (fun _ hx => h.mer hx.1)
    (.const _) LiftsOn.id.snd.fst LiftsOn.id.snd.snd) (fun _ _ => trivial)

namespace LitUp

variable {f g : KV 2 → K → KV 2 → A}

theorem mono (hf : LitUp w D s f) {D' : Set (KV 2)} (h : D' ⊆ D) : LitUp w D' s f :=
  ⟨hf.toGlows.mono h, fun hz => hf.width (h hz), hf.lifts.mono (fun _ hx => ⟨h hx.1,hx.2⟩)⟩

theorem congr (hf : LitUp w D s f) (wide : ∀ Z ∈ D, disc (s - rVal) Z ⊆ D)
    (e : Set.EqOn f g D) : LitUp w D s g where
  toGlows := hf.toGlows.congr e
  lifts := hf.lifts.congr (fun _ hx => congrFun (congrFun (e hx.1) _) _)
  width hz u ψ := (hf.width hz u ψ).congr
    (fun _ hx => congrFun (congrFun (e (wide _ hz hx)) _) _)

theorem zero : LitUp w D s (fun _ _ _ => (0 : A)) :=
  ⟨.zero, fun _ _ _ => .const _, .const _⟩

theorem const [FourierTheory] (a : A) : LitUp w D s (fun _ _ _ => a) :=
  ⟨.const _, fun _ _ _ => .const _, .const _⟩

theorem pair {g : KV 2 → K → KV 2 → B} (hf : LitUp w D s f) (hg : LitUp w D s g) :
    LitUp w D s (fun Z u ψ => (f Z u ψ, g Z u ψ)) :=
  ⟨hf.toGlows.pair hg.toGlows, fun hz u ψ => (hf.width hz u ψ).pair (hg.width hz u ψ),
    hf.lifts.pair hg.lifts⟩

variable [Prices A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [Prices B] [Cart B] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [Prices C] [Cart C] [AddCommGroup T] [Module ℝ T] [RepsCart C T]

theorem linear (hf : LitUp w D s f) (L : A →ₗ[K] B) :
    LitUp w D s (fun Z u ψ => L (f Z u ψ)) :=
  ⟨hf.toGlows.linear L, fun h _ _ => (hf.width h ..).linear L, hf.lifts.linear L⟩

variable [FourierTheory]

theorem bilinear [ArcTheory] {g : KV 2 → K → KV 2 → B} (hf : LitUp w D s f) (hg : LitUp w D s g)
    (L : A →ₗ[K] B →ₗ[K] C) :
    LitUp w D s (fun Z u ψ => L (f Z u ψ) (g Z u ψ)) :=
  ⟨hf.toGlows.bilinear hg.toGlows L,
    fun hz u ψ => (hf.width hz u ψ).bilinear (hg.width hz u ψ) L,
    (Hol.id.fst.bilinear Hol.id.snd L).lifts_univ.comp (hf.lifts.pair hg.lifts)
      (fun _ _ => trivial)⟩

theorem fixed [IntegrationTheory] (hf : LitUp w D s f) {δ : K} (hp : High 0 δ) (hn : δ ≠ 0)
    (hz : Z ∈ D) (h : ∀ u ψ, f Z (u + δ) ψ = f Z u ψ) (u ψ) :
    f Z u ψ = f Z 0 ψ :=
  tiny_period hp hn (hf.lifts.comp ((LiftsOn.const Z).pair (LiftsOn.id.pair (.const ψ)))
    (fun _ _ => ⟨hz, trivial⟩)) (fun _ => hf.slow hz _ ψ) (fun _ => h _ ψ) u

/-- Fixing azimuth: it suffices to have the invariance with **same
spectator offsets**. -/
theorem fixed_twist [IntegrationTheory] (hf : LitUp w D s f) {δ : K} (hp : High 0 δ) (hn : δ ≠ 0)
    {k : KV 2} (hi : CartInt k) (hz : Z ∈ D)
    (h : ∀ u ψ, f Z (u + δ) (ψ + k) = f Z u ψ) (u ψ) :
    f Z u ψ = f Z 0 ψ :=
  hf.fixed hp hn hz (fun v φ => (((hf.reg _).trig hz).periodic φ _ hi).symm.trans (h v φ)) u ψ

end LitUp

section

variable [Prices A] [Cart A] [Prices B] [Cart B]

/-- A parameter, e.g. momentum, can be taken to depend on meridian
and azimuth in changing frame, given unit width in this parameter. -/
theorem LitUp.param [ArcTheory] {p : KV 2 → K → B}
    (hp : LitUp w D s (fun Z u (_ : KV 2) => p Z u))
    {V : Set B} (hv : ∀ Z ∈ D, ∀ u, p Z u ∈ V) (pv : ∀ b ∈ V, Price 0 b)
    {f : B → KV 2 → K → KV 2 → A}
    (hf : ∀ b ∈ V, LitUp w D s (f b))
    (hl : LiftsOn (fun x : B × KV 2 × K × KV 2 => f x.1 x.2.1 x.2.2.1 x.2.2.2)
      (V ×ˢ (D ×ˢ Set.univ)))
    (ha : ∀ b ∈ V, ∀ Z ∈ D, ∀ u ψ, Hol (fun b => f b Z u ψ) (disc 0 b))
    (wide : ∀ Z ∈ D, disc (s - rVal) Z ⊆ D) :
    LitUp w D s (fun Z u ψ => f (p Z u) Z u ψ) := by
  have diag (z : K → KV 2) (u : K → K) (ψ : K → KV 2) (hz : Set.MapsTo z delta D)
      (h : ∀ b ∈ V, Arc (fun t => f b (z t) (u t) (ψ t)))
      (hp : Arc (fun t => p (z t) (u t))) :
      Arc (fun t => f (p (z t) (u t)) (z t) (u t) (ψ t)) := by
    have m i (hi : i ∈ delta) := hv _ (hz hi) (u i)
    exact arc_diag (fun i j => f (p (z i) (u i)) (z j) (u j) (ψ j))
      (fun _ hi => h _ (m _ hi))
      (fun _ hj => ha _ (m _ zero_mem_delta) _ (hz hj) _ _ hp
        (fun _ hi => hp.high_sub_zero
          (fun _ hk => (pv _ (m _ hk)).sub (pv _ (m _ zero_mem_delta))) hi))
  refine {
    slow := fun {Z} hz u ψ a aa ma => diag (fun _ => Z) a _ (fun _ _ => hz)
      (fun _ h => (hf _ h).slow hz u ψ aa ma) (hp.slow hz u ψ aa ma)
    reg := fun u => {
      trig := fun hz => ((hf _ (hv _ hz u)).reg u).trig hz
      soft := fun hz => ((hf _ (hv _ hz u)).reg u).soft hz
      arc := fun h hm ψ => diag _ (fun _ => u) _ hm
        (fun _ hb => ((hf _ hb).reg u).arc h hm ψ) ((hp.reg u).arc h hm ψ) }
    width := fun hz u ψ a aa ma => diag a (fun _ => u) _ (fun _ hi => wide _ hz (ma hi))
      (fun _ h => (hf _ h).width hz u ψ aa ma) (hp.width hz u ψ aa ma)
    lifts := hl.comp (hp.lifts.pair .id) (fun _ h => ⟨hv _ h.1 _, h⟩) }

end

theorem Ready.litUp_plain [FourierTheory] (h : l.Ready D s) {f : KV 2 × K → A}
    (hl : LiftsOn f ({y | Shadows y 0} ×ˢ Set.univ))
    (ha : ∀ u, Hol f ({y | Shadows y 0} ×ˢ disc 0 u)) :
    LitUp l.wind D s (fun Z u _ => f (l.mer Z, u)) where
  slow hz u _ := (ha u).comp ((Hol.const _).pair .id) (fun _ hv => ⟨h.mer hz,hv⟩)
  reg u := .plain fun _ hz hm => ha u
    (((Arc.const _).add ((Arc.const _).smul hz.arc)).pair (.const _))
    (fun _ hi => ⟨h.mer (hm hi), mem_disc_self⟩)
  width hz u _ := (ha u).comp
    (((Hol.const _).add ((Hol.const _).smul .id)).pair (.const _))
    (fun _ hy => ⟨h.mer (h.wide hz hy), mem_disc_self⟩)
  lifts := hl.comp (((LiftsOn.const _).add ((LiftsOn.const _).smul LiftsOn.id.fst)).pair
    LiftsOn.id.snd.fst) (fun _ hx => ⟨h.mer hx.1, trivial⟩)

theorem Ready.mono {s' : ℝ} (h : l.Ready D s) (k : s ≤ s') : l.Ready D s' where
  size := h.size
  mer := h.mer
  integral := h.integral
  width := h.width.trans (sub_le_sub_right k _)
  wide hz _ hy := h.wide hz (High.mono hy (sub_le_sub_right k _))
  wind := h.wind.mono (neg_le_neg (sub_le_sub_right k _))
  freq := h.freq.mono (neg_le_neg k)
  num := h.num.mono (neg_le_neg k)

/-! ## Small translations in Cartesian coordinates -/

open AxK

section

variable [AxK.Theory]

theorem X_yaw (Z : KV 2) (t u v : K) : l.X Z t (u + v) = rot v (l.X Z t u) := by
  rw [X, X, ← polar_shiftZ]
  exact congrArg _ (ext4 rfl rfl rfl rfl)

theorem X_tick (Z : KV 2) (t u v : K) : l.X Z (t + v) u = shiftT v (l.X Z t u) := by
  rw [X, X, ← polar_shiftT]
  exact congrArg _ (ext4 rfl rfl rfl rfl)

end

theorem polarPatch_X (hz : Shadows (l.mer Z) 0) (t u : K) :
    stack2 (vec2 t u) (Atlas.mer (l.mer Z)) ∈ polarPatch u := by
  have q := Atlas.mer_sh hz
  have a : Shadows (K.pi / 2) (Real.pi / 2) := .div .pi_const (.ofNat _) (by norm_num)
  have y : Shadows (Atlas.mer (l.mer Z) 1) 0 := q.apply 1
  exact ⟨⟨(q.apply 0).pos (show (0:ℝ)<3 by norm_num), y.abs.lt a (by rw [abs_zero]; positivity)⟩,
    show |u-u| < _ by simpa using a.pos (by positivity)⟩

private theorem X_right (hz : Shadows (l.mer Z) 0) :
    Shadows (l.X Z 0 0 1) 3 := by
  have q := Atlas.mer_sh hz
  have a : Shadows (Atlas.mer (l.mer Z) 0) 3 := q.apply 0
  have b : Shadows (Atlas.mer (l.mer Z) 1) 0 := q.apply 1
  change Shadows (_ * (_ * K.cos 0)) _
  rw [K.cos_zero, mul_one]
  simpa only [Real.cos_zero, mul_one] using! a.mul b.cos

section

variable [AxK.Theory] {Y : KV 4} (hz : Shadows (l.mer Z) 0)
include hz

private theorem hol_inv :
    Hol (polarInv 0) (disc 0 (l.X Z 0 0)) :=
  hol_polarInv (by rw [neg_zero, rot_zero]; exact (X_right hz).low (by norm_num))

private theorem target (hy : Y ∈ disc 0 (l.X Z 0 0)) : Y ∈ polarTarget 0 := by
  show 0 < rot (-0) Y 1
  rw [neg_zero,rot_zero]
  have a : Shadows (Y 1) 3 := by
    simpa using! ((show High 0 _ from hy).apply 1).shadows.add (X_right hz)
  exact a.pos (by norm_num)

private theorem price_inv (hy : Y ∈ disc 0 (l.X Z 0 0)) : Price 0 (polarInv 0 Y) := by
  have py : Price 0 Y := by
    simpa using (show High _ _ from hy).price.add (price_X hz .zero 0)
  obtain ⟨⟨_,h₃⟩,h₁⟩ := polarInv_maps (target hz hy)
  rw [sub_zero] at h₁
  have a : Price 0 (K.pi/2) := Shadows.price (.div .pi_const (.ofNat _) (by norm_num))
  intro i; fin_cases i
  · exact py.apply 0
  · exact a.of_abs_le (h₁.le.trans (le_abs_self _))
  · exact price_srad_iff.mpr (fun j => py.apply j.succ)
  · exact a.of_abs_le (h₃.le.trans (le_abs_self _))

variable [ArcTheory]

private theorem inv_mer (hy : Y ∈ disc 0 (l.X Z 0 0)) :
    Shadows (bot2 (polarInv 0 Y)) (vec2 3 0) := by
  have a := (hol_inv hz).mapsTo_disc (fun _ => price_inv hz) hy
  rw [X, polarInv_polar (polarPatch_X hz 0 0)] at a
  have b : High 0 (bot2 (polarInv 0 Y) - Atlas.mer (l.mer Z)) := by
    refine high_pi_iff.mpr (fun i => ?_)
    change High _ _ at a
    fin_cases i
    · exact a.apply 2
    · exact a.apply 3
  simpa using b.shadows.add (Atlas.mer_sh hz)

end

private noncomputable def returnPair (Y : KV 4) : KV 2 × K :=
  (Atlas.unmer (bot2 (polarInv 0 Y)), longitude 0 Y)

section

variable [AxK.Theory] [ArcTheory] [ElemTheory] (hz : Shadows (l.mer Z) 0)
include hz

private theorem return_hol : Hol returnPair (disc 0 (l.X Z 0 0)) :=
  (Atlas.unmer_hol.comp (hol_bot2 (hol_inv hz)) (fun _ => inv_mer hz)).pair ((hol_inv hz).apply 1)

private theorem return_disc {Y : KV 4} {p : ℝ} (hp : 0 ≤ p)
    (hy : Y ∈ disc p (l.X Z 0 0)) : returnPair Y ∈ disc p (l.mer Z, 0) := by
  have h : returnPair (l.X Z 0 0) = (l.mer Z, 0) := by
    rw [returnPair, X, polarInv_polar (polarPatch_X hz 0 0), longitude_polar (polarPatch_X hz 0 0),
      bot2_stack2, Atlas.unmer_mer hz]
    rfl
  rw [← h]
  change High p _
  simpa only [sub_zero, zero_add] using (return_hol hz).high_sub_disc (p:=0) (fun _ hv =>
    (Atlas.unmer_sh (inv_mer hz hv)).price.pair ((price_inv hz hv).apply 1))
    (High.mono hy hp) mem_disc_self hy

end

/-- Coordinates near an image point, after moving that point back
to the zero azimuth. -/
def ret (l : Lamp) (Y : KV 4) : KV 2 × K :=
  (rZ⁻¹ • ((returnPair Y).1 - l.center), (returnPair Y).2)

section

variable [AxK.Theory] [ArcTheory] [ElemTheory] (hz : Shadows (l.mer Z) 0)
include hz

theorem ret_hol : Hol l.ret (disc 0 (l.X Z 0 0)) :=
  ((Hol.const _).smul ((return_hol hz).fst.sub (.const _))).pair (return_hol hz).snd

theorem ret_spec (hs : l.size = rZ) {p : ℝ} (hp : 0 ≤ p)
    {Y : KV 4} (hy : Y ∈ disc p (l.X Z 0 0)) :
    (l.ret Y).1 ∈ disc (p - rVal) Z ∧ High p (l.ret Y).2 ∧
    l.X (l.ret Y).1 (Y 0) (l.ret Y).2 = Y := by
  have a : High _ _ := return_disc hz hp hy
  refine ⟨?_, ?_, ?_⟩
  · show High (p - rVal) (_ • _ - Z)
    have b : High p ((returnPair Y).1 - l.mer Z) := a.fst
    rw [mer, hs, ← sub_sub] at b
    have pi : Price (-rVal) rZ⁻¹ := (ExactPrice.mon rVal).inv.price
    simpa only [smul_sub rZ⁻¹ _ (rZ • Z), inv_smul_smul₀ (mon_pos rVal).ne', neg_add_eq_sub]
      using pi.smul_high b
  · rw [← sub_zero (l.ret Y).2]; exact a.snd
  · have hy' := High.mono hy hp
    have me : l.mer (l.ret Y).1 = (returnPair Y).1 := by
      simp only [mer, ret, hs, smul_inv_smul₀ (mon_pos rVal).ne', add_sub_cancel]
    rw [X, me, returnPair]
    rw [Atlas.mer_unmer (inv_mer hz hy')]
    change AxK.polar (stack2 (top2 (polarInv 0 Y)) _) = _
    rw [stack2_eta, polar_polarInv (target hz hy')]

end

/-- Add a Cartesian increment to a point. New meridian and azimuth
increment. -/
def jog (l : Lamp) (Z : KV 2) (u : K) (x : KV 4) : KV 2 × K :=
  l.ret (l.X Z 0 0 + rot (-u) x)

section

variable [AxK.Theory]

private theorem rot_add_vector (u : K) (x y : KV 4) : rot u (x + y) = rot u x + rot u y := by
  simp only [← rotM_mulVec, Matrix.mulVec_add]

private theorem shift_add_vector (u : K) (x y : KV 4) :
    shiftT u (x + y) = shiftT u x + y := by
  rw [shiftT_eq_add_smul, shiftT_eq_add_smul, add_right_comm]

private theorem rot_high {x : KV 4} {p : ℝ} (hx : High p x) (u : K) : High p (rot u x) :=
  let ⟨_,hq,k⟩ := hx; ⟨_, hq, price_rot u k⟩

variable [ArcTheory] [ElemTheory]

/-- In particular, nearby Cartesian points are all represented. -/
theorem jog_spec (hz : Shadows (l.mer Z) 0) (hs : l.size = rZ)
    (t u : K) {p : ℝ} (hp : 0 ≤ p) {x} (hx : High p x) :
    (l.jog Z u x).1 ∈ disc (p - rVal) Z ∧ High p (l.jog Z u x).2 ∧
    l.X (l.jog Z u x).1 (t + x 0) (u + (l.jog Z u x).2) = l.X Z t u + x := by
  obtain ⟨h₁,h₂,h₃⟩ := ret_spec hz hs hp (add_mem_disc (rot_high hx (-u)))
  refine ⟨h₁,h₂,?_⟩
  rw [add_comm t, X_tick, add_comm u, X_yaw]
  change l.X (l.jog Z u x).1 (0 + x 0) (l.jog Z u x).2 = _ at h₃
  rw [zero_add] at h₃
  rw [h₃, rot_add_vector, rot_rot_neg, shift_add_vector, ← X_yaw, ← X_tick, zero_add, zero_add]

theorem jog_hol (hz : Shadows (l.mer Z) 0) (u : K) :
    Hol (l.jog Z u) (disc 0 0) :=
  (ret_hol hz).comp ((Hol.const _).add ((hol_rot_const _).mono (Set.subset_univ _)))
    (fun x hx => add_mem_disc (rot_high (by simpa using (show High _ _ from hx)) _))

theorem jog_arc {z : K → KV 2} {u} {c : K} {x : K → KV 4}
    (hz : Arc z) (hm : ∀ t ∈ delta, Shadows (l.mer (z t)) 0)
    (hu : Arc u) (hc : Set.MapsTo u delta (disc 0 c))
    (hx : Arc x) (hp : ∀ t ∈ delta, High 0 (x t)) :
    Arc (fun t => l.jog (z t) (u t) (x t)) := by
  have ar : Arc (fun t => rot (-u t) (x t)) := by
    refine hol_rot (-c) (hu.neg.pair hx) (fun t ht => ⟨?_, trivial⟩)
    show High 0 (-u t - -c)
    rw [← neg_sub']
    exact High.neg (hc ht)
  have a := arc_X hz hm (.const 0) (.const 0) (fun _ _ => mem_disc_self)
  have p i (hi : i ∈ delta) := price_X (hm i hi) (.zero) 0
  exact ret_hol (hm _ zero_mem_delta) (a.add ar) (fun t ht =>
    disc_subset (a.high_sub_zero (fun _ hi => (p _ hi).sub (p _ zero_mem_delta)) ht)
      (add_mem_disc (rot_high (hp _ ht) _)))

end

theorem phase_add (t u a b : K) : l.phase (t+a) (u+b) = l.phase t u + l.phase a b := by
  unfold phase
  rw [add_smul, add_smul, add_add_add_comm]

theorem Ready.phase_high (h : l.Ready D s) {t u : K} (ht : High s t) (hu : High s u) :
    High 0 (l.phase t u) := by
  simpa [phase] using (ht.smul_price h.freq).add (hu.smul_price h.num)

section

private def bend (l : Lamp) (x : KV 4) : Bend where
  z Z u := (l.jog Z u x).1
  u Z u := u + (l.jog Z u x).2
  v Z u := l.phase (x 0) (l.jog Z u x).2

variable [AxK.Theory] [ArcTheory] [ElemTheory]

private theorem bend_safe (h : l.Ready D s) {x} (hx : High s x) :
    (l.bend x).Safe D (s - rVal) where
  tiny := by
    intro Z hz u
    obtain ⟨hz',hu,_⟩ := jog_spec (h.mer hz) h.size 0 u h.pos.le hx
    exact ⟨hz', add_mem_disc (hu.mono h.pos.le), h.phase_high (hx.apply _) hu⟩
  yaw := by
    intro Z hz u a ha ma
    have q := jog_arc (.const Z) (fun _ _ => h.mer hz) ha ma (.const _)
      (fun _ _ => hx.mono h.pos.le)
    exact q.fst.pair ((ha.add q.snd).pair ((Arc.const _).add (q.snd.smul (.const _))))
  sharp := by
    intro z hz hm u
    have q := jog_arc hz.arc (fun _ hi => h.mer (hm hi)) (.const u) (fun _ _ => mem_disc_self)
      (.const _) (fun _ _ => hx.mono h.pos.le)
    exact q.fst.pair (((Arc.const u).add q.snd).pair ((Arc.const _).add (q.snd.smul (.const _))))

/-- Translation invariance, for Cartesian increments priced
to match the width (the high-valuation ideal). -/
theorem Shines.shift [Prices A] [Cart A] [FourierTheory] (hf : l.Shines D f)
    (h : l.Ready D s) (hw : ∀ Z ∈ D, ∀ u ψ, Hol f (disc s (l.state Z 0 u ψ)))
    {x : KV 4} (hx : High s x) :
    l.Shines D (fun p => f (p.1, p.2 + x)) := by
  refine shines_of_glows (hf.glows.bend h.integral h.width h.wind (fun _ => h.wide)
    (fun _ hz => h.profile_hol hz (hw _ hz)) (bend_safe h hx)) ?_
  intro Z hz t u ψ
  obtain ⟨k,_,e⟩ := jog_spec (h.mer hz) h.size t u h.pos.le hx
  refine Eq.trans ?_ (hf.still (h.wide hz k) (t + x 0) _ _)
  simp only [bend, profile, state, phase_add, add_sub_add_right_eq_sub, e]

end

section

variable [Prices A] [Cart A] [AxK.Theory] [ArcTheory] [ElemTheory] [FourierTheory]

/-- Recover Cartesian (joint) width from the profile. -/
theorem Ready.of_prism (h : l.Ready D s) {g : KV 2 → K → KV 2 → A}
    (hg : Glows l.wind D g) (hw : ∀ Z ∈ D, ∀ u ψ, Hol (fun z => g z u ψ) (disc (s - rVal) Z))
    (e : ∀ Z ∈ D, ∀ t u φ, f (φ, l.X Z t u) = g Z u (φ + l.phase t u))
    (hz : Z ∈ D) (t u : K) (φ : KV 2) : Hol f (disc s (φ, l.X Z t u)) := by
  intro a ha ma
  let x i := (a i).2 - l.X Z t u
  have hx : Arc x := ha.snd.sub (.const _)
  have p i (hi : i ∈ delta) : High s (x i) := (show High s _ from ma hi).snd
  have q := jog_arc (.const Z) (fun _ _ => h.mer hz) (.const u) (fun _ _ => mem_disc_self)
    hx (fun _ hi => (p _ hi).mono h.pos.le)
  have r i (hi : i ∈ delta) := jog_spec (h.mer hz) h.size t u h.pos.le (p _ hi)
  have hu := (Arc.const u).add q.snd
  have hp := ((Arc.const t).add (hx.apply 0)).smul (.const l.freq) |>.add
    (hu.smul (.const l.num))
  refine (hg.hol (h.wide hz) (hw _ hz) u (φ + l.phase t u)
    (q.fst.pair (hu.pair (ha.fst.add hp))) ?_).congr ?_
  · intro i hi
    refine ⟨(r _ hi).1, add_mem_disc ((r _ hi).2.1.mono h.pos.le), ?_⟩
    show High _ ((a i).1 + l.phase (_+_) (_+_) - (_+_))
    rw [phase_add, add_sub_add_comm, add_sub_cancel_left]
    exact (((show High s _ from ma hi).fst).mono h.pos.le).add
      (h.phase_high ((p _ hi).apply _) (r _ hi).2.1)
  · intro i hi
    have b := e _ (h.wide hz (r _ hi).1) (t + x i 0) (u + (l.jog Z u (x i)).2) (a i).1
    rw [(r _ hi).2.2, show _ + x i = (a i).2 from add_sub_cancel _ _] at b
    exact b.symm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Lamp
