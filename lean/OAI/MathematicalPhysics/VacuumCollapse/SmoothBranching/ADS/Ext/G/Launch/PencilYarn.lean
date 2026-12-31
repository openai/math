module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart.PencilModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrandMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The strand palette

The reflecting proof (ADS gend). Use the glyph calculus to build a
family calculus including variation of the exterior data. Here we use
variables (q, θ, χ, n): pulse parameter, phase, radial angle, direction.
See also the same palette in cell coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Pr Screen Screen.Pulse
open scoped Matrix FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

namespace RayChart

abbrev w := Beacon.pilot.width
abbrev path := lane w
abbrev cap := Shade.plan (1 + a₁)
abbrev Sheet (A : Type) := Dial → Rail A

variable {A : Type}

def DueAll [Prices A] (p : ℝ) (f : Sheet A) : Prop :=
  ∀ z, Vol z → Due path p (f z)

def face (σ : Bool) : Sheet K := fun z _ => (Shade.front z).face (way σ)
def faceAt (σ : Bool) (z : Dial) := (Shade.front z).face (way σ)

end RayChart

open RayChart

-- Common hypotheses for this part of the pencil construction.

set_option linter.unusedSectionVars false
variable [DressBasic] [spoken : Spoke] [GlyphTheory] [Channel.Theory] [ArcTheory]
include spoken

namespace RayChart

lemma ready {z} (hz : Vol z) {p} (hp : DialTier p z) : (stage p z).OK :=
  let ⟨_, h⟩ := (Spoke.tablet hz).payload hp
  h.ready

lemma ok {z} (hz : Vol z) {p} (hp : DialTier p z) :
    GlyphOK (Shade.plan p) Lens.tri w := (ready hz hp).good

lemma okCap : GlyphOK cap Lens.tri w := ok DressBasic.vol (.top _)

lemma w₀ : 0 ≤ w := okCap.w0
lemma w₁ : w ≤ s 401 := Spoke.worthy.width_hi.trans (by price [])
lemma p₁ : cap.p ≤ s 401 := okCap.lt.le.trans w₁

lemma path_afloat {x} (hx : x ∈ path) : Afloat x := lane_afloat w₀ hx

end RayChart

namespace Strand

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
variable {σ : Bool} {f g : Sheet A}

lemma top (hf : Strand σ f) {z} (hz : Vol z) :
    Glyph cap Lens.tri w (way σ) (f z) := hf.glyph z hz _ (.top _)

lemma vista (hf : Strand σ f) {z} (hz : Vol z) :
    Vista path (s 402) (s 402) (f z) :=
  ((hf.top hz).vista okCap).mono (by zprice [w₁]) (by zprice [w₁, p₁])

lemma limit (h : ∀ p, ∃ g, Strand σ g ∧ DueAll p (f - g)) : Strand σ f where
  bound := by
    obtain ⟨g, hg, hd⟩ := h 0
    obtain ⟨p, hp⟩ := hg.bound
    refine ⟨min 0 p, fun z hz q hq θ x hx n => ?_⟩
    have i : Price 0 (f z q θ x n - g z q θ x n) := hd z hz q hq θ x hx n
    simpa only [sub_add_cancel] using (i.mono (min_le_left 0 p)).add
      ((hp z hz q hq θ x hx n).mono (min_le_right ..))
  glyph z hz p hp := .closed (ok hz hp) fun r =>
    let ⟨_, hg, hd⟩ := h r
    ⟨_, hg.glyph z hz p hp, hd z hz⟩
  line z hz q hq θ x hx n := arc_of_approx fun _ hr p =>
    let ⟨_, hg, hd⟩ := h p
    ⟨_, hg.line z hz q hq θ x hx n, fun _ ht => hd _ (hz.vol _ (ht.high hr)) q hq θ x hx n⟩
  twist φ z z' hz hz' tw q hq θ x hx n := eq_of_price fun p => by
    obtain ⟨g, hg, hd⟩ := h p
    apply Price.sub_trans (b := g z' q θ x n) (hd z' hz' q hq θ x hx n)
    rw [hg.twist φ z z' hz hz' tw q hq θ x hx n]
    exact Price.sub_symm (hd z hz q hq (θ + φ) x hx n)

lemma congr (hf : Strand σ f)
    (e : ∀ z, Vol z → ∀ q, Price 0 q → ∀ θ, ∀ x ∈ path, ∀ n, f z q θ x n = g z q θ x n) :
    Strand σ g := by
  refine limit fun p => ⟨f, hf, fun z hz q hq θ x hx n => ?_⟩
  change Price p (g .. - f z q θ x n)
  rw [e z hz q hq θ x hx n, sub_self]; exact .zero

lemma simple {a : K → K → KS2 → A}
    (h : ∀ z, Vol z → ∀ p, DialTier p z →
      Glyph (Shade.plan p) Lens.tri w (way σ) (fun q _ => a q)) :
    Strand σ (fun _ q _ => a q) where
  bound := let ⟨_, k⟩ := (h _ DressBasic.vol _ (.top _)).bound; ⟨_, fun _ _ => k⟩
  glyph _ hz _ hp := h _ hz _ hp
  line _ _ _ _ _ _ _ _ := .const _
  twist _ _ _ _ _ _ _ _ _ _ _ _ := rfl

lemma const (a : A) : Strand σ (fun _ _ _ _ _ => a) :=
  simple (fun _ hz _ hp => .const (ok hz hp) _)

lemma of_coord (h : ∀ i, Strand σ (fun z q θ x n => Cart.coord (f z q θ x n) i)) :
    Strand σ f where
  bound := by
    choose p hp using (fun i => (h i).bound)
    obtain ⟨b, hb⟩ := Finite.exists_ge p
    exact ⟨b, fun z hz q hq θ x hx n => Cart.price_iff.mpr fun i =>
      (hp i z hz q hq θ x hx n).mono (hb i)⟩
  glyph z hz p hp := .of_coord fun i => (h i).glyph z hz p hp
  line z hz q hq θ x hx n := Cart.arc_iff.mpr fun i => (h i).line z hz q hq θ x hx n
  twist φ z z' hz hz' tw q hq θ x hx n :=
    Cart.coord.injective (funext fun i => (h i).twist φ z z' hz hz' tw q hq θ x hx n)

lemma coord (hf : Strand σ f) (i) : Strand σ (fun z q θ x n => Cart.coord (f z q θ x n) i) where
  bound := let ⟨_, h⟩ := hf.bound; ⟨_, fun z hz q hq θ x hx n => Cart.price_iff.mp (h z hz q hq θ x hx n) i⟩
  glyph z hz p hp := (hf.glyph z hz p hp).coord i
  line z hz q hq θ x hx n := Cart.arc_iff.mp (hf.line z hz q hq θ x hx n) i
  twist φ z z' hz hz' tw q hq θ x hx n :=
    congrArg (fun a => Cart.coord a i) (hf.twist φ z z' hz hz' tw q hq θ x hx n)

lemma pair {g : Sheet B} (hf : Strand σ f) (hg : Strand σ g) :
    Strand σ (fun z q θ x n => (f z q θ x n, g z q θ x n)) := by
  refine of_coord ?_
  rintro (i|i)
  · exact hf.coord i
  · exact hg.coord i

lemma add (hf : Strand σ f) (hg : Strand σ g) :
    Strand σ (fun z q θ x n => f z q θ x n + g z q θ x n) where
  bound := by
    obtain ⟨p, h⟩ := hf.bound
    obtain ⟨r, k⟩ := hg.bound
    exact ⟨min p r, fun z hz q hq θ x hx n =>
      ((h z hz q hq θ x hx n).mono (min_le_left ..)).add ((k z hz q hq θ x hx n).mono (min_le_right ..))⟩
  glyph z hz p hp := (hf.glyph z hz p hp).add (hg.glyph z hz p hp) (ok hz hp)
  line z hz q hq θ x hx n := (hf.line z hz q hq θ x hx n).add (hg.line z hz q hq θ x hx n)
  twist φ z z' hz hz' tw q hq θ x hx n :=
    congrArg₂ (· + ·) (hf.twist φ z z' hz hz' tw q hq θ x hx n)
      (hg.twist φ z z' hz hz' tw q hq θ x hx n)

lemma smul {a : Sheet K} (ha : Strand σ a) (hf : Strand σ f) :
    Strand σ (fun z q θ x n => a z q θ x n • f z q θ x n) where
  bound := by
    obtain ⟨_, h⟩ := ha.bound
    obtain ⟨_, k⟩ := hf.bound
    exact ⟨_, fun z hz q hq θ x hx n => (h z hz q hq θ x hx n).smul (k z hz q hq θ x hx n)⟩
  glyph z hz p hp := (ha.glyph z hz p hp).smul (hf.glyph z hz p hp) (ok hz hp)
  line z hz q hq θ x hx n := (ha.line z hz q hq θ x hx n).smul (hf.line z hz q hq θ x hx n)
  twist φ z z' hz hz' tw q hq θ x hx n :=
    congrArg₂ (· • ·) (ha.twist φ z z' hz hz' tw q hq θ x hx n)
      (hf.twist φ z z' hz hz' tw q hq θ x hx n)

lemma sum {ι : Type} {s : Finset ι} {f : ι → Sheet A} (h : ∀ i ∈ s, Strand σ (f i)) :
    Strand σ (fun z q θ x n => ∑ i ∈ s, f i z q θ x n) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma apply_linear (hf : Strand σ f) (L : Sheet (A →ₗ[K] B))
    (h : ∀ a, Strand σ (fun z q θ x n => L z q θ x n a)) :
    Strand σ (fun z q θ x n => L z q θ x n (f z q θ x n)) := by
  let := Fintype.ofFinite (Cart.Index A)
  simpa only [← map_smul, ← map_sum, Cart.sum_coord] using
    (sum (s := Finset.univ) fun i _ => (hf.coord i).smul (h (Cart.unit i)))

lemma linear (hf : Strand σ f) (L : A →ₗ[K] B) :
    Strand σ (fun z q θ x n => L (f z q θ x n)) :=
  hf.apply_linear (fun _ _ _ _ _ => L) (fun a => const (L a))

lemma bilinear {g : Sheet B} (hf : Strand σ f) (hg : Strand σ g) (L : A →ₗ[K] B →ₗ[K] C) :
    Strand σ (fun z q θ x n => L (f z q θ x n) (g z q θ x n)) :=
  hg.apply_linear (fun z q θ x n => L (f z q θ x n)) (fun b => hf.linear (L.flip b))

lemma neg (hf : Strand σ f) : Strand σ (fun z q θ x n => -f z q θ x n) :=
  hf.linear (-LinearMap.id)

lemma sub (hf : Strand σ f) (hg : Strand σ g) : Strand σ (fun z q θ x n => f z q θ x n - g z q θ x n) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul {a b : Sheet K} (ha : Strand σ a) (hb : Strand σ b) :
    Strand σ (fun z q θ x n => a z q θ x n * b z q θ x n) := ha.smul hb

lemma fst {g : Sheet (A × B)} (hg : Strand σ g) :
    Strand σ (fun z q θ x n => (g z q θ x n).1) := hg.linear (LinearMap.fst K A B)

lemma snd {g : Sheet (A × B)} (hg : Strand σ g) :
    Strand σ (fun z q θ x n => (g z q θ x n).2) := hg.linear (LinearMap.snd K A B)

section
variable {ι κ : Type} [Finite ι] [Finite κ]

lemma pi {f : Sheet (ι → A)} (h : ∀ i, Strand σ (fun z q θ x n => f z q θ x n i)) :
    Strand σ f := of_coord fun i => (h i.1).coord i.2

lemma apply {f : Sheet (ι → A)} (hf : Strand σ f) (i) :
    Strand σ (fun z q θ x n => f z q θ x n i) := hf.linear (LinearMap.proj i)

lemma mat {f : Sheet (Matrix ι κ A)}
    (h : ∀ i j, Strand σ (fun z q θ x n => f z q θ x n i j)) :
    Strand σ f := of_coord fun i => (h i.1 i.2.1).coord i.2.2

lemma entry {f : Sheet (Matrix ι κ A)} (hf : Strand σ f) (i j) :
    Strand σ (fun z q θ x n => f z q θ x n i j) := of_coord fun k => hf.coord ⟨i, j, k⟩
end

/-! ### Ground fields -/

lemma pulse : Strand σ (fun _ q _ _ _ => q) :=
  simple fun _ hz _ hp => .q (ok hz hp)

lemma angle : Strand σ (fun _ _ _ x _ => x) :=
  simple fun _ hz _ hp => .radius (ok hz hp)

lemma sin : Strand σ (fun _ _ _ x _ => K.sin x) :=
  simple fun _ hz _ hp => .sin (ok hz hp)

lemma sin_inv : Strand σ (fun _ _ _ x _ => (K.sin x)⁻¹) :=
  simple fun _ hz _ hp => .sin_inv (ok hz hp)

lemma cos : Strand σ (fun _ _ _ x _ => K.cos x) :=
  simple fun _ hz _ hp => .cos (ok hz hp)

lemma rho_val : Strand σ (fun _ _ _ x _ => rho x) :=
  simple fun _ hz _ hp => .rho_val (ok hz hp)

lemma rho_inv : Strand σ (fun _ _ _ x _ => (rho x)⁻¹) :=
  simple fun _ hz _ hp => .rho_inv (ok hz hp)

lemma dir : Strand σ (fun _ _ _ _ n => n.val) :=
  simple fun _ hz _ hp => .dir (ok hz hp)

lemma face_field : Strand σ (RayChart.face σ) where
  bound := by
    -- Uniform bound using nearness to dial zero.
    obtain ⟨p, h⟩ := ((ready DressBasic.vol (.top _)).glyph (way σ)).bound
    refine ⟨min p (2 * (s 800 : ℝ)), fun z hz q hq θ x hx n => ?_⟩
    have ha := ((Spoke.tablet hz).near (way σ) θ hx n).mono (min_le_right p _)
    have hb : Price p ((Shade.front Dress.z₀).face (way σ) θ x n) := h q hq θ x hx n
    simpa only [sub_add_cancel, RayChart.face] using ha.add (hb.mono (min_le_left ..))
  glyph z hz p hp := (ready hz hp).glyph _
  line _ hz _ _ θ _ hx n := Spoke.arc_face hz _ θ hx n
  twist _ _ _ hz hz' tw _ _ θ _ hx n := Spoke.twist_face hz hz' tw _ θ hx n

/-! ### Inversion and square root -/

lemma eval_arc {p : ℝ} {a : Sheet K} (ha : Strand σ a)
    (h : DueAll p a) (hp : 0 < p) {F : K → A} (hf : Arc F) :
    Strand σ (fun z q θ x n => F (a z q θ x n)) where
  bound := let ⟨_, k⟩ := hf.exists_price hp; ⟨_, fun z hz q hq θ x hx n => k _ (h z hz q hq θ x hx n)⟩
  glyph z hz r hr := (ha.glyph z hz r hr).eval_arc (ok hz hr) (h z hz) hp hf
  line z hz q hq θ x hx n := hf.comp (ha.line z hz q hq θ x hx n) fun _ ht =>
    (h _ (hz.vol _ ht) q hq θ x hx n).high hp
  twist φ z z' hz hz' tw q hq θ x hx n := congrArg F (ha.twist φ z z' hz hz' tw q hq θ x hx n)

lemma eval_one {p : ℝ} {a : Sheet K} (ha : Strand σ a)
    (h : DueAll p (fun z q θ x n => a z q θ x n - 1)) (hp : 0 < p)
    {F : K → A} (hf : Arc (fun t => F (t+1))) :
    Strand σ (fun z q θ x n => F (a z q θ x n)) := by
  simpa only [sub_add_cancel] using (ha.sub (const 1)).eval_arc h hp hf

lemma inv_one {p : ℝ} {a : Sheet K} (ha : Strand σ a)
    (h : DueAll p (fun z q θ x n => a z q θ x n - 1)) (hp : 0 < p) :
    Strand σ (fun z q θ x n => (a z q θ x n)⁻¹) :=
  ha.eval_one h hp (F := Inv.inv) ((Arc.id.add (Arc.const 1)).inv
    (p := 0) (fun t ht => (mem_delta.mp ht).price.add .one)
    (by rw [zero_add]; exact ExactPrice.one.low))

lemma sqrt_one [ElemTheory] {p : ℝ} {a : Sheet K} (ha : Strand σ a)
    (h : DueAll p (fun z q θ x n => a z q θ x n - 1)) (hp : 0 < p) :
    Strand σ (fun z q θ x n => K.sqrt (a z q θ x n)) :=
  ha.eval_one h hp (F := K.sqrt) ((Arc.id.add (Arc.const 1)).sqrt
    (p := 0) (by rw [zero_add]; exact ExactPrice.one.low)
    (fun t ht => by rw [zero_add, add_sub_cancel_right]; exact (mem_delta.mp ht).price))

/-! ### Arc dependence -/

lemma line_pose (hf : Strand σ f) {z} (hz : FullLine z)
    {q} (hq : Price 0 q) (θ) {x} (hx : x ∈ path) (n)
    {q' : K → K} {n' : K → KS2} (hqa : Arc q') (hna : Arc n')
    (d : Set.MapsTo q' delta (kBall 0 q))
    (e : Set.MapsTo n' delta (kBall (s 402) n)) :
    Arc (fun t => f (z t) (q' t) θ x (n' t)) := by
  refine arc_diag (fun t u => f (z t) (q' u) θ x (n' u)) ?_ ?_
  · intro t ht
    exact (hf.vista (hz.vol t ht)).hol q hq θ x hx n
      (hqa.pair ((Arc.const _).pair ((Arc.const _).pair hna)))
      (fun _ hu => ⟨d hu, mem_kBall, self_relBall, e hu⟩)
  · intro u hu
    have h : High 0 (q' u - q) := d hu
    exact hf.line z hz _ (by zprice [h, hq]) θ x hx _

/-! ### Differentiation -/

lemma q_ball {q q' : K} (hq : Price 0 q) (hq' : q' ∈ kBall 0 q) :
    Price 0 q' := by change High _ _ at hq'; zprice [hq, hq']

lemma dq (hf : Strand σ f) : Strand σ (fun z => (f z).dq) where
  bound := let ⟨_, h⟩ := hf.bound; ⟨_, fun _ hz => (hf.vista hz).due_dq (h _ hz)⟩
  glyph z hz p hp := (hf.glyph z hz p hp).dq (ok hz hp)
  twist φ z z' hz hz' tw q hq θ x hx n := difZ_congr
    ((mem_nhdsZ.mpr (NearZ.disc 0 q)).mono fun _ h =>
      hf.twist φ z z' hz hz' tw _ (q_ball hq h) θ x hx n) 1
  line z hz q hq θ x hx n := by
    have mem (u : K) (hu : u ∈ delta) : q + u • (1 : K) ∈ kBall 0 q := by
      change High _ _
      simpa only [add_sub_cancel_left, smul_eq_mul, mul_one] using mem_delta.mp hu
    exact arc_difZ (x := fun _ => q) (v := fun _ => 1)
      (f := fun t u => f (z t) u θ x n)
      (fun t ht => (hf.vista (hz.vol t ht)).pulse q hq θ x hx n (.line ..) (fun _ => mem _))
      (fun u hu => hf.line z hz _ (q_ball hq (mem u hu)) θ x hx n)

lemma rot [KmanTheory] (hf : Strand σ f) (i) : Strand σ (fun z => (f z).rot i) where
  bound := let ⟨_, h⟩ := hf.bound; ⟨_, fun _ hz => (hf.vista hz).due_rot (h _ hz) i⟩
  glyph z hz p hp := (hf.glyph z hz p hp).kRderiv (ok hz hp) i
  twist φ z z' hz hz' tw q hq θ x hx n := congrArg (fun a => kRderiv i a n)
    (funext (hf.twist φ z z' hz hz' tw q hq θ x hx))
  line z hz q hq θ x hx n := arc_of_hasDifZ
    (x := fun _ => n.val) (v := fun _ => kRframe i n)
    (f := fun t b => f (z t) q θ x (KSph.toSph b))
    (fun t ht => Hol.has_kRderiv ((hf.vista (hz.vol t ht)).angular q hq θ x hx n) i)
    (Filter.Eventually.of_forall fun _ => hf.line z hz q hq θ x hx _)

lemma radial_at (hf : Strand σ f) {z} (hz : Vol z)
    {q} (hq : Price 0 q) (θ) {x} (hx : x ∈ path) (n) :
    HolAt (fun y => f z q θ y n) x := by
  have h := (hf.vista hz).radial q hq θ x hx n
  obtain ⟨_, k⟩ := exists_exact (path_afloat hx).low.ne_zero
  rw [relBall_eq_kBall _ k] at h
  exact ⟨_, h⟩

lemma dx (hf : Strand σ f) : Strand σ (fun z => (f z).dx) where
  bound := by
    obtain ⟨p, h⟩ := hf.bound
    refine ⟨p - s 402 - s 800, fun z hz q hq θ x hx n => ?_⟩
    have k : Price (p - s 402) (x • (f z).dx q θ x n) :=
      (hf.vista hz).due_euler (h _ hz) q hq θ x hx n
    have v := (path_afloat hx).low
    rw [← inv_smul_smul₀ v.ne_zero ((f z).dx q θ x n)]
    zprice [v, k]
  glyph z hz p hp := (hf.glyph z hz p hp).radialDeriv (ok hz hp)
  twist φ z z' hz hz' tw q hq θ x hx n := difZ_congr
    ((mem_nhdsZ.mpr (NearZ.disc (w + s 800) x)).mono fun _ h =>
      hf.twist φ z z' hz hz' tw q hq θ _ (lane_stay w₀ hx h) n) 1
  line z hz q hq θ x hx n := by
    refine arc_of_hasDifZ (x := fun _ => x) (v := fun _ => 1)
      (f := fun t y => f (z t) q θ y n)
      (fun t ht => (hf.radial_at (hz.vol t ht) hq θ hx n).hasDifZ 1) ?_
    filter_upwards [mem_nhdsZ.mpr (NearZ.disc (w + s 800) (0 : K))] with t ht
    refine hf.line z hz q hq θ _ (lane_stay w₀ hx ?_) n
    simpa only [kBall_eq_disc, mem_disc, add_sub_cancel_left, smul_eq_mul, mul_one, sub_zero] using ht

/-! ### Integration -/

lemma box_path {x} (hx : x ∈ path) : (boxZ wallAngle x).set ⊆ path :=
  boxZ_set_k .. ▸ (lane_ord w₀).uIcc_subset (lane_wall w₀) hx

-- Supply real coordinates locally in applying the integration API.

private abbrev chart (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] :
    Reps A (Cart.Index A → ℝ) where
  Reads a x := Reads (Cart.coord a) x
  exists_reads a := exists_reads (Cart.coord a)
  unique h k := Cart.coord.injective (Reads.uniq h k)
  congr h := Reps.congr h

private abbrev chartOK (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] :
    letI := chart A
    RepsCart A (Cart.Index A → ℝ) := letI := chart A; ⟨LinearEquiv.refl .., Iff.rfl⟩

variable [ElemTheory] [GenericTheory] [IntegrationTheory]

lemma prim (hf : Strand σ f) : Strand σ (fun z => (f z).prim) := by
  let := chart A
  let := chartOK A
  refine ⟨?_, fun z hz p hp => (hf.glyph z hz p hp).prim (ok hz hp), ?_, ?_⟩
  · obtain ⟨_, h⟩ := hf.bound
    exact ⟨_, fun _ hz => (hf.top hz).due_prim okCap (h _ hz)⟩
  · intro z hz q hq θ x hx n
    exact arc_integralZ_finite (μ := boxZ wallAngle x) (f := fun t y => f (z t) q θ y n)
      (fun y hy => hf.line z hz q hq θ y (box_path hx hy) n)
      (fun t ht => ((hf.top (hz.vol t ht)).lifts_radial q hq θ n).mono (box_path hx))
  · intro φ z z' hz hz' tw q hq θ x hx n
    exact integralZ_congr (μ := boxZ wallAngle x)
      (f := fun y => f z' q θ y n) (g := fun y => f z q (θ+φ) y n)
      (fun y hy => hf.twist φ z z' hz hz' tw q hq θ y (box_path hx hy) n)

lemma primSin (hf : Strand σ f) : Strand σ (fun z => (f z).primSin) :=
  (sin_inv.smul hf).prim

lemma primSin_due (hf : Strand σ f) {p} (h : DueAll p f) :
    DueAll p (fun z => (f z).primSin) :=
  letI := chart A
  letI := chartOK A
  fun _ hz => (hf.top hz).due_primSin okCap (h _ hz)

lemma primSin_deriv (hf : Strand σ f) {z} (hz : Vol z)
    {q} (hq : Price 0 q) (θ) {x} (hx : x ∈ path) (n) :
    HasDifZ (fun y => (f z).primSin q θ y n) x 1 ((K.sin x)⁻¹ • f z q θ x n) :=
  letI := chart A
  letI := chartOK A
  (hf.top hz).hasDifZ_primSin okCap q hq θ x hx n

end Strand

namespace RayChart
open scoped KArith Ultra.Auction

/-! ### Cell geometry -/

attribute [local price_def] pitch

variable {σ space : Bool} {z : Dial} {θ : Phase} {x : KV 4} {χ : K}

def packTime (σ space : Bool) (z : Dial) (q : K) (θ : Phase) (χ : K) (n : KS2) :=
  bif space then faceAt σ z θ χ n + pitch * q else q

lemma pack_zero (σ space z q θ χ n) :
    pack σ space z q θ χ n 0 = packTime σ space z q θ χ n := ktx_zero ..

lemma pitch_nonzero : pitch ≠ 0 := (mon_pos _).ne'

lemma chi_pack (σ space z q θ χ n) (h : χ ∈ path) :
    chi (pack σ space z q θ χ n) = χ :=
  angleAt_pt (packTime σ space z q θ χ n) n (path_afloat h).sector (path_afloat h).pos

lemma rayUnit_pack (σ space z q θ χ n) (h : χ ∈ path) :
    rayUnit (pack σ space z q θ χ n) = n :=
  dirAt_pt (packTime σ space z q θ χ n) n (path_afloat h).sector (path_afloat h).pos

lemma off_pack (σ space z q θ χ n) (h : χ ∈ path) :
    off σ space z θ (pack σ space z q θ χ n) = q := by
  rw [off, chi_pack _ _ _ _ _ _ _ h, rayUnit_pack _ _ _ _ _ _ _ h, pack_zero]
  cases space
  · rfl
  · change (faceAt σ z θ χ n + pitch * q - faceAt σ z θ χ n) / pitch = q
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ pitch_nonzero]

lemma pack_off (σ space z θ x) :
    pack σ space z (off σ space z θ x) θ (chi x) (rayUnit x) = x := by
  suffices h : packTime σ space z (off σ space z θ x) θ (chi x) (rayUnit x) = x 0 from
    (congrArg (fun t => pt t (chi x) (rayUnit x)) h).trans (pt_at x)
  cases space
  · rfl
  · simp only [packTime, faceAt, off, Bool.cond_true, mul_div_cancel₀ _ pitch_nonzero, add_sub_cancel]

lemma pack_rect (σ space z q θ χ n) (hq : Price 0 q) (h : χ ∈ path) :
    (θ, pack σ space z q θ χ n) ∈ rect σ space z :=
  ⟨by rwa [chi_pack _ _ _ _ _ _ _ h], by rwa [off_pack _ _ _ _ _ _ _ h]⟩

lemma track_mem (h : χ ∈ path) : χ ∈ track (c 160) :=
  kThick_anti (by price []) (voyage_track w₀ (lane_voyage w₀ h))

lemma face_err (σ) (hz : Vol z) (θ) (h : χ ∈ path) (n) :
    Price (s 570) (faceAt σ z θ χ n - (way σ).val * χ) :=
  (ready hz (.top _)).price _ _ _ _ (track_mem h)

lemma way_price (σ) : ExactPrice 0 (way σ).val := by
  cases σ
  · exact ExactPrice.one.neg
  · exact ExactPrice.one

lemma face_price (σ) (hz : Vol z) (θ) (h : χ ∈ path) (n) :
    Price 0 (faceAt σ z θ χ n) := by
  zprice [face_err σ hz θ h n, way_price σ, (path_afloat h).price]

lemma low_rho (hx : chi x ∈ path) : Low (s 800) (rhoAt x) := by
  rw [← rho_angleAt]
  change Low (s 800) (rho (chi x))
  zprice [(path_afloat hx).low, val_rho (path_afloat hx).sector]

lemma space_ne (hx : chi x ∈ path) : ksp x ≠ 0 :=
  sea_space_ne w₀ ((angleAt_mem_voyage w₀ (by price [])).mp (lane_voyage w₀ hx))

lemma chi_stay (hx : chi x ∈ path) :
    Set.MapsTo chi (kBall (s 810) x) (relBall (s 402) (chi x)) := by
  intro y hy
  change High _ _ at hy
  have v : valZ (y-x) ≤ valZ (chi y - chi x) := val_angleAt_sub y x
  rw [mem_relBall]
  zprice [v, hy, (path_afloat hx).low]

lemma path_stay (hx : chi x ∈ path) : Set.MapsTo chi (kBall (s 810) x) path :=
  (chi_stay hx).mono_right
    ((Strand.dir (σ := true)).vista DressBasic.vol |>.stay _ hx)

lemma rayUnit_stay (hx : chi x ∈ path) :
    Set.MapsTo rayUnit (kBall (s 810) x) (kBall (s 402) (rayUnit x)) := by
  intro y hy
  change High _ _ at hy
  change High _ ((dirAt y).val - (dirAt x).val)
  zprice [hy, val_dirAt_sub y x, low_rho hx]

private lemma price_ball (hx : chi x ∈ path) :
    ∃ p, kBall (s 810) x ⊆ {y | ExactPrice p (rhoAt y)} := by
  obtain ⟨p, hp⟩ := exists_exact (low_rho hx).ne_zero
  refine ⟨p, fun y hy => ?_⟩
  change High _ _ at hy
  change ExactPrice p (rhoAt y)
  zprice [hy, val_rhoAt_sub y x, low_rho hx, hp]

lemma chi_hol [KmanTheory] [ElemTheory] (hx : chi x ∈ path) : Hol chi (kBall (s 810) x) :=
  let ⟨_, h⟩ := price_ball hx; (hol_angleAt _).mono h

lemma rayUnit_hol [KmanTheory] (hx : chi x ∈ path) : Hol rayUnit (kBall (s 810) x) :=
  let ⟨_, h⟩ := price_ball hx; (hol_dirAt _).mono h

variable {a b : Phase × KV 4}

lemma ball_phase {r} (hr : (s 810 : ℝ) ≤ r) (hb : b ∈ kBall r a) : b.1 ∈ kBall 0 a.1 := by
  rw [kBall_prod] at hb; exact kBall_anti (by price [hr]) hb.1

lemma ball_point {r} (hr : (s 810 : ℝ) ≤ r) (hb : b ∈ kBall r a) : b.2 ∈ kBall (s 810) a.2 := by
  rw [kBall_prod] at hb; exact kBall_anti hr hb.2

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f : Sheet A}

section
variable [KmanTheory] [ElemTheory]

lemma hol_eval (hf : Strand σ f) (hz : Vol z) (ha : chi a.2 ∈ path)
    {r} (hr : (s 810 : ℝ) ≤ r) {q} (hq : Price 0 q) {g}
    (hg : Hol g (kBall r a)) (d : Set.MapsTo g (kBall r a) (kBall 0 q)) :
    Hol (fun y => f z (g y) y.1 (chi y.2) (rayUnit y.2)) (kBall r a) := by
  exact ((hf.vista hz).hol q hq a.1 _ ha (rayUnit a.2)).comp
    (hg.pair (Hol.id.fst.pair (((chi_hol ha).pair (rayUnit_hol ha)).comp Hol.id.snd
      (fun _ hb => ball_point hr hb))))
    (fun _ hb => ⟨d hb, ball_phase hr hb,
      chi_stay ha (ball_point hr hb), rayUnit_stay ha (ball_point hr hb)⟩)

def graph (σ : Bool) (z : Dial) (θ : Phase) (x : KV 4) :=
  faceAt σ z θ (chi x) (rayUnit x)

lemma graph_hol (σ) (hz : Vol z) (ha : chi a.2 ∈ path) :
    Hol (Function.uncurry (graph σ z)) (kBall (s 810) a) :=
  hol_eval (Strand.face_field (σ := σ)) hz ha le_rfl (.zero (A := K)) (.const 0)
    (fun _ _ => mem_kBall)

lemma off_hol (σ space) (hz : Vol z) (ha : chi a.2 ∈ path) :
    Hol (Function.uncurry (off σ space z)) (kBall (s 810) a) := by
  have t : Hol (fun y => y.2 0) (kBall (s 810) a) := Hol.id.snd.apply _
  cases space
  · exact t
  · change Hol (fun y : Phase × KV 4 => (y.2 0 - graph σ z y.1 y.2) / pitch) _
    simp only [div_eq_mul_inv]
    exact (t.sub (graph_hol σ hz ha)).mul (.const pitch⁻¹)

lemma graph_diff (σ) (hz : Vol z) (ha : chi a.2 ∈ path) (hb : b ∈ kBall (s 840) a) :
    Price (s 820) (graph σ z b.1 b.2 - graph σ z a.1 a.2) := by
  -- Disc estimate, also in the phase variables.
  let c := mon (s 820)
  have hc : ExactPrice (s 820) c := by unfold c; zprice []
  let v := c⁻¹ • (b - a)
  let l (t : K) := a + t • v
  have l₁ : l c = b := by unfold l v; rw [smul_inv_smul₀ hc.ne_zero, add_sub_cancel]
  have l₀ : l 0 = a := by unfold l; rw [zero_smul, add_zero]
  have lm : Set.MapsTo l delta (kBall (s 810) a) := by
    intro t ht
    rw [kBall_eq_disc, mem_disc] at hb
    unfold l v; rw [kBall_eq_disc, mem_disc, add_sub_cancel_left]
    zprice [hc, hb, mem_delta.mp ht]
  have la : Arc l :=
    (Phase.arc_iff.mpr (fun i => Arc.line (a.1 i) (v.1 i)) :
     Arc (fun t => a.1 + t • v.1)).pair (.line a.2 v.2)
  have lb := graph_hol σ hz ha la lm
  have p (t) (ht : t ∈ delta) : Price 0 (Function.uncurry (graph σ z) (l t)) :=
    face_price _ hz _ (path_stay ha (ball_point le_rfl (lm ht))) _
  have d := lb.price_sub p (hc.price.high (by price [])) zero_mem_delta
    (sub_zero c ▸ hc.price)
  rw [l₁, l₀, zero_add] at d; exact d

lemma off_stay (σ space) (hz : Vol z) (ha : chi a.2 ∈ path)
    (hb : b ∈ kBall (s 840) a) :
    off σ space z b.1 b.2 ∈ kBall 0 (off σ space z a.1 a.2) := by
  change High _ _
  have h : Price (s 840) (b.2 0 - a.2 0) := by
    rw [kBall_prod] at hb; exact (show High _ _ from hb.2).price 0
  cases space
  · exact h.high (by price [])
  · change High _ ((b.2 0 - graph σ z b.1 b.2) / pitch - (a.2 0 - graph σ z a.1 a.2) / pitch)
    rw [← sub_div, sub_sub_sub_comm]
    zprice [h, graph_diff σ hz ha hb]

lemma rect_width (hz : Vol z) (ha : a ∈ rect σ space z) :
    kBall (s 840) a ⊆ rect σ space z :=
  fun _ hb => ⟨path_stay ha.1 (ball_point (by price []) hb),
    Strand.q_ball ha.2 (off_stay _ _ hz ha.1 hb)⟩

lemma strung_hol {g : Cell A} (h : Strung σ space g)
    (hz : Vol z) (ha : a ∈ rect σ space z) :
    Hol (Function.uncurry (g z)) (kBall (s 840) a) := by
  refine (hol_eval h hz ha.1 (by price []) ha.2
    ((off_hol _ _ hz ha.1).mono (kBall_anti (by price [])))
    (fun _ hb => off_stay _ _ hz ha.1 hb)).congr (fun b _ => ?_)
  exact congrArg (g z b.1) (pack_off _ _ _ _ _)

end

lemma graph_lifts (σ) (hz : Vol z) :
    LiftsOn (Function.uncurry (graph σ z)) {a | chi a.2 ∈ path} :=
  ((Strand.face_field (σ := σ)).top hz).lifts.comp
    ((LiftsOn.const 0).pair (LiftsOn.id.fst.pair
      ((lifts_angleAt.comp LiftsOn.id.snd (fun _ _ => trivial)).pair
        (lifts_dirAt.comp LiftsOn.id.snd (fun _ ha => space_ne ha)))))
    (fun _ ha => ⟨.zero, ha⟩)

lemma off_lifts (σ space) (hz : Vol z) :
    LiftsOn (Function.uncurry (off σ space z)) {a | chi a.2 ∈ path} := by
  have t : LiftsOn (fun y : Phase × KV 4 => y.2 0) {a | chi a.2 ∈ path} := LiftsOn.id.snd.apply _
  cases space
  · exact t
  · exact (t.sub (graph_lifts σ hz)).div (.const pitch) (fun _ _ => pitch_nonzero)

lemma lifts_coord {g : Cell A} (h : Strung σ space g)
    (hz : Vol z) (i) :
    LiftsOn (fun y => Cart.coord (g z y.1 y.2) i) (rect σ space z) := by
  refine (((Strand.top h hz).lifts_coord i).comp
    (((off_lifts σ space hz).mono (fun _ ha => ha.1)).pair (LiftsOn.id.fst.pair
      ((lifts_angleAt.comp LiftsOn.id.snd (fun _ _ => trivial)).pair
        (lifts_dirAt.comp LiftsOn.id.snd (fun _ ha => space_ne ha.1)))))
    (fun _ ha => ⟨ha.2, ha.1⟩)).congr fun b _ => ?_
  exact congrArg (fun p => Cart.coord (g z b.1 p) i) (pack_off _ _ _ _ _)

/-! ### Dial and phase variation -/

lemma off_close (σ space) (hz : Vol z) (θ) (hx : chi x ∈ path) :
    off σ space z θ x ∈ kBall 0 (off σ space Dress.z₀ θ x) := by
  cases space
  · exact mem_kBall
  · rw [kBall_eq_disc, mem_disc]
    simp only [off, Bool.cond_true, ← sub_div, sub_sub_sub_cancel_left]
    zprice [((Spoke.tablet hz).near (way σ) θ hx (rayUnit x)).sub_symm]

lemma rect_common (σ space) (hz : Vol z) :
    rect σ space z = rect σ space Dress.z₀ :=
  Set.ext fun _ =>
    ⟨fun h => ⟨h.1, Strand.q_ball h.2 (kBall_symm (off_close _ _ hz _ h.1))⟩,
     fun h => ⟨h.1, Strand.q_ball h.2 (off_close _ _ hz _ h.1)⟩⟩

lemma off_arc (σ space) {z} (hz : FullLine z) (θ) (hx : chi x ∈ path) :
    Arc (fun t => off σ space (z t) θ x) := by
  cases space
  · exact .const _
  · simp only [off, Bool.cond_true, div_eq_mul_inv]
    exact ((Arc.const _).sub (Spoke.arc_face hz _ _ hx _)).mul (.const _)

lemma line {g : Cell A} (h : Strung σ space g) {z}
    (hz : FullLine z) (hx : (θ, x) ∈ rect σ space Dress.z₀) :
    Arc (fun t => g (z t) θ x) :=
  (Strand.line_pose h hz hx.2 θ hx.1 (rayUnit x) (off_arc σ space hz θ hx.1) (.const _)
    (fun _ ht => off_close _ _ (hz.vol _ ht) _ hx.1) (fun _ _ => mem_kBall)).congr
    (fun t _ => congrArg (g (z t) θ) (pack_off _ _ _ _ _))

lemma off_twist (σ space) {z' φ} (hz : Vol z) (hz' : Vol z') (tw : Twist φ z z')
    (θ) (hx : chi x ∈ path) :
    off σ space z' θ x = off σ space z (θ+φ) x := by
  rw [off, off, Spoke.twist_face hz hz' tw _ _ hx]

lemma rect_twist {z' φ} (hz : Vol z) (hz' : Vol z') (tw : Twist φ z z') :
    ((θ, x) ∈ rect σ space z' ↔ (θ+φ, x) ∈ rect σ space z) :=
  and_congr_right fun hx => by rw [off_twist _ _ hz hz' tw _ hx]

lemma by_stow (g : Cell A) {θ' z'}
    (e : off σ space z θ x = off σ space z' θ' x)
    (h : let q := off σ space z θ x
         stow σ space z (g z) q θ (chi x) (rayUnit x) =
           stow σ space z' (g z') q θ' (chi x) (rayUnit x)) :
    g z θ x = g z' θ' x := by
  dsimp only [stow] at h
  rwa [pack_off, e, pack_off] at h

lemma twist {g : Cell A} (h : Strung σ space g)
    {z' φ} (hz : Vol z) (hz' : Vol z') (tw : Twist φ z z') (hx : (θ, x) ∈ rect σ space z') :
    g z' θ x = g z (θ+φ) x :=
  by_stow _ (off_twist σ space hz hz' tw θ hx.1)
    (Strand.twist h φ z z' hz hz' tw _ hx.2 θ _ hx.1 _)

lemma off_period (σ space) (hz : Vol z)
    (θ) (hx : chi x ∈ path) (k : Phase) (hk : k.Label) :
    off σ space z (θ+(2*K.pi) • k) x = off σ space z θ x := by
  have e : (Shade.front z).face (way σ) (θ+(2*K.pi) • k) (chi x) (rayUnit x) =
      (Shade.front z).face (way σ) θ (chi x) (rayUnit x) :=
    ((Strand.face_field (σ := σ)).top hz).per 0 .zero _ hx _ θ k hk
  rw [off, off, e]

lemma rect_period (hz : Vol z) (k : Phase) (hk : k.Label) :
    ((θ, x) ∈ rect σ space z ↔ (θ+(2*K.pi) • k, x) ∈ rect σ space z) :=
  and_congr_right fun hx => by rw [off_period _ _ hz _ hx k hk]

lemma period {g : Cell A} (h : Strung σ space g) (hz : Vol z)
    (hx : (θ, x) ∈ rect σ space z) (k : Phase) (hk : k.Label) :
    g z (θ+(2*K.pi) • k) x = g z θ x :=
  (by_stow _ (off_period σ space hz θ hx.1 k hk).symm
    ((Strand.top h hz).per _ hx.2 _ hx.1 _ θ k hk).symm).symm

lemma pack_moat (σ space z q θ χ n) (hx : χ ∈ path) : pack σ space z q θ χ n ∈ moat :=
  .inl (by rwa [chi_pack _ _ _ _ _ _ _ hx])

lemma stamp_glyph (σ) (hz : Vol z) {p} (hp : DialTier p z) :
    Glyph (Shade.plan p) Lens.tri w (way σ) (stow σ true z (stone z)) :=
  let ⟨_, h⟩ := (Spoke.tablet hz).payload hp
  h.glyph _

lemma stamp (σ) : Strung σ true stone where
  bound := ⟨0, fun _ hz _ _ θ _ hx _ => (Spoke.tablet hz).price θ (pack_moat _ _ _ _ _ _ _ hx)⟩
  glyph _ hz _ hp := stamp_glyph _ hz hp
  twist φ z z' hz hz' tw q _ θ χ hx n := by
    unfold stow
    rw [Spoke.twist hz hz' tw θ (pack_moat _ _ _ _ _ _ _ hx)]
    simp only [pack, Spoke.twist_face hz hz' tw _ _ hx]
  line z hz q hq θ χ hx n := by
    refine arc_diag (fun t u => stone (z t) θ (pack σ true (z u) q θ χ n)) ?_
      (fun u _ => Spoke.arc hz θ (pack_moat _ _ _ _ _ _ _ hx))
    intro t ht
    let a u := (Shade.front (z u)).face (way σ) θ χ n
    let r u := q + pitch⁻¹ * (a u - a t)
    have ar : Arc r := (Arc.const _).add
      ((Arc.const _).mul ((Spoke.arc_face hz (way σ) θ hx n).sub (.const _)))
    have ph := (stamp_glyph σ (hz.vol t ht) (.top _)).qhol q hq θ χ hx n
    have d : Set.MapsTo r delta (kBall 0 q) := by
      intro u hu
      have near (v) (hv : v ∈ delta) := (Spoke.tablet (hz.vol v hv)).near (way σ) θ hx n
      have e : Price (2 * (s 800 : ℝ)) (a u - a t) :=
        (near u hu).sub_trans (near t ht).sub_symm
      unfold r
      rw [kBall_eq_disc, mem_disc, add_sub_cancel_left]
      zprice [e]
    refine (ph ar d).congr fun u _ => ?_
    exact congrArg (fun t' => stone (z t) θ (pt t' χ n))
      (show a t + pitch * r u = a u + pitch * q by
        unfold r; rw [mul_add, mul_inv_cancel_left₀ pitch_nonzero]; abel)

/-! ### Radial and angular differentials -/

open AxK

lemma toSph_has [KmanTheory] [ElemTheory] (n : KS2) (v) :
    HasDifZ (fun y => (KSph.toSph y).val) n.val v (tangent n.val v) := by
  have d : HasDifZ krad n.val v (v ⬝ᵥ n.val) := by
    rw [show krad = (fun x : KV 3 => K.sqrt (x ⬝ᵥ x)) from funext krad_def]
    refine ((dot_has .id .id).sqrt (by rw [n.prop]; exact zero_lt_one)).congr_value ?_
    rw [n.prop, K.sqrt_one, dotProduct_comm n.val]
    karith
  have hol : Hol (fun n : KS2 => n.val) (kBall 0 n) := fun _ h _ => h
  obtain ⟨b, hb⟩ : ∃ b, HasDifZ (fun y => (KSph.toSph y).val) n.val v b :=
    ⟨_, hasDifZ_pull_ks2 hol v⟩
  have j := (d.smul hb).difZ
  simp only [KSph.krad_smul_toSph, HasDifZ.id.difZ, KSph.toSph_val_self] at j
  rw [krad_def, n.prop, K.sqrt_one, one_smul] at j
  exact hb.congr_value (by unfold tangent; exact (eq_sub_iff_add_eq').mpr j.symm)

def rt (χ : K) := rho χ / 2

lemma clean (h : χ ∈ path) : Clear χ := path_afloat h

lemma rt_pos (h : χ ∈ path) : 0 < rt χ :=
  half_pos ((rho_pos (clean h).sector).mpr (clean h).pos)

lemma sin_rt (h : χ ∈ path) : K.sin χ = stereo χ * rt χ := by
  rw [sin_eq (clean h).sector, stereo, rt]; ring

lemma sin_ne (h : χ ∈ path) : K.sin χ ≠ 0 :=
  sin_rt h ▸ mul_ne_zero (clean h).stereo_pos.ne' (rt_pos h).ne'

lemma stereo_inv (h : χ ∈ path) : (stereo χ)⁻¹ = (1 + rt χ ^ 2) / 2 := by
  rw [stereo, rt, factor_eq (clean h).sector, inv_div]

lemma rt_has [ElemTheory] (h : χ ∈ path) : HasDifZ rt χ 1 (stereo χ)⁻¹ := by
  rw [stereo_inv h, rt]
  refine ((hasDifZ_rho (clean h).sector 1).div (.const 2) two_ne_zero).congr_value ?_
  ring

lemma srad_pack (σ space z q θ χ n) (h : χ ∈ path) :
    srad (pack σ space z q θ χ n) = rt χ := srad_ktx (rt_pos h) _ n.prop

lemma sdir_pack (σ space z q θ χ n) (h : χ ∈ path) :
    sdir (pack σ space z q θ χ n) = n.val := sdir_ktx (rt_pos h) _ n.prop

lemma dr_pack (σ space z q θ χ n) (h : χ ∈ path) :
    dr (pack σ space z q θ χ n) = ktx 0 n.val := by
  exact congrArg (ktx 0) (sdir_pack _ _ _ _ _ _ _ h)

lemma factor_pack (σ space z q θ χ n) (h : χ ∈ path) :
    KSph.factor (ksp (pack σ space z q θ χ n)) = stereo χ :=
  factor_pt (packTime σ space z q θ χ n) n (clean h).sector

/-- Angular derivative via direction normalization. -/
def turn (g : KS2 → A) (n : KS2) (v : KV 3) : A :=
  difZ (fun t => g (KSph.toSph t)) n.val v

lemma turn_has [KmanTheory] {g : KS2 → A} {p n} (hg : Hol g (kBall p n)) (v) :
    HasDifZ (fun t => g (KSph.toSph t)) n.val v (turn g n v) :=
  hg.pull_ksph_at.hasDifZ v

end RayChart

namespace Strand

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {σ : Bool} {f : Sheet A}

lemma cross {a b : Sheet (KV 3)} (ha : Strand σ a) (hb : Strand σ b) :
    Strand σ (fun z q θ x n => cross3 (a z q θ x n) (b z q θ x n)) := by
  have m (i j) := ((ha.apply i).mul (hb.apply j)).sub ((ha.apply j).mul (hb.apply i))
  refine pi fun i => ?_
  fin_cases i
  · exact m 1 2
  · exact m 2 0
  · exact m 0 1

lemma spin [KmanTheory] (hf : Strand σ f) {a : Sheet (KV 3)} (ha : Strand σ a) :
    Strand σ (fun z q θ x n => turn (f z q θ x) n (a z q θ x n)) :=
  (sum (s := Finset.univ) fun i _ => ((dir.cross ha).apply i).smul (hf.rot i)).congr
    fun z hz q hq θ x hx n => (hasDifZ_pull_ks2 ((hf.vista hz).angular q hq θ x hx n)
      (a z q θ x n)).difZ.symm

lemma dot {ι : Type} [Fintype ι] {a b : Sheet (ι → K)} (ha : Strand σ a) (hb : Strand σ b) :
    Strand σ (fun z q θ x n => a z q θ x n ⬝ᵥ b z q θ x n) :=
  sum fun i _ => (ha.apply i).mul (hb.apply i)

lemma event {m : ℕ} {t : Sheet K} {y : Sheet (KV m)} (ht : Strand σ t) (hy : Strand σ y) :
    Strand σ (fun z q θ x n => ktx (t z q θ x n) (y z q θ x n)) :=
  (ht.pair hy).linear ktxLin

lemma time (σ space) : Strand σ (packTime σ space) := by
  cases space
  · exact pulse
  · exact face_field.add ((const pitch).mul pulse)

lemma div_const {a : Sheet K} (ha : Strand σ a) (c : K) :
    Strand σ (fun z q θ x n => a z q θ x n / c) := by
  simp only [div_eq_mul_inv]; exact ha.mul (const _)

lemma radius : Strand σ (fun _ _ _ x _ => rt x) := rho_val.div_const 2

lemma radius_inv : Strand σ (fun _ _ _ x _ => (rt x)⁻¹) := by
  simp only [rt, inv_div]
  simp only [div_eq_mul_inv]
  exact (const 2).mul rho_inv

lemma factor : Strand σ (fun _ _ _ x _ => stereo x) := (const 1).add cos

lemma factor_inv : Strand σ (fun _ _ _ x _ => (stereo x)⁻¹) :=
  (((const 1).add (radius.mul radius)).div_const 2).congr fun _ _ _ _ _ _ hx _ => by
    rw [stereo_inv hx, sq]

lemma packed (σ space) : Strand σ (pack σ space) := (time _ _).event (radius.smul dir)

end Strand

namespace RayChart

open AxK

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {σ space : Bool} {z : Dial} {q : K} {χ : K}

def packed (σ space : Bool) (f : Cell A) : Sheet A :=
  fun z => stow σ space z (f z)

lemma field_at [KmanTheory] [ElemTheory] {f : Cell A} (hf : Strung σ space f) (hz : Vol z)
    {θ x} (hx : (θ, x) ∈ rect σ space z) : HolAt (f z θ) x := by
  refine ⟨s 840, (strung_hol hf hz hx).comp ((Hol.const θ).pair Hol.id) (fun _ hy => ?_)⟩
  rw [kBall_prod]; exact ⟨mem_kBall, hy⟩

def stretch (space : Bool) : K := bif space then pitch else 1

lemma stretch_nonzero (space) : stretch space ≠ 0 := by
  cases space
  · exact one_ne_zero
  · exact pitch_nonzero

def timeVec (space : Bool) : KV 4 := ktx (stretch space) 0

def radVec (σ space : Bool) : Sheet (KV 4) :=
  fun z q θ χ n => ktx (Rail.dx (packTime σ space z) q θ χ n) ((stereo χ)⁻¹ • n.val)

def angVec (σ space : Bool) : Sheet (KV 3 → KV 4) :=
  fun z q θ χ n v =>
    ktx (turn (packTime σ space z q θ χ) n v) (rt χ • tangent n.val v)

section
variable [KmanTheory] [ElemTheory]
variable {f : Cell A} (hf : Strung σ space f) (hz : Vol z) (hq : Price 0 q) (θ : Phase)
  (hχ : χ ∈ path) (n : KS2)
include hf hz hq hχ

lemma pack_at : HolAt (f z θ) (pack σ space z q θ χ n) :=
  field_at hf hz (pack_rect _ _ _ _ _ _ _ hq hχ)

lemma time_response : difZ (f z θ) (pack σ space z q θ χ n) (timeVec space) =
    (packed σ space f z).dq q θ χ n := by
  have h : HasDifZ (fun t => pack σ space z t θ χ n) q 1 (timeVec space) := by
    refine ktx_has (t := fun t => packTime σ space z t θ χ n)
      ?_ (.const ((rt χ) • n.val))
    cases space
    · exact .id
    · exact ((HasDifZ.const (faceAt σ z θ χ n)).add (HasDifZ.id.const_smul pitch)).congr_value
        (by rw [zero_add, smul_eq_mul, mul_one]; rfl)
  exact (h.comp (pack_at hf hz hq θ hχ n)).difZ.symm

lemma radial_response : difZ (f z θ) (pack σ space z q θ χ n) (radVec σ space z q θ χ n) =
    (packed σ space f z).dx q θ χ n := by
  have h : HasDifZ (fun t => pack σ space z q θ t n) χ 1 (radVec σ space z q θ χ n) :=
    ktx_has (((Strand.time σ space).radial_at hz hq θ hχ n).hasDifZ 1)
      (((rt_has hχ).smul (.const n.val)).congr_value (by rw [smul_zero, add_zero]))
  exact (h.comp (pack_at hf hz hq θ hχ n)).difZ.symm

lemma angle_response (v) :
    difZ (f z θ) (pack σ space z q θ χ n) (angVec σ space z q θ χ n v) =
      turn (packed σ space f z q θ χ) n v := by
  have h : HasDifZ (fun t => pack σ space z q θ χ (KSph.toSph t)) n.val v
      (angVec σ space z q θ χ n v) :=
    ktx_has (turn_has (((Strand.time σ space).vista hz).angular q hq θ χ hχ n) v)
      ((toSph_has n v).const_smul (rt χ))
  have j : HolAt (f z θ) (pack σ space z q θ χ (KSph.toSph n.val)) := by
    rw [KSph.toSph_val_self]; exact pack_at hf hz hq θ hχ n
  have e := (h.comp j).difZ
  rw [KSph.toSph_val_self] at e
  exact e.symm

end

def radialCoeff (χ : K) (n : KS2) (v : KV 4) := stereo χ * (ksp v ⬝ᵥ n.val)

def timeCoeff (σ space : Bool) (v : KV 4) : Sheet K :=
  fun z q θ χ n =>
    (v 0 - (radialCoeff χ n v * Rail.dx (packTime σ space z) q θ χ n +
            (rt χ)⁻¹ * turn (packTime σ space z q θ χ) n (ksp v))) / stretch space

lemma vector_eq (σ space z q θ χ n) (hχ : χ ∈ path) (v : KV 4) :
    v = timeCoeff σ space v z q θ χ n • timeVec space +
        (radialCoeff χ n v • radVec σ space z q θ χ n +
         (rt χ)⁻¹ • angVec σ space z q θ χ n (ksp v)) := by
  rw [timeVec, radVec, angVec, ← ktx_smul, ← ktx_smul, ← ktx_smul, ← ktx_add, ← ktx_add]
  rw [timeCoeff, div_mul_cancel₀ _ (stretch_nonzero space), sub_add_cancel,
    smul_zero, zero_add, inv_smul_smul₀ (rt_pos hχ).ne', radialCoeff, smul_smul,
    mul_right_comm, mul_inv_cancel₀ (clean hχ).stereo_pos.ne', one_mul, tangent, add_sub_cancel,
    ktx_ksp]

lemma dif [KmanTheory] [ElemTheory] {f : Cell A} (hf : Strung σ space f) (v) :
    Strung σ space (fun z θ x => difZ (f z θ) x v) := by
  have h : Strand σ (packed σ space f) := hf
  have r : Strand σ (fun _ _ _ χ n => radialCoeff χ n v) :=
    Strand.factor.mul ((Strand.const (ksp v)).dot Strand.dir)
  have t := Strand.time σ space
  have k : Strand σ (timeCoeff σ space v) :=
    ((Strand.const (v 0)).sub ((r.mul t.dx).add
      (Strand.radius_inv.mul (t.spin (Strand.const (ksp v)))))).div_const _
  refine ((k.smul h.dq).add ((r.smul h.dx).add
    (Strand.radius_inv.smul (h.spin (Strand.const (ksp v)))))).congr
    (fun z hz q hq θ χ hχ n => ?_)
  symm
  change difZ (f z θ) (pack σ space z q θ χ n) v = _
  have l := pack_at hf hz hq θ hχ n
  conv_lhs => rw [vector_eq σ space z q θ χ n hχ v]
  rw [l.difZ_dir_add, l.difZ_dir_add, l.difZ_dir_smul, l.difZ_dir_smul, l.difZ_dir_smul,
    time_response hf hz hq θ hχ n, radial_response hf hz hq θ hχ n,
    angle_response hf hz hq θ hχ n]

/-! ### Euler integration on labels -/

lemma angVec_label (σ z q θ χ n v) :
    angVec σ false z q θ χ n v = rt χ • ktx 0 (tangent n.val v) := by
  rw [angVec, ← ktx_smul, mul_zero]
  exact congrArg (fun t => ktx t _) (difZ_const q n.val v)

lemma radVec_label (σ z q θ χ n) :
    radVec σ false z q θ χ n = ktx 0 ((stereo χ)⁻¹ • n.val) :=
  congrArg (fun t => ktx t _) (difZ_const q χ 1)

lemma euler_pack (σ z q θ χ n) (hχ : χ ∈ path) :
    srad (pack σ false z q θ χ n) • dr (pack σ false z q θ χ n) =
      K.sin χ • radVec σ false z q θ χ n := by
  rw [srad_pack _ _ _ _ _ _ _ hχ, dr_pack _ _ _ _ _ _ _ hχ, radVec_label,
    ← ktx_smul, ← ktx_smul, mul_zero, mul_zero, smul_smul, sin_rt hχ, mul_right_comm,
    mul_inv_cancel₀ (clean hχ).stereo_pos.ne', one_mul]

lemma euler_response [KmanTheory] [ElemTheory] {f : Cell A} (hf : Strung σ false f)
    (hz : Vol z) (hq : Price 0 q) (θ) (hχ : χ ∈ path) (n) :
    let a := pack σ false z q θ χ n
    difZ (f z θ) a (srad a • dr a) = K.sin χ • (packed σ false f z).dx q θ χ n := by
  dsimp only
  rw [euler_pack _ _ _ _ _ _ hχ, (pack_at hf hz hq θ hχ n).difZ_dir_smul,
    radial_response hf hz hq θ hχ n]

lemma prim_pack (f : Cell A) (σ z q θ χ n) (hχ : χ ∈ path) :
    Cell.primitive σ f z θ (pack σ false z q θ χ n) =
      (packed σ false f z).primSin q θ χ n := by
  rw [Cell.primitive, chi_pack _ _ _ _ _ _ _ hχ, rayUnit_pack _ _ _ _ _ _ _ hχ, pack_zero]; rfl

lemma due_pack {f : Cell A} {p} (h : Cell.Due σ space p f) :
    DueAll p (packed σ space f) :=
  fun z hz _ hq θ _ hx _ => h z hz θ _ (pack_rect _ _ _ _ _ _ _ hq hx)

variable [KmanTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

lemma primitive {f : Cell A} (hf : Strung σ false f) :
    Strung σ false (Cell.primitive σ f) :=
  (Strand.primSin hf).congr (fun _ _ _ _ _ _ hx _ => (prim_pack _ _ _ _ _ _ _ hx).symm)

lemma primitive_price {f : Cell A} (hf : Strung σ false f) {p} (h : Cell.Due σ false p f) :
    Cell.Due σ false p (Cell.primitive σ f) := by
  intro z hz θ x hx
  rw [← pack_off σ false z θ x, prim_pack _ _ _ _ _ _ _ hx.1]
  exact Strand.primSin_due hf (due_pack h) z hz _ hx.2 θ _ hx.1 _

lemma path_mem_nhds (h : χ ∈ path) : path ∈ nhdsZ χ :=
  mem_nhdsZ.mpr ((NearZ.disc ..).mono (lane_stay w₀ h))

lemma primitive_euler {f : Cell A} (hf : Strung σ false f)
    {θ a} (hz : Vol z) (ha : (θ, a) ∈ rect σ false z) :
    difZ (Cell.primitive σ f z θ) a (srad a • dr a) = f z θ a := by
  have h (q) (hq : Price 0 q) (χ) (hχ : χ ∈ path) (n) :
      (packed σ false (Cell.primitive σ f) z).dx q θ χ n =
        (K.sin χ)⁻¹ • packed σ false f z q θ χ n :=
    ((Strand.primSin_deriv hf hz hq θ hχ n).congr
      ((path_mem_nhds hχ).mono fun _ hx => (prim_pack _ _ _ _ _ _ _ hx).symm)).difZ
  rw [← pack_off σ false z θ a,
    euler_response (primitive hf) hz ha.2 θ ha.1, h _ ha.2 _ ha.1,
    smul_inv_smul₀ (sin_ne ha.1)]
  rfl

end RayChart

theorem makeStrandTheory [KmanTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    : StrandTheory where
  chi_pack := chi_pack
  rayUnit_pack := rayUnit_pack
  off_pack := off_pack
  pack_off σ space z θ x _ := pack_off σ space z θ x
  rect_width := rect_width
  rect_eq_rect σ space _ _ hz hz' := (rect_common σ space hz).trans (rect_common _ _ hz').symm
  rect_twist := rect_twist
  rect_period := rect_period
  hol h := strung_hol h
  lifts_coord h := lifts_coord h
  line h := RayChart.line h
  twist h := twist h
  period h := period h
  const a := Strand.const a
  of_coord h := Strand.of_coord h
  pair h k := Strand.pair h k
  linear h L := Strand.linear h L
  bilinear h k L := Strand.bilinear h k L
  dif h v := RayChart.dif h v
  limit h := Strand.limit fun p =>
    let ⟨_, hg, hd⟩ := h p; ⟨_, hg, due_pack hd⟩
  primitive h := primitive h
  primitive_price h := primitive_price h
  primitive_euler h := primitive_euler h
  event := Strand.packed _ _
  off_field := Strand.pulse.congr fun _ _ _ _ _ _ hx _ => (off_pack _ _ _ _ _ _ _ hx).symm
  dir := Strand.dir.congr fun _ _ _ _ _ _ hx _ =>
    congrArg (·.val) (rayUnit_pack _ _ _ _ _ _ _ hx).symm
  angle := Strand.angle.congr fun _ _ _ _ _ _ hx _ => (chi_pack _ _ _ _ _ _ _ hx).symm
  stamp := RayChart.stamp _
  simple _ _ h e := (Strand.simple h).congr
    fun z hz q hq θ x hx n => (e z hz q hq θ x hx n).symm

/-! ### Inverse metric -/

namespace Strand

variable {σ : Bool}

lemma inv_of_partner {a b : Sheet K} (ha : Strand σ a) (hb : Strand σ b)
    {p} (h : DueAll p (fun z q θ x n => a z q θ x n * b z q θ x n - 1)) (hp : 0 < p) :
    Strand σ (fun z q θ x n => (a z q θ x n)⁻¹) :=
  (hb.mul ((ha.mul hb).inv_one h hp)).congr fun z hz q hq θ x hx n => by
    have i : Price p (a z q θ x n * b z q θ x n - 1) := h z hz q hq θ x hx n
    have e : ExactPrice 0 (a z q θ x n * b z q θ x n) := by zprice [i, hp]
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul e.ne_zero), one_mul]

lemma pow {a : Sheet K} (ha : Strand σ a) (k : ℕ) :
    Strand σ (fun z q θ x n => a z q θ x n ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ _ ih => simp only [pow_succ]; exact ih.mul ha

lemma prod {ι : Type} {s : Finset ι} {f : ι → Sheet K}
    (h : ∀ i ∈ s, Strand σ (f i)) :
    Strand σ (fun z q θ x n => ∏ i ∈ s, f i z q θ x n) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : Sheet (Matrix ι ι K)}

lemma det (hg : Strand σ g) : Strand σ (fun z q θ x n => (g z q θ x n).det) := by
  simp only [Matrix.det_apply']
  exact sum fun _ _ => (const _).mul (prod fun _ _ => hg.entry _ _)

lemma adjugate (hg : Strand σ g) : Strand σ (fun z q θ x n => (g z q θ x n).adjugate) := by
  refine mat fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine det (mat fun i' j' => ?_)
  simp only [Matrix.updateRow_apply]
  split
  · exact const _
  · exact hg.entry i' j'

lemma inv (hg : Strand σ g) (hd : Strand σ (fun z q θ x n => (g z q θ x n).det⁻¹)) :
    Strand σ (fun z q θ x n => (g z q θ x n)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact hd.smul hg.adjugate

end Strand

namespace RayChart

lemma armed {z} (hz : Vol z) {p} (hp : DialTier p z) :
    ∃ g₀, Armed (stage p z) g₀ (Dress.g z) Beacon.pilot :=
  let ⟨_, h⟩ := (Spoke.tablet hz).payload hp
  ⟨_, h, Spoke.close⟩

lemma stamp_inv (σ) : Strung σ true (fun z θ x => (stone z θ x)⁻¹) := by
  have h : Strand σ (packed σ true stone) := stamp σ
  refine h.inv (h.det.inv_of_partner (Strand.factor_inv.pow 6).neg (p := s 260)
    (fun z hz q hq θ x hx n => ?_) (by price []))
  obtain ⟨_, k⟩ := armed hz (.top _)
  have u := (clean hx).stereo_exact
  have d : Pair (s 260) (packed σ true stone z q θ x n).det (-(stereo x ^ 6)) :=
    (clean hx).shield_det n.prop ▸ (k.shield_pair θ (packTime σ true z q θ x n) n hx).det
  have e := (d.mul (.same (show Price 0 (-(stereo x)⁻¹^6) by zprice [u]))).diff
  rwa [neg_mul_neg, ← mul_pow, mul_inv_cancel₀ u.ne_zero, one_pow] at e

end RayChart

theorem makeStrandMore : StrandMore where
  inv_near_one h d hp := Strand.inv_one h (due_pack d) hp
  stamp_inv := RayChart.stamp_inv _
  radius := Strand.radius.congr fun _ _ _ _ _ _ hx _ => (srad_pack _ _ _ _ _ _ _ hx).symm
  radius_inv := Strand.radius_inv.congr fun _ _ _ _ _ _ hx _ =>
    congrArg Inv.inv (srad_pack _ _ _ _ _ _ _ hx).symm
  factor := Strand.factor.congr fun _ _ _ _ _ _ hx _ => (factor_pack _ _ _ _ _ _ _ hx).symm
  factor_inv := Strand.factor_inv.congr fun _ _ _ _ _ _ hx _ =>
    congrArg Inv.inv (factor_pack _ _ _ _ _ _ _ hx).symm
  z_field := (Strand.factor.sub (Strand.const 1)).congr fun _ _ _ _ _ _ hx _ =>
    congrArg (· - 1) (factor_pack _ _ _ _ _ _ _ hx).symm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.G.Launch.makeStrandTheory SmoothBranching.ADS.Ext.G.Launch.makeStrandMore

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
