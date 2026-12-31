module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Nook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Grading curvature calculations

For checking bounds and regularity on the Einstein equation and our
optical observable. We need an exact homogeneous derivative count:
sometimes derivatives give decay and sometimes they cost.
(All operations in question are indeed homogeneous, assigning two
derivatives to the curvature parameter.)

The grading is applied in different situations:

* On discs, for analytic bounds and derivatives,
* on the matching neck, and
* with growth and asymptotics to infinity as in `Ear`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

variable [Zoom]

/-- Grade scalar field families by number of derivatives. Constants of price zero
are in degree zero; sums in a common grade preserve the grade; products add grades;
partial derivatives add one (when starting at positive grade). -/
structure Grading (α : Type) where
  ok : ℕ → (α → KV 4 → K) → Prop
  const {c} : Price 0 c → ok 0 (fun _ _ => c)
  zero {n} : ok n (fun _ _ => 0)
  add {n f g} : ok n f → ok n g → ok n (fun a x => f a x + g a x)
  neg {n f} : ok n f → ok n (fun a x => -f a x)
  mul {m n f g} : ok m f → ok n g → ok (m+n) (fun a x => f a x * g a x)
  diff {n f} : 0 < n → ok n f → ∀ i, ok (n+1) (fun a => Cal.D i (f a))

namespace Grading

variable {α : Type} (G : Grading α)

variable {m n : ℕ}

theorem sub {f g} (hf : G.ok n f) (hg : G.ok n g) :
    G.ok n (fun a x => f a x - g a x) := by
  simp only [sub_eq_add_neg]
  exact G.add hf (G.neg hg)

theorem sum {ι : Type} [Fintype ι] {f : α → KV 4 → ι → K}
    (hf : ∀ i : ι, G.ok n (fun a x => f a x i)) :
    G.ok n (fun a x => ∑ i, f a x i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (G.zero (n := n))
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact G.add (hf i) ih

theorem half : G.ok 0 (fun _ _ => EE.half) :=
  G.const (by rw [EE.half, map_inv₀, map_ofNat]; zprice [])

private theorem connection {u : α → KV 4 → KMat 4 4} {d : α → KV 4 → Fin 4 → KMat 4 4}
    (hu : ∀ i j, G.ok m (fun a x => u a x i j))
    (hd : ∀ i j k, G.ok n (fun a x => d a x i j k))
    (i j k : Fin 4) :
    G.ok (m+n) (fun a x => EE.christ (u a x) (d a x) i j k) := by
  rw [← zero_add (m+n)]
  exact G.mul G.half (G.sum fun l =>
    G.mul (hu i l) (G.sub (G.add (hd j k l) (hd k j l)) (hd l j k)))

/-- Basic fields meeting grade assumptions. -/
structure Ready (Λ : α → K) (g : α → Inn) : Prop where
  parameter : G.ok 2 (fun a _ => Λ a)
  mat : ∀ i j, G.ok 0 (fun a x => g a x i j)
  inv : ∀ i j, G.ok 0 (fun a x => (g a x)⁻¹ i j)
  dm : ∀ i j k, G.ok 1 (fun a x => EE.Spot.dm (g a) x i j k)

namespace Ready

variable {G} {Λ : α → K} {g : α → Inn}
variable (h : G.Ready Λ g)
include h

theorem christ (i j k : Fin 4) :
    G.ok 1 (fun a x => EE.Spot.christ (g a) x i j k) :=
  G.connection h.inv h.dm i j k

theorem dChrist (l i j k : Fin 4) :
    G.ok 2 (fun a x => EE.Spot.dChrist (g a) x l i j k) := by
  have hu (b c) : G.ok 1 (fun a x =>
      EE.linInv (g a x)⁻¹ (EE.Spot.dm (g a) x l) b c) :=
    G.neg (G.sum fun s => G.mul (G.sum fun t => G.mul (h.inv b t) (h.dm l t s)) (h.inv s c))
  have hd (a b c) : G.ok 2 (fun z x => EE.Spot.ddm (g z) x l a b c) :=
    G.diff (by decide) (h.dm a b c) l
  exact G.add (G.connection h.inv hd i j k) (G.connection hu h.dm i j k)

theorem riemannUp (i j k l : Fin 4) :
    G.ok 2 (fun a x => EE.Spot.riemannUp (g a) x i j k l) :=
  G.add (G.sub (h.dChrist k i l j) (h.dChrist l i k j)) (G.sum fun b =>
    G.sub (G.mul (h.christ i k b) (h.christ b l j))
      (G.mul (h.christ i l b) (h.christ b k j)))

theorem einstein (i j : Fin 4) :
    G.ok 2 (fun a x => EE.Spot.einstein (-3 * Λ a) (g a) x i j) := by
  have hR (i j) : G.ok 2 (fun a x => EE.Spot.ricci (g a) x i j) :=
    G.sum fun l => h.riemannUp l i l j
  have hS : G.ok 2 (fun a x => EE.Spot.scalar (g a) x) :=
    G.sum fun i => G.sum fun j => G.mul (h.inv i j) (hR i j)
  exact G.add (hR i j) (G.mul (G.sub (G.mul (G.const (by zprice [])) h.parameter)
    (G.mul G.half hS)) (h.mat i j))

theorem curv (i j k l : Fin 4) :
    G.ok 2 (fun a x => Optic.curv (Λ a) (g a) x i j k l) :=
  G.add (G.sum fun b => G.mul (h.mat i b) (h.riemannUp b j k l))
    (G.mul h.parameter
      (G.sub (G.mul (h.mat i k) (h.mat j l)) (G.mul (h.mat i l) (h.mat j k))))

private theorem nabla {W : α → KV 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → K}
    (hn : 0 < n) (hW : ∀ i j k l, G.ok n (fun a x => W a x i j k l)) (b i j k l : Fin 4) :
    G.ok (n+1) (fun a x => EE.Spot.nablaFour (g a) (W a) x b i j k l) := by
  unfold EE.Spot.nablaFour EE.nablaFour
  refine G.sub (G.diff hn (hW i j k l) b) ?_
  rw [add_comm]
  exact G.sum fun s => G.add (G.add (G.add
    (G.mul (h.christ s b i) (hW s j k l)) (G.mul (h.christ s b j) (hW i s k l)))
    (G.mul (h.christ s b k) (hW i j s l))) (G.mul (h.christ s b l) (hW i j k s))

theorem hess (b c i j k l : Fin 4) :
    G.ok 4 (fun a x => Optic.hess (Λ a) (g a) x b c i j k l) := by
  have hU := h.nabla (by decide) h.curv
  exact G.sub (h.nabla (by decide) (hU c) b i j k l)
    (G.sum fun s => G.mul (h.christ s b c) (hU s i j k l))

end Ready

end Grading

/-! ### Slots of the optical observable -/

inductive Slot
  | four (i j k l : Fin 4)
  | six (a b i j k l : Fin 4)

namespace Slot

def order : Slot → ℕ
  | .four .. => 2
  | .six .. => 4

omit [Zoom] in
theorem orders (s : Slot) : s.order = 2 ∨ s.order = 4 := by cases s <;> simp [order]

def read (s : Slot) (Λ : K) (g : Inn) (x : KV 4) : K :=
  match s with
  | .four i j k l => Optic.curv Λ g x i j k l
  | .six a b i j k l => Optic.hess Λ g x a b i j k l

def pull (s : Slot) (J : KMat 4 4) (F : Slot → K) : K :=
  match s with
  | .four i j k l => EE.pullFour J (fun i j k l => F (.four i j k l)) i j k l
  | .six a b i j k l => EE.pullSix J (fun a b i j k l => F (.six a b i j k l)) a b i j k l

@[simp] theorem pull_one (s : Slot) (F : Slot → K) : s.pull 1 F = F s := by
  cases s <;> simp [pull, EE.pullSix, EE.pullFive, EE.pullFour, Matrix.one_apply]

/-- Induction principle: expressions linear in the slots (of one given order),
polynomial in a matrix. -/
inductive Word (k : ℕ) : (KMat 4 4 → (Slot → K) → K) → Prop
  | slot (s : Slot) : s.order = k → Word k (fun _ F => F s)
  | sum {v : KMat 4 4 → (Slot → K) → Fin 4 → K} :
      (∀ i, Word k (fun J F => v J F i)) → Word k (fun J F => ∑ i, v J F i)
  | mul (i j : Fin 4) {v} : Word k v → Word k (fun J F => J i j * v J F)

theorem word (s : Slot) : Word s.order s.pull := by
  change Word _ (fun J F => s.pull J F)
  cases s <;> simp only [pull, EE.pullSix, EE.pullFive, EE.pullFour, mul_assoc]
  all_goals
    repeat' first | exact .slot _ rfl | refine .sum fun _ => ?_ | refine .mul _ _ ?_

end Slot

theorem Grading.Ready.read {α} {G : Grading α} {Λ : α → K} {g : α → Inn}
    (h : G.Ready Λ g) (s : Slot) :
    G.ok s.order (fun a => s.read (Λ a) (g a)) := by
  cases s
  · exact h.curv ..
  · exact h.hess ..

/-! ### Analytic grading
For holomorphic families on a disc we grade by the Cauchy cost. -/

structure Poly {α E : Type} [Arcs α] [Prices E] [Arcs E]
    (S : Set α) (w : ℝ) (z : KV 4) (p : ℝ) (f : α → KV 4 → E) : Prop where
  hol : Hol (fun y => f y.1 y.2) (S ×ˢ disc w z)
  price : ∀ a ∈ S, ∀ x ∈ disc w z, Price p (f a x)

namespace Poly

variable {α : Type} [Arcs α] {S : Set α} {w p : ℝ} {z : KV 4}

section
variable {E : Type} [Arcs E] [Prices E] {f : α → KV 4 → E}

theorem left (h : Poly S w z p f) {x} (hx : x ∈ disc w z) : Hol (fun a => f a x) S :=
  fun _ ha hm => h.hol (ha.pair (.const x)) (fun _ ht => ⟨hm ht, hx⟩)

theorem right (h : Poly S w z p f) {a} (ha : a ∈ S) : Hol (f a) (disc w z) :=
  fun _ hx hm => h.hol ((Arc.const a).pair hx) (fun _ ht => ⟨ha, hm ht⟩)

end

variable [AddCommGroup α] [Module K α] [Prices α] [Cart α] [ArcTheory]

theorem diff {f : α → KV 4 → K} (h : Poly S w z p f) (hS : WideZ S) (i : Fin 4) :
    Poly S w z (p-w) (fun a => Cal.D i (f a)) where
  hol := (h.hol.hol_difZ_const (hS.prod (.disc ..)) (0, Pi.single i 1)).congr <| by
    rintro ⟨a, x⟩ _
    change _ = difZ (f a) x (Pi.single i 1)
    apply difZ_congr_line; simp
  price a ha x hx := by
    simpa only [add_zero] using! (h.right ha).price_difZ_disc (h.price a ha) hx (price_basis i)

def grading (hS : WideZ S) (w : ℝ) (z : KV 4) : Grading α where
  ok n := Poly S w z (-n*w)
  const hc := ⟨.const _, fun _ _ _ _ => by simpa using hc⟩
  zero := ⟨.const _, fun _ _ _ _ => .zero⟩
  add hf hg := ⟨hf.hol.add hg.hol, fun a ha x hx => (hf.price a ha x hx).add (hg.price a ha x hx)⟩
  neg hf := ⟨hf.hol.neg, fun a ha x hx => (hf.price a ha x hx).neg⟩
  mul hf hg := ⟨hf.hol.mul hg.hol, fun a ha x hx =>
    ((hf.price a ha x hx).mul (hg.price a ha x hx)).mono (by push_cast; apply le_of_eq; ring)⟩
  diff _ hf i := by
    push_cast; convert hf.diff hS i using 1; ring

structure Family (S : Set α) (w : ℝ) (z : KV 4) (Λ : α → K) (g : α → Inn) : Prop where
  hol : Hol (fun y => g y.1 y.2) (S ×ˢ disc w z)
  crisp : ∀ a ∈ S, ∀ x ∈ disc w z, Crisp (g a x)
  parameter : Hol Λ S
  price : ∀ a ∈ S, Price (-2*w) (Λ a)

namespace Family

variable {Λ : α → K} {g : α → Inn}

theorem ready (h : Family S w z Λ g) (hS : WideZ S) :
    (grading hS w z).Ready Λ g := by
  have hm (i j) : Poly S w z (-↑(0:ℕ)*w) (fun a x => g a x i j) :=
    ⟨fun _ ha he => (h.hol ha he).entry i j, fun a ha x hx => by
      simpa using (h.crisp a ha x hx).price.entry i j⟩
  refine ⟨?_, hm, fun i j => ?_, fun i j k => ?_⟩
  · exact ⟨fun _ hy he => h.parameter hy.fst (fun _ ht => (he ht).1), fun a ha _ _ => by
      simpa using h.price a ha⟩
  · exact ⟨fun y hy he => (arc_minv (h.hol hy he) (fun _ ht =>
        h.crisp _ (he ht).1 _ (he ht).2)).entry i j,
      fun a ha x hx => by simpa using (h.crisp a ha x hx).price_inv.entry i j⟩
  · change Poly _ _ _ _ _
    simpa using! (hm j k).diff hS i

theorem read (h : Family S w z Λ g) (hS : WideZ S) (s : Slot) :
    Poly S w z (-s.order*w) (fun a => s.read (Λ a) (g a)) :=
  (h.ready hS).read s

theorem einstein (h : Family S w z Λ g) (hS : WideZ S) :
    Poly S w z (-2*w) (fun a => EE.Spot.einstein (-3*Λ a) (g a)) := by
  have he (i j) : Poly S w z (-2*w) (fun a x =>
      EE.Spot.einstein (-3*Λ a) (g a) x i j) := by
    rw [← Nat.cast_ofNat]
    exact (h.ready hS).einstein i j
  exact ⟨fun _ ha hm i j => (he i j).hol ha hm,
    fun a ha x hx i j => (he i j).price a ha x hx⟩

end Family

end Poly

section
variable [ArcTheory] {Λ : K} {g g' : Inn} {w p : ℝ} {z : KV 4}

theorem hol_read (s : Slot) (hp : Price (-2*w) Λ) (hg : Hol g (disc w z))
    (hc : ∀ x ∈ disc w z, Crisp (g x)) :
    Hol (s.read Λ g) (disc w z) ∧ ∀ x ∈ disc w z, Price (-s.order*w) (s.read Λ g x) :=
  let h : Poly.Family (disc 0 (0:K)) w z (fun _ => Λ) (fun _ => g) :=
    ⟨fun _ hy he => hg hy.snd (fun _ ht => (he ht).2), fun _ _ => hc, .const _, fun _ _ => hp⟩
  let h' := h.read (.disc ..) s
  ⟨h'.right mem_disc_self, h'.price _ mem_disc_self⟩

theorem price_read_sub (s : Slot) (hp : Price (-2*w) Λ) (hg : Hol g (disc w z))
    (hc : ∀ x ∈ disc w z, Crisp (g x)) (hg' : Hol g' (disc w z))
    (he : ∀ x ∈ disc w z, Price p (g x - g' x)) (hpos : 0 < p) :
    Price (-s.order*w + p) (s.read Λ g z - s.read Λ g' z) := by
  let f (t : K) : Inn := g - t • (g - g')
  have h : Poly.Family (disc (-p) 0) w z (fun _ => Λ) f := by
    refine ⟨?_, fun a ha x hx => (hc x hx).of_high ?_, .const _, fun _ _ => hp⟩
    · have h' (g) (hg : Hol g (disc w z)) :
          Hol (fun y => g y.2 : K × KV 4 → KMat 4 4) (disc (-p) 0 ×ˢ disc w z) :=
        fun _ hy hm => hg hy.snd (fun _ ht => (hm ht).2)
      exact (h' _ hg).sub (Hol.id.fst.smul ((h' _ hg).sub (h' _ hg')))
    · rw [mem_disc, sub_zero] at ha
      change High _ (_ - a • (g x - g' x) - _)
      simpa using (ha.smul_price (he x hx)).neg
  have hr := h.read (.disc ..) s
  have h10 : (1:K) ∈ disc (-p) 0 := by
    rw [mem_disc, sub_zero]; exact Price.one.high (by linarith)
  have he' := (hr.left mem_disc_self).price_sub_disc
    (fun a ha => hr.price a ha z mem_disc_self)
    mem_disc_self h10 (q := 0) (Price.zero.sub Price.one)
  simpa [f] using he'

end

/-! ### In the inner window -/

def sight (p : Pilot) (s : Slot) (x : KV 4) (d : Page) : K :=
  s.read d.2.2 (field p d) x

section

variable [ArcTheory] [AFTheory] [ToolsTheory] {w : ℝ} {p : Pilot} {x : KV 4}
variable (hw : 0 < w) (hp : Okay p w) (hx : x ∈ nook w)
include hw hp hx

theorem combo_family {ι : Type} [Fintype ι] {u : ι → Page} (hu : ∀ i, Paid w 0 (u i)) :
    Poly.Family (disc 0 0) w x (fun a => (combo u a).2.2) (fun a => field p (combo u a)) where
  hol z hz hm := by
    change Arc (fun t => p.g (z t).2 + (∑ i, (z t).1 i • u i).1 (z t).2)
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply]
    have hm' : Set.MapsTo (fun t => (z t).2) delta (disc w x) := fun _ ht => (hm ht).2
    exact .add ((Sound.pilot hw hp).hol hx hz.snd hm') (.sum fun i _ =>
      (hz.fst.apply i).smul ((hu i).hol x hx hz.snd hm'))
  crisp _ ha _ hy := (Sound.field hw hp (.combo hu ha)).crisp (disc_nook hw.le hx hy)
  parameter _ ha _ := combo_scalar_arc _ ha
  price a ha :=
    let ⟨_, hr, hd⟩ := Slight.combo hu ha
    hd.scalar.mono (by linarith)

theorem window_sight (s : Slot) : Windowed w (-s.order*w) (sight p s x) := by
  intro _ _ _ hu
  have h := (combo_family hw hp hx hu).read (.disc ..) s
  exact ⟨h.left mem_disc_self, fun a ha => h.price a ha x mem_disc_self⟩

theorem window_bulk :
    Windowed w (-2*w) (fun d => EE.Spot.einstein (-3*d.2.2) (field p d) x) := by
  intro _ _ _ hu
  have h := (combo_family hw hp hx hu).einstein (.disc ..)
  exact ⟨h.left mem_disc_self, fun a ha => h.price a ha x mem_disc_self⟩

open Cal

theorem sensor_bulk [ZoomTheory] :
    Sensor w (-2*w) (fun d => EE.Spot.einstein (-3*d.2.2) (field p d) x)
      (fun d => A p d.1 x) := by
  have h := window_bulk hw hp hx
  refine ⟨h, ?_⟩
  intro r d hd hz
  rw [← dotM_zoom (niceAtM_zoom.mpr (h.at_zero hd))]
  simp only [Prod.smul_snd, hz, smul_zero, mul_zero]
  let f (t : K) := p.g + t • d.1
  have h0 : f 0 = p.g := by simp [f]
  have hg := Sound.pilot hw hp
  have hj : niceJointM f 0 x := niceJointM_zoom.mpr <|
    (((hg.hol hx).at_disc mem_disc_self).comp HolAt.id.snd).add
      (HolAt.id.fst.smul (((hd.hol x hx).at_disc mem_disc_self).comp HolAt.id.snd))
  have hn : (f 0 x).det ≠ 0 := h0.symm ▸ (hg.metric hx).det_ne
  have hv : (fun y => dotM (fun t => f t y) 0) = d.1 := by
    funext y
    rw [dotM_zoom (f := fun t => f t y) (niceAtM_zoom.mpr (.add (.const _) (.smul .id (.const _))))]
    apply Eq.trans _ (difZ_id (p.g y) (d.1 y))
    apply difZ_congr_line
    simp [f]
  change dotM (fun t => EE.Spot.einstein 0 (f t) x) 0 = _
  rw [EE.Spot.dot_einstein hj hn, h0, hv]
  rfl

end

/-! ### Exact optical covariance -/

open Ext.EE.Spot Filter Cal

section

variable (Λ : K) {g g' : Inn} {φ : Vec} {x : KV 4}

theorem curv_eq (g : Inn) (x : KV 4) :
    Optic.curv Λ g x = riemann g x + (Λ / 2) • EE.kul (g x) (g x) := by
  funext i j k l
  simp only [Optic.curv, EE.kul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable [ZoomTheory]

theorem nice_curv (hg : IsMetricAt g x) : niceFour (Optic.curv Λ g) x :=
  fun i j k l => (hg.nice_riemann ..).add <| (nice_const Λ).mul <|
    ((hg.nice i k).mul (hg.nice j l)).sub ((hg.nice i l).mul (hg.nice j k))

variable [EE.Theory]

variable (hφ : IsChartAt φ x) (hg : IsMetricAt g (φ x)) (he : g' =ᶠ[hood x] EE.Spot.pull φ g)
include hφ hg he

theorem pull_curv :
    Optic.curv Λ g' x = EE.pullFour (Jac φ x) (Optic.curv Λ g (φ x)) := by
  have h := (hg.pull hφ).congr he.symm
  have eq : riemann g' x = riemann (EE.Spot.pull φ g) x := by
    rw [riemann, riemann, hood_self he, dm_congr h.nice he, ddm_congr h.nice he]
  rw [curv_eq, curv_eq, EE.pullFour_add, EE.pullFour_smul, hood_self he, eq,
    hφ.riemann_pull hg, EE.Spot.pull, EE.kul_pull, jac_self]

theorem pull_hess :
    Optic.hess Λ g' x = EE.pullSix (Jac φ x) (Optic.hess Λ g (φ x)) := by
  refine hφ.secondFour_pull hg (nice_curv Λ hg) he ?_
  filter_upwards [hφ.eventually, (tendsto_hood hφ.nice).eventually hg.eventually,
    hood_hood he] with y h1 h2 h3
  exact pull_curv Λ h1 h2 h3

theorem pull_read (s : Slot) :
    s.read Λ g' x = s.pull (Jac φ x) (fun u => u.read Λ g (φ x)) := by
  cases s
  · unfold Slot.read
    rw [pull_curv Λ hφ hg he]
    rfl
  · unfold Slot.read
    rw [pull_hess Λ hφ hg he]
    rfl

theorem pull_einstein :
    einstein Λ g' x = EE.pull (Jac φ x) (einstein Λ g (φ x)) := by
  have h := (hg.pull hφ).congr he.symm
  refine Eq.trans ?_ (hφ.einstein_pull hg Λ)
  rw [einstein, einstein, hood_self he, dm_congr h.nice he, ddm_congr h.nice he]

end

/-! ### Along a gauge path -/

namespace Slot.Word

theorem at_zero {k v} (h : Slot.Word k v) {J : K → KMat 4 4} {F : K → Slot → K}
    (hj : HolAt J 0) (hf : ∀ s, HolAt (fun t => F t s) 0) :
    HolAt (fun t => v (J t) (F t)) 0 := by
  induction h with
  | slot s => exact hf s
  | sum _ ih => exact .sum fun i _ => ih i
  | mul i j _ ih =>
    obtain ⟨r, h⟩ := hj
    exact .mul ⟨r, fun _ ha hm => (h ha hm).entry i j⟩ ih

variable {k : ℕ} {J J' : KMat 4 4} {F F' : Slot → K} {q r : ℝ}

theorem price {v} (h : Slot.Word k v) (hj : Price 0 J)
    (hf : ∀ s : Slot, s.order = k → Price q (F s)) :
    Price q (v J F) := by
  induction h with
  | slot s hk => exact hf s hk
  | sum _ ih => exact .sum fun i _ => ih i
  | mul i j _ ih => simpa using (hj.entry i j).mul ih

theorem price_right {v} (h : Slot.Word k v)
    (hj : Price 0 J) (hf : ∀ s : Slot, s.order = k → Price q (F s - F' s)) :
    Price q (v J F - v J F') := by
  induction h with
  | slot s hk => exact hf s hk
  | sum _ ih =>
    rw [← Finset.sum_sub_distrib]
    exact .sum fun i _ => ih i
  | mul i j _ ih =>
    rw [← mul_sub]
    simpa using (hj.entry i j).mul ih

theorem price_left {v} (h : Slot.Word k v)
    (hf : ∀ s : Slot, s.order = k → Price q (F s))
    (hj : Price 0 J) (hj' : Price 0 J') (he : Price r (J-J')) :
    Price (r+q) (v J F - v J' F) := by
  induction h with
  | slot s hk =>
    rw [sub_self]; exact .zero
  | sum _ ih =>
    rw [← Finset.sum_sub_distrib]
    exact .sum fun i _ => ih i
  | mul i j h ih =>
    have alg (a b c d : K) : a*b - c*d = (a-c)*b + c*(b-d) := by ring
    rw [alg]
    exact ((he.entry i j).mul (h.price hj hf)).add (by simpa using (hj'.entry i j).mul ih)

end Slot.Word

/-- Given displacement and its Jacobian, the optical field seen
along the indicated path. -/
def turnRead (p : Pilot) (s : Slot) (x X : KV 4) (J : KMat 4 4) (t : K) : K :=
  s.pull (1 + t • J) (fun u => u.read 0 p.g (x + t • X))

section
variable [ZoomTheory] [ArcTheory] [AFTheory] {X : Vec} {w q : ℝ} {x : KV 4} {p : Pilot}

theorem Staff.chart (h : Staff w q X) (hw : 0 < w) (hq : w < q) (hx : x ∈ nook w) :
    IsChartAt (via X) x :=
  ⟨niceV_zoom.mpr ⟨_, h.via_reg.hol _ hx⟩, (h.pos hw hq hx).ne'⟩

variable [ToolsTheory]

omit [ZoomTheory] in
theorem read_pilot (hp : Okay p w) (hx : x ∈ extAF w) (s : Slot) :
    HolAt (s.read 0 p.g) x :=
  let hw := hp.facts.width
  let hg := ((hp.good.reg.mono hp.width).hol x hx).mono (disc_sub hw hx)
  ⟨w, (hol_read s Price.zero hg (fun _ hy =>
    Sound.pilot_crisp hp (discAF_subset hw hx (disc_sub hw hx hy)))).1⟩

variable [KCartDiff] [EE.Theory]

theorem Staff.seen (h : Staff w q X) (hw : 0 < w) (hp : Okay p w) (s : Slot)
    (hx : x ∈ nook w) :
    difZ (sight p s x) 0 (lie p X) = difZ (turnRead p s x (X x) (Jac X x)) 0 1 := by
  refine (window_sight hw hp hx s).on_lie hw hp h ?_ ?_ ?_
  · apply s.word.at_zero (.add (.const _) (.smul .id (.const _))) (fun u => ?_)
    refine HolAt.comp ?_ (.add (.const _) (.smul .id (.const _)))
    simpa using read_pilot hp hx.1 u
  · simp [sight, field_zero, turnRead]
  · intro t _ ht hq
    let ht' := h.smul ht
    rw [sight, veer_field,
      pull_read _ (ht'.chart hw hq hx)
        ((Sound.pilot hw hp).metric (ht'.maps hw hq hx))
        (g' := gpull _ _) (Eventually.of_forall (fun _ => rfl)),
      jac_via (ht'.nice hx), jac_smul (h.nice hx)]
    rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy
