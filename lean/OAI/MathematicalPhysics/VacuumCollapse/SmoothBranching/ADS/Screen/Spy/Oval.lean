module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Balance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Family
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSExpansion

/-!
# Overlap calculus

For the gauge-adjusted samples we verify neck agreement through a long
overlap. The metric has a Laurent-log expansion. For reading curvature
we track its constant term (using sentinel values on both sides).
This uses closure under differentiation and composition in necks.

We use y=1/r (not the outer radius) as the radial variable
for expansions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

open Neck

/-! ### Along a tube

Suppose that at fixed offsets throughout a narrow tube around a curve,
a field has a neck expansion. The same holds for derivatives.
-/

section

variable [Zoom]

structure Tube {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
    (e : K) (w : ℝ) (x : K → KV 4) (f : KV 4 → E) : Prop where
  hol : ∀ y ∈ belt e, Hol f (disc w (x y))
  along : ∀ v : KV 4, High w v → Both e (fun y => f (x y + v))

namespace Tube

variable {e : K} {w : ℝ} {x : K → KV 4}

theorem center {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
    {f : KV 4 → E} (hf : Tube e w x f) : Both e (fun y => f (x y)) := by
  simpa only [add_zero] using hf.along _ High.zero

variable [Neck.ExpansionTheory] [FamilyTheory] [ArcTheory]

theorem diff {f : KV 4 → K} (hf : Tube e w x f) (i : Fin 4) :
    Tube e w x (Cal.D i f) where
  hol y hy := (hf.hol y hy).hol_difZ_const (.disc ..) _
  along v hv := by
    let d := mon w • Pi.single i (1:K)
    have h (t : K) (ht : t ∈ delta) : High w (v + t • d) := by
      unfold d
      zprice [hv, mem_delta.mp ht, price_basis i]
    have hb := both_difZ (f := fun z y => f (x y + z))
      (fun t ht => hf.along _ (h t ht)) (fun y hy =>
        hf.hol y hy ((Arc.const _).add (Arc.line v d)) (fun _ ht => add_mem_disc (h _ ht)))
    refine (hb.const_smul (mon w)⁻¹).congr fun y hy => ?_
    have hh := (hf.hol y hy).at_disc (add_mem_disc hv)
    have hh' : difZ (fun z => f (x y + z)) v d = difZ f (x y + v) d := by
      apply difZ_congr_line; simp [add_assoc]
    dsimp only
    rw [hh', hh.difZ_dir_smul, inv_smul_smul₀ (mon_pos _).ne']
    rfl

omit [FamilyTheory] [ArcTheory] in
theorem const (he : Gap e) (c : K) : Tube e w x (fun _ => c) :=
  ⟨fun _ _ => .const _, fun _ _ => .const he c⟩

omit [FamilyTheory] [ArcTheory] in
theorem entry {g : Inn} (hg : Tube e w x g) (i j : Fin 4) :
    Tube e w x (fun z => g z i j) :=
  ⟨fun y hy _ a m => (hg.hol y hy a m).entry i j, fun v hv => (hg.along v hv).entry i j⟩

theorem inv {g : Inn} (hg : Tube e w x g) {M} (hm : Crisp M)
    (hc : ∀ y ∈ belt e, ∀ z ∈ disc w (x y), High 0 (g z - M)) :
    Tube e w x (fun z => (g z)⁻¹) := by
  have h : Hol (fun m => m⁻¹) (disc 0 M) :=
    fun _ a m => arc_minv a (fun _ ht => hm.of_high (m ht))
  exact ⟨fun y hy => h.comp (hg.hol y hy) (fun _ hz => hc y hy _ hz),
    fun v hv => (hg.along v hv).hol_comp h (fun _ hy => hc _ hy _ (add_mem_disc hv))
      ⟨0, fun _ h => (hm.of_high h).price_inv⟩⟩

variable [NeckTheory]

def grading (he : Gap e) (w : ℝ) (x : K → KV 4) : Grading Unit where
  ok _ f := Tube e w x (f ())
  const _ := const he _
  zero := const he _
  add f g := ⟨fun y h => (f.hol y h).add (g.hol y h), fun v h => (f.along v h).add (g.along v h)⟩
  neg f := ⟨fun y h => (f.hol y h).neg, fun v h => (f.along v h).neg⟩
  mul f g := ⟨fun y h => (f.hol y h).mul (g.hol y h), fun v h => (f.along v h).mul (g.along v h)⟩

  diff _ f := f.diff

theorem read {g : Inn} (hg : Tube e w x g) {M} (hm : Crisp M)
    (hc : ∀ y ∈ belt e, ∀ z ∈ disc w (x y), High 0 (g z - M))
    (Λ : K) (s : Slot) :
    Tube e w x (s.read Λ g) := by
  have he := hg.center.gap
  have hr : (grading he w x).Ready (fun _ => Λ) (fun _ => g) :=
    ⟨const he _, hg.entry, (hg.inv hm hc).entry, fun i j k => (hg.entry j k).diff i⟩
  exact hr.read s

end Tube

/-! ### Rays -/

def beam (T : K) (n : KS2) (y : K) : KV 4 :=
  ktx T (y⁻¹ • n.1)

variable {y e : K} {w r : ℝ}

@[simp] theorem beam_time (T : K) (n : KS2) : beam T n y 0 = T := ktx_zero ..

@[simp] theorem beam_space (T : K) (n : KS2) : ksp (beam T n y) = y⁻¹ • n.1 := ksp_ktx ..

theorem beam_shift (T : K) (n : KS2) : shiftT T (beam 0 n y) = beam T n y := by
  rw [shiftT, beam_time, zero_add, beam_space]; rfl

theorem srad_krad (x : KV 4) : srad x = krad (ksp x) := (krad_def _).symm

theorem sphere_unit (n : KS2) : ExactPrice 0 n.1 := by
  rw [← exactPrice_krad_iff, n.krad_val]
  exact .one

theorem beam_encode (x : KV 4) :
    beam (x 0) (KSph.toSph (ksp x)) (srad x)⁻¹ = x := by
  rw [beam, inv_inv, srad_krad, KSph.krad_smul_toSph, ktx_ksp]

theorem beam_rad (hy : 0 < y) (T : K) (n : KS2) : srad (beam T n y) = y⁻¹ := by
  rw [srad_krad, beam_space, krad_smul, n.krad_val, mul_one, abs_of_pos (inv_pos.mpr hy)]

theorem beam_ext (hy : y ∈ belt e) (T : K) (n : KS2) : beam T n y ∈ extAF w := by
  left; rw [beam_rad hy.1, le_inv_comm₀ (by norm_num) hy.1]
  have g := hy.2.1.abs_lt (show Low 0 ((3:K)⁻¹) by zprice [])
  rw [abs_of_pos hy.1, abs_of_pos (by norm_num)] at g
  exact g.le

theorem belt_cost (hy : y ∈ belt (mon r)) :
    ∃ s, 0 < s ∧ s < r ∧ ExactPrice s y :=
  let ⟨_, h⟩ := exists_exact hy.1.ne'
  ⟨_, hy.2.1.lt h.low, by zprice [h, hy.2.2], h⟩

theorem beam_high {T} (ht : High (-r) T) (hy : y ∈ belt (mon r)) (n : KS2) :
    High (-r) (beam T n y) :=
  let ⟨_, _, hr, h⟩ := belt_cost hy
  ht.ktx (by zprice [hr, h, sphere_unit n])

variable [Neck.ExpansionTheory] [NeckTheory]

theorem beam_both (he : Gap e) (hne : e ≠ 0) (T) (n : KS2) :
    Both e (beam T n) := by
  apply Both.pi he
  intro i
  induction i using Fin.cases with
  | zero => simp only [beam_time]; exact .const he _
  | succ i =>
    simp only [beam, ktx_succ, Pi.smul_apply]
    exact (Both.inv_id he hne).smul (.const he _)

theorem beam_pow (he : Gap e) (hne : e ≠ 0) (k : ℤ) :
    Both e (fun y => y ^ k) := by
  cases k with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact (Both.id he).pow k
  | negSucc k =>
    simp only [zpow_negSucc, ← inv_pow]
    exact (Both.inv_id he hne).pow _

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R] [Cart E]

theorem ear_both (he : Gap e) (hne : e ≠ 0) {k : ℤ} {f : KV 4 → E}
    (h : Ear w w 1 k f) (T : K) (n : KS2) :
    Both e (fun y => f (beam T n y)) := by
  refine ((beam_pow he hne (-k)).smul ((h.neck n).restrict_end he)).congr fun y hy => ?_
  dsimp only
  rw [← beam_shift, h.sta _ (beam_ext hy _ _) T, Ear.ray, one_div, inv_zpow,
    smul_smul, mul_inv_cancel₀ (zpow_ne_zero _ hy.1.ne'), one_smul, beam]

end

section
variable [Zoom] {w : ℝ} {p : Pilot}

theorem crisp_eta : Crisp (keta 4) := by
  constructor
  · intro i j
    simp only [keta, Matrix.diagonal_apply]
    split
    · split <;> zprice []
    exact .zero
  have h : (keta 4).det * (keta 4).det = 1 := by
    rw [← Matrix.det_mul, keta_mul_self, Matrix.det_one]
  rcases (mul_self_eq_one_iff.mp h) with h|h <;> rw [h] <;> zprice []

theorem tune (hw : 0 ≤ w) : Tuned w w 1 := ⟨hw, le_rfl, le_rfl⟩

variable [Tip.EarTheory]

theorem ear_jac {X : Vec} {k} (hw : 0 ≤ w) (h : Ear w w 1 k X) :
    Ear w w 1 (k - 1) (Cal.Jac X) :=
  .matrix fun i j => (h.apply i).D (tune hw) j

variable [EarOpsTheory]

omit [Tip.EarTheory] in
theorem pilot_ops (hp : p.Good) : EarOps p p.width p.width 1 :=
  EarOpsTheory.ops ⟨hp, le_rfl⟩ hp.width le_rfl le_rfl

theorem pilot_ear (hp : p.Good) : Ear p.width p.width 1 0 p.g := by
  simpa using ((pilot_ops hp).metric.up (tune hp.width) (by decide : (-1:ℤ) ≤ 0)).add
    (.const (keta 4))

end

/-! ### A bent sample -/

open Scroll Tests
variable [Request] [Design] [Block]

abbrev spanGap : K := mon reach

theorem span_gap : Gap spanGap :=
  ⟨(mon_pos _).le, (Price.mon _).high reach_pos⟩

theorem span_ne : spanGap ≠ 0 := (mon_pos _).ne'

variable {p : Pilot} {X : Vec} {T y : K}

theorem beam_room (ht : T ∈ wait) (hy : y ∈ belt spanGap) (n : KS2) :
    beam T n y ∈ room p :=
  ⟨beam_ext hy _ _, beam_high (mem_wait.mp ht) hy n⟩

section
variable [NeckTheory]

theorem both_original (s : Shelf p) (ht : T ∈ wait) (n : KS2) :
    Both spanGap (fun y => s.val.g (beam T n y)) :=
  (s.property.neck T (wait_sub ht) n).restrict span_gap
    (div_mul_cancel₀ (mon (-wide)) span_ne).symm (by zprice [wide_reach])

private theorem both_off_axis (s : Shelf p) (ht : T ∈ wait)
    {v : KV 3} (hv : ExactPrice 0 v) :
    Both spanGap (fun y => s.val.g (ktx T (y⁻¹ • v))) := by
  have h := hv.krad
  have hp : 0 < krad v := (krad_nonneg v).lt_of_ne h.ne_zero.symm
  refine ((both_original s ht (KSph.toSph v)).scale span_gap ?_
    (inv_pos.mpr hp) ?_ h.price).congr (fun y _ => ?_)
  · rw [inv_mul_cancel₀ hp.ne', one_mul]
  · simpa using h.inv.price
  · simp only [beam, mul_inv_rev, inv_inv, mul_smul, KSph.krad_smul_toSph]

end

theorem cone_inc (hy : y ∈ belt spanGap) (n : KS2) (T) (w) {v}
    (hv : v ∈ disc w n.1) : ktx T (y⁻¹ • v) ∈ discAF w (beam T n y) := by
  rw [discAF, Set.mem_ofPred, beam_rad hy.1, inv_inv, beam, ← ktx_sub, ← smul_sub, ← ktx_smul,
      smul_smul, mul_inv_cancel₀ hy.1.ne', one_smul, sub_self, mul_zero]
  exact High.zero.ktx hv

theorem cone_of (hy : y ∈ belt spanGap) (n : KS2) (T) (w) {z}
    (hz : z ∈ discAF w (beam T n y)) : y • ksp z ∈ disc w n.1 := by
  rw [discAF, Set.mem_ofPred, beam_rad hy.1, inv_inv] at hz
  have hs := hz.ksp
  rw [ksp_smul, ksp_sub, beam_space, smul_sub, smul_smul, mul_inv_cancel₀ hy.1.ne', one_smul] at hs
  exact hs

section

variable [ArcTheory] [AxK.Theory] [AFTheory] [ToolsTheory] [Neck.ExpansionTheory] [NeckTheory] [FamilyTheory]

theorem both_bent (hp : p.Worthy) (s : Shelf p) (ht : T ∈ wait) (n : KS2)
    {x : K → KV 4} (hx : Both spanGap x)
    (hd : ∀ y ∈ belt spanGap, x y ∈ discAF p.width (beam T n y)) :
    Both spanGap (fun y => s.val.g (x y)) := by
  let f (t : K) (v : KV 3) (y : K) := s.val.g (ktx t (y⁻¹ • v))
  have hpr (t) (h : t ∈ wait) (v) (hv : v ∈ disc p.width n.1) (y) (hy : y ∈ belt spanGap) :
      Price 0 (f t v y) := (scroll_crisp hp s <| room_sub <|
        disc_room hp (beam_room h hy n) (cone_inc hy n t _ hv)).price
  let v (y : K) := y • ksp (x y)
  have hv : Set.MapsTo v (belt spanGap) (disc p.width n.1) :=
    fun y h => cone_of h n T _ (hd y h)
  have hb (t) (h : t ∈ wait) : Both spanGap (fun y => f t (v y) y) := by
    refine both_substitute_disc ?_ ?_ ⟨0, hpr t h⟩
      ((Both.id span_gap).smul (Both.pi span_gap fun i => hx.apply i.succ)) hv
    · intro z hz
      exact both_off_axis s h (by zprice [hp.width, mem_disc.mp hz, sphere_unit n])
    · intro y hy z hz hm
      exact s.property.hol _ (room_sub (beam_room h hy n))
        ((Arc.const _).ktx ((Arc.const _).smul hz)) (fun _ hr => cone_inc hy n t _ (hm hr))
  have hm (y) (hy : y ∈ belt spanGap) : x y ∈ room p :=
    disc_room hp (beam_room ht hy n) (hd y hy)

  have ha (y) (hy : y ∈ belt spanGap) : Hol (fun t => f t (v y) y) wait := by
    simp only [f, v, inv_smul_smul₀ hy.1.ne']
    exact (s.property.time _ (room_sub (hm y hy))).mono wait_sub
  refine (both_substitute_disc hb ha ⟨0, fun t h y hy => hpr t h _ (hv hy) y hy⟩
    (hx.apply 0) (fun _ hy => time_room (hm _ hy))).congr fun y hy => ?_
  simp only [f, v, inv_smul_smul₀ hy.1.ne', ktx_ksp]

end

namespace Bend

open Cal

variable [Neck.ExpansionTheory] [NeckTheory]

theorem both_send (h : Bend p X) (T : K) (n : KS2) :
    Both spanGap (fun y => send X (beam T n y)) :=
  (beam_both span_gap span_ne T n).add (ear_both span_gap span_ne h.ear T n).neg

variable [AFTheory]

theorem both_jac [ZoomTheory] [Tip.EarTheory] (h : Bend p X) (hp : p.Worthy) (T : K) (n : KS2) :
    Both spanGap (fun y => Jac (send X) (beam T n y)) :=
  ((Both.const span_gap 1).add
    (ear_both span_gap span_ne (ear_jac hp.width h.ear.neg) T n)).congr
      fun _ hy => (jac_via (niceV_zoom.mpr
        (h.ear.reg.neg.holAt (beam_ext hy T n)))).symm

variable [AxK.Theory]

omit [Neck.ExpansionTheory] [NeckTheory] in
theorem disc_send (h : Bend p X) (hp : p.Worthy) {x} (hx : x ∈ room p) :
    disc p.width (send X x) ⊆ discAF p.width x := by
  obtain ⟨s, hs, _, hr⟩ := room_cost hp hx
  have hd := h.close hp hx
  rw [discAF_eq hr] at hd ⊢
  exact fun _ hz => disc_subset hd (High.mono hz (by linarith))

variable [ArcTheory] [ToolsTheory] [FamilyTheory]

theorem scroll_tube (h : Bend p X) (hp : p.Worthy) (s : Shelf p) (ht : T ∈ wait) (n : KS2) :
    Tube spanGap p.width (fun y => send X (beam T n y)) s.val.g where
  hol _ hy :=
    let hx := beam_room (p := p) ht hy n
    (s.property.hol _ (room_sub hx)).mono (h.disc_send hp hx)
  along v hv := both_bent hp s ht n ((h.both_send T n).add (.const span_gap v)) fun _ hy =>
    h.disc_send hp (beam_room ht hy n) (add_mem_disc hv)

theorem both_read (h : Bend p X) (hp : p.Worthy) (s : Shelf p) (ht : T ∈ wait) (n : KS2)
    (o : Slot) :
    Both spanGap (fun y => o.read (ftn^2) s.val.g (send X (beam T n y))) := by
  refine ((h.scroll_tube hp s ht n).read crisp_eta ?_ _ _).center
  intro y hy z hz
  have hx := beam_room (p := p) ht hy n
  have hd := h.disc_send hp hx hz
  have hm := disc_room hp hx hd
  obtain ⟨r, hr, _, hb⟩ := belt_cost hy
  have hb' : ExactPrice (-r) (srad (beam T n y)) := by rw [beam_rad hy.1]; exact hb.inv
  have hok : Okay p p.width := ⟨hp.toGood, le_rfl⟩
  exact (s.property.close _ (room_sub hm)).sub_trans
    ((hok.facts.g_flat.val hm.1 (cost_discAF hb' hp.width hd)).high (by linarith))

variable [ZoomTheory] [Tip.EarTheory] [EarOpsTheory]

theorem both_write (h : Bend p X) (hp : p.Worthy) (s : Shelf p) (ht : T ∈ wait) (n : KS2) :
    Both spanGap (fun y => (writeOn s X).1 (beam T n y)) := by
  rw [write_eq]
  have hj := h.both_jac hp T n
  have hj' : Both spanGap (fun y => (Jac (send X) (beam T n y))ᵀ) :=
    .matrix span_gap fun i j => hj.entry j i
  exact ((hj'.mul (h.scroll_tube hp s ht n).center).mul hj).sub
    (ear_both span_gap span_ne (pilot_ear hp.toGood) T n)

end Bend

/-! ### Constant terms

We track the constant maker (order zero, log variable set to zero),
up to price, for scalar fields on the nook. Only the time-zero
restriction matters.
-/

abbrev maker (g : K → K) := coeff spanGap g 0 0

def Token (p : Pilot) (q : ℝ) (F : KV 4 → K) (c : K) : Prop :=
  ∀ n : KS2, ∃ g, Both spanGap g ∧ Price q (maker g - c) ∧
    ∀ y ∈ belt spanGap, beam 0 n y ∈ nook p.width → Price q (g y - F (beam 0 n y))

namespace Token

variable {q r : ℝ} {F F' : KV 4 → K} {c c' : K}

theorem mono (h : Token p q F c) (hr : r ≤ q) : Token p r F c := fun n =>
  let ⟨_, h, hc, he⟩ := h n
  ⟨_, h, hc.mono hr, fun y hy h => (he y hy h).mono hr⟩

theorem approx (h : Token p q F c)
    (he : ∀ x ∈ nook p.width, x 0 = 0 → Price q (F x - F' x)) :
    Token p q F' c := fun n =>
  let ⟨_, h, hc, hf⟩ := h n
  ⟨_, h, hc, fun y hy h => (hf y hy h).sub_trans (he _ h (beam_time ..))⟩

variable [Neck.ExpansionTheory]

theorem maker_const (a : K) : maker (fun _ => a) = a := by
  simpa using (Tate.const a).coeff_log span_gap 0 .zero

theorem zero : Token p q (fun _ => 0) 0 := fun _ =>
  ⟨_, .const span_gap 0, by rw [maker_const, sub_zero]; exact .zero,
    fun _ _ _ => by rw [sub_zero]; exact .zero⟩

theorem add (h : Token p q F c) (h' : Token p q F' c') :
    Token p q (fun x => F x + F' x) (c+c') := by
  intro n
  obtain ⟨_, hg, hc, hf⟩ := h n
  obtain ⟨_, hg', hc', hf'⟩ := h' n
  refine ⟨_, hg.add hg', ?_, fun y hy h => ?_⟩
  · rw [maker, hg.coeff_add hg', add_sub_add_comm]
    exact hc.add hc'
  rw [add_sub_add_comm]
  exact (hf y hy h).add (hf' y hy h)

theorem smul (h : Token p q F c) {a : K} (ha : Price r a) :
    Token p (r+q) (fun x => a • F x) (a • c) := by
  intro n
  obtain ⟨_, hg, hc, hf⟩ := h n
  refine ⟨_, hg.const_smul a, ?_, fun y hy h => ?_⟩
  · rw [maker, hg.coeff_const_smul, ← smul_sub]
    exact ha.smul hc
  rw [← smul_sub]
  exact ha.smul (hf y hy h)

theorem sum {ι : Type} {s : Finset ι} {F : ι → KV 4 → K} {c : ι → K}
    (h : ∀ i ∈ s, Token p q (F i) (c i)) :
    Token p q (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

variable {g g' : K → K}

theorem window (hg : Both spanGap g) (hg' : Both spanGap g') (hr : 0 < r) (hr' : r < reach)
    (he : ∀ y ∈ belt spanGap, ExactPrice r y → Price q (g y - g' y)) :
    Price q (maker g - maker g') := by
  have hm : mon r ∈ belt spanGap := ⟨mon_pos _, (Price.mon _).high hr, by zprice [hr']⟩
  simpa only [monom_zero, one_smul, hg.coeff_sub hg'] using
    (hg.sub hg').window hm (fun t ht => he _ (belt_window hm ht)
      (by simpa using (ExactPrice.mon r).mul (ExactPrice.one.add ht))) 0 0

theorem window_nook (hg : Both spanGap g) (hg' : Both spanGap g') (hp : p.Worthy) (n : KS2)
    (he : ∀ y ∈ belt spanGap, beam 0 n y ∈ nook p.width → Price q (g y - g' y)) :
    Price q (maker g - maker g') := by

  have hw := width_pos hp
  refine window hg hg' (half_pos hw) (by zprice [hp.width_hi]) fun y hy h => he y hy
    ⟨beam_ext hy _ _, High.zero.ktx ?_⟩
  zprice [hw, h, sphere_unit n]

theorem compare (h : Token p q F c) (h' : Token p q F c') (hp : p.Worthy) :
    Price q (c-c') := by
  let n : KS2 := KSph.toSph 0
  obtain ⟨_, hg, hc, hf⟩ := h n
  obtain ⟨_, hg', hc', hf'⟩ := h' n
  exact hc.sub_symm.sub_trans ((window_nook hg hg' hp n (fun y hy h =>
    (hf y hy h).sub_trans (hf' y hy h).sub_symm)).sub_trans hc')

end Token

/-! ### Outer comparison -/

theorem book_eq : Scroll.book = disc wide 0 := by
  ext; rw [mem_disc, sub_zero]; rfl

variable [ArcTheory]

theorem sheet_crisp (s : Shelf p) {x} (hx : x ∈ Scroll.book) :
    Crisp (s.val.sheet x) :=
  crisp_eta.of_high (s.property.sheet_close x hx)

theorem sheet_read (s : Shelf p) (o : Slot) :
    Hol (o.read (ftn^2) s.val.sheet) (disc wide 0) ∧
    ∀ x ∈ disc wide 0, Price (-o.order*wide) (o.read (ftn^2) s.val.sheet x) := by
  refine hol_read o (by zprice []) ?_ ?_
  · rw [← book_eq]; exact s.property.sheet_hol
  · rw [← book_eq]; exact fun _ hx => sheet_crisp s hx

section

variable [Neck.ExpansionTheory] [NeckTheory] [FamilyTheory]
variable [AFTheory] [ToolsTheory] [AxK.Theory]

/-- Propagate agreement from the outer sentinel inwards, losing
one radial power. -/
theorem outside (hp : p.Worthy) (s : Shelf p) {x : KV 4} (hx : x ∈ room p)
    {r : ℝ} (hx' : ExactPrice (-r) (srad x)) (hr : 0 < r) :
    Price (r - 10*lumen) (s.val.g x - s.val.sheet x) := by
  let n := KSph.toSph (ksp x)
  let B := beam (x 0) n
  let e := mon (-wide)
  have ht : x 0 ∈ circuit := wait_sub (time_room hx)
  have he : Gap e := ⟨(mon_pos _).le, (Price.mon _).high (by zprice [])⟩
  have hne : e ≠ 0 := (mon_pos _).ne'

  have hm : Set.MapsTo B (belt e) (path p) := by
    have ht' : High (- - wide) (x 0) := by simpa only [neg_neg] using! ht
    exact fun y hy => ⟨beam_ext hy _ _, by
      simpa only [neg_neg] using! beam_high ht' hy n⟩
  have hb : Both e (fun y => s.val.sheet (B y)) := by
    refine (beam_both he hne _ _).hol_comp (r := wide) (a := 0) ?_ ?_ ?_ <;> rw [← book_eq]
    · exact s.property.sheet_hol
    · exact fun _ hy => (hm hy).2
    · exact ⟨0, fun _ hy => (sheet_crisp s hy).price⟩
  have hf : Both e (fun y => y⁻¹ • (s.val.g (B y) - s.val.sheet (B y))) :=
    (Both.inv_id he hne).smul ((s.property.neck _ ht n).sub hb)
  have hf' : ∀ y ∈ belt e, Price (-(10*lumen)) (y⁻¹ • (s.val.g (B y) - s.val.sheet (B y))) := by
    apply hf.sentinel
    · refine fun q hq => ⟨lumen, by zprice [], fun y hy hn => ?_⟩
      obtain ⟨r, _, _, h⟩ := belt_cost hy
      exact (h.inv.price.smul ((scroll_crisp hp s (hm hy)).price.sub
        (sheet_crisp s (hm hy).2).price)).mono (by zprice [hq, h, hn])
    · refine fun q hq => ⟨leaf, by zprice [], fun y hy hn => ?_⟩
      obtain ⟨r, _, hr, h⟩ := belt_cost hy
      refine (h.inv.price.smul (s.property.outer _ (hm hy) ?_)).mono (by zprice [hq, hr])
      rw [beam_rad hy.1, inv_inv]
      unfold e at hn
      zprice [h, hn]

  have hy : (srad x)⁻¹ ∈ belt e :=
    ⟨inv_pos.mpr (srad_pos hp.width hx.1), hx'.inv.price.high (by linarith), by
      unfold e
      zprice [srad_high hx.2, hx']⟩
  specialize hf' _ hy
  unfold B n at hf'
  rw [beam_encode, inv_inv] at hf'
  simpa [hx'.ne_zero, sub_eq_add_neg] using hx'.inv.price.smul hf'

abbrev highWindow := reach - lumen

theorem outside_read (hp : p.Worthy) (s : Shelf p) {x : KV 4} (hx : x ∈ room p)
    (hx' : ExactPrice (-highWindow) (srad x)) (o : Slot) :
    Price (quota o.order) (o.read (ftn^2) s.val.g x - o.read (ftn^2) s.val.sheet x) := by
  refine (price_read_sub (w := p.width-highWindow) (p := highWindow - 10*lumen) o
    (by zprice [hp.width]) ?_ ?_ ?_ ?_ (by zprice [])).mono ?_
  rotate_right
  · rcases o.orders with h|h
    · rw [h]; push_cast; rw [quota_two]; zprice [hp.width_hi]
    · rw [h]; push_cast; rw [quota_four]; zprice [hp.width_hi]
  all_goals rw [← discAF_eq hx']
  · exact s.property.hol x (room_sub hx)
  · exact fun _ hy => scroll_crisp hp s (room_sub (disc_room hp hx hy))
  · exact s.property.sheet_hol.mono (fun _ hy => (room_sub (disc_room hp hx hy)).2)
  · exact fun _ hy => outside hp s (disc_room hp hx hy) (cost_discAF hx' hp.width hy)
      (by zprice [])

end

/-! ### Reading a bent sample -/

open Cal

/-- The optical observable as viewed through a sample gauge. -/
def seen (X : Vec) (g : Inn) (o : Slot) (x : KV 4) : K :=
  o.pull (Jac (send X) x) (fun u => u.read (ftn^2) g (send X x))

variable [AFTheory] [ToolsTheory] [AxK.Theory] [ZoomTheory]

namespace Bend

theorem seen_eq [EE.Theory] (h : Bend p X) (hp : p.Worthy) (s : Shelf p)
    (o : Slot) {x} (hx : x ∈ room p) :
    sight p o x (writeOn s X) = seen X s.val.g o x := by
  rw [sight, field_write]
  have hm := room_sub (h.maps hp hx)
  exact pull_read _ ⟨h.nice hx.1, (h.jac hp hx).det.ne_zero⟩
    ⟨niceM_zoom.mpr ⟨_, (s.property.hol _ hm).mono (disc_sub hp.width hm.1)⟩,
      Filter.mem_of_superset (nhds_room hp (h.maps hp hx))
        (fun _ hy => s.property.symm _ (room_sub hy)),
      (scroll_crisp hp s hm).det.ne_zero⟩
    (Filter.Eventually.of_forall (fun _ => rfl)) o

omit [ToolsTheory] in
theorem seen_inner (h : Bend p X) (hp : p.Worthy) (s : Shelf p) (o : Slot) {x}
    (hx : x ∈ nook p.width) :
    Price (quota o.order) (seen X s.val.sheet o x - o.read (ftn^2) s.val.sheet 0) := by
  have hr := nook_room hp hx
  have hm : send X x ∈ disc wide 0 := book_eq ▸ (room_sub (h.maps hp hr)).2
  let F := fun u : Slot => u.read (ftn^2) s.val.sheet (send X x)
  have hb : ∀ u : Slot, u.order = o.order → Price (-o.order*wide) (F u) :=
    fun u hu => hu ▸ (sheet_read s u).2 _ hm
  obtain ⟨r, _, hr', hc⟩ := cost hp.width hx
  have hj : Price life (Jac (send X) x - 1) :=
    (h.jac_change hp hr hc).mono (by zprice [hr', hp.width_hi])
  have he := o.word.price_left hb (h.jac hp hr).price Crisp.one.price hj
  rw [Slot.pull_one] at he
  refine (he.mono ?_).sub_trans ?_
  · rcases o.orders with h|h
    · rw [h]; push_cast; rw [quota_two]; zprice []
    · rw [h]; push_cast; rw [quota_four]; zprice []
  have hd : Price (-p.width) (send X x - 0) := by
    have hd := h.close hp hr
    rw [discAF_eq hc, mem_disc] at hd
    rw [sub_zero]
    zprice [hd, hx.2, hr', hp.width]
  refine ((sheet_read s o).1.price_sub_disc (sheet_read s o).2 hm mem_disc_self hd).mono ?_
  rcases o.orders with h|h
  · rw [h]; push_cast; rw [quota_two]; zprice [hp.width_hi]
  · rw [h]; push_cast; rw [quota_four]; zprice [hp.width_hi]

variable [Neck.ExpansionTheory] [NeckTheory] [FamilyTheory]

theorem seen_outer (h : Bend p X) (hp : p.Worthy) (s : Shelf p) (o : Slot) {x}
    (hx : x ∈ room p) (hx' : ExactPrice (-highWindow) (srad x)) :
    Price (quota o.order) (seen X s.val.g o x - seen X s.val.sheet o x) :=
  o.word.price_right (h.jac hp hx).price fun u hu =>
    hu ▸ outside_read hp s (h.maps hp hx) (cost_discAF hx' hp.width (h.close hp hx)) u

omit [ArcTheory] [AxK.Theory] [AFTheory] [ToolsTheory] [ZoomTheory] [FamilyTheory] in
private theorem word_both {J : K → KMat 4 4} {F : K → Slot → K}
    (hj : Both spanGap J) (hf : ∀ u, Both spanGap (fun y => F y u)) {k v}
    (hv : Slot.Word k v) :
    Both spanGap (fun y => v (J y) (F y)) := by
  induction hv with
  | slot s => exact hf s
  | sum _ ih => exact Both.sum span_gap fun i _ => ih i
  | mul i j _ ih => exact (hj.entry i j).mul ih

variable [Tip.EarTheory] [EE.Theory]

theorem token (h : Bend p X) (hp : p.Worthy) (s : Shelf p) (o : Slot) :
    Token p (quota o.order) (fun x => sight p o x (writeOn s X)) (o.read (ftn^2) s.val.sheet 0) := by
  intro n
  have ht : 0 ∈ wait := mem_disc_self
  have hj := h.both_jac hp 0 n
  have hg : Both spanGap (fun y => seen X s.val.g o (beam 0 n y)) :=
    word_both hj (h.both_read hp s ht n) o.word

  have hs : Both spanGap (fun y => seen X s.val.sheet o (beam 0 n y)) :=
    word_both hj (fun u => (h.both_send 0 n).hol_comp (sheet_read s u).1 (fun _ hy =>
      book_eq ▸ (room_sub (h.maps hp (beam_room ht hy n))).2) ⟨_, (sheet_read s u).2⟩) o.word
  refine ⟨_, hg, ?_, fun y hy _ => ?_⟩
  · rw [← Token.maker_const (o.read ..)]
    refine (Token.window hg hs (r := highWindow) (by zprice []) (by zprice []) ?_).sub_trans
      (Token.window_nook hs (.const span_gap _) hp n (fun _ _ hx => h.seen_inner hp s o hx))
    exact fun y hy hy' => h.seen_outer hp s o (beam_room ht hy n)
      (by rw [beam_rad hy.1]; exact hy'.inv)
  dsimp only
  rw [h.seen_eq hp s o (beam_room ht hy n), sub_self]
  exact .zero

end Bend

end

/-! ### Constant terms in the stationarity gauge kernel

The curvature observable vanishes at infinity on the pilot,
with a decay gain of one on top of its natural weight.
Thus its change under infinitesimal pullback has zero constant term
for gauge generators of controlled growth.
-/

open ZoomCalc hiding wide
open AxK Ext SS Neck Cal
open scoped Matrix FastAdd

section
variable [Zoom] [Tip.EarTheory]

private def fall (n : ℕ) : ℤ :=
  -(n : ℤ) - if n = 0 then 0 else 1

private def decay {w : ℝ} (hw : 0 ≤ w) : Grading Unit where
  ok n f := Ear w w 1 (fall n) (f ())
  const _ := .const _
  zero := .zero
  add h h' := h.add h'
  neg h := h.neg
  mul h h' := (h.mul h').up (tune hw) (by unfold fall; split_ifs <;> omega)
  diff hn h i := (h.D (tune hw) i).up (tune hw) (by unfold fall; split_ifs <;> omega)

variable [EarOpsTheory] [ArcTheory] {p : Pilot}

theorem ear_read (hp : p.Good) (o : Slot) :
    Ear p.width p.width 1 (-(o.order:ℤ)-1) (o.read 0 p.g) := by
  have ht := tune hp.width
  have hi : Ear p.width p.width 1 0 (fun x => (p.g x)⁻¹) := by
    simpa using ((pilot_ops hp).inv_metric.up ht (by decide : (-1:ℤ) ≤ 0)).add
      (.const (keta 4))
  have hr : (decay hp.width).Ready (fun _ => 0) (fun _ => p.g) := by
    refine ⟨(decay hp.width).zero, (pilot_ear hp).entry, hi.entry, fun i j k => ?_⟩

    refine (((pilot_ops hp).metric.entry j k).D ht i).congr ht (fun x hx => ?_)
    change difZ (fun x => p.g x j k - keta 4 j k) _ _ = difZ _ _ _
    rw [((pilot_ear hp).entry j k |>.holAt hp.width x hx).difZ_sub (.const _), difZ_const, sub_zero]
  cases o <;> exact hr.read _

private structure Float (w : ℝ) (k : ℤ) (f : KV 4 → K → K) : Prop where
  hol : ∀ x ∈ extAF w, HolAt (f x) 0
  base : Ear w w 1 (-k-1) (fun x => f x 0)
  change : Ear w w 1 (-1) (fun x => difZ (f x) 0 1)

omit [EarOpsTheory] in
private theorem float_line {w : ℝ} {k} {f : KV 4 → K} {V : Vec}
    (hw : 0 ≤ w) (hf : Ear w w 1 (-k-1) f) (hv : Ear w w 1 (k+1) V) :
    Float w k (fun x t => f (x + t • V x)) := by
  refine ⟨fun x hx => .comp (by simpa using hf.holAt hw x hx)
    (.add (.const _) (.smul .id (.const _))), by simpa, ?_⟩
  have he : Ear w w 1 (-1) (fun x => ∑ i, V x i • Cal.D i f x) :=
    .sum fun i _ => ((hv.apply i).smul (hf.D (tune hw) i)).up (tune hw) (by omega)
  refine he.congr (tune hw) fun x hx => Eq.trans ?_ (show difZ f x (V x) = _ by
    apply difZ_congr_line; simp)
  have hh := hf.holAt hw x hx
  change ∑ i, V x i • difZ f x (Pi.single i 1) = _
  simp_rw [← hh.difZ_dir_smul, ← hh.difZ_dir_sum]
  congr 1
  ext
  simp [Finset.sum_apply, Pi.single_apply]

omit [EarOpsTheory] in
private theorem float_mul {w : ℝ} {k} {f : KV 4 → K → K} {J : KV 4 → K}
    (hw : 0 ≤ w) (hf : Float w k f) (hj : Ear w w 1 k J) (a : K) :
    Float w k (fun x t => (a + t • J x) * f x t) := by
  have ha (x) : HolAt (fun t : K => a + t • J x) 0 :=
    .add (.const _) (.smul .id (.const _))
  refine ⟨fun x hx => (ha x).mul (hf.hol x hx), ?_, ?_⟩
  · simpa [smul_eq_mul] using hf.base.const_smul a
  have he := ((hj.mul hf.base).up (tune hw) (by omega)).add (hf.change.const_smul a)
  refine he.congr (tune hw) fun x hx => ?_
  have hh : difZ (fun t : K => a + t • J x) 0 1 = J x := by
    refine Eq.trans ?_ (difZ_id a (J x)); apply difZ_congr_line; simp
  dsimp only
  rw [(ha x).difZ_mul (hf.hol x hx), hh, zero_smul, add_zero, smul_eq_mul]

omit [EarOpsTheory] in
private theorem float_sum {w : ℝ} {k} {f : KV 4 → K → Fin 4 → K}
    (hw : 0 ≤ w) (hf : ∀ i, Float w k (fun x t => f x t i)) :
    Float w k (fun x t => ∑ i, f x t i) :=
  ⟨fun x hx => .sum fun i _ => (hf i).hol x hx, .sum fun i _ => (hf i).base,
    (Ear.sum fun i _ => (hf i).change).congr (tune hw) fun x hx =>
      (HolAt.difZ_sum (fun i _ => (hf i).hol x hx) _).symm⟩

theorem ear_turn (hp : p.Good) (o : Slot) {V : Vec} {J : KV 4 → KMat 4 4}
    (hv : Ear p.width p.width 1 (o.order+1) V) (hj : Ear p.width p.width 1 o.order J) :
    Ear p.width p.width 1 (-1) (fun x => difZ (turnRead p o x (V x) (J x)) 0 1) := by
  suffices ∀ v, Slot.Word o.order v → Float p.width o.order (fun x t =>
      v (1 + t • J x) (fun u => u.read 0 p.g (x + t • V x))) from (this _ o.word).change
  intro v h
  induction h with
  | slot s he => exact float_line hp.width (he ▸ ear_read hp s) hv
  | sum _ ih => exact float_sum hp.width ih
  | mul i j _ ih => exact float_mul hp.width ih (hj.entry i j) _

end

variable [Request] [Design] [Block]
variable {p : Pilot} {q r : ℝ} {k : ℤ}
variable [Neck.ExpansionTheory]

theorem Token.negative [NeckTheory] {f : KV 4 → K} (h : Ear p.width p.width 1 (-1) f) :
    Token p q f 0 := by
  intro n
  have hi := Both.id Gap.zero
  have hg := hi.smul (h.neck n)
  refine ⟨_, hg.restrict_end span_gap, ?_, fun y hy _ => ?_⟩
  · rw [maker, sub_zero]
    have hu := hg.coeff_scale span_gap (u := 1) (v := 0) (by simp)
      (by norm_num) .one .zero 0 (z := 0) .zero
    simp only [one_mul, ite_eq_left le_rfl, one_pow, one_smul] at hu
    have he : coeff 0 (fun y => y) 0 0 = 0 := by
      simpa [monom_one] using (Tate.const (1:K)).coeff_term Gap.zero 1 (k := 0)
        (.inl le_rfl) (z := 0) .zero
    rw [hu, K.log_one, add_zero, hi.coeff_zero_smul (h.neck n), he, zero_smul]
    exact .zero
  · rw [Ear.ray, one_div, neg_neg, zpow_one, smul_smul, mul_inv_cancel₀ hy.1.ne', one_smul,
        beam, sub_self]
    exact .zero

/-- Invisible to the linearized curvature target. -/
structure Blind (p : Pilot) (k : ℤ) (q : ℝ) (d : Page) : Prop where
  paid : ∃ r, Paid p.width r d
  token : ∀ o : Slot, o.order = k → Token p q (fun x => difZ (sight p o x) 0 d) 0

variable [ArcTheory] [AFTheory] [ToolsTheory]

namespace Blind

variable {d d' : Page}

omit [Neck.ExpansionTheory] in
private theorem win (hp : p.Worthy) {x} (hx : x ∈ nook p.width) (o : Slot) :
    Windowed p.width (-(4*p.width)) (sight p o x) :=
  (window_sight (width_pos hp) ⟨hp.toGood, le_rfl⟩ hx o).mono (by
    rcases o.orders with h|h <;> rw [h] <;> push_cast <;> linarith [hp.width])

theorem small (hp : p.Worthy) (hd : Paid p.width r d) (hr : q ≤ r - 4*p.width) :
    Blind p k q d :=
  ⟨⟨_, hd⟩, fun o _ => Token.zero.approx fun x hx _ => by rw [zero_sub]; zprice [(win hp hx o).price hd, hr]⟩

theorem add (h : Blind p k q d) (h' : Blind p k q d') (hp : p.Worthy) :
    Blind p k q (d + d') := by
  obtain ⟨_, hd⟩ := h.paid
  obtain ⟨_, hd'⟩ := h'.paid
  refine ⟨⟨_, (hd.mono (min_le_left ..)).add (hd'.mono (min_le_right ..))⟩, fun o ho => ?_⟩
  rw [← add_zero (0:K)]
  apply ((h.token o ho).add (h'.token o ho)).approx
  intro x hx _
  rw [(win hp hx o).add hd hd', sub_self]
  exact .zero

theorem of_sub (h : Blind p k q (d - d')) (h' : Blind p k q d') (hp : p.Worthy) :
    Blind p k q d :=
  sub_add_cancel d d' ▸ h.add h' hp

end Blind

variable [NeckTheory] [Tip.EarTheory] [ZoomTheory] [EE.Theory]

theorem Staff.blind [KCartDiff] [EarOpsTheory]
    {X : Vec} (h : Staff p.width r X) (hp : p.Worthy)
    {V : Vec} {J : KV 4 → KMat 4 4}
    (hv : Ear p.width p.width 1 (k+1) V) (hj : Ear p.width p.width 1 k J)
    (he : ∀ x ∈ nook p.width, x 0 = 0 → X x = V x ∧ Jac X x = J x) :
    Blind p k q (lie p X) := by
  have hok : Okay p p.width := ⟨hp.toGood, le_rfl⟩
  refine ⟨⟨_, h.lie_paid (width_pos hp) hok⟩, fun o ho => ?_⟩
  subst k
  refine (Token.negative (ear_turn hp.toGood o hv hj)).approx fun x hx ht => ?_
  rw [h.seen (width_pos hp) hok o hx, (he x hx ht).1, (he x hx ht).2, sub_self]
  exact .zero

/-! ### Reading a relation

Consequently stage recovery reduces to blindness of `record`
(and, at leading order, finding a gauge that carries the resolution
to full order). -/

open Tests Scroll

namespace Stage

variable [AxK.Theory] [FamilyTheory]
variable {σ : Type} [Fintype σ] {s : σ → Shelf p} {X : σ → Vec} {a : σ → K}
variable {J : Tests}

theorem recovered (h : Stage J k s X a) (hp : p.Worthy)
    (hb : Blind p k (quota k - lumen) (record s X a))
    (o : Slot) (ho : o.order = k) :
    Price (quota k - lumen) (∑ i, a i • o.read (ftn^2) (s i).val.sheet 0) := by
  have ht : Token p (quota k - lumen) (fun x => ∑ i, a i • sight p o x (settled s X i))
      (∑ i, a i • o.read (ftn^2) (s i).val.sheet 0) :=
    Token.sum fun i _ => (((h.bend i).token hp (s i) o).smul (h.pay.apply i)).mono (by
      rw [ho]; zprice [])
  rw [← sub_zero (∑ i, _)]
  exact (ht.approx (fun x hx _ => (h.test (Blind.win hp hx o)).mono
    (by zprice [hp.width_hi]))).compare (hb.token o ho) hp

theorem scaled (h : Stage J k s X a) (hp : p.Worthy)
    (hb : Blind p k (quota k - lumen) (record s X a))
    (o : Slot) (ho : o.order = k) :
    Price (life - 10^40*lumen)
      (∑ i, a i • mon (-lumen) • (o.read (ftn^2) (s i).val.sheet 0 / ftn^o.order)) := by
  have e (a b c d : K) : a • b • (c / d) = a • c * (b * d⁻¹) := by
    simp only [smul_eq_mul, div_eq_mul_inv]; ring
  simp only [e, ← Finset.sum_mul]
  have hr := h.recovered hp hb o ho
  refine (hr.mul ((Price.mon _).mul (((ExactPrice.mon life).pow _).inv.price))).mono ?_
  subst k
  rcases o.orders with e|e
  · rw [e]; push_cast; rw [quota_two]; zprice []
  rw [e]; push_cast; rw [quota_four]; zprice []

theorem first_read (h : Stage J 2 s X a) (hp : p.Worthy)
    (hb : Blind p 2 (quota 2 - lumen) (record s X a)) :
    Price (life - 10^40*lumen) (∑ i, a i • (s i).val.printInk.1) := by
  intro m n
  rw [Matrix.sum_apply]
  exact h.scaled hp hb (.four m.succ 0 n.succ 0) rfl

theorem second_read (h : Stage J 4 s X a) (hp : p.Worthy)
    (hb : Blind p 4 (quota 4 - lumen) (record s X a)) :
    Price (life - 10^40*lumen) (∑ i, a i • (s i).val.printInk.2) := by
  intro u v m n
  rw [Finset.sum_apply, Finset.sum_apply, Matrix.sum_apply]
  exact h.scaled hp hb (.six u.succ v.succ m.succ 0 n.succ 0) rfl

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy
