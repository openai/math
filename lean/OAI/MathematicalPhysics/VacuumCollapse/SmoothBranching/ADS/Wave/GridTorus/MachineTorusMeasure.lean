module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Sparse torus theory: groundwork

Here we set up Haar integration for the hyperfinite phase variables. We
implement it by a grid rule, taking advantage of exact flatness in K: the
mesh is flat so we can label a permutation of the grid by any translation!

Also the dot product, and the basic Fourier coefficient calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.GridTorus

set_option autoImplicit false

public section
noncomputable section

section

open Ultra ZoomCalc Phase TorusAPI
open scoped ComplexConjugate
open Classical

/-! ## Phase boxes -/

section

variable [Request] [Design] [Block] [Loom]

/-- Feed an array the rounded input. -/
@[expose] def node (g : ℕ → Clr → ℝ) (x : ℝ) := g (round x).toNat

theorem reads_node {θ : Phase} {g : Hy (ℕ → Clr → ℝ)}
    (h : Site.Ticks θ g) : Reads θ (node g) :=
  fun _ _ hx => h.modelsOn (Set.mem_univ _) hx

omit [Loom] in
theorem read_Icc {a b : K} {x y z : Hy ℝ} (hx : Reads a x) (hy : Reads b y)
    (hz : Ev (z ∈ Set.Icc x y)) : ∃ t ∈ Set.Icc a b, Reads t z := by
  have m := (hy.sub hx).moderate.of_bound (.of_le
    (hz.mono fun h => sub_nonneg.mpr h.1) (hz.mono fun h => sub_le_sub h.2 le_rfl))
  have mz : Moderate z := by simpa using m.add hx.moderate
  obtain ⟨t, ht⟩ := mz.exists_value
  exact ⟨t, ⟨hx.le ht (hz.mono And.left), ht.le hy (hz.mono And.right)⟩, ht⟩

theorem read_node_box {p : Site → Clr → K → Prop} (g : Hy (ℕ → Clr → ℝ))
    (h : ∀ i c, ∃ t, p i c t ∧ Reads t (g i.tick c)) :
    ∃ θ : Phase, (∀ i c, p i c (θ i c)) ∧ Reads θ (node g) := by
  choose f hf hr using h
  have ht : Site.Ticks f g := fun i c => hr i c
  exact ⟨⟨f, ht.lifts⟩, hf, reads_node ht⟩

theorem boxes [GenericTheory] (a b : Phase) :
    CompactZ {θ : Phase | ∀ i c, θ i c ∈ Set.Icc (a i c) (b i c)} := by
  by_cases h : ∀ i c, a i c ≤ b i c
  swap
  · convert (CompactZ.empty (α := Phase))
    exact Set.eq_empty_iff_forall_notMem.mpr fun θ hθ => h fun i c => (hθ i c).1.trans (hθ i c).2
  obtain ⟨x, hx⟩ := Site.lifts_iff_ticks.mp a.lifts
  obtain ⟨y, hy⟩ := Site.lifts_iff_ticks.mp b.lifts
  let r : Hy ((ℕ → Clr → ℝ) → ℕ → Clr → ℝ) :=
    fun g n c => max (x n c) (min (y n c) (g n c))
  refine ⟨Set.range (fun g => node (r g)), ?_, ?_⟩
  · intro z hz
    obtain ⟨g, hg⟩ := ev_exists.mp hz
    have rd (i : Site) (c) : ∃ t ∈ Set.Icc (a i c) (b i c), Reads t (r g i.tick c) := by
      rw [← max_eq_right (h i c)]
      exact read_Icc (hx i c) ((hx i c).max (hy i c)) (.of_forall
        ⟨le_max_left .., max_le_max le_rfl (min_le_left ..)⟩)
    obtain ⟨θ, hθ, hr⟩ := read_node_box _ rd
    exact ⟨θ, hθ, hr.congr hg⟩
  · intro θ hθ
    obtain ⟨g,hg⟩ := Site.lifts_iff_ticks.mp θ.lifts
    refine ⟨_, .of_forall ⟨g,rfl⟩, reads_node (fun i c => ?_)⟩
    simpa [(hθ i c).1,(hθ i c).2] using (hx i c).max ((hy i c).min (hg i c))

end

/-! ## Haar grid -/

@[expose] def ray {n : ℕ} (a : Fin n) : ℝ := (a.val : ℝ) / n

theorem ray_mem {n : ℕ} (a : Fin n) : ray a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold ray; positivity,
    div_le_one_of_le₀ (Nat.cast_le.mpr a.isLt.le) (by positivity)⟩

theorem ray_shift {n : ℕ} [NeZero n] (t : ℝ) :
    ∃ b : Fin n, ∀ a : Fin n, ∃ k : ℤ,
      k - (ray (a+b) - (ray a + t)) ∈ Set.Icc (0 : ℝ) (1 / n) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h := mul_nonneg (Int.fract_nonneg t) hp.le
  let b : Fin n := ⟨⌊Int.fract t * n⌋₊, (Nat.floor_lt h).mpr
    (mul_lt_of_lt_one_left hp (Int.fract_lt_one _))⟩
  refine ⟨b, fun a => ?_⟩
  have add : ∃ k : ℤ, ray (a+b) = ray a + ray b + k := by
    simp only [ray, Fin.val_add_eq_ite]
    split
    · refine ⟨-1, ?_⟩
      rw [Nat.cast_sub ‹_›]; push_cast; field_simp; ring
    · exact ⟨0, by simp [add_div]⟩
  obtain ⟨k, hk⟩ := add
  have lo : ray b ≤ Int.fract t := (div_le_iff₀ hp).mpr (Nat.floor_le h)
  have hi : Int.fract t < ray b + 1 / n := by
    rw [ray, ← add_div]
    exact (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)
  exact ⟨k - ⌊t⌋, by push_cast; constructor <;> linarith [Int.floor_add_fract t]⟩

theorem reads_tau [Zoom] : Reads (2*K.pi) (2*Real.pi) :=
  (Reads.ofNat 2).mul Reads.pi_const

def m [Zoom] : Hy ℕ := ⌈(stepR Zoom.big)⁻¹⌉₊
@[expose] def n [Zoom] : Hy ℕ := m+1

instance [Zoom] [UIdx] : NeZero n := inferInstanceAs (NeZero (m+1))

theorem mesh [Zoom] : Flat (1 / (n:ℝ)) := by
  -- As in Solve.Cluster.
  apply flat_iff.mpr
  intro p
  filter_upwards [Zoom.huge.one_lt, Zoom.huge p (.const _)] with i h hp
  have : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [abs_of_pos (by positivity)]
  have : 1 / (n:ℝ) ≤ stepR Zoom.big := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← inv_le_iff_one_le_mul₀ (stepR_pos _)]
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_succ _))
  exact this.trans_lt (Real.rpow_lt_rpow_of_exponent_lt h (neg_lt_neg hp))

section

variable [Request] [Design] [Block] [Loom]

abbrev G : Hy Type := Fin (Site.stop+1) → Clr → Fin n

@[expose] def tick [UIdx] (i : ℕ) : Fin (Site.stop+1) :=
  ⟨min i Site.stop, Nat.lt_succ_of_le (min_le_right ..)⟩

@[expose] def row [UIdx] (g : G) (i : ℕ) (c : Clr) : ℝ :=
  2 * Real.pi * ray (g (tick i) c)

@[expose] def At (g : ∀ [UIdx], G) (θ : Phase) : Prop := Reads θ (node (row g))

theorem hit (g : ∀ [UIdx], G) : ∃ θ ∈ cube, At g θ := by
  apply read_node_box (p := fun _ _ t => t ∈ Set.Icc 0 (2*K.pi))
  intro i c
  apply read_Icc Reads.zeroK reads_tau
  apply Ev.of_forall
  intro _
  have h := ray_mem (g (tick i.tick) c)
  exact ⟨mul_nonneg Real.two_pi_pos.le h.1, mul_le_of_le_one_right Real.two_pi_pos.le h.2⟩

theorem at_zero : At 0 0 := reads_node fun _ _ => Reads.zeroK.congr
  (.of_forall (by simp [row, ray]))

theorem turn {g : ∀ [UIdx], G} {θ : Phase} (h : At g θ) (i : Site) (c : Clr) :
    Reads (θ i c / (2*K.pi)) (ray (g (tick i.tick) c)) := by
  have hrow : Reads (θ i c) (row g i.tick c) :=
    (h (i.reads_tick) c).congr (.of_forall (by simp [node]))
  apply (hrow.div reads_tau (mul_ne_zero two_ne_zero K.pi_pos.ne')).congr
  exact .of_forall (mul_div_cancel_left₀ _ Real.two_pi_pos.ne')

/-- A translation can be implemented by a permutation of the grid,
modulo periods. -/
theorem shift (φ : Phase) :
    ∃ b : ∀ [UIdx], G, ∀ (a : ∀ [UIdx], G) θ ψ, At a θ → At (a+b) ψ →
      ∃ k : Phase, Label k ∧ (θ+φ) + (2*K.pi) • k = ψ := by
  let c := (2*K.pi)⁻¹
  have hn : 2*K.pi ≠ 0 := mul_ne_zero two_ne_zero K.pi_pos.ne'
  obtain ⟨f,hf⟩ := Site.lifts_iff_ticks.mp (c • φ).lifts
  let b : ∀ [UIdx], G := fun i j => (ray_shift (n := n) (f i j)).choose
  refine ⟨b, fun a θ ψ ha hab => ⟨c • (ψ - (θ+φ)), fun i j => ?_, by
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul, add_sub_cancel]⟩⟩
  let err : Hy ℝ := ray (a (tick i.tick) j + b (tick i.tick) j) -
    (ray (a (tick i.tick) j) + f (tick i.tick) j)
  have f' := (hf i j).congr (show Ev (f i.tick j = f (tick i.tick) j) from
    i.tick_le_stop.mono fun h => by simp [tick, h])
  have rd : Reads ((c • (ψ - (θ+φ))) i j) err := by
    simpa only [div_eq_inv_mul, smul_apply, sub_apply, add_apply, Pi.smul_apply,
      Pi.sub_apply, Pi.add_apply, smul_eq_mul, mul_sub, mul_add] using
      (turn hab i j).sub ((turn ha i j).add f')
  have he : Ev (∃ k : ℤ, k - err ∈ Set.Icc (0:ℝ) (1 / n)) :=
    .of_forall ((ray_shift (n := n) _).choose_spec _)
  obtain ⟨k,hk⟩ := ev_exists.mp he
  exact ⟨k, rd.of_flat (mesh.of_bound (.of_le (hk.mono And.left) (hk.mono And.right)))⟩

theorem reduce (φ : Phase) : ∃ k, Label k ∧ φ + (2*K.pi) • k ∈ cube := by
  obtain ⟨b, hb⟩ := shift φ
  obtain ⟨θ,hθ,r⟩ := hit (0+b)
  obtain ⟨k,hk,rfl⟩ := hb _ _ _ at_zero r
  exact ⟨k,hk, by simpa only [zero_add] using hθ⟩

end

/-! ## Price properties -/

section

variable [Request] [Design] [Block] [Loom]

theorem complete : PriceComplete Phase := by
  refine ⟨fun {f} h => ?_⟩
  obtain ⟨g,hg⟩ := PriceComplete.complete (f := fun n => (f n).val) h
  have l : Lifts g := .limit fun p =>
    let ⟨n,hn⟩ := (hg p).exists
    ⟨_, (f n).lifts, fun i _ => hn i⟩
  exact ⟨⟨g,l⟩, hg⟩

theorem exists_cube {A : Type} {f : Phase → A} (h : Per f) (θ) : ∃ φ ∈ cube, f θ = f φ :=
  let ⟨_,hk,hc⟩ := reduce θ
  ⟨_, hc, (h _ _ hk).symm⟩

variable [GenericTheory]

theorem tester :
    ∃ m : Phase → Site, Lifts (fun θ : Phase => Cart.size (θ (m θ))) ∧
      ∀ (θ : Phase) p, Price p (θ (m θ)) → Price p θ := by
  choose m _ hm using fun θ : Phase =>
    Site.compact.exists_isMaxOn ⟨0,trivial⟩ (θ.lifts.post Cart.lifts_size)
  refine ⟨m, ?_, fun θ p h i =>
    Cart.price_size.mp ((Cart.price_size.mpr h).of_le (Cart.size_nonneg _) (hm θ (Set.mem_univ i)))⟩
  exact LiftsOn.maxOn ((lifts_eval.restrict _).post Cart.lifts_size)
    Site.compact (fun θ _ => ⟨⟨_,trivial,rfl⟩, by rintro _ ⟨i,hi,rfl⟩; exact hm θ hi⟩)

theorem testSize : ∃ g : Phase → K, Lifts g ∧ ∀ θ p, Price p (g θ) ↔ Price p θ :=
  let ⟨_,hl,hm⟩ := tester
  ⟨_, hl, fun θ p => Cart.price_size.trans ⟨hm θ p, fun h => h _⟩⟩

theorem cubeK : CompactZ cube := boxes 0 (Phase.const (fun _ => _))

end

theorem space [GenericTheory] : SpaceTheory where
  priceComplete := complete
  exists_cube := exists_cube
  reduce := reduce
  box_compact := boxes
  cube_compact := cubeK
  exists_size := testSize
  priceFinite := ⟨fun θ =>
    let ⟨g,_,hg⟩ := testSize
    let ⟨p,hp⟩ := exists_price (g θ)
    ⟨p,(hg _ _).mp hp⟩⟩
  high_iff := ⟨fun ⟨q,hq,h⟩ i => ⟨q,hq,h i⟩, fun h =>
    let ⟨m,_,hm⟩ := tester
    let ⟨q,hq,h⟩ := h (m _)
    ⟨q,hq,hm _ _ h⟩⟩
  exists_price := fun per lifts =>
    let ⟨p,hp⟩ := cubeK.exists_price_image (lifts.restrict _)
    ⟨p, fun θ => by obtain ⟨_,h,e⟩ := exists_cube per θ; rw [e]; exact hp _ h⟩
  exists_price_compact := fun hs =>
    let ⟨_,hl,hg⟩ := testSize
    let ⟨p,hp⟩ := hs.exists_price_image (hl.restrict _)
    ⟨p, fun _ h => (hg _ _).mp (hp _ h)⟩
  exists_compact := fun p =>
    let ⟨q,hq⟩ := exists_lt p
    ⟨_, boxes (Phase.const fun _ => -mon q) (Phase.const fun _ => mon q),
      fun _ h i j => abs_le.mp (((h i j).high hq).abs_lt_mon.le)⟩

/-! ## Pairing -/

namespace D

variable [Request] [Design] [Block] [Loom]

@[expose] def pair (k θ : Phase) : Site → K := fun i => ∑ c, k i c * θ i c

theorem lifts (k θ : Phase) : Lifts (pair k θ) :=
  .sum (fun c _ => (k.lifts.apply c).mul (θ.lifts.apply c))

theorem price {p q} {k θ : Phase} (hk : Price p k) (hθ : Price q θ) (i) :
    Price (p+q) (pair k θ i) := .sum fun c _ => (hk i c).mul (hθ i c)

@[expose] def d (k θ : Phase) : K := integralZ siteZ (pair k θ)

theorem dz (k) : d k 0 = 0 := by unfold d pair; simp [integralZ_zero]

theorem da (k θ φ) : d k (θ+φ) = d k θ + d k φ := by
  unfold d pair; simp [mul_add, Finset.sum_add_distrib, integralZ_add]

variable [SiteTheory]

theorem ds (k i w) : d k (single i w) = ∑ c, k i c * w c := by
  rw [d, siteZ_single i]
  · simp [pair]
  · intro j hj
    simp [pair, single_ne hj]

theorem dl : Lifts (Function.uncurry d) := by
  refine liftsOn_siteZ (f := fun p : Phase × Phase => pair p.1 p.2) ?_
  exact .sum fun c _ =>
    (((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post lifts_eval).apply c).mul
      (((LiftsOn.id.fst.snd.pair LiftsOn.id.snd).post lifts_eval).apply c)

theorem df (k θ : Phase) : k.dot θ = d k θ := by
  have h : Dot.Primitive k (d k) :=
    ⟨((LiftsOn.const k).pair .id).post dl, dz k, fun _ _ _ => by rw [da, ds]⟩
  have g := dot_spec k ⟨_, h⟩
  have e := const_of_single (g.1.sub h.1) (by
    intro φ i w
    rw [g.2.2, h.2.2, add_sub_add_right_eq_sub]) θ 0
  simpa only [g.2.1, h.2.1, sub_zero, sub_eq_zero] using e

theorem l : Lifts (Function.uncurry dot) := dl.congr (fun _ _ => (df ..).symm)

theorem arc [IntegrationTheory] {k θ : K → Phase} (hk : Arc k) (ht : Arc θ) :
    Arc (fun t => (k t).dot (θ t)) := by
  simp only [df, d]
  exact arc_integralZ (fun i _ => Arc.sum fun c _ => (hk i c).mul (ht i c))
    (fun _ _ => (lifts _ _).integrableZ _)

theorem sym (k θ : Phase) : k.dot θ = θ.dot k := by
  simp only [df, d]
  exact integralZ_congr fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm ..

@[expose] def lin (k : Phase) : Phase →ₗ[K] K where
  toFun := k.dot
  map_add' _ _ := by simp only [df, da]
  map_smul' c θ := by
    change _ = c * _
    rw [df, df, d, d, ← integralZ_const_mul]
    exact integralZ_congr fun i _ => by
      rw [pair, pair, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem ds' (k : Phase) i w : k.dot (single i w) = ∑ c, k i c * w c :=
  (df ..).trans (ds ..)

theorem sd i w (θ : Phase) : (single i w).dot θ = ∑ c, w c * θ i c :=
  (sym ..).trans ((ds' ..).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..))

theorem rdzero (a : Phase) : dot a 0 = 0 :=
  map_zero (lin a)

theorem rwzero (a : Phase) : wave a 0 = 1 := by
  simp only [wave, rdzero, KC.phase_zero]

theorem rdadd (a b c : Phase) : dot a (b+c) = dot a b + dot a c :=
  map_add (lin a) b c

theorem rwadd (a b c : Phase) : wave a (b+c) = wave a b * wave a c := by
  simp only [wave, rdadd, KC.phase_add]

theorem rdneg (a b : Phase) : dot a (-b) = -dot a b :=
  map_neg (lin a) b

theorem rwneg (a b : Phase) : wave a (-b) = (wave a b)⁻¹ := by
  simp only [wave, rdneg, KC.phase_neg]

theorem rdsub (a b c : Phase) : dot a (b-c) = dot a b - dot a c :=
  map_sub (lin a) b c

theorem rwsub (a b c : Phase) : wave a (b-c) = wave a b / wave a c := by
  simp only [wave, rdsub, KC.phase_sub]

theorem rdsmul (r : K) (a b : Phase) : dot a (r • b) = r * dot a b :=
  map_smul (lin a) r b

theorem ldzero (a : Phase) : dot 0 a = 0 := by
  rw [sym 0, rdzero]

theorem lwzero (a : Phase) : wave 0 a = 1 := by
  simp only [wave, ldzero, KC.phase_zero]

theorem ldadd (b c a : Phase) : dot (b+c) a = dot b a + dot c a := by
  rw [sym (b+c), sym b, sym c, rdadd]

theorem lwadd (b c a : Phase) : wave (b+c) a = wave b a * wave c a := by
  simp only [wave, ldadd, KC.phase_add]

theorem ldneg (b a : Phase) : dot (-b) a = -dot b a := by
  rw [sym (-b), sym b, rdneg]

theorem lwneg (b a : Phase) : wave (-b) a = (wave b a)⁻¹ := by
  simp only [wave, ldneg, KC.phase_neg]

theorem ldsub (b c a : Phase) : dot (b-c) a = dot b a - dot c a := by
  rw [sym (b-c), sym b, sym c, rdsub]

theorem lwsub (b c a : Phase) : wave (b-c) a = wave b a / wave c a := by
  simp only [wave, ldsub, KC.phase_sub]

theorem ldsmul (r : K) (b a : Phase) : dot (r • b) a = r * dot b a := by
  rw [sym (r • b), sym b, rdsmul]

variable {k : Phase}

theorem int {l} (hk : Label k) (hl : Label l) : IntK (k.dot l) := by
  rw [df]
  refine intK_siteZ (lifts ..) (fun i => Finset.sum_induction _ IntK (fun _ _ => IntK.add)
    .zero (fun c _ => (hk i c).mul (hl i c)))

theorem per (hk : Label k) : Per (wave k) := by
  intro θ l hl
  rw [rwadd, mul_eq_left₀ (wave_ne_zero _ _), wave, rdsmul]
  exact (KC.wave_eq_one_iff.mpr (int hk hl))

theorem spike (k : Phase) i c t :
    k.dot (single i (Pi.single c t)) = k i c * t := by
  simp [ds', Pi.single_apply]

theorem label (hp : Per (wave k)) : Label k := by
  intro i c
  have h : IntWord (Pi.single c 1) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  have e := hp 0 _ (Label.single i h)
  rw [rwzero, zero_add, wave, rdsmul, spike, mul_one] at e
  exact KC.wave_eq_one_iff.mp e

theorem probe {i} : (∀ w, k.wave (single i w) = 1) ↔ k i = 0 := by
  constructor
  · intro h
    refine funext fun c => by_contra fun hne => ?_
    have e := h (Pi.single c (K.pi / k i c))
    rw [wave, spike, mul_div_cancel₀ _ hne, KC.phase_pi] at e
    norm_num at e
  · intro h w
    simp [wave, ds', h]

theorem inj : Function.Injective wave := by
  intro k l h
  apply sub_eq_zero.mp
  exact Phase.ext fun _ => probe.mp fun _ => by rw [lwsub, h, div_self (wave_ne_zero _ _)]

theorem deck_wave i w :
    (single i w).wave deck = KC.wave ((∑ c, w c) / 2) := by
  simp only [deck, wave, rdsmul, sd, const_apply, mul_one, KC.wave]
  congr 1
  ring

theorem odd i w : Red (single i w) ↔ OddWord w := by
  have e : KC.wave (1/2) = -1 := by
    rw [KC.wave, show 2 * K.pi * (1/2) = K.pi by ring, KC.phase_pi]
  rw [Red, deck_wave, ← e, KC.wave_eq_wave_iff, OddWord, sub_div]

theorem red (h : Label k) : Red k ↔ k.wave deck ≠ 1 := by
  have e := (per h).deck_twice 0
  rw [rwzero, zero_add, rwadd, ← sq, sq_eq_one_iff] at e
  exact ⟨fun h => (show k.wave deck = -1 from h).trans_ne (by norm_num), e.resolve_left⟩

theorem sparse {n} {p q} {θ : Phase} (h : AtMost n k)
    (hk : Price p k) (hθ : Price q θ) : Price (p+q) (k.dot θ) := by
  obtain ⟨s, _, hs⟩ := h
  rw [df, d, siteZ_of_support s]
  · exact .sum (fun _ _ => price hk hθ _)
  · intro i hi
    have : k i = 0 := by_contra fun h => hi (hs i h)
    simp [pair, this]

theorem order {n} (h : AtMost n k) : Order n (wave k) := by
  obtain ⟨s, h, hs⟩ := h
  apply Order.of_depends h
  intro θ φ he
  simp only [wave, df, d]
  refine congrArg _ (integralZ_congr fun i _ => ?_)
  by_cases hi : k i = 0
  · simp [pair, hi]
  · simp only [pair, he i (hs i hi)]

end D

open D in
theorem characters [SiteTheory] [IntegrationTheory] [ElemTheory] : DotTheory where
  dot_def := df
  lifts_dot := D.l
  dot_comm := sym
  dot_single := ds'
  single_dot := sd
  price_dot := fun hk ht => by rw [df]; exact price_siteZ (lifts ..) (price hk ht)
  arc_dot := arc
  lifts_wave := D.l.phase
  dot_zero := rdzero
  wave_zero := rwzero
  dot_add := rdadd
  wave_add := rwadd
  dot_neg := rdneg
  wave_neg := rwneg
  dot_sub := rdsub
  wave_sub := rwsub
  dot_smul := rdsmul
  zero_dot := ldzero
  zero_wave := lwzero
  add_dot := ldadd
  add_wave := lwadd
  neg_dot := ldneg
  neg_wave := lwneg
  sub_dot := ldsub
  sub_wave := lwsub
  smul_dot := ldsmul
  per_wave_iff := ⟨label, per⟩
  per_wave := per
  wave_injective := fun h => inj h
  wave_single_eq_one := probe
  single_wave_deck_one := by intros; rw [deck_wave, KC.wave_eq_one_iff, EvenWord]
  red_single := odd _ _
  red_iff := red
  dot_int := int
  dot_price := sparse
  order_wave := order
  arc_wave := fun h hk ha ht => (arc (fun i c => Arc.const _) ha).phase fun t he => by
    rw [← rdsub]
    simpa only [neg_add_cancel] using sparse h hk (ht t he)

/-! ## Haar invariance -/

namespace H

variable [Request] [Design] [Block] [Loom]

@[expose] def q : Hy (Rule (ℝ → Clr → ℝ)) where
  Index := G
  indices := Finset.univ
  x a := node (row a)
  weight _ := (Fintype.card G : ℝ)⁻¹

theorem cardPos [UIdx] : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos

theorem mass [UIdx] : Rule.mass q = 1 := by simp [q, Rule.mass]

theorem valid : Rule.Valid cube q where
  signed := .of_forall (.inl fun _ _ => inv_nonneg.mpr cardPos.le)
  nodes {x} hx := by
    have : Ev (∃ g : G, node (row g) = x) :=
      hx.mono fun ⟨g,_,e⟩ => ⟨g,e⟩
    obtain ⟨g,hg⟩ := ev_exists'.mp this
    obtain ⟨θ,hθ,hr⟩ := hit g
    exact ⟨_,hθ,Reads.congr hr hg⟩
  mass := by simp only [mass]; exact .const _

theorem compare [UIdx] (f g : (ℝ → Clr → ℝ) → ℝ) (b : G) :
    ∃ a : G, |Rule.eval q f - Rule.eval q g| ≤
      |f (node (row a)) - g (node (row (a+b)))| := by
  simp only [Rule.eval, q, smul_eq_mul, ← Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight b) (fun a => g (node (row a))),
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr cardPos)]
  let z := (fun a => f (node (row a)) - g (node (row (a+b))))
  have h : ∑ _a : G, (Fintype.card G : ℝ)⁻¹ * |∑ a, z a| ≤ ∑ a, |z a| := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ cardPos.ne']
    exact Finset.abs_sum_le_sum_abs ..
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨a,ha⟩

variable [GenericTheory] [SpaceTheory]

theorem spec : IsHaar haar := by
  have hs := valid.samples
  refine MeasureZ.choose_spec
    ⟨_, rfl, ⟨cube_compact, _, hs⟩, hs.mass.eq .one (.of_forall mass), ?_⟩
  intro f hf hp φ
  obtain ⟨b,hb⟩ := shift φ
  obtain ⟨F,hF⟩ := ((LiftsOn.id.add (.const φ)).post hf).restrict cube
  obtain ⟨g,hg⟩ := hf.restrict cube
  apply ((hs.reads_k hF).flat_sub_iff (hs.reads_k hg)).mp
  obtain ⟨a,ha⟩ := ev_exists'.mp (Ev.of_forall (compare F g b))
  obtain ⟨θ,hθ,hr⟩ := hit a
  obtain ⟨ψ,hψ,hr'⟩ := hit (a+b)
  obtain ⟨k,hk,e⟩ := hb a θ ψ hr hr'
  have he : f (θ+φ) = f ψ := (hp _ _ hk).symm.trans (congrArg f e)
  exact (((hF hθ hr).flat_sub_iff (hg hψ hr')).mpr he).of_bound (.of_abs_le ha)

local instance finite : haar.Finite := spec.finite

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem const (x : A) : (∫ᶻ _, x ∂haar) = x := by rw [integralZ_const, spec.mass, one_smul]

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : Phase → A}

theorem translate (hf : Lifts f) (hp : Per f) (φ) :
    (∫ᶻ θ, f (θ+φ) ∂haar) = integralZ haar f := by
  refine Cart.coord.injective (funext fun i => ?_)
  rw [Cart.coord_integralZ, Cart.coord_integralZ]
  exact spec.invariant (hf.coord.apply i) (hp.comp fun x => Cart.coord x i) _

theorem comp {g : Phase → Phase} (hg : Lifts g) (ha : ∀ θ φ, g (θ + φ) = g θ + g φ)
    (hs : Function.Surjective g) (hf : Lifts f) (hp : Per f) (hp' : Per (fun θ => f (g θ))) :
    (∫ᶻ θ, f (g θ) ∂haar) = integralZ haar f := by
  rw [← const (∫ᶻ θ, f (g θ) ∂haar), ← const (integralZ haar f)]
  calc
    _ = ∫ᶻ φ, (∫ᶻ θ, f (φ + g θ) ∂haar) ∂haar := by
      refine integralZ_congr fun φ _ => ?_
      obtain ⟨ψ,rfl⟩ := hs φ
      exact (translate (hg.post hf) hp' ψ).symm.trans
        (integralZ_congr fun _ _ => by rw [ha, add_comm])
    _ = _ := (integralZ_swap_finite
        ((LiftsOn.id.fst.add (LiftsOn.id.snd.post hg)).post hf)).trans
      (integralZ_congr fun _ _ => translate hf hp _)

theorem vanish [DotTheory] {k} (hk : Label k) (hne : k ≠ 0) :
    integralZ haar (wave k) = 0 := by
  by_contra h
  refine hne (wave_injective (funext fun φ => ?_))
  have hw : Lifts (wave k) := ((LiftsOn.const k).pair .id).post lifts_wave
  rw [zero_wave, ← mul_eq_left₀ h, ← integralZ_mul_const_c]
  exact (integralZ_congr fun _ _ => (wave_add ..).symm).trans (translate hw hk.per_wave φ)

end H

theorem per_reflect [Request] [Design] [Block] [Loom] {A : Type} {f : Phase → A}
    (h : Per f) : Per (fun θ => f (-θ)) := by
  intro θ k hk; dsimp only; rw [neg_add, ← smul_neg]; exact h _ _ hk.neg

attribute [local instance] H.finite in
theorem measure [GenericTheory] [SpaceTheory] [DotTheory] : HaarTheory where
  haar_finite := H.finite
  haar_mass := H.spec.mass
  haar_pos := pos_of_mass_nonneg (by rw [H.spec.mass]; exact zero_le_one)
  haar_const := H.const
  haar_translate := H.translate
  haar_comp := H.comp
  haar_neg := fun hf hp => H.comp LiftsOn.id.neg neg_add (fun x => ⟨_,neg_neg x⟩) hf hp
    (per_reflect hp)
  price_haar := fun hf hp => by
    simpa only [zero_add] using price_integralZ_finite
      (show Price 0 haar.mass from H.spec.mass.symm ▸ Price.one) (hf.restrict _) (fun _ _ => hp _)
  haar_wave_of_ne := H.vanish

/-! ## Complex and real probes -/

section
variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Complex-valued linear probe of a real coordinate. -/
@[expose] def probe (i : Cart.Index A) : A →ₗ[K] KC :=
  (Algebra.linearMap K KC).comp ((LinearMap.proj i).comp Cart.coord.toLinearMap)

theorem probe_ext {x y : A} (h : ∀ e : A →ₗ[K] KC, e x = e y) : x = y :=
  Cart.coord.injective (funext fun i => KC.ofK_injective (h (probe i)))

@[expose] def bar : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add _
  map_smul' c z := by simp [KC.smul_def]

variable [Module KC A] [IsScalarTower K KC A]

omit [Prices A] [Arcs A] [Cart A] in
theorem ofK_smul (c : K) (x : A) : (c:KC) • x = c • x := algebraMap_smul KC _ _

/-- Complex-linear part of a real-linear probe, doubled. -/
@[expose] def plus (e : A →ₗ[K] KC) : A →ₗ[KC] KC where
  toFun x := e x - KC.I * e (KC.I • x)
  map_add' _ _ := by simp only [map_add, smul_add, mul_add]; abel
  map_smul' z x := by
    change e (z • x) - KC.I * e (KC.I • (z • x)) = z * _
    rw [smul_comm KC.I z, ← KC.re_add_im z]
    simp only [add_smul, mul_smul, ofK_smul]
    rw [smul_smul KC.I, KC.I_mul_I, neg_one_smul]
    simp only [map_add, map_smul, map_neg, KC.smul_def]
    linear_combination (z.im : KC) * e (KC.I • x) * KC.I_mul_I

omit [Prices A] [Arcs A] [Cart A] in
theorem plus_bar (e : A →ₗ[K] KC) (x) :
    (2 : KC) • e x = plus e x + conj (plus (bar.comp e) x) := by
  change 2 * _ = (_ - _) + conj (conj (e x) - KC.I * conj _)
  rw [map_sub, map_mul, KC.conj_I, starRingEnd_self_apply, starRingEnd_self_apply]
  ring

theorem complex_ext {x y : A} (h : ∀ e : A →ₗ[KC] KC, e x = e y) : x = y := by
  refine probe_ext fun e => mul_left_cancel₀ (show (2 : KC) ≠ 0 from two_ne_zero) ?_
  change (2 : KC) • e x = (2 : KC) • e y
  rw [plus_bar, plus_bar, h (plus e), h (plus (bar.comp e))]

theorem re_plus_probe (i : Cart.Index A) (x : A) :
    (plus (probe i) x).re = Cart.coord x i := by
  change ((Cart.coord x i : KC) - KC.I * (Cart.coord _ i : KC)).re = _
  simp

end

/-! ## Coefficients -/

section
variable [Request] [Design] [Block] [Loom]

theorem priceWave (k θ : Phase) : Price 0 (k.wave θ) := Price.phase _

theorem waveL [DotTheory] (k : Phase) : Lifts (wave k) :=
  ((LiftsOn.const k).pair .id).post lifts_wave

theorem waveBar [DotTheory] (k θ : Phase) :
    conj (k.wave θ) = (-k).wave θ := by simp [wave, neg_dot]

namespace C

theorem signal_k {f : Phase → K} {k} :
    Signal f k ↔ coeff (fun θ => (f θ : KC)) k ≠ 0 := by
  refine ⟨?_, fun h => ⟨Algebra.linearMap K KC,h⟩⟩
  rintro ⟨e, he⟩ h
  refine he ((coeff_congr (g := fun θ => (f θ : KC) • e 1) (fun θ _ => ?_) k).trans ?_)
  · dsimp only; rw [ofK_smul, ← map_smul, smul_eq_mul, mul_one]
  · rw [coeff_smul_const, h, zero_smul]

variable [DotTheory]

theorem barCoeff (f : Phase → KC) k :
    coeff (fun θ => conj (f θ)) k = conj (coeff f (-k)) := by
  simp only [coeff, neg_neg, conj_integralZ, smul_eq_mul, map_mul, waveBar]

theorem turnSignal {A : Type} [AddCommGroup A] [Module K A] {f : Phase → A} {k}
    (h : Signal f k) : Signal f (-k) := by
  obtain ⟨e,h⟩ := h
  refine ⟨bar.comp e, show coeff (fun θ => conj (e (f θ))) (-k) ≠ 0 from ?_⟩
  rw [barCoeff, neg_neg]
  exact (map_ne_zero _).mpr h

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Module KC A]

theorem modulate (f : Phase → A) a k :
    coeff (fun θ => a.wave θ • f θ) k = coeff f (k-a) :=
  integralZ_congr fun θ _ => by rw [show -(k-a) = -k+a by abel, add_wave, smul_smul]

theorem zero (f : Phase → A) : coeff f 0 = integralZ haar f := by
  simp [coeff, zero_wave]

variable [IsScalarTower K KC A]

omit [DotTheory] in
theorem of_coeff {f : Phase → A} {k} (h : coeff f k ≠ 0) : Signal f k := by
  by_contra g
  refine h (complex_ext fun e => ?_)
  rw [map_zero, map_coeff]
  exact by_contra fun ne => g ⟨e.restrictScalars K,ne⟩

theorem sig {f : Phase → A} {k} :
    Signal f k ↔ coeff f k ≠ 0 ∨ coeff f (-k) ≠ 0 := by
  refine ⟨?_, Or.rec of_coeff (fun h => neg_neg k ▸ turnSignal (of_coeff h))⟩
  rintro ⟨e,he⟩
  by_contra! h
  refine he ((smul_eq_zero.mp ?_).resolve_left (show (2:KC) ≠ 0 from two_ne_zero))
  rw [← coeff_smul]
  simp only [plus_bar, coeff_add, barCoeff, ← map_coeff, h.1, h.2, map_zero, add_zero]

variable [HaarTheory]

theorem const (x : A) {k} (hk : Label k) :
    coeff (fun _ => x) k = if k = 0 then x else 0 := by
  split
  · rw [‹k = _›, zero, haar_const]
  · rw [coeff, integralZ_csmul_const, haar_wave_of_ne hk.neg (neg_ne_zero.mpr ‹_›), zero_smul]

theorem char {a k} (ha : Label a) (hk : Label k) :
    coeff (wave a) k = if a = k then 1 else 0 := by
  simpa only [smul_eq_mul, mul_one, sub_eq_zero, eq_comm] using
    (modulate (fun _ => (1 : KC)) a k).trans (const _ (hk.sub ha))

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : Phase → A}

theorem price [PriceSMul KC A] {p} (hf : Lifts f) (h : ∀ θ, Price p (f θ)) k :
    Price p (coeff f k) :=
  price_haar ((waveL _).csmul hf)
    (fun θ => by simpa only [zero_add] using (priceWave (-k) θ).smul (h θ))

theorem reflect {k} (hf : Lifts f) (hp : Per f) (hk : Label k) :
    coeff (fun θ => f (-θ)) k = coeff f (-k) := by
  simp only [coeff, neg_neg]
  refine Eq.trans (integralZ_congr ?_) (haar_neg ((waveL k).csmul hf)
    (hk.per_wave.smul hp))
  intro θ _
  simp only [wave_neg, neg_wave]

theorem translate {k} (hf : Lifts f) (hp : Per f) (hk : Label k) (φ) :
    coeff (fun θ => f (θ+φ)) k = k.wave φ • coeff f k := by
  simp only [coeff]
  rw [← haar_translate ((waveL (-k)).csmul hf) (hk.neg.per_wave.smul hp) φ,
    ← integralZ_csmul]
  refine integralZ_congr fun θ _ => ?_
  rw [wave_add, smul_smul, mul_left_comm, neg_wave, neg_wave,
    mul_inv_cancel₀ (wave_ne_zero _ _), mul_one]

variable [GenericTheory] {X S : Type} [Reps X S] {s : Set X}

theorem lifts {f : X → Phase → A} {k : X → Phase}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)) (hk : LiftsOn k s) :
    LiftsOn (fun x => coeff (f x) (k x)) s :=
  .integralZ_finite ((((hk.neg.comp LiftsOn.id.fst (fun _ h => h.1)).pair LiftsOn.id.snd).post
    lifts_wave).csmul (hf.mono (fun _ h => ⟨h.1,trivial⟩)))

theorem lifts' (hf : Lifts f) : Lifts (coeff f) :=
  lifts (LiftsOn.id.snd.post hf) .id

theorem swap {μ : MeasureZ X} [μ.Finite] {f : X → Phase → A}
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (k) :
    coeff (fun θ => ∫ᶻ x, f x θ ∂μ) k = ∫ᶻ x, coeff (f x) k ∂μ := by
  simp only [coeff, ← integralZ_csmul]
  exact (integralZ_swap_finite ((LiftsOn.id.snd.post (waveL _)).csmul
    (hf.mono (fun _ h => ⟨h.1,trivial⟩)))).symm

end C
end

theorem coefficients [GenericTheory] [DotTheory] [HaarTheory] : CoeffTheory where
  signal_k := C.signal_k
  signal_neg := ⟨fun h => by simpa only [neg_neg] using C.turnSignal h, C.turnSignal⟩
  signal_complex := C.sig
  lifts_coeff := C.lifts'
  liftsOn_coeff := C.lifts
  coeff_zero_label := C.zero
  price_coeff := C.price
  coeff_translate := C.translate
  coeff_reflect := C.reflect
  coeff_modulate := C.modulate
  coeff_wave := C.char
  coeff_const := C.const
  coeff_conj := C.barCoeff
  coeff_integralZ := C.swap

end

open ADS.Wave.GridTorus in
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] space characters
  SmoothBranching.ADS.Wave.GridTorus.measure coefficients

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.GridTorus
