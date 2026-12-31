module

public import OAI.Analysis.Langlands.Age.Tile
public import OAI.Analysis.Langlands.Age.Camera

/-!
# Code stencils and window profiles

A code with a linear layer bound, relative to some real coordinates
and locally constant tags. On a pitch interval multiply an exponential
signal with a function of the code. This allows an L¹ displacement
bound charging the two pitch edges, variation within the interval,
and changes in the code in the interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (G) in
def band (a b : ℝ) : Set (TimeGroup G) := {z | z.1.toAdd ∈ Ioc a b}

theorem band_meas (a b : ℝ) : MeasurableSet (band G a b) :=
  pitch_preserving.measurable measurableSet_Ioc

theorem band_mass (a b : ℝ) : kappa G (band G a b) = ENNReal.ofReal (b - a) :=
  (pitch_preserving.measure_preimage measurableSet_Ioc.nullMeasurableSet).trans
    (Real.volume_Ioc)

variable (G) in
def fieldOfView (m : ℝ) := (kappa G).restrict {z | |z.1.toAdd| ≤ m}

theorem view_mass (m : ℝ) :
    fieldOfView G m univ = ENNReal.ofReal (2*m) := by
  rw [fieldOfView, Measure.restrict_apply_univ]
  simp_rw [abs_le]
  convert (pitch_preserving (G := G)).measure_preimage (s := Icc (-m) m)
    measurableSet_Icc.nullMeasurableSet
  · rfl
  rw [Real.volume_Icc]; ring_nf


instance (m : ℝ) : IsFiniteMeasure (fieldOfView G m) :=
  ⟨by rw [view_mass]; exact ENNReal.ofReal_lt_top⟩

abbrev Near (G : Type) := ℝ → TimeGroup G → TimeGroup G → Prop

variable {D : Type}

structure Stencil (near : Near G) (m : ℝ) (key : TimeGroup G → D) (B : ℝ) : Prop where
  cost : 0 ≤ B
  preimage (s : Set D) : MeasurableSet (key ⁻¹' s)
  layer (r) : 0 < r → ∃ s : Set (TimeGroup G), MeasurableSet s ∧
    (fieldOfView G m).real s ≤ B*r ∧
    ∀ z, z ∉ s → ∀ y, near r z y → key z = key y

structure Near.Flows (near : Near G) : Prop where
  pitch {r z y} : near r z y → |y.1.toAdd - z.1.toAdd| ≤ r
  localize (z r) : 0 < r → ∀ᶠ y in 𝓝 z, near r z y
  path (P : Path G) : ∃ C : ℝ, 0 < C ∧
    ∀ t x s z, near (C*|t|) z (shift P t x s z)

structure Panel (key : TimeGroup G → D) (m L T : ℝ)
    (F : TimeGroup G → ℝ) : Prop where
  window : ∃ a b c : ℝ, -m ≤ a ∧ b ≤ m ∧ b-a ≤ L ∧ |c| ≤ 1 ∧
    ∃ w : D → ℝ, ∀ z, F z = w (key z) * (box c a b).sig z
  peak (z) : |F z| ≤ T
  width : 0 ≤ L

variable {near : Near G} {key : TimeGroup G → D} {m L T B : ℝ}
  {F : TimeGroup G → ℝ}

theorem Stencil.ae_local (h : Stencil near m key B) (g : near.Flows) :
    ∀ᵐ z ∂kappa G, |z.1.toAdd| ≤ m → ∀ᶠ y in 𝓝 z, key z = key y := by
  refine (ae_restrict_iff' (measurableSet_le pitch_preserving.measurable.norm measurable_const : MeasurableSet {z : TimeGroup G | |z.1.toAdd| ≤ m})).mp ?_
  change ∀ᵐ z ∂fieldOfView G m, _
  let s := {z | ¬∀ᶠ y in 𝓝 z, key z = key y}
  suffices hs : (fieldOfView G m).real s ≤ 0 by
    exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hs measureReal_nonneg))
  have t : Tendsto (fun r => B * r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp (tendsto_id (x := 𝓝[>] (0:ℝ)))).1.const_mul B
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨u,-,b,c⟩ := h.layer r hr
  refine le_trans (measureReal_mono ?_) b
  intro z (hz : ¬∀ᶠ y in 𝓝 z, key z = key y)
  by_contra hn
  exact hz ((g.localize z r hr).mono (c z hn))

theorem Panel.nonneg (p : Panel key m L T F) : 0 ≤ T :=
  (abs_nonneg _).trans (p.peak 1)

theorem Panel.out (p : Panel key m L T F) {z} (hz : ¬ |z.1.toAdd| ≤ m) : F z = 0 := by
  obtain ⟨a,b,c,ha,hb,_,_,w,e⟩ := p.window
  have hx : z.1.toAdd ∉ Ioc a b := fun hx =>
    hz (abs_le.mpr ⟨ha.trans hx.1.le,hx.2.trans hb⟩)
  simp [e z,sig_box,hx]

private theorem decay {x y u r : ℝ} (xp : |x| ≤ T) (yp : |y| ≤ T)
    (e : y = x * Real.exp u) (hu : |u| ≤ r) : |y-x| ≤ T*r := by
  have aux {x u : ℝ} (hx : |x| ≤ T) (nu : u ≤ 0) (h : |u| ≤ r) :
      |x * Real.exp u - x| ≤ T*r := by
    rw [← mul_one x, mul_assoc, one_mul, ← mul_sub, abs_mul]
    apply mul_le_mul hx _ (abs_nonneg _) ((abs_nonneg _).trans hx)
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr nu))]
    linarith [Real.add_one_le_exp u, neg_le_abs u]
  rcases le_total u 0 with n|n
  · rw [e]; exact aux xp n hu
  · have : x = y * Real.exp (-u) := by rw [e,mul_assoc,← Real.exp_add];simp
    rw [abs_sub_comm, this]
    exact aux yp (neg_nonpos.mpr n) ((abs_neg _).trans_le hu)

theorem band_real {a b : ℝ} {L : ℝ} (len : b-a ≤ L) (l : 0 ≤ L) :
    (kappa G).real (band G a b) ≤ L := by
  rw [Measure.real, band_mass, ENNReal.toReal_ofReal']
  exact max_le len l

private theorem edge {x y c r : ℝ} (hx : x ∉ Ioc (c-r) (c+r))
    (h : |y-x| ≤ r) : x ≤ c ↔ y ≤ c := by
  rw [abs_le] at h
  constructor <;> intro he <;> by_contra! hn <;> exact hx ⟨by linarith,by linarith⟩

private theorem bad_edge (h : Stencil near m key B) (g : near.Flows)
    {a b r} (ha : -m ≤ a) (hb : b ≤ m) (hr : 0 < r) :
    ∃ d : Set (TimeGroup G), MeasurableSet d ∧ kappa G d < ⊤ ∧
      (kappa G).real d ≤ (B+4)*r ∧
      ∀ z, z ∉ d → ∀ y, near r z y →
        (z ∈ band G a b ↔ y ∈ band G a b) ∧ (z ∈ band G a b → key z = key y) := by
  obtain ⟨s,ms,bs,eq⟩ := h.layer _ hr
  let edgeBand c := band G (c-r) (c+r)
  let w := s ∩ {z | |z.1.toAdd| ≤ m}
  have ew : kappa G w = fieldOfView G m s := (Measure.restrict_apply ms).symm
  refine ⟨w ∪ (edgeBand a ∪ edgeBand b),
    (ms.inter (measurableSet_le pitch_preserving.measurable.norm measurable_const)).union
      ((band_meas ..).union (band_meas ..)), ?_, ?_, fun z hz y hy => ?_⟩
  · simp [edgeBand, measure_union_lt_top_iff, band_mass,ew, measure_lt_top]
  · have t c : (kappa G).real (edgeBand c) ≤ 2*r :=
      band_real (by linarith) (by positivity)
    have u : (kappa G).real w ≤ B*r := by rw [Measure.real,ew]; exact bs
    refine (measureReal_union_le ..).trans ((add_le_add u
      ((measureReal_union_le ..).trans (add_le_add (t a) (t b)))).trans ?_)
    exact le_of_eq (by ring)
  · simp only [mem_union,not_or] at hz
    constructor
    · simp only [band,mem_ofPred,mem_Ioc,← not_le]
      rw [edge hz.2.1 (g.pitch hy), edge hz.2.2 (g.pitch hy)]
    · exact fun zm => eq z (fun zs => hz.1 ⟨zs,abs_le.mpr
        ⟨ha.trans zm.1.le,zm.2.trans hb⟩⟩) y hy

theorem Panel.displace (p : Panel key m L T F) (h : Stencil near m key B) (g : near.Flows)
    {r} (hr : 0 < r) (u : TimeGroup G → TimeGroup G) (hu : ∀ z, near r z (u z)) :
    ∫ z, ‖F (u z)-F z‖ ∂kappa G ≤ T * (2*(B+4)+L) * r := by
  obtain ⟨a,b,c,ha,hb,len,hc,w,e⟩ := p.window
  have n := p.nonneg
  obtain ⟨d,md,fd,bd,hd⟩ := bad_edge h g ha hb hr
  have i₁ : Integrable (d.indicator (fun _ => 2*T)) (kappa G) :=
    (integrable_indicator_iff md).mpr (integrableOn_const fd.ne)
  have i₂ : Integrable ((band G a b).indicator (fun _ => T*r)) (kappa G) :=
    (integrable_indicator_iff (band_meas ..)).mpr (integrableOn_const (by simp [band_mass]))
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _)
    (i₁.add i₂) (ae_of_all _ fun z => ?_)).trans ?_
  · dsimp
    by_cases hz : z ∈ d
    · rw [indicator_of_mem hz]
      exact le_add_of_le_of_nonneg ((abs_sub ..).trans (by linarith [p.peak (u z), p.peak z]))
        (indicator_nonneg (fun _ _ => by positivity) _)
    rw [indicator_of_notMem hz, zero_add]
    obtain ⟨m,ke⟩ := hd z hz _ (hu z)
    by_cases zx : z ∈ band G a b
    · rw [indicator_of_mem zx]
      simp only [band,mem_ofPred] at m zx
      refine decay (p.peak _) (p.peak _) (u := c*((u z).1.toAdd - z.1.toAdd)) ?_ ?_
      · rw [e (u z), e z,sig_box,sig_box,ite_eq_left (m.mp zx),ite_eq_left zx,ke zx,mul_assoc,
          ← Real.exp_add, mul_sub]
        ring_nf
      · rw [abs_mul]
        simpa using mul_le_mul hc (g.pitch (hu z)) (abs_nonneg _) (by norm_num)
    · rw [indicator_of_notMem zx]
      simp only [band,mem_ofPred] at m zx
      rw [e (u z),e z,sig_box,sig_box,ite_eq_right (mt m.mpr zx),ite_eq_right zx]
      simp
  · simp only [Pi.add_apply]
    rw [integral_add i₁ i₂, integral_indicator md, integral_indicator (band_meas ..),
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right bd (by positivity))
      (mul_le_mul_of_nonneg_right (band_real len p.width) (by positivity))) ?_
    exact le_of_eq (by ring)

theorem Panel.regular (p : Panel key m L T F) (h : Stencil near m key B) (g : near.Flows) :
    Regular F where
  measurable := by
    obtain ⟨a,b,c,_,_,_,_,w,e⟩ := p.window
    rw [funext e]
    exact (show Measurable (w ∘ key) from fun s _ => h.preimage (w ⁻¹' s)).mul
      (box c a b).regular.measurable
  ae_cont := by
    obtain ⟨a,b,c,_,_,_,_,w,e⟩ := p.window
    filter_upwards [h.ae_local g,(box c a b).regular.ae_cont] with z hz hc
    by_cases zm : |z.1.toAdd| ≤ m
    · refine (hc.const_mul (w (key z))).congr_of_eventuallyEq ?_
      filter_upwards [hz zm] with y hy
      rw [e y,← hy]
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      have cont : Continuous fun z : TimeGroup G => |z.1.toAdd| := by fun_prop
      filter_upwards [cont.continuousAt.eventually (lt_mem_nhds (not_le.mp zm))]
        with y hy
      exact p.out (not_le.mpr hy)
  bound := by
    have n := p.nonneg
    refine ⟨T * Real.exp m, by positivity, fun z => ?_⟩
    by_cases zm : |z.1.toAdd| ≤ m
    · rw [mul_assoc,← Real.exp_add]
      exact (p.peak _).trans (le_mul_of_one_le_right n (Real.one_le_exp_iff.mpr (by linarith)))
    · rw [p.out zm,abs_zero]
      positivity
  modulus P := by
    obtain ⟨C,cp,hp⟩ := g.path P
    have n := p.nonneg
    have l := p.width
    have b := h.cost
    refine ⟨T * (2*(B+4)+L)*C,by positivity,fun t x s _ => ?_⟩
    by_cases nt : t = 0
    · cases s <;> simp [nt,shift]
    rw [mul_assoc _ C]
    exact p.displace h g (by positivity) _ (hp _ _ _)

theorem Stencil.tile (h : Stencil near m key B) (g : near.Flows)
    {a b} (ha : -m ≤ a) (hb : b ≤ m) (s : Set D) :
    Tile {z | z.1.toAdd ∈ Ioc a b ∧ key z ∈ s} := by
  let f : TimeGroup G → ℝ := {z | z.1.toAdd ∈ Ioc a b ∧ key z ∈ s}.indicator 1
  have p : Panel key m (max (b-a) 0) (Real.exp (b/2)) (signal f) := by
    refine ⟨⟨a,b,1/2,ha,hb,le_max_left ..,by norm_num,s.indicator 1,fun z => ?_⟩,
      fun z => ?_, le_max_right ..⟩
    · by_cases hz : key z ∈ s <;> simp [signal,f,sig_box,indicator,hz,rt,div_eq_inv_mul]
    · change |rt z * f z| ≤ _
      simp only [f,indicator,mem_ofPred]
      split
      next hz => simp [rt]; linarith [hz.1.2]
      next => rw [mul_zero,abs_zero]; positivity
  exact ⟨Age.mk f (p.regular h g), rfl⟩

end OAI.Analysis.Langlands.Age
