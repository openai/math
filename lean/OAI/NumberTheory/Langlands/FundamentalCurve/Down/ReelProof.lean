module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Axis
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Dials
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Duplex
public import OAI.NumberTheory.Langlands.Meter.Joint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rating

/-! Finite dial selection and extrapolation across the price cone. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var RankUpper Module

variable {M : ModeAlg} {w : Tree}
    {α : Type}

namespace Face

/-- The chosen slicing coordinates: first-column tickets on rich list probes,
and matching positive squares. -/
def coords (f : α → Price M w) : Set (α → ℝ) :=
  {g | ∃ b : Grip M w, b.Wide ∧ ∃ u, g = fun i => f i b.x (twice (bothRow u 0))}

/-- Prices at real-ticket labels, extrapolated linearly. -/
def quoteAt (f : α → Price M w) (l : (α → ℝ) →ₗ[ℝ] ℝ) : Price M w :=
  fun t => (l.restrictScalars ℚ).comp (LinearMap.pi fun i => f i t)

variable {f : α → Price M w} (hf : ∀ i, Balanced (f i))
include hf

private theorem pic (W) :
    ∃ g : M.Sq w.channel →ₗ[ℝ] (α → ℝ),
      ∀ t, (fun i => f i t W) = g t.point := by
  choose g hg using fun i => ((hf i).legal W).exists
  exact ⟨LinearMap.pi g,fun t => funext fun i => hg i t⟩

theorem legal (l) (W) : Currency.Legal (fun t => quoteAt f l t W) := by
  obtain ⟨g,h⟩ := pic hf W
  exact Currency.mk (l.comp g) fun t => congrArg l (h t)

theorem balanced (l) (h : ∀ (b : Grip M w) r s u,
    0 ≤ quoteAt f l (b.shot r s) (Width.sq u)) :
    Balanced (quoteAt f l) where
  legal := legal hf l
  pos := h
  across t n k := by
    change l (fun i => f i t _) = 0
    simp [(hf _).across t n k]; exact map_zero l

theorem dials : Nonempty (Dials (coords f)) := by
  apply Dials.exists
  let b := finBasis ℚ (Width w.channel)
  choose g h using fun i => pic hf (b i)
  let P := ⨆ i, (g i).range
  have mem (t W) : (fun i => f i t W) ∈ P := by
    let p := LinearMap.pi fun i => f i t
    change p W ∈ P
    rw [← b.sum_repr W, map_sum]
    apply P.sum_mem
    intro i _
    rw [map_smul]
    apply P.smul_of_tower_mem
    exact Submodule.mem_iSup_of_mem i ⟨_,(h i t).symm⟩
  refine Submodule.finiteDimensional_of_le (S₂ := P) (Submodule.span_le.mpr ?_)
  rintro _ ⟨c,_,u,rfl⟩
  exact mem _ _

theorem mem (d : Dials (coords f)) (b : Grip M w) (r s W) :
    (fun i => f i (b.shot r s) W) ∈ Submodule.span ℝ (Set.range d.name) := by
  let P := Submodule.span ℝ (Set.range d.name)
  have mem₂ (u) : (fun i => f i b.x (twice (bothRow u 0))) ∈ P := by
    set V := twice (bothRow u 0)
    obtain ⟨xs,hx⟩ := exists_rich w.pos
    have h (ys) (hy : Rich ys) :
        (fun i => f i ⟨b.p,rods ys 1 0⟩ V) ∈ P :=
      d.span ⟨⟨b.p,ys⟩,hy,u,rfl⟩
    convert P.sub_mem (h _ (hx.right b.xs)) (h _ hx) using 1
    funext i
    simpa [Grip.x,Grip.shot,rods] using
      (eq_sub_of_add_eq (((hf i).legal V).append b.p (rods b.xs 1 0) (rods xs 1 0)).symm)
  have h (u) : (fun i => f i b.x (Width.sq (bothRow u 0))) ∈ P := by
    convert P.smul_mem (1/2 : ℝ) (mem₂ u) using 1
    funext i
    simp [twice,two_smul]; ring

  change (fun i => f i (b.shot r s) W) ∈ P
  induction W using Width.sq_induction with
  | square x =>
    obtain ⟨u,v,rfl⟩ := duo x
    simp only [(hf _).formula b r s]
    exact P.add_mem (P.add_mem (P.smul_mem _ (h u)) (P.smul_mem _ (h v))) (P.smul_mem _
      (P.sub_mem (P.sub_mem (h _) (h _)) (h _)))
  | add _ _ ha hb => simp only [map_add]; exact P.add_mem ha hb
  | neg _ ha => simp only [map_neg]; exact P.neg_mem ha

end Face
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Passing from a finite set of mass dials to a common meter. Also, extending the domination from central meters to arbitrary refinements. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open MeasureTheory Set

namespace Dials

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]
    {S : Set (L → ℝ)} (d : Dials S)

/-- Produce a central meter. All dials and all their linear combinations
are represented on the label space. -/
theorem board [MassTheory] (h : ∀ f ∈ S, Mass f) :
    ∃ m : Meter L (Fin d.n → ℝ), (∀ x, m.Splits x) ∧
      ∀ f ∈ Submodule.span ℝ (range d.name), Duplex m (d.val f) f := by
  choose p hp using fun i => MassTheory.meter (h _ (d.inS i))
  obtain ⟨m,hm⟩ := Meter.exists_pi p fun i _ _ _ => (hp i).split _
  have sp x : m.Splits x := Meter.splits_pi_iff.mpr fun i => hm i ▸ (hp i).split x
  refine ⟨m, sp, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    rw [show (⇑(d.val (d.name i))) = id ∘ (· i) from funext (d.coord i)]
    exact (hp i).pull sp (hm i ▸ m.read_marginal i)
  | zero =>
    rw [map_zero]
    exact ⟨sp, measurable_const, integrable_zero _ _ _, by simp⟩
  | add _ _ _ _ a b => rw [map_add]; exact a.add b
  | smul _ _ _ a => rw [map_smul]; exact a.smul _

end Dials

variable {L : Type} [Lattice L] [BoundedOrder L] [Ranked L]
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

namespace Duplex

variable {m : Meter L Y} {p : Meter L X} {u : X → Y}
    (r : p.Read m u)

include r

private theorem cutFn {s : Y → ℝ} (hs : Integrable s m.measure)
    (ms : Measurable s) {E F} (k : Span E F) :
    (∫ y, s y ∂(m.toPMeter.restrict (p.cell F)).measure)
      - (∫ y, s y ∂(m.toPMeter.restrict (p.cell E)).measure) =
    ∫ x in F \ E, s (u x) ∂p.measure := by
  rw [r.measure_eq] at hs
  refine Eq.trans ?_ (setIntegral_sdiff k.lo (hs.comp_measurable r.measurable).integrableOn k.le).symm
  have eq (G) (hg : MeasurableSet G) :
      (∫ y, s y ∂(m.toPMeter.restrict (p.cell G)).measure) =
      ∫ x in G, s (u x) ∂p.measure := by
    have sp : p.toPMeter.Splits (p.cell G) := p.splits_cell G
    rw [← r.map_eq, Meter.toPMeter_map, sp.restrict_map,
      PMeter.measure_map, integral_map r.measurable.aemeasurable ms.aestronglyMeasurable]
    rw [show p.cell G = p.toPMeter.cell G from rfl,
      PMeter.measure_restrict_cell _ hg,Meter.measure_toPMeter]
  rw [eq _ k.lo,eq _ k.hi]
  rfl

variable {A : Type} [Lattice A] [Ranked A] {e : L → A} {d : A → ℝ} {s : Y → ℝ}

/-- Rate on arbitrary refinements, not necessarily central.
The meter lives on a sublattice undiminishing interval calls. -/
theorem rated (h : Duplex m s (d ∘ e)) (td : Tariff d)
    (mono : Monotone e) (rk_eq : ∀ x, rk (e x) = rk x)
    (dom : ∀ a b : L, a ≤ b → ∀ t, win d (e a) (e b) t ≤ win (d ∘ e) a b t) :
    Rated p.measure (e ∘ p.cell) d (s ∘ u) where
  order k := mono (p.cell_mono k.lo k.hi k.le)
  size k := by
    simp only [Function.comp_apply,rk_eq]
    rw [measureReal_sdiff k.le k.lo,p.measureReal_apply k.hi,p.measureReal_apply k.lo,
      sub_sub_sub_cancel_right]
  toTariff := td
  meas := h.meas.comp r.measurable
  int := by
    have hs := h.integrable
    rw [r.measure_eq] at hs
    exact hs.comp_measurable r.measurable
  due k := by
    change (d ∘ e) _ - (d ∘ e) _ = _
    rw [h.eq,h.eq]
    exact cutFn r h.integrable h.meas k
  dom k t := by
    have ab := p.cell_mono k.lo k.hi k.le
    apply (dom _ _ ab t).trans
    exact (h.dom_all ab t).trans_eq (cutFn r
      ((h.integrable.sub (integrable_const t)).pos_part)
      ((h.meas.sub measurable_const).max measurable_const) k)

end Duplex

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Finishing the score meter. Qualify pinched labels using the pointwise rank criterion. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var RankUpper Matrix
open scoped Ac

variable [Division] {M : ModeAlg} {w : Tree}
    {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}

open MeasureTheory Filter

open scoped ComplexOrder in
omit [Division] in
theorem zero_qualified : Qualified (0 : Price M w) where
  legal _ := Submodule.zero_mem _
  across _ _ _ := rfl
  pos _ _ _ _ := le_rfl
  gram _ _ := ⟨0,⟨Matrix.PosSemidef.zero, by intros; simp [Price.mid]⟩, by simp; linarith [M.one_le]⟩

variable (F : Cloth S A) [F.Still]

/-- Continuous precursor of a reel. -/
structure FramePrice {X Y : Type} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] (m : Meter F.Pool X) (u : X → Y) (q : Y → Price M w) : Prop where
  meas : Measurable u
  cont (t W) : Continuous (fun y => q y t W)
  legal (y W) : Currency.Legal (fun t => q y t W)
  balance (y) :
    (∀ (b : Grip M w) r s v, 0 ≤ q y (b.shot r s) (Width.sq v)) → Balanced (q y)
  shot (b : Grip M w) (r s : ℝ) (W) :
    Rated m.measure (fun E => m.cell E W)
      (F.val (b.shot r s) W) (fun x => q (u x) (b.shot r s) W)

variable [S.Tame] [F.Spinning]

private theorem framePrice [S.Spans] [MassTheory]
    {Λ : Type} [MeasurableSpace Λ] [StandardBorelSpace Λ] (base : Meter F.Pool Λ) :
    ∃ (n : ℕ) (p : Meter F.Pool ((Fin n → ℝ) × Λ)), ∃ q,
      FramePrice F p Prod.fst q ∧ p.Read base Prod.snd := by
  obtain ⟨d⟩ := Face.dials F.coin_balanced
  have mass : ∀ f ∈ Face.coords F.coin, Mass f := by
    rintro _ ⟨b,h,u,rfl⟩
    simp only [Cloth.coin_bank]
    exact (F.match_of_wide h u).mass
  obtain ⟨m,sp,h⟩ := d.board mass
  have joint : m.Joint base := (show m.Commute base from fun _ _ => sp _).joint
  let q y := Face.quoteAt F.coin (LinearMap.flip d.val y)
  refine ⟨d.n, m.prod base,q,?_,joint.right⟩
  refine ⟨measurable_fst,fun t W => ?_,fun y => Face.legal F.coin_balanced _,
    fun y => Face.balanced F.coin_balanced _,fun b r s W => ?_⟩
  · exact (d.val _).continuous_of_finiteDimensional
  · have dp : Duplex m (fun y => q y (b.shot r s) W) (F.bank (b.shot r s) W) := by
      have k := h _ (Face.mem F.coin_balanced d b r s W)
      change Duplex m (fun y => q y (b.shot r s) W) _ at k
      simpa only [Cloth.coin_bank] using k
    exact Duplex.rated (e := fun P => P.view W) (d := F.val _ W) joint.left dp
      (S.tariff ..) (fun _ _ h => h W) (fun P => P.rk_at W)
      (fun _ _ => F.win_shot b r s W)

namespace FramePrice

variable {F} {X Y : Type} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {m : Meter F.Pool X} {u : X → Y} {q : Y → Price M w}
    (h : FramePrice F m u q)
include h

private theorem positive {E} {y} (p : Pinch m.measure u y E) :
    Balanced (q y) := by
  apply h.balance
  intro b r s v
  apply ge_of_tendsto (p.mean h.meas (h.cont (b.shot r s) (Width.sq v)))
  refine Eventually.of_forall fun n => div_nonneg ?_ (p.pos n).le
  have z := (h.shot b r s (Width.sq v)).due
    ⟨MeasurableSet.empty,p.meas n, Set.empty_subset _⟩
  rw [Set.sdiff_empty,Meter.cell_empty] at z
  rw [← z]
  change 0 ≤ F.bank _ _ _ - F.bank _ _ ⊥
  rw [Cloth.bank_bot, sub_zero, ← Cloth.coin_bank]
  exact (F.coin_balanced _).pos b r s v

omit [S.Tame] [OpensMeasurableSpace Y] in
private theorem mix (b : Grip M w) {t} (ht : 0 ≤ t) (W) :
    Rated m.measure (fun E => m.cell E W)
      (F.val (b.mix t) W) (fun x => q (u x) (b.mix t) W) := by
  have eq (f : Ticket M w → ℝ) (hf : Currency.Legal f) :
      f (b.mix t) = f b.x + f (b.shot 0 (√t)) := by
    rw [hf.mix b ht, hf.shot b 0 (√t), Real.sq_sqrt ht]
    ring
  convert (h.shot b 1 0 W).add (h.shot b 0 (√t) W) using 1
  · funext k; exact eq _ (F.val_legal W k)
  · funext x; exact eq _ (h.legal (u x) W)

variable [Division.Laws] [CensorAPI] {s : Pigment G}
    (tints : S.Tints s) (sketch : Sketches (gallery s) A)
include tints sketch

private theorem qualify {E} {y} (pin : Pinch m.measure u y E) :
    Qualified (q y) := by
  have pos := h.positive pin
  refine ⟨pos, fun p v => ?_⟩
  let b : Grip M w := ⟨p,[v]⟩
  obtain ⟨R,c⟩ := (pos.chromatic b).scores
  refine ⟨R,c,?_⟩
  obtain ⟨xs,hx⟩ := exists_rich w.pos
  let g : Grip M w := ⟨p,xs⟩
  have pay (k) : S.Pays (S.col k (F.m 0)) (g.mix 1) b.x b.mix
      (bonus M.a⁻¹ b.x b.y b.z) := by
    have eq : b.z = Ticket.hit p (castRay 1 0 v + castRay 0 1 v) := by
      rw [show castRay 1 0 v + castRay 0 1 v = castRay 1 1 v by
        rw [castRay_split 1 1,one_smul,one_smul]]
      rfl
    rw [g.mix_one,eq]
    intro _ _ _
    exact (Cloth.Spinning.ready (F := F)).rebate p _ hx.axes k (castRay 1 0 v) (castRay 0 1 v)
  rw [← div_le_iff₀ (zero_lt_one.trans_le M.one_le),div_eq_mul_inv]
  refine CensorAPI.rank tints F sketch pay h.meas pin m.cell (by intro W; rw [Meter.cell_empty]; rfl)
    c (fun W => ?_)
  refine ⟨⟨_,_, h.cont (g.mix 1) W,rfl,h.mix g zero_le_one W⟩,
    ⟨_,h.cont b.x W,rfl,h.shot b 1 0 W⟩,
    ⟨_,h.cont b.y W,rfl,h.shot b 0 1 W⟩,
    ⟨_,h.cont b.z W,?_,h.shot b 1 1 W⟩,
    fun t ht => ⟨_,h.cont (b.mix t) W,(h.legal y W).mix b ht.1.le,h.mix b ht.1.le W⟩⟩
  simpa using pos.shot b 1 1 W

private theorem reel [SecondCountableTopology Y] :
    ∃ r : Reel F X, r.m = m ∧ r.Valid := by
  classical
  have ae : ∀ᵐ x ∂m.measure, Qualified (q (u x)) := by
    filter_upwards [ae_pinch (μ := m.measure) h.meas] with x hx
    obtain ⟨E,p⟩ := hx
    exact h.qualify tints sketch p
  obtain ⟨D,bad,hd,z⟩ := exists_measurable_superset_of_null (ae_iff.mp ae)
  let k x := if x ∈ D then 0 else q (u x)
  refine ⟨⟨m,k⟩,rfl, ⟨fun x => ?_, fun b r s W => ?_⟩⟩
  · change Qualified (k x)
    unfold k
    split
    · exact zero_qualified
    · exact not_not.mp (mt (@bad x) ‹x ∉ D›)
  · have eq : (fun x => k x (b.shot r s) W) =
        fun x => if x ∈ D then 0 else q (u x) (b.shot r s) W := by
      funext x; unfold k; split <;> rfl
    change Rated _ _ _ (fun x => k x (b.shot r s) W)
    rw [eq]
    apply (h.shot ..).congr
    · filter_upwards [compl_mem_ae_iff.mpr z] with x hx using (ite_eq_right hx).symm
    · exact Measurable.ite hd measurable_const ((h.cont ..).measurable.comp h.meas)

end FramePrice
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED

/-- Score-meter construction from a loft with weft.
Requires rank-censor input and central slicing. -/
theorem reelAPI [Division] [Division.Laws] [CensorAPI] [MassTheory] : ReelAPI where
  exists_reel F _ ready weft _ tints sketch _ _ _ base := by
    have := ready.tame
    have := ready.spans
    have : F.Spinning := ⟨weft,ready⟩
    obtain ⟨_,_,_,h,k⟩ := framePrice F base
    obtain ⟨r,rfl,valid⟩ := h.reel tints sketch
    exact ⟨_, inferInstance, inferInstance, r, Prod.snd, measurable_snd, k.map_eq, valid⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
