module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Band
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pair

/-!
# Thin bands with moving center

The lemma `translated_band`: can translate probe patches with moving centers,
still satisfying the band hypothesis (enclose in outer strips). For example
for moving ball bands as in full seams. Proof:
* `grow`: thicken a cell just a little.
* `proxies`: thus can cover moving translates by selecting from finitely
  many translates of the thickening.
* `near_left`: they too concentrate.
* `thin_change`: such finite choices permit age control.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup Profile Filter Set _root_.MeasureTheory Function
open scoped Topology

namespace MovingBand

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

open scoped Pointwise

private lemma area (y : TimeGroup G) : Tendsto Cell.area (Cell.near y) (𝓝 0) := by
  have nul : kappa G {y} = 0 := by
    have n : volume ({y.1} : Set (Multiplicative ℝ)) = 0 :=
      measure_singleton (μ := (volume : Measure ℝ)) _
    rw [show {y} = ({y.1} : Set (Multiplicative ℝ)) ×ˢ {y.2} by ext; simp [Prod.ext_iff],
      kappa, Measure.prod_prod, n, zero_mul]
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun c => hb.trans c.area_pos, ?_⟩
  intro b hb
  obtain ⟨V, i, o, m⟩ := exists_isOpen_lt_of_lt _ _
    (nul.trans_lt <| ENNReal.ofReal_pos.mpr hb)
  filter_upwards [Cell.eventually_closure_subset (o.mem_nhds (i rfl : y ∈ V))] with c hc
  apply (ENNReal.ofReal_lt_ofReal_iff hb).mp
  rw [Cell.area, measureReal_def, ENNReal.ofReal_toReal c.jordanSet.measure_lt_top.ne]
  exact (measure_mono (subset_closure.trans hc)).trans_lt m

-- Thickening operation.
private lemma grow (c : Cell G) : ∃ d : Cell G,
    closure c.set ⊆ d.set ∧ d.area ≤ c.area * (1 + c.area) ∧
    d.set ⊆ c.set * c.set⁻¹ * closure c.set := by
  have o : IsOpen (c.set * c.set⁻¹ * closure c.set) := c.isOpen.mul_right.mul_right
  have s : closure c.set ⊆ c.set * c.set⁻¹ * closure c.set := by
    obtain ⟨x, hx⟩ := c.nonempty
    exact fun y hy => ⟨1, ⟨x, hx, x⁻¹, inv_mem_inv.mpr hx, mul_inv_cancel x⟩, y, hy, one_mul y⟩
  let r := c.area * (1 + c.area)
  have hr : c.area < r := (lt_mul_iff_one_lt_right c.area_pos).mpr
    (lt_add_of_pos_right 1 c.area_pos)
  have er : kappa G (closure c.set) < ENNReal.ofReal r := by
    rw [c.jordanSet.measure_closure, ← ENNReal.ofReal_toReal c.jordanSet.measure_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (c.area_pos.trans hr)).mpr hr
  obtain ⟨V, i, v, m⟩ := exists_isOpen_lt_of_lt _ _ er
  obtain ⟨d, lo, hi⟩ := c.enclose (o.inter v) (subset_inter s i)
  refine ⟨d, lo, le_of_lt ?_, hi.trans inter_subset_left⟩
  apply (ENNReal.ofReal_lt_ofReal_iff (c.area_pos.trans hr)).mp
  rw [Cell.area, measureReal_def, ENNReal.ofReal_toReal d.jordanSet.measure_lt_top.ne]
  exact (measure_mono (hi.trans inter_subset_right)).trans_lt m

-- Finite-range proxies: move the enlarged patch to contain the moving patch.
omit [T2Space G] [SecondCountableTopology G] in
private lemma proxies {c d : Cell G} (h : closure c.set ⊆ d.set)
    {K : Set (TimeGroup G)} (k : IsCompact K) :
    ∃ p : TimeGroup G → TimeGroup G, (range p).Finite ∧
      ∀ x ∈ K, (c.left x).set ⊆ (d.left (p x)).set := by
  let U (x : TimeGroup G) := {y | (c.left y).set ⊆ (d.left x).set}
  have hu (x : TimeGroup G) : U x ∈ 𝓝 x := by
    have sub : {x} ×ˢ closure c.set ⊆ (fun p => p.1 * p.2) ⁻¹' (d.left x).set := by
      rw [Cell.set_left]
      rintro ⟨y, v⟩ ⟨rfl : y = x, hv⟩
      simpa using h hv
    obtain ⟨V, W, v, _, i, j, g⟩ := generalized_tube_lemma isCompact_singleton c.isCompact
      ((d.left x).isOpen.preimage (continuous_fst.mul continuous_snd)) sub
    refine mem_of_superset (v.mem_nhds (i rfl : x ∈ V)) ?_
    intro y hy z hz
    rw [Cell.set_left, mem_preimage] at hz
    have t := g (mk_mem_prod hy (j (subset_closure hz)))
    simpa using t
  obtain ⟨t, _, sub⟩ := k.elim_nhds_subcover U (fun x _ => hu x)
  have f (x : TimeGroup G) : ∃ y ∈ insert 1 (t : Set (TimeGroup G)), x ∈ K → x ∈ U y := by
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, e⟩ := mem_iUnion₂.mp (sub hx)
      exact ⟨y, .inr hy, fun _ => e⟩
    · exact ⟨1, .inl rfl, fun h => (hx h).elim⟩
  choose p hp g using f
  exact ⟨p, (t.finite_toSet.insert 1).subset (range_subset_iff.mpr hp), g⟩

omit [SecondCountableTopology G] in
private lemma tends {α : Type} {l : Filter α} {y : TimeGroup G} {c : α → Cell G} :
    Tendsto c l (Cell.near y) ↔
    ∀ u : α → TimeGroup G, (∀ i, u i ∈ (c i).set) → Tendsto u l (𝓝 y) := by
  constructor
  · intro h u e
    exact fun _ o => (h.eventually (Cell.eventually_closure_subset o)).mono
      fun i g => g (subset_closure (e i))
  intro h _ m
  obtain ⟨U, o, g⟩ := m
  obtain ⟨V, v, r⟩ := exists_mem_nhds_isClosed_subset o
  have f (i : α) : ∃ x ∈ (c i).set, x ∈ V → (c i).set ⊆ V := by
    by_cases hs : (c i).set ⊆ V
    · obtain ⟨x, hx⟩ := (c i).nonempty; exact ⟨x, hx, fun _ => hs⟩
    obtain ⟨x, hx, e⟩ := not_subset.mp hs
    exact ⟨x, hx, fun h => (e h).elim⟩
  choose u e b using f
  exact mem_map.mpr <| mem_of_superset (h u e v) fun i t =>
    g _ ((closure_minimal (b i t) r.1).trans r.2)

variable {α : Type} {l : Filter α} {x : α → TimeGroup G} {z y : TimeGroup G} {c d : α → Cell G}

omit [T2Space G] [SecondCountableTopology G] in
private lemma at_limit (h : Tendsto c l (Cell.near y))
    (e : ∀ᶠ i in l, x i ∈ closure (c i).set) : Tendsto x l (𝓝 y) := by
  exact fun _ o => mem_map.mpr <|
    ((h.eventually <| Cell.eventually_closure_subset o).and e).mono fun _ g => g.1 g.2

omit [SecondCountableTopology G] in
private lemma grown (h : Tendsto c l (Cell.near y))
    (g : ∀ i, (d i).set ⊆ (c i).set * (c i).set⁻¹ * closure (c i).set) :
    Tendsto d l (Cell.near y) := by
  rw [tends]; intro u e
  have spl (i : α) : ∃ a ∈ (c i).set, ∃ b ∈ (c i).set, ∃ v ∈ closure (c i).set,
      a * b⁻¹ * v = u i := by
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, v, hv, E⟩ := g i (e i)
    exact ⟨a, ha, b⁻¹, hb, v, hv, by simpa using E⟩
  choose a ha b hb v hv E using spl
  simpa [E] using ((tends.mp h a ha).mul (tends.mp h b hb).inv).mul
    (at_limit h (.of_forall hv))

omit [SecondCountableTopology G] in
private lemma near_left {p : α → TimeGroup G} (h : Tendsto c l (Cell.near y))
    (hx : Tendsto x l (𝓝 z)) (k : Tendsto d l (Cell.near y))
    (e : ∀ᶠ i in l, ((c i).left (x i)).set ⊆ ((d i).left (p i)).set) :
    Tendsto (fun i => (d i).left (p i)) l (Cell.near (z * y)) := by
  have hp : Tendsto p l (𝓝 z) := by
    choose a ha using fun i => (c i).nonempty
    have hb : Tendsto (fun i => (p i)⁻¹ * (x i * a i)) l (𝓝 y) := by
      apply at_limit k
      filter_upwards [e] with i g
      rw [Cell.set_left, Cell.set_left] at g
      exact subset_closure (g (show (x i)⁻¹ * (x i * a i) ∈ (c i).set by simpa using ha i))
    simpa [mul_assoc] using (hx.mul (tends.mp h a ha)).mul hb.inv
  rw [tends]; intro u g
  simp only [Cell.set_left, mem_preimage] at g
  simpa using hp.mul (tends.mp k (fun i => (p i)⁻¹ * u i) g)

omit [T2Space G] [SecondCountableTopology G] in
private lemma thin_change {s : α → Strip G} {A : Cell G → Set (Cell G)}
    (h : Tendsto s l (thin y)) (k : Tendsto d l (Cell.near z))
    (f : ∀ c, (A c).Finite) (e : ∀ i, d i ∈ A (s i).cell) :
    Tendsto (fun i => {s i with cell := d i}) l (thin z) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro V v
  let P (c : Cell G) := ∀ᶠ t in c.tiny, t ∈ V
  have hm : ∀ᶠ s in thin y, ∀ c ∈ A s.cell, P c → {s with cell := c} ∈ V := by
    refine eventually_thin.mpr (.of_forall fun b => ?_)
    have u : ∀ᶠ s in b.tiny, ∀ c ∈ A b, P c → {s with cell := c} ∈ V := by
      rw [eventually_all_finite (f b)]
      intro c _; rw [eventually_imp_distrib_left]
      exact fun p => Cell.eventually_tiny.mpr (Cell.eventually_tiny.mp p)
    filter_upwards [u, b.eventually_tiny_cell] with s g E
    rwa [E]
  have kp : ∀ᶠ i in l, P (d i) := k.eventually (eventually_thin.mp v)
  filter_upwards [h.eventually hm, kp] with i g o
  exact g _ (e i) o

/-- **Moving centers**. A probe tending to thin at y, translated on the left
by x tending to z, gives a band at z * y. Thus covered by the kernel estimates
in Flight, with m asymptotic to its mass as always in `Band`.

In particular for ball bands varying center: given balls at identity that
are open Jordan rectangles, eventually inside every neighborhood of identity,
the thinning along any limits (age first) implies exactly `thin` for the probes
on the identity balls.
-/
public theorem translated_band {s : α → Strip G} (h : Tendsto s l (thin y))
    (hx : Tendsto x l (𝓝 z)) :
    ∃ m, Band l (z * y) (fun i => (s i).profile.left (x i)) m := by
  choose D incl cost tight using (grow (G := G))
  obtain ⟨K, k, nh⟩ := exists_compact_mem_nhds z
  choose p f g using fun c => proxies (incl c) k
  let c i := (s i).cell
  let d i := (D (c i)).left (p (c i) (x i))
  have hc : Tendsto c l (Cell.near y) := (tendsto_cell_thin y).comp h
  have inside : ∀ᶠ i in l, ((c i).left (x i)).set ⊆ (d i).set :=
    (hx.eventually (eventually_mem_set.mpr nh)).mono fun _ u => g _ _ u
  have hd : Tendsto d l (Cell.near (z * y)) :=
    near_left hc hx (grown hc fun i => tight _) inside
  let t i := {s i with cell := d i}
  have ht : Tendsto t l (thin (z * y)) :=
    thin_change h hd (fun c => (f c).image (D c).left)
      (fun i => mem_image_of_mem _ (mem_range_self (x i)))
  let u i := {s i with cell := (c i).left (x i)}
  rw [show (fun i => (s i).profile.left (x i)) = (fun i => (u i).profile) from
    funext fun _ => (Cell.strip_left ..).symm]
  have le : ∀ᶠ i in l, (u i).profile ≤ (t i).profile := by
    filter_upwards [inside] with i e b
    rw [Strip.profile_apply]
    by_cases hb : b ∈ (u i).cell.set
    · rw [indicator_of_mem hb, Strip.profile_apply, indicator_of_mem (e hb)]
    · rw [indicator_of_notMem hb]; exact Profile.nonneg _ _
  have lim : Tendsto (fun i => 1 / (1 + (c i).area)) l (𝓝 1) := by
    simpa only [add_zero, div_one] using!
      (tendsto_const_nhds (x := 1)).div (((area y).comp hc).const_add 1) (by simp)
  refine ⟨fun i => (t i).mass, .of_forall fun _ => Strip.jordan_profile _, ⟨t, ht,
    le.mono fun _ r => ⟨r, rfl⟩⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
  · refine .of_forall fun i => (div_le_div_iff₀ (add_pos one_pos (c i).area_pos)
      (t i).mass_pos).mpr ?_
    simp only [one_mul, Strip.mass_profile, Strip.mass_eq, u, t, d, Cell.area_left]
    rw [mul_right_comm (c i).area]
    exact mul_le_mul_of_nonneg_right (cost _) (s i).pos.le
  · filter_upwards [le] with i r
    rw [div_le_one (t i).mass_pos, ← Strip.mass_profile]
    exact Profile.mass_le_mass r

end MovingBand

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
