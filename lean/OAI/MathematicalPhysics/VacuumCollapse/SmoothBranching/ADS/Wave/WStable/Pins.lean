module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWStableLAPins
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Pin sets for integer boxes and finite colors

Convenience for application to truncated oscillator spaces (cf. hstable of the AdS
reference). The index types are transparent, enabling use of concrete raw representatives
where convenient, but the pin types themselves are identified only via theorems.

* `grid ha hb`, for Cartesian integer endpoints (supply the proofs as arguments,
  endpoints themselves inferred). `coords` identifies its pins with the box.
  `sheet` unpacks a vector as a function on the grid, extended by zero. Liftable
  on Cartesian integer inputs.
* `interval ha hb`: one-dimensional convenience. `num`, `point`, `reverse`.
* `tint` adds an auxiliary standard-finite dimension. `paint` tags a pin
  with a color; this gives an equivalence. `patch`/`slice` combines and splits vectors.
  Liftability lemmas treat the colors as parameters (so we need no `Reps` on colors).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pins

set_option autoImplicit false
public section
noncomputable section
open scoped ZoomCalc.ZPrice ZoomCalc.ZRead
open Ultra ZoomCalc
open scoped ComplexConjugate
variable [Zoom]

/-! ## Box -/
section Grid
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι → K}
section
omit [DecidableEq ι]
def gridEnd (ha : CartInt a) : Hy (ι → ℤ) :=
  fun j => (cartInt_k.mp (cartInt_pi.mp ha j)).choose

theorem reads_gridEnd (ha : CartInt a) : Reads a (fun j => ↑(gridEnd ha j)) :=
  fun j => (cartInt_k.mp (cartInt_pi.mp ha j)).choose_spec
end

variable [IntegrationTheory]

@[expose, instance_reducible] def grid (ha : CartInt a) (hb : CartInt b) : Pins where
  Index := ι → ℤ
  nodes := Finset.Icc (gridEnd ha) (gridEnd hb)
  small := by
    have h := reads_gridBoxZ_pi (f := fun _ => (1 : K)) (g := fun _ => 1)
      (fun _ _ _ _ => .one) (reads_gridEnd ha) (reads_gridEnd hb)
    simpa using h.moderate

variable {ha : CartInt a} {hb : CartInt b}

def coords (i : (grid ha hb).Pin) : ι → K :=
  fun j => K.of (↑(rep i j))

variable {i : (grid ha hb).Pin} {n : Hy (ι → ℤ)} {z : ι → K}

@[zread] theorem reads_coords {n : Hy (grid ha hb).Index} (h : Reads i n) :
    Reads (coords i) (fun j => ↑(n j)) := by
  let g := Reads.rep i
  suffices Reads (coords i) (fun j => ↑(rep i j)) from
    this.congr ((g.ev_pin_eq h).mono fun e =>
      congrArg (fun f : ι → ℤ => fun j => (f j : ℝ)) (e.mpr rfl))
  intro j
  apply Moderate.reads
  apply (((reads_gridEnd ha j).abs).add ((reads_gridEnd hb j).abs)).moderate.of_bound
  refine .of_abs_le ?_
  filter_upwards [g.pin_mem] with _ hm
  let m : ι → ℤ := rep i
  change m ∈ Finset.Icc (gridEnd ha) (gridEnd hb) at hm
  have hm := Finset.mem_Icc.mp hm
  refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (le_abs_self _)
  · exact (neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans
      ((neg_abs_le _).trans (Int.cast_le.mpr (hm.1 j)))
  · exact (Int.cast_le.mpr (hm.2 j)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

theorem coords_mem_iff (ha : CartInt a) (hb : CartInt b) (h : Reads z (fun j => ↑(n j))) :
    z ∈ (gridBoxZ a b).set ↔ Ev (n ∈ (grid ha hb).nodes) := by
  change _ ↔ Ev (n ∈ Finset.Icc (gridEnd ha) (gridEnd hb))
  simp only [mem_gridBoxZ_set_pi, mem_gridBoxZ_set_k, Finset.mem_Icc, Pi.le_def,
    ← forall_and, Ev, Filter.eventually_all]
  refine forall_congr' fun j => ?_
  rw [and_iff_right (show IntK (z j) from ⟨_, h j⟩),
    (reads_gridEnd ha j).le_int_iff (h j), (h j).le_int_iff (reads_gridEnd hb j),
    ← ev_and]
  rfl

theorem coords_mem (i : (grid ha hb).Pin) : coords i ∈ (gridBoxZ a b).set :=
  (coords_mem_iff ha hb (reads_coords (Reads.rep i))).mpr (Reads.rep i).pin_mem

theorem coords_injective :
    Function.Injective (coords (ha := ha) (hb := hb)) := by
  intro i k e
  refine (Reads.rep i).eq (Reads.rep k) ?_
  have g := reads_coords (Reads.rep i)
  have h := reads_coords (Reads.rep k)
  exact (Filter.eventually_all.mpr fun j => ((g j).eq_int_iff (h j)).mp (congrFun e j)).mono
    fun _ hj => funext hj

theorem coords_onto (ha : CartInt a) (hb : CartInt b) (h : z ∈ (gridBoxZ a b).set) :
    ∃ i : (grid ha hb).Pin, coords i = z := by
  have hz := reads_gridEnd h.1
  have hi := (grid ha hb).reads_pin ((coords_mem_iff ha hb hz).mp h)
  exact ⟨_, (reads_coords hi).uniq hz⟩

/-! ### Inverse, sheet -/

def node (ha : CartInt a) (hb : CartInt b) {z} (hz : z ∈ (gridBoxZ a b).set) :
    (grid ha hb).Pin := (coords_onto ha hb hz).choose

@[simp] theorem coords_node (ha : CartInt a) (hb : CartInt b)
    (hz : z ∈ (gridBoxZ a b).set) : coords (node ha hb hz) = z :=
  (coords_onto ha hb hz).choose_spec

theorem node_coords (i : (grid ha hb).Pin) :
    node ha hb (coords_mem i) = i := coords_injective (coords_node ..)

variable {x : Hy (ι → ℝ)}

omit [DecidableEq ι] [IntegrationTheory] in
theorem reads_grid_round (hz : CartInt z) (hx : Reads z x) :
    Reads z (fun j => ↑(round (x j))) := by
  intro j
  have h := reads_gridEnd hz j
  have r : Reads (1/2 : K) (1/2) := by zread; norm_num
  refine h.congr ?_
  filter_upwards [(h.sub r).ev_lt (hx j) (sub_lt_self _ (by positivity)),
    (hx j).ev_lt (h.add r) (lt_add_of_pos_right _ (by positivity))] with _ lo hi
  exact congrArg _ (round_eq_iff.mpr ⟨lo.le, hi⟩).symm

@[zread] theorem reads_node (ha : CartInt a) (hb : CartInt b)
    (hz : z ∈ (gridBoxZ a b).set) (hx : Reads z x) :
    Reads (node ha hb hz) (fun j => round (x j)) := by
  have h := reads_grid_round hz.1 hx
  have hi := (grid ha hb).reads_pin ((coords_mem_iff ha hb h).mp hz)
  rwa [coords_injective ((coords_node ha hb hz).trans (h.uniq (reads_coords hi)))]

open scoped Classical

def sheet (u : (grid ha hb).V) (z : ι → K) : KC :=
  if h : z ∈ (gridBoxZ a b).set then u (node ha hb h) else 0

variable {u : (grid ha hb).V}

theorem sheet_mem (hz : z ∈ (gridBoxZ a b).set) :
    sheet u z = u (node ha hb hz) := dite_eq_left hz

theorem sheet_zero (hz : z ∉ (gridBoxZ a b).set) : sheet u z = 0 := dite_eq_right hz

@[simp] theorem sheet_coords (u : (grid ha hb).V) (i) : sheet u (coords i) = u i := by
  rw [sheet_mem (coords_mem i), node_coords]

@[expose] def gridRaw (ha : CartInt a) (hb : CartInt b) [UIdx] (f : (grid ha hb).Index → ℂ)
    (x : ι → ℝ) : ℂ :=
  let m : (grid ha hb).Index := fun j => round (x j)
  if m ∈ (grid ha hb).nodes then f m else 0

@[zread] theorem reads_sheet {f : Hy ((grid ha hb).Index → ℂ)}
    (hu : Reads u f) (hz : CartInt z) (hx : Reads z x) :
    Reads (sheet u z) (gridRaw ha hb f x) := by
  by_cases h : z ∈ (gridBoxZ a b).set
  · rw [sheet_mem h]
    have hi := reads_node ha hb h hx
    exact (hu.pin_apply hi).congr (hi.pin_mem.mono fun hm => (ite_eq_left hm).symm)
  · rw [sheet_zero h]
    exact Reads.zero.congr ((ev_not.mpr <| mt
      (coords_mem_iff ha hb (reads_grid_round hz hx)).mpr h).mono fun hm => (ite_eq_right hm).symm)

theorem liftsOn_sheet (u : (grid ha hb).V) : LiftsOn (sheet u) {z | CartInt z} := by
  zread
  exact fun _ h => h

theorem grid_integral [GenericTheory] {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (ha : CartInt a) (hb : CartInt b)
    {f : (ι → K) → B} (hl : LiftsOn f (gridBoxZ a b).set) :
    ∫ᶻ i, f (coords i) ∂(grid ha hb).pinZ = integralZ (gridBoxZ a b) f := by
  obtain ⟨g, h⟩ := hl
  have hm : Models (fun i : (grid ha hb).Pin => f (coords i)) (fun n => g (fun j => ↑(n j))) :=
    fun i _ _ hi => h (coords_mem i) (reads_coords hi)
  exact (reads_sum hm).uniq (reads_gridBoxZ_pi h (reads_gridEnd ha) (reads_gridEnd hb))

theorem grid_ip [GenericTheory] (u v : (grid ha hb).V) :
    u.ip v = ∫ᶻ z, conj (sheet u z) * sheet v z ∂gridBoxZ a b := by
  rw [← grid_integral ha hb, V.ip_def]
  · simp only [sheet_coords]
  · zread <;> exact fun _ h => h.1

end Grid
/-! ## Interval convenience -/
section Interval
variable {a b : K}

theorem cartInt_unit (h : IntK a) : CartInt (fun _ : Unit => a) :=
  cartInt_pi.mpr fun _ => cartInt_k.mpr h

variable [IntegrationTheory]

@[expose, instance_reducible] def interval (ha : IntK a) (hb : IntK b) : Pins :=
  grid (cartInt_unit ha) (cartInt_unit hb)

variable {ha : IntK a} {hb : IntK b}

def num (i : (interval ha hb).Pin) : K := coords i ()

@[zread] theorem reads_num {i : (interval ha hb).Pin} {x : Hy (interval ha hb).Index}
    (hi : Reads i x) : Reads (num i) (↑(x ())) := reads_coords hi ()

theorem num_injective : Function.Injective (num (ha:=ha) (hb:=hb)) :=
  fun _ _ e => coords_injective (funext fun _ => e)

theorem num_mem (i : (interval ha hb).Pin) : num i ∈ (gridBoxZ a b).set :=
  mem_gridBoxZ_set_pi.mp (coords_mem i) ()

theorem num_spec (i : (interval ha hb).Pin) : IntK (num i) ∧ a ≤ num i ∧ num i ≤ b :=
  mem_gridBoxZ_set_k.mp (num_mem i)

variable {z : K}

def point (ha : IntK a) (hb : IntK b) (hz : z ∈ (gridBoxZ a b).set) :
    (interval ha hb).Pin :=
  node _ _ (z := fun _ => z) (mem_gridBoxZ_set_pi.mpr fun _ => hz)

@[simp] theorem num_point (ha : IntK a) (hb : IntK b) (hz : z ∈ (gridBoxZ a b).set) :
    num (point ha hb hz) = z := congrFun (coords_node ..) ()

@[zread] theorem reads_point (ha : IntK a) (hb : IntK b) (hz : z ∈ (gridBoxZ a b).set)
    {x : Hy ℝ} (h : Reads z x) : Reads (point ha hb hz) (fun _ => round x) :=
  reads_node _ _ _ (x := fun _ => x) (fun _ => h)

def lineSheet (u : (interval ha hb).V) (z : K) : KC := sheet u (fun _ => z)

theorem lineSheet_mem (u : (interval ha hb).V) (hz : z ∈ (gridBoxZ a b).set) :
    lineSheet u z = u (point ha hb hz) := sheet_mem _

@[simp] theorem lineSheet_num (u : (interval ha hb).V) (i) : lineSheet u (num i) = u i :=
  sheet_coords u i

theorem lineSheet_zero (u : (interval ha hb).V) (hz : z ∉ (gridBoxZ a b).set) :
    lineSheet u z = 0 :=
  sheet_zero fun h => hz (mem_gridBoxZ_set_pi.mp h ())

@[zread] theorem reads_lineSheet {u : (interval ha hb).V} {g : Hy ((interval ha hb).Index → ℂ)}
    (hu : Reads u g) (hz : IntK z) {x : Hy ℝ} (h : Reads z x) :
    Reads (lineSheet u z) (gridRaw (cartInt_unit ha) (cartInt_unit hb) g (fun _ => x)) :=
  reads_sheet hu (cartInt_unit hz) (fun _ => h)

omit [IntegrationTheory] in
private theorem reindex_unit : Cart.Reindex (fun x : Unit → K => x ()) :=
  ⟨⟨fun _ => ⟨(), ()⟩, fun _ => (), fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

theorem interval_integral [GenericTheory] {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (ha : IntK a) (hb : IntK b)
    {f : K → B} (hf : LiftsOn f (gridBoxZ a b).set) :
    ∫ᶻ i, f (num i) ∂(interval ha hb).pinZ = integralZ (gridBoxZ a b) f := by
  refine (grid_integral (cartInt_unit ha) (cartInt_unit hb) (f := fun x => f (x ())) ?_).trans
    (gridBoxZ_reindex reindex_unit hf)
  zread [hf]
  exact fun _ h => mem_gridBoxZ_set_pi.mp h ()

theorem interval_ip [GenericTheory] (u v : (interval ha hb).V) :
    u.ip v = ∫ᶻ z, conj (lineSheet u z) * lineSheet v z ∂gridBoxZ a b := by
  rw [← interval_integral ha hb, V.ip_def]
  · simp only [lineSheet_num]
  · zread <;> exact fun _ h => (mem_gridBoxZ_set_k.mp h).1

private theorem reverse_mem (i : (interval hb.neg hb).Pin) :
    -num i ∈ (gridBoxZ (-b) b).set :=
  let ⟨hi, hlo, hhi⟩ := num_spec i
  mem_gridBoxZ_set_k.mpr ⟨hi.neg, neg_le_neg hhi, neg_le.mp hlo⟩

def reverse (i : (interval hb.neg hb).Pin) : (interval hb.neg hb).Pin :=
  point _ _ (reverse_mem i)

@[simp] theorem num_reverse (i : (interval hb.neg hb).Pin) : num (reverse i) = -num i :=
  num_point ..

@[simp] theorem reverse_reverse (i : (interval hb.neg hb).Pin) : reverse (reverse i) = i :=
  num_injective (by rw [num_reverse, num_reverse, neg_neg])

@[zread] theorem reads_reverse {i : (interval hb.neg hb).Pin}
    {x : Hy (interval hb.neg hb).Index} (hi : Reads i x) :
    Reads (reverse i) (fun _ => -x ()) := by
  have h := reads_point hb.neg hb (reverse_mem i) (reads_num hi).neg
  simp only [← Int.cast_neg, round_intCast] at h
  exact h

end Interval

/-! ## Colors -/

variable {C : Type} [Fintype C] {p : Pins}

@[expose, instance_reducible] def tint (p : Pins) (C : Type) [Fintype C] : Pins where
  Index := C × p.Index
  nodes := Finset.univ ×ˢ p.nodes
  small := by
    simp only [Finset.card_product, Nat.cast_mul]
    exact (Moderate.const _).mul p.small

def paint (c : C) (i : p.Pin) : (p.tint C).Pin :=
  (p.tint C).pin (c, rep i)
    ((Reads.rep i).pin_mem.mono fun hm => Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)

@[zread] theorem reads_paint (c : C) {i : p.Pin} {x : Hy p.Index} (h : Reads i x) :
    Reads (paint c i) (c, x) :=
  ((p.tint C).reads_pin _).congr
    (((Reads.rep i).ev_pin_eq h).mono fun e => congrArg (c, ·) (e.mpr rfl))

@[simp] theorem paint_eq_paint {c d : C} {i j : p.Pin} :
    paint c i = paint d j ↔ c = d ∧ i = j := by
  refine ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h := (reads_paint c (Reads.rep i)).ev_pin_eq (reads_paint d (Reads.rep j))
  exact ⟨ev_const.mp (h.mono fun g => congrArg Prod.fst (g.mpr e)),
    (Reads.rep i).eq (Reads.rep j) (h.mono fun g => congrArg Prod.snd (g.mpr e))⟩

@[elab_as_elim]
theorem paint_induction {P : (p.tint C).Pin → Prop} (k : (p.tint C).Pin)
    (h : ∀ c i, P (paint c i)) : P k := by
  obtain ⟨x, hx⟩ := exists_reads k
  obtain ⟨c, hc⟩ : ∃ c : C, Ev (x.1 = c) := by
    by_contra! hf
    have : Ev (∀ c, x.1 ≠ c) := Filter.eventually_all.mpr fun c => ev_not.mpr (hf c)
    exact ev_const.mp (this.mono fun g => g _ rfl)
  have hm : Ev (x.2 ∈ p.nodes) := hx.pin_mem.mono fun g => (Finset.mem_product.mp g).2
  rw [hx.eq (reads_paint c (p.reads_pin hm)) (hc.mono fun g => Prod.ext g rfl)]
  exact h ..

private theorem painted (k : (p.tint C).Pin) :
    ∃ t : C × p.Pin, paint t.1 t.2 = k := paint_induction k fun c i => ⟨(c, i), rfl⟩

def color (k : (p.tint C).Pin) : C := (painted k).choose.1
def plain (k : (p.tint C).Pin) : p.Pin := (painted k).choose.2

@[simp] theorem paint_plain (k : (p.tint C).Pin) :
    paint (color k) (plain k) = k := (painted k).choose_spec
@[simp] theorem color_paint (c : C) (i : p.Pin) :
    color (paint c i) = c := (paint_eq_paint.mp (paint_plain _)).1
@[simp] theorem plain_paint (c : C) (i : p.Pin) :
    plain (paint c i) = i := (paint_eq_paint.mp (paint_plain _)).2

variable {k : (p.tint C).Pin} {x : Hy (p.tint C).Index}

theorem tint_eta (h : Reads k x) : Ev (x = (color k, rep (plain k))) :=
  (h.ev_pin_eq (reads_paint _ (Reads.rep (plain k)))).mono fun e => e.mpr (paint_plain k).symm

theorem ev_color (h : Reads k x) : Ev (x.1 = color k) :=
  (tint_eta h).mono fun e => congrArg Prod.fst e

@[zread] theorem reads_plain (h : Reads k x) : Reads (plain k) x.2 :=
  (Reads.rep _).congr ((tint_eta h).mono fun e => congrArg Prod.snd e.symm)

/-- Select according to color. Use this to help `zread` when varying over pins. -/
@[expose] def byColor {A : Type} (v : C → A) (k : (p.tint C).Pin) : A := v (color k)

@[zread] theorem reads_byColor {A R : Type} [Reps A R] {v : C → A} {y : Hy (C → R)}
    (hv : Reads v y) (h : Reads k x) : Reads (byColor v k) (y x.1) :=
  (hv _).congr ((ev_color h).mono fun e => congrArg _ e.symm)

/-! ### Splitting vectors -/

def slice (u : (p.tint C).V) (c : C) : p.V := ⟨fun i => u (paint c i), by zread⟩

def patch (v : C → p.V) : (p.tint C).V := ⟨fun k => byColor v k (plain k), by zread⟩

theorem slice_apply (u : (p.tint C).V) (c : C) (i) : slice u c i = u (paint c i) := by rfl

theorem patch_apply (v : C → p.V) (k) : patch v k = v (color k) (plain k) := by rfl

@[simp] theorem patch_paint (v : C → p.V) (c i) : patch v (paint c i) = v c i := by
  rw [patch_apply, color_paint, plain_paint]

@[simp] theorem slice_patch (v : C → p.V) : slice (patch v) = v :=
  funext fun _ => V.ext fun _ => patch_paint ..

@[simp] theorem patch_slice (u : (p.tint C).V) : patch (slice u) = u :=
  V.ext fun _ => by rw [patch_apply, slice_apply, paint_plain]

@[zread] theorem reads_slice {u : (p.tint C).V} {f : Hy ((p.tint C).Index → ℂ)}
    (h : Reads u f) (c : C) : Reads (slice u c) (fun j => f (c, j)) := by
  intro i _ x hx
  exact h.pin_apply (reads_paint c hx)

@[zread] theorem reads_patch {v : C → p.V} {g : Hy (C → p.Index → ℂ)}
    (h : Reads v g) : Reads (patch v) (fun x => g x.1 x.2) := by
  intro k _ x hx
  exact (reads_byColor h hx).pin_apply (reads_plain hx)

theorem tint_integral [GenericTheory] {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {f : (p.tint C).Pin → B} (hf : Lifts f) :
    integralZ (p.tint C).pinZ f = ∑ c : C, ∫ᶻ i, f (paint c i) ∂p.pinZ := by
  obtain ⟨g, hg⟩ := hf
  refine (reads_sum hg).eq (y := ∑ c : C, ∑ i ∈ p.nodes, g (c, i)) ?_
    (.of_forall (Finset.sum_product ..))
  zread [hg]

theorem tint_ip [GenericTheory] (u v : (p.tint C).V) :
    u.ip v = ∑ c : C, (slice u c).ip (slice v c) := by
  simp only [V.ip_def, slice_apply]
  exact tint_integral (by zread)

variable [GenericTheory]

theorem size_sq_tint (u : (p.tint C).V) :
    u.size ^ 2 = ∑ c : C, (slice u c).size ^ 2 := by
  simp only [V.sq_size, tint_ip u]
  exact map_sum KC.reₗ _ _

theorem size_slice_le (u : (p.tint C).V) (c) : (slice u c).size ≤ u.size := by
  rw [← sq_le_sq₀ (V.size_nonneg _) (V.size_nonneg _), size_sq_tint]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (slice u i).size) (Finset.mem_univ _)

@[zprice_rule slice] theorem valZ_slice (u : (p.tint C).V) (c) : valZ u ≤ valZ (slice u c) :=
  valZ_le_valZ.mpr fun _ h =>
    V.price_size_iff.mp (h.size.of_le (V.size_nonneg _) (size_slice_le u c))

theorem price_slice_iff {r : ℝ} {u : (p.tint C).V} :
    Price r u ↔ ∀ c, Price r (slice u c) := by
  refine ⟨fun h c => valZ_le_valZ.mp (valZ_slice u c) _ h, fun h => ?_⟩
  have g : Price (r + r) (u.size ^ 2) := by
    rw [size_sq_tint]
    exact Price.sum fun c _ => by rw [sq]; exact (h c).size.mul (h c).size
  zprice [g]

@[simp] theorem price_patch {r : ℝ} {v : C → p.V} :
    Price r (patch v) ↔ Price r v := by
  rw [price_slice_iff, slice_patch]
  rfl

@[zprice_rule patch] theorem valZ_patch (v : C → p.V) : valZ (patch v) = valZ v :=
  le_antisymm (valZ_le_valZ.mpr fun _ => price_patch.mp)
    (valZ_le_valZ.mpr fun _ => price_patch.mpr)

/-! ## Counting measure helpers -/

open scoped Classical

def pinInd (i j : p.Pin) : K := if i = j then 1 else 0

omit [GenericTheory] in
@[simp] theorem pinInd_self (i : p.Pin) : pinInd i i = 1 := ite_eq_left rfl

omit [GenericTheory] in
theorem pinInd_zero {i j : p.Pin} (h : i ≠ j) : pinInd i j = 0 := ite_eq_right h

omit [GenericTheory] in
@[zread] theorem reads_pinInd {i j : p.Pin} {x y : Hy p.Index} (hi : Reads i x) (hj : Reads j y) :
    Reads (pinInd i j) (if x = y then 1 else 0) := by
  rw [pinInd]
  split
  · exact Reads.one.congr ((hi.ev_pin_eq hj).mono fun h => (ite_eq_left (h.mpr ‹_›)).symm)
  · exact Reads.zero.congr ((hi.ev_pin_eq hj).mono fun h => (ite_eq_right (mt h.mp ‹_›)).symm)

theorem integral_pinInd (i : p.Pin) : ∫ᶻ j, pinInd j i ∂p.pinZ = 1 := by
  have h := Reads.rep i
  refine (reads_sum (g := fun y => if y = rep i then 1 else 0)
    (by zread [h])).eq Reads.one ?_
  filter_upwards [h.pin_mem] with _ hm
  simp [hm]

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem integral_single {f : p.Pin → B} (i : p.Pin) (h : ∀ j, j ≠ i → f j = 0) :
    integralZ p.pinZ f = f i := by
  have : integralZ p.pinZ f = ∫ᶻ j, pinInd j i • f i ∂p.pinZ := by
    refine integralZ_congr fun j _ => ?_
    by_cases hj : j = i
    · rw [hj, pinInd_self, one_smul]
    · rw [pinInd_zero hj, zero_smul, h j hj]
  rw [this, integralZ_smul_const, integral_pinInd, one_smul]

theorem le_integral {f : p.Pin → K} (hf : Lifts f) (h : ∀ j, 0 ≤ f j) (i) :
    f i ≤ integralZ p.pinZ f := by
  calc
    _ = ∫ᶻ j, pinInd j i • f i ∂p.pinZ := by
      rw [integralZ_smul_const, integral_pinInd, one_smul]
    _ ≤ _ := by
      refine integralZ_mono_finite p.mass_nonneg (by zread) hf fun j _ => ?_
      by_cases hj : j = i
      · rw [hj, pinInd_self, one_smul]
      · rw [pinInd_zero hj, zero_smul]
        exact h j

theorem integral_reindex {q : Pins} {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S]
    [RepsCart B S] {f : q.Pin → B} {r : p.Pin → q.Pin}
    (hr : Lifts r) (hb : Function.Bijective r) (hf : Lifts f) :
    ∫ᶻ i, f (r i) ∂p.pinZ = integralZ q.pinZ f := by
  calc
    _ = ∫ᶻ i, ∫ᶻ j, pinInd j (r i) • f j ∂q.pinZ ∂p.pinZ := ?_
    _ = ∫ᶻ j, ∫ᶻ i, pinInd j (r i) • f j ∂p.pinZ ∂q.pinZ :=
      integralZ_swap_finite (by unfold Function.uncurry; zread [hf, hr])
    _ = _ := ?_
  · refine integralZ_congr fun i _ => ?_
    rw [integral_single (r i), pinInd_self, one_smul]
    intro j hj
    rw [pinInd_zero hj, zero_smul]
  · refine integralZ_congr fun j _ => ?_
    obtain ⟨i, rfl⟩ := hb.2 j
    rw [integral_single i, pinInd_self, one_smul]
    intro k hk
    rw [pinInd_zero (mt (@hb.1 i k) (Ne.symm hk)), zero_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pins
