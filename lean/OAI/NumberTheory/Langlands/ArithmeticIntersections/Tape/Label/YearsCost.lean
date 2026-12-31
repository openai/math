module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ContactDefs

/-! Contact calculations in finitely many years. -/

@[expose] public section
noncomputable section
-- Keep ambient compact group.
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open TimeGroup _root_.MeasureTheory Profile Set

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {p : Nat.Primes} {L : ℝ}
variable {u : G} {N M : ℕ} {f g : Profile G} {U V W : Cell G}

lemma integrable_scale (f : Profile G) : Integrable (fun z => scale z * f z) (kappa G) :=
  (f.weight 1).integrable.congr (Filter.Eventually.of_forall fun z => by simp [scale, weight_apply])

lemma integ_term (f : Profile G) (y : TimeGroup G) :
    Integrable (fun z => scale z * f z * f (z*y)) (kappa G) := by
  have hm : Measurable (fun z => f (z*y)) := f.measurable.comp (by fun_prop)
  obtain ⟨C,hC⟩ := f.bdd
  have h := (integrable_scale f).bdd_mul hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => hC _)
  exact h.congr (Filter.Eventually.of_forall fun z => mul_comm ..)

def feeTerm (p) (u : G) (N : ℕ) (f : Profile G) (z : TimeGroup G) :=
  scale z * f z * ∑ i ∈ Finset.range N, f (z * annual p u ^ (i+1))

lemma integrable_feeTerm (p) (u : G) (N) (f) : Integrable (feeTerm p u N f) (kappa G) := by
  unfold feeTerm
  simp only [Finset.mul_sum]
  exact integrable_finsetSum _ (fun i _ => integ_term ..)

lemma Based.bill (hf : Based p u U N f) (pit : Pitched p U) :
    contact p u f = logPrime p * ∫ z, feeTerm p u N f z ∂kappa G := by
  rw [contact,← Equiv.pnatEquivNat.symm.tsum_eq]
  congr 1
  change ∑' i : ℕ, (∫ z, scale z * f z * f (z * annual p u ^ (i+1)) ∂kappa G) = _
  rw [tsum_eq_sum (s := Finset.range N)]
  · unfold feeTerm
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integ_term ..)]
  · intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    refine (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)).trans (integral_zero ..)
    by_cases e : f z = 0
    · rw [e,mul_zero,zero_mul]
    suffices f (z * annual p u ^ (i+1)) = 0 by rw [this,mul_zero]
    by_contra e'
    obtain ⟨j,_,y,hy,rfl⟩ := hf e
    rw [mul_assoc,← pow_add] at e'
    obtain ⟨k,hk,x,hx,h⟩ := hf e'
    have := (pit.unique hy hx h).1
    omega

lemma Based.contact_limit (pit : Pitched p U) (hf : Based p u U N f)
    {g : ℕ → Profile G} (le : ∀ i, g i ≤ f)
    (lim : ∀ z, Filter.Tendsto (fun i => g i z) Filter.atTop (nhds (f z))) :
    Filter.Tendsto (fun i => contact p u (g i)) Filter.atTop (nhds (contact p u f)) := by
  simp_rw [fun i => (hf.down (le i)).bill pit,hf.bill pit]
  apply Filter.Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (feeTerm p u N f)
  · exact fun _ => (integrable_feeTerm ..).aestronglyMeasurable
  · exact integrable_feeTerm ..
  · refine fun i => Filter.Eventually.of_forall fun z => ?_
    have s := (scale_pos z).le
    unfold feeTerm
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg s ((g i).nonneg_apply _))
      (Finset.sum_nonneg fun _ _ => (g i).nonneg _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le i z) s)
      (Finset.sum_le_sum fun _ _ => le i _)
      (Finset.sum_nonneg fun _ _ => (g i).nonneg _) (mul_nonneg s (f.nonneg z))
  · exact Filter.Eventually.of_forall fun z =>
      ((lim z).const_mul _).mul (tendsto_finsetSum _ fun _ _ => lim _)

lemma Halves.foreign (h : Halves U V W) (pit : Pitched p U)
    (hf : Based p u V N f) (hg : Based p u W N g) {z} (hz : f z ≠ 0) (i : ℕ) :
    g (z * annual p u ^ i) = 0 := by
  by_contra h'
  obtain ⟨j,_,x,hx,rfl⟩ := hf hz
  obtain ⟨k,_,y,hy,e⟩ := hg h'
  rw [mul_assoc,← pow_add] at e
  obtain rfl := (pit.unique (h.left hx) (h.right hy) e).2
  exact Set.disjoint_left.mp h.2 hx hy

lemma Halves.cost (h : Halves U V W) (pit : Pitched p U)
    (hf : Based p u V N f) (hg : Based p u W N g) :
    (f ⊔ g).mass = f.mass + g.mass ∧
    contact p u (f ⊔ g) = contact p u f + contact p u g := by
  have fg : f ⊔ g = f + g := by
    ext z; rw [sup_apply,Profile.add_apply]
    by_cases hz : f z = 0
    · rw [hz,zero_add,max_eq_right (g.nonneg_apply _)]
    · rw [show g z = 0 by simpa using h.foreign pit hf hg hz 0,
        add_zero,max_eq_left (f.nonneg_apply _)]
  refine ⟨by rw [fg,mass_add],?_⟩
  have hs := (hf.up h.left).sup (hg.up h.right)
  rw [hs.bill pit,hf.bill (pit.mono h.left),hg.bill (pit.mono h.right),← mul_add,
      ← integral_add (integrable_feeTerm ..) (integrable_feeTerm ..)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  rw [fg]
  simp only [feeTerm,Profile.add_apply]
  by_cases hx : f z = 0
  · by_cases hy : g z = 0
    · simp [hx,hy]
    · simp [h.symm.foreign pit hg hf hy,hx]
  · have hy : g z = 0 := by simpa using h.foreign pit hf hg hx 0
    simp [h.foreign pit hf hg hx,hy]

lemma Ages.total_eq (a : Ages) (N) :
    a.total N = ∑ i ∈ Finset.range (N+1), a.col i := by
  induction N generalizing a with
  | zero => simp [Ages.total]
  | succ N ih =>
    rw [Finset.sum_range_succ', Ages.total, ih,add_comm]
    rfl

lemma years_split (pit : Pitched p U) (u : G) (a : Ages) (N) :
    years p u U a (N+1) = U.layer (a.col 0) +
      years p u (U.right (annual p u)) a.tail N := by
  rw [years_succ]
  ext z
  rw [sup_apply,Profile.add_apply]
  by_cases hz : z ∈ U
  · rw [(based_years ..).tail_zero pit hz,add_zero,max_eq_left (Profile.nonneg_apply ..)]
  · rw [Cell.layer_notMem hz,zero_add,max_eq_right (Profile.nonneg_apply ..)]

lemma years_mass (pit : Pitched p U) (u : G) (a : Ages) (N) :
    (years p u U a N).mass = U.size * a.total N := by
  induction N generalizing U a with
  | zero => exact Cell.mass_layer _ (a.nn _)
  | succ N ih =>
    rw [years_split pit,mass_add,Cell.mass_layer _ (a.nn _),ih (pit.right _),size_right,
      Ages.total,mul_add]

lemma years_fee (pit : Pitched p U) (u : G) (a : Ages) (N) (z : TimeGroup G) :
    feeTerm p u (N+1) (years p u U a (N+1)) z =
      a.col 0 * a.tail.total N * (scale z * U.layer 1 z) +
      feeTerm p u (N+1) (years p u (U.right (annual p u)) a.tail N) z := by
  let g := years p u (U.right (annual p u)) a.tail N
  have hg := based_years p u (U.right (annual p u)) a.tail N
  change _ = _ + feeTerm p u (N+1) g z
  unfold feeTerm
  by_cases hz : z ∈ U
  · rw [show g z = 0 from hg.tail_zero pit hz,mul_zero,zero_mul,add_zero,
      Cell.layer_mem hz,max_eq_left zero_le_one]
    have h0 : years p u U a (N+1) z = a.col 0 := by
      simpa using years_eval u pit a (Nat.zero_le (N+1)) hz
    have hs : ∑ i ∈ Finset.range (N+1), years p u U a (N+1) (z * annual p u ^ (i+1))
        = a.tail.total N := by
      rw [Ages.total_eq]
      exact Finset.sum_congr rfl fun i hi => years_eval u pit a (Finset.mem_range.mp hi) hz
    rw [h0,hs]
    ring
  · rw [years_split pit]
    rw [Profile.add_apply,Cell.layer_notMem hz, Cell.layer_notMem hz,mul_zero,mul_zero,zero_add,
      zero_add]
    by_cases he : g z = 0
    · unfold g at *
      rw [he,mul_zero,zero_mul,zero_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨j,_,x,hx,rfl⟩ := hg.tail_loc he
    rw [Profile.add_apply,mul_assoc,← pow_add,
      Cell.layer_notMem (pit.out hx u (show 0 < j+1+(i+1) by omega)), zero_add]

lemma years_contact {U : Tile G L} (pit : Pitched p U.cell) (u : G) (a : Ages) (N) :
    contact p u (years p u U.cell a N) = U.load p * (year p).cost a N := by
  induction N generalizing U a with
  | zero =>
    rw [(based_years ..).bill pit]
    simp [Stride.cost,feeTerm]
  | succ N ih =>
    let V := U.forward (year p) u
    let g := years p u (U.cell.right (annual p u)) a.tail N
    have c : contact p u g = U.load p * (year p).ratio * (year p).cost a.tail N := by
      have vc : V.cell = U.cell.right (annual p u) := by rw [← year_step]; rfl
      unfold g
      rw [← vc,ih (by rw [vc]; exact pit.right _),Tile.load_forward]
    rw [(based_years ..).bill pit]
    simp_rw [years_fee pit]
    rw [integral_add ((integrable_scale _).const_mul _) (integrable_feeTerm ..),
      integral_const_mul,mul_add,← (based_years ..).tail_up.bill pit,c,Stride.cost]
    change logPrime p * (_ * (U.cell.layer 1).moment) + _ = _
    unfold Tile.load
    ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
