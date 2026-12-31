module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Profit
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.NumberTheory.Langlands.BlochKato.SW.Life

/-!
# Assay meters on marker space

Sensors synchronized with an orthonormal basis extending the diagonals.
Used as the assay columns. At a diagonal column the spectral sensor requests
the seat profile itself (and no other profile); at off-diagonal columns
the spectral sensor is zero, even though a tilt meter may be active there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Analysis.Langlands Probability.Langlands

open _root_.MeasureTheory Filter
open scoped Classical Topology
open _root_.Matrix
open scoped ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace

/-- Coordinate axis in marker return space. -/
def blip {m : Type} [DecidableEq m] (i : m) : Herm m :=
  .mk (single i i 1) (by simp [IsHermitian])

lemma blip_read {m : Type} [DecidableEq m] [Fintype m] (X : Herm m) (i : m) :
    ⟪X, blip i⟫ = (X.val i i).re := by
  rw [real_inner_comm, inner_tr]
  change ((single i i (1 : ℂ) * X.val).trace).re = _
  rw [trace_single_mul]
  simp

/-- A basis supporting all marker diagonal sensors. -/
structure Meters (n : ℕ) (T : Type) [Fintype T] where
  I : Type
  [finite : Fintype I]
  b : OrthonormalBasis I ℝ (Return n T)
  atPos : ReelIx n T ↪ I
  read (i) : b (atPos i) = blip i

attribute [instance] Meters.finite

set_option backward.isDefEq.respectTransparency.types false in
lemma meters (n : ℕ) (T : Type) [Fintype T] : Nonempty (Meters n T) := by
  let f : ReelIx n T → Return n T := blip
  have h : Orthonormal ℝ f := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    rw [blip_read]
    change ((single i i (1 : ℂ)) j j).re = _
    by_cases e : i = j <;> simp [single, e]
  have g : Orthonormal ℝ ((↑) : Set.range f → Return n T) := by
    refine orthonormal_iff_ite.mpr ?_
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    simpa [h.linearIndependent.injective.eq_iff] using orthonormal_iff_ite.mp h i j
  obtain ⟨u,b,l,e⟩ := g.exists_orthonormalBasis_extension
  exact ⟨⟨_, b, ⟨fun i => ⟨_, l (Set.mem_range_self i)⟩,
    fun _ _ r => h.linearIndependent.injective (congrArg Subtype.val r)⟩, fun i => congrFun e _⟩⟩


section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {M : Age.Score G}

private lemma zero_kernel : M.Kernel 0 0 :=
  ⟨continuous_const, ⟨0, by simp⟩, fun _ => by simp⟩

lemma kernel {f : Age G} (h : M.Test f) : M.Kernel f (M.K f) := by
  rw [Age.Score.K, dite_eq_left h]
  exact h.choose_spec

private lemma k_zero (m : M.Sound) : M.K 0 = 0 :=
  m.Kernel_unique (kernel ⟨_,zero_kernel⟩) zero_kernel

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type}
variable [Fintype T] {H : Hall B T} {r : Roll K} {d : Drum T}

abbrev PulseBank (B : Movie K n 1) (T : Type) :=
  ∀ k, T → Age (B.C.G k)

namespace Meters

variable (m : Meters n T)

/-- Spectral query of a column. -/
def request (f : PulseBank B T) (k : ℕ) (i : m.I) :=
  if h : i ∈ Set.range m.atPos then f k h.choose.1.1 else 0

lemma at_pos (f : PulseBank B T) (k i) :
    m.request f k (m.atPos i) = f k i.1.1 := by
  have h := Set.mem_range_self (f:=m.atPos) i
  rw [request,dite_eq_left h, m.atPos.injective h.choose_spec]

variable {f : PulseBank B T}

lemma test (fit : d.Fits H r f) (k i) :
    (B.C.score r k).Test (m.request f k i) := by
  rw [request]
  split
  · exact fit.test ..
  · exact ⟨_,zero_kernel⟩

lemma bound (fit : d.Fits H r f) (i) :
    ∃ C, ∀ k z, |(B.C.score r k).K (m.request f k i) z| ≤ C := by
  by_cases h : i ∈ Set.range m.atPos
  · simp only [request,dite_eq_left h]
    exact fit.bound _
  · exact ⟨0, fun k _ => by
      rw [request,dite_eq_right h,k_zero (B.C.score_valid r k).toSound]
      simp⟩

lemma sum_diag {g : m.I → ℝ} (h : ∀ i, i ∉ Set.range m.atPos → g i = 0) :
    ∑ i, g i = ∑ c, ∑ a, g (m.atPos (c,a)) := by
  rw [← Finset.sum_subset (s₁:=Finset.univ.map m.atPos) (Finset.subset_univ _)
    (fun i _ hi => h i (by simpa using hi)),
    Finset.sum_map,Fintype.sum_prod_type]

lemma cost (fit : d.Fits H r f) (k) :
    ∑ i, (B.C.score r k).Q (m.request f k i) = d.spec n := by
  rw [m.sum_diag (fun i hi => by simp [request, hi, Age.Score.Q])]
  simp [at_pos,fit.q,Drum.spec, Finset.mul_sum, block, Cal.Sq]

def impact (r : Roll K) (f : PulseBank B T) (k i) (z : Patch.rel.X B.C k)
    (X : Return n T) :=
  Age.rt z * ⟪X, m.b i⟫ * (B.C.score r k).K (m.request f k i) z

lemma impacts (r : Roll K) (f : PulseBank B T) (k z) (X : Return n T) :
    ∑ i, m.impact r f k i z X = ∑ c : Cable T,
      (Age.rt z * (B.C.score r k).K (f k c.1) z) * tr (segment X.val c c) := by
  rw [m.sum_diag (fun i hi => by simp [impact, request, hi,
    k_zero (B.C.score_valid r k).toSound])]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tr, trace, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [impact, m.read, blip_read, at_pos]
    exact mul_right_comm ..

end Meters

set_option backward.isDefEq.respectTransparency.types false in
/-- Total return in the thermal direction. -/
lemma return_total (X : Return n T) : ⟪X, 1⟫ = ∑ c, tr (segment X.val c c) := by
  rw [inner_tr]
  change tr (X.val * 1) = _
  rw [Matrix.mul_one]
  simp only [tr, trace, Complex.re_sum, Fintype.sum_prod_type (α₁ := (Cable T))]
  rfl

namespace Shadow

variable {W : Wave B} (S : Shadow H W)

/-- Diagonal deficit by cable. -/
def waste (c : Cable T) : W.Air ℝ :=
  if c.2 then 0 else S.leak.out c.1

def heat (x : Return n T) : W.Air ℝ :=
  fun a i z => ⟪S.R a i z, x⟫

set_option backward.isDefEq.respectTransparency.types false in
lemma waste_sum (a i z) : ∑ c, S.waste c a i z = S.leak.output a i z := by
  rw [Fintype.sum_prod_type]
  simp [waste, Leak.output]

namespace Valid

variable {S} (v : S.Valid)
include v

lemma trace (a i z c) :
    tr (segment (S.R a i z).val c c) + S.waste c a i z =
      block n * (H.seat c.1).depth a z := by
  rcases c with ⟨s,_|_⟩ <;>
    simp [(v.shape a i z).diag, Hall.temps, waste,block, Cal.Sq, Leak.out,mul_comm]

lemma waste_nonneg (h : H.Sound) (c a i z) :
    0 ≤ S.waste c a i z := by
  unfold waste; split
  · exact le_rfl
  · exact v.nice.out_nonneg h ..

lemma heat (x) : H.Tight (S.heat x) :=
  v.tight.comp (continuous_id.inner continuous_const) (inner_zero_left _)

lemma nonneg (a i z) : 0 ≤ S.heat 1 a i z := by
  rw [Shadow.heat,return_total]
  exact Finset.sum_nonneg fun _ _ => (v.shape a i z).tr _

lemma heat_eq (a i z) :
    S.heat 1 a i z + S.leak.output a i z =
      block n * ∑ c : Cable T, (H.seat c.1).depth a z := by
  rw [Shadow.heat, return_total, ← S.waste_sum, ← Finset.sum_add_distrib]
  simp [v.trace, Finset.mul_sum]

lemma total_nonneg (i j) : 0 ≤ H.due (along j (S.heat 1)) i :=
  H.total_nonneg fun _ _ => mul_nonneg (Patch.fee_nonneg ..) (v.nonneg ..)

lemma total_heat (h : H.Sound) {f : PulseBank B T} (fit : d.Fits H r f) (i j) :
    H.due (along j (S.heat 1)) i + H.due (along j S.leak.output) i =
      d.weight n j := by
  rw [Deck.due,Deck.due, ← H.total_add
    (fun a => ((v.heat _).along _).integrable a _)
    (fun a => ((v.nice.tight_output h).along _).integrable a _)]
  simp_rw [along, ← mul_add, v.heat_eq, mul_left_comm _ (block n)]
  rw [H.total_mul]
  simp_rw [Finset.mul_sum]
  rw [H.total_sum Finset.univ (fun c _ a => (((h.seat c.1).tight W).along j).integrable a i)]
  simp_rw [fit.mom]
  rfl

end Valid
end Shadow

omit [Fintype T] in
private lemma impact_integrable {W : Wave B} {x : W.Air ℝ}
    (hx : H.Tight x) (i) {f} (hf : (B.C.score r (W.k i)).Test f) :
    Integrable (fun z => Age.rt z * x .rel i z * (B.C.score r _).K f z) (W.μ .rel i) := by
  obtain ⟨_,b⟩ := (kernel hf).bounded
  apply Integrable.mul_bdd _ (kernel hf).continuous.aestronglyMeasurable
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (b z))
  exact (hx.liftPitch (r := fun _ y a => Real.exp (y/2) * a)
    (fun _ => by fun_prop) (fun _ _ => mul_zero _)).integrable .rel i

omit [Fintype T] in
private lemma depth_impact (h : H.Sound) {f : PulseBank B T} (fit : d.Fits H r f)
    {W : Wave B} (i : W.I) (s : T) :
    (let u : W.X .rel i → ℝ := fun z =>
      Age.rt z * (H.seat s).depth .rel z * (B.C.score r _).K (f _ s) z
    Integrable u (W.μ .rel i) ∧ ∫ z, u z ∂(W.μ .rel i) = 2 * d.q s) := by
  dsimp
  refine ⟨impact_integrable ((h.seat s).tight W) i (fit.test ..), ?_⟩
  have e := (kernel (fit.test (W.k i) s)).inner (f _ s)
  simp_rw [Age.sig_apply,fit.rel] at e
  refine e.symm.trans ?_
  rw [real_inner_self_eq_norm_sq, ← fit.q (W.k i),Age.Score.Q]
  ring

namespace Shadow

variable {W : Wave B} (S : Shadow H W)

/-- Stage penalty. -/
def price (i : W.I) :=
  H.tax * (H.due (along false S.leak.output) i + H.due (along true S.leak.output) i)

namespace Valid

variable {S} (v : S.Valid) (h : H.Sound)
include v h

lemma price : Tendsto S.price W.U.f (𝓝 (penalty S)) :=
  (((v.nice.tight_output h).along false).value.add
    ((v.nice.tight_output h).along true).value).const_mul _

private lemma price_ge (i) :
    (let p : W.X .rel i → ℝ := fun z => (H.tax * (1 + Age.u z)) * S.leak.output .rel i z
    Integrable p (W.μ .rel i) ∧ ∫ z, p z ∂(W.μ .rel i) ≤ S.price i) := by
  let s := S.leak.output
  let f := along false s
  let g := along true s
  let t : W.Air ℝ := fun a i z => H.tax * (f a i z + g a i z)
  have hf := (v.nice.tight_output h).along false
  have hg := (v.nice.tight_output h).along true
  have tm := (hf.add hg).mul_left H.tax
  have ne (a i z) : 0 ≤ t a i z := by
    have b : 0 ≤ s a i z := Finset.sum_nonneg fun _ _ => v.nice.out_nonneg h ..
    exact mul_nonneg h.tax (add_nonneg (mul_nonneg (Patch.fee_nonneg ..) b)
      (mul_nonneg (Patch.fee_nonneg ..) b))
  dsimp only
  rw [show (fun z => (H.tax * (1 + Age.u z)) * S.leak.output .rel i z) = t .rel i from by
    funext z; rw [mul_assoc,add_mul]; rfl]
  refine ⟨tm.integrable .., ?_⟩
  rw [Shadow.price,Deck.due,Deck.due, ← H.total_add
    (fun a => hf.integrable a _) (fun a => hg.integrable a _), ← H.total_mul]
  exact Finset.single_le_sum (f := fun a => ∫ z, t a i z ∂(W.μ a i))
    (fun _ _ => integral_nonneg (ne _ _)) H.rel_mem

variable {f : PulseBank B T} (fit : d.Fits H r f)
include fit

private lemma deficit (i) (z : W.X .rel i) (c : Cable T) :
    let α := (B.C.score r _).K (f _ c.1) z
    block n * (Age.rt z * (H.seat c.1).depth .rel z * α) ≤
      (Age.rt z * α) * tr (segment (S.R .rel i z).val c c) +
        (H.tax * (1 + Age.u z)) * S.waste c .rel i z := by
  intro α
  have e := v.trace .rel i z c
  by_cases hz : z ∈ (H.seat c.1).life .rel
  · have g : Age.rt z * α ≤ H.tax * (1 + Age.u z) :=
      (le_abs_self _).trans (fit.tax _ _ _ hz)
    have := v.waste_nonneg h c .rel i z
    linear_combination - (Age.rt z * α) * e + S.waste c .rel i z * g
  · have tr_zero' : tr (segment (S.R .rel i z).val c c) = 0 := by
      simp [(v.shape ..).zero c c (.inl hz)]
    rw [tr_zero', zero_add, Seat.depth_off hz, mul_zero] at e
    simp [Seat.depth_off hz,tr_zero',e]

lemma spec (m : Meters n T) (i) :
    2 * d.spec n ≤
      (∑ j, ∫ z, m.impact r f (W.k i) j z (S.R .rel i z) ∂(W.μ .rel i)) + S.price i := by
  have hi (j) : Integrable (fun z => m.impact r f (W.k i) j z (S.R .rel i z)) (W.μ .rel i) :=
    impact_integrable (v.heat _) _ (m.test fit ..)
  have hp := v.price_ge h i
  let g (c : Cable T) : W.X .rel i → ℝ := fun z => block n *
    (Age.rt z * (H.seat c.1).depth .rel z * (B.C.score r _).K (f _ c.1) z)
  have eq (c : Cable T) :
      (2 * block n) * d.q c.1 = ∫ z, g c z ∂(W.μ .rel i) := by
    unfold g
    rw [integral_const_mul, (depth_impact h fit i _).2]
    ring
  have hg (c) : Integrable (g c) (W.μ .rel i) :=
    (depth_impact h fit i c.1).1.const_mul _
  refine le_trans ?_ (add_le_add le_rfl hp.2)
  rw [Drum.spec, ← mul_assoc, Finset.mul_sum]
  simp_rw [eq]
  have sg := integrable_finsetSum Finset.univ fun c _ => hg c
  have si := integrable_finsetSum Finset.univ fun j _ => hi j
  rw [← integral_finsetSum _ (fun _ _ => hg _),
    ← integral_finsetSum _ (fun _ _ => hi _), ← integral_add si hp.1]
  refine integral_mono sg (si.add hp.1) (fun z => ?_)
  rw [m.impacts, ← S.waste_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun c _ => v.deficit h fit i z c)

end Valid
end Shadow

end OAI.NumberTheory.Langlands.BlochKato.SW
