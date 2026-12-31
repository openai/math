module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BarInduction
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Profiles aligned for a crossing

An extension lemma: for a closed crossing relation stable under sup,
the rule on aligned bars implies the rule on aligned profiles, even
at the exact aperture and assuming only a pointwise match.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Profile Set

variable {G : Type*} [Group G]

/-- Physical duration per thickness in the crossing aperture at a point. -/
def aperture (p : Nat.Primes) (z z' : TimeGroup G) : ℝ :=
  logPrime p * min (Real.exp z.1.toAdd) (Real.exp z'.1.toAdd)

variable [TopologicalSpace G] [MeasurableSpace G]

/-- The profile conditions for `f` should imply those for `g` via the
return `r`, through windows of duration `d`. -/
def Aligned (p : Nat.Primes) (r : TimeGroup G) (d : ℝ) (f g : Profile G) : Prop :=
  ∀ z : TimeGroup G, 0 < g (z*r) → d ≤ (f z - g (z*r)) * aperture p z (z*r)

variable [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G]

/-- A relation satisfying the crossing rules on bars. -/
structure CrossRule (L : ℝ) (p : Nat.Primes) (r : TimeGroup G) (d : ℝ)
    (R : Profile G → Profile G → Prop) : Prop where
  pos : 0 < L
  dur : 0 < d
  closed : IsClosed {x : Profile G × Profile G | R x.1 x.2}
  zero (f) : R f 0
  mono {f g g'} : R f g → g' ≤ g → R f g'
  sup {f f' g g'} : R f g → R f' g' → R (f ⊔ f') (g ⊔ g')
  atom {B C : Box L} :
    C.band = B.band.shift r.1.toAdd → C.age < B.age → d ≤ crossDepth p B C →
      ∀ {s t : Set G} (hs : MeasurableSet s) (ht : MeasurableSet t),
        (· * r.2) ⁻¹' t = s → R (B.bar hs) (C.bar ht)

end OAI.NumberTheory.Langlands.ArithmeticIntersections

end

end

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Profile Set Filter
open scoped Topology NNReal

variable {G : Type*} {p : Nat.Primes}

lemma aperture_pos (p : Nat.Primes) (z z' : TimeGroup G) :
    0 < aperture p z z' :=
  mul_pos (logPrime_pos _) (lt_min (Real.exp_pos _) (Real.exp_pos _))

variable [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {r : TimeGroup G} {d : ℝ} {f g : Profile G}

lemma Aligned.le (h : Aligned p r d f g) (hd : 0 ≤ d) (z : TimeGroup G) :
    g (z*r) ≤ f z := by
  by_cases hg : 0 < g (z*r)
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (hd.trans (h z hg)) (aperture_pos ..))
  exact (not_lt.mp hg).trans (f.nonneg_apply z)

variable [BorelSpace G] [IsTopologicalGroup G]

lemma Aligned.adjust (h : Aligned p r d f g) (f') :
    Aligned p r d f' (g - (f-f').right r) := by
  intro z
  rw [Profile.sub_apply,right_apply,mul_inv_cancel_right,Profile.sub_apply]
  intro pos
  have gt := (lt_max_iff.mp pos).resolve_right (lt_irrefl _)
  have nonneg : 0 ≤ max (f z - f' z) 0 := le_max_right ..
  apply (h z (by linarith)).trans
  refine mul_le_mul_of_nonneg_right ?_ (aperture_pos ..).le
  rw [max_eq_left gt.le]
  linarith [le_max_left (f z - f' z) 0]

variable [CompactSpace G]

namespace CrossRule

variable {L : ℝ} {R : Profile G → Profile G → Prop} (hr : CrossRule L p r d R)
include hr

private lemma strong_closed (a : ℝ) : IsClosed {f | ∀ g, Aligned p r a f g → R f g} := by
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm ?_ subset_closure
  intro f hf g h
  have ct : Continuous (fun f' => (f', g - (f-f').right r)) :=
    continuous_id.prodMk (continuous_const.sub
      ((isometry_right r).continuous.comp (continuous_const.sub continuous_id)))
  have h' : R f (g - (f-f).right r) :=
    closure_minimal (by exact fun f' hf' => hf' _ (h.adjust f')) (hr.closed.preimage ct) hf
  simpa using h'

private lemma strong_sup (a : ℝ) {f f'}
    (h₁ : ∀ g, Aligned p r a f g → R f g)
    (h₂ : ∀ g, Aligned p r a f' g → R f' g) :
    ∀ g, Aligned p r a (f ⊔ f') g → R (f ⊔ f') g := by
  intro g h
  refine hr.mono (hr.sup (h₁ _ (h.adjust f)) (h₂ _ (h.adjust f'))) ?_
  intro z
  simp only [sup_apply,Profile.sub_apply,right_apply]
  rcases le_total (f (z*r⁻¹)) (f' (z*r⁻¹)) with h|h
  · apply le_max_of_le_right; rw [max_eq_right h]; simp
  · apply le_max_of_le_left; rw [max_eq_left h]; simp

private lemma strong_atom {k : ℝ} (hk : 0 < k)
    {B : Box L} (small : Real.exp B.band.len ≤ k) {s : Set G} (hs : MeasurableSet s)
    (h : Aligned p r (k*d) (B.bar hs) g) :
    R (B.bar hs) g := by
  let J := B.band.shift r.1.toAdd
  let t := (· * r.2⁻¹) ⁻¹' s
  have ht : MeasurableSet t :=
    hs.preimage ((continuous_id.mul continuous_const).measurable)
  let rate := logPrime p * min B.band.lower J.lower
  have rp : 0 < rate :=
    mul_pos (logPrime_pos _) (lt_min B.band.lower_pos J.lower_pos)
  let a := B.age - d / rate
  have bound : ∀ y, 0 < g y → g y ≤ a ∧ y.1.toAdd ∈ J.region ∧ y.2 ∈ t := by
    intro y
    obtain ⟨z, rfl⟩ : ∃ z, z*r = y := ⟨y*r⁻¹, by simp⟩
    intro pos
    have le := h.le (mul_pos hk hr.dur).le z
    have mem := (Box.bar_pos_iff ..).mp (pos.trans_le le)
    have hz := h z pos
    rw [Box.bar_mem _ _ mem] at le hz
    have m : (z*r).1.toAdd ∈ J.region :=
      ⟨add_lt_add_left mem.1.1 _, add_le_add_left mem.1.2 _⟩
    refine ⟨?_, m, ?_⟩
    swap
    · simpa [t] using mem.2
    have upper (I : FBand L) (ilen : I.len = B.band.len) {x} (hx : x ∈ I.region) :
        Real.exp x ≤ k * I.lower := by
      apply (Real.exp_le_exp.mpr hx.2).trans
      have : Real.exp I.len ≤ k := ilen ▸ small
      rw [FBand.len,Real.exp_sub] at this
      exact (div_le_iff₀ I.lower_pos).mp this
    have ap : aperture p z (z*r) ≤ k * rate := by
      rw [aperture,show k * rate = logPrime p * (k * min B.band.lower J.lower) by unfold rate; ring,
        mul_min_of_nonneg _ _ hk.le]
      exact mul_le_mul_of_nonneg_left
        (min_le_min (upper _ rfl mem.1) (upper J (FBand.shift_len ..) m)) (logPrime_pos _).le
    apply le_sub_comm.mpr
    apply (div_le_iff₀ rp).mpr
    apply le_of_mul_le_mul_left _ hk
    rw [mul_left_comm]
    exact hz.trans (mul_le_mul_of_nonneg_left ap (sub_nonneg.mpr le))
  by_cases ha : 0 < a
  · let C : Box L := ⟨J,a,ha⟩
    have age : C.age < B.age := sub_lt_self _ (div_pos hr.dur rp)
    have dep : d ≤ crossDepth p B C := by
      rw [crossDepth,mul_assoc]
      change d ≤ (B.age - (B.age - d/rate)) * rate
      rw [sub_sub_cancel,div_mul_cancel₀ _ rp.ne']
    refine hr.mono (hr.atom rfl age dep hs ht (by ext; simp [t])) ?_
    intro y
    rcases le_or_gt (g y) 0 with e|pos
    · exact e.trans (Profile.nonneg_apply ..)
    rw [Box.bar_mem _ _ (bound y pos).2]
    exact (bound y pos).1
  refine hr.mono (hr.zero _) (fun y => not_lt.mp fun pos => ha (pos.trans_le (bound y pos).1))

private lemma strong {k : ℝ} (hk : 1 < k) (f) :
    ∀ g, Aligned p r (k*d) f g → R f g := by
  let P := fun f => ∀ g, Aligned p r (k*d) f g → R f g
  refine Box.cover_induction (lt_min hr.pos (Real.log_pos hk)) (P := P)
    ?_ (fun _ _ _ => hr.strong_sup _) f
  intro B f fit
  refine Box.bar_induction (P := P) ?_ ?_ (fun _ _ _ _ _ => hr.strong_sup _) fit
  · exact (hr.strong_closed _).preimage (continuous_id.inf continuous_const)
  · intro C _ s hs g h
    have kp : 0 < k := zero_lt_one.trans hk
    have small : Real.exp C.band.len ≤ k :=
      (Real.exp_le_exp.mpr (C.band.len_le.trans (min_le_right ..))).trans (Real.exp_log kp).le
    exact hr.strong_atom (B := C.relax (min_le_left ..)) kp small hs h

theorem of_aligned (h : Aligned p r d f g) : R f g := by
  have ct : Continuous (fun k : ℝ≥0 => (k • f, g)) := by fun_prop
  suffices h' : R ((1 : ℝ≥0) • f) g by simpa using h'
  refine (hr.closed.preimage ct).mem_of_tendsto
    (show Tendsto id (𝓝[>] (1 : ℝ≥0)) (𝓝 1) from tendsto_id.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 1 < k)
  apply hr.strong (show (1 : ℝ) < k from hk)
  intro z pos
  rw [Profile.smul_apply]
  apply (mul_le_mul_of_nonneg_left (h z pos) k.coe_nonneg).trans
  rw [← mul_assoc,mul_sub]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (le_mul_of_one_le_left pos.le (show (1:ℝ) ≤ k from hk.le)) _)
    (aperture_pos ..).le

end CrossRule
end OAI.NumberTheory.Langlands.ArithmeticIntersections
