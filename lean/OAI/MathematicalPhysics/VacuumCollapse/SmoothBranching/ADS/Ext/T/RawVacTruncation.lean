module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.PatchLuma
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Studio

/-!
# Uniform truncation

`Luma.Reg` already has a powerful spectral restriction: only
*standard* frequencies. Under liftability in all variables,
we get uniformity through the whole support ring.

See ADS, torus construction and private ring class.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Ultra Filter

namespace RawVac

/-- Countable covers, by detectable predicates, of a relatively
closed part of a compact set. -/
lemma subcover {A R ι : Type} [Reps A R] [Countable ι]
    {U V : Set A} (h : CompactZ V) (hu : U ⊆ V)
    (d : DetectOn V (fun a => a ∉ U))
    (P : ι → A → Prop) (hs : ∀ i, DetectOn U (P i))
    (hc : ∀ a ∈ U, ∃ i, P i a) :
    ∃ s : Finset ι, ∀ a ∈ U, ∃ i ∈ s, P i a := by
  classical
  obtain ⟨v, m⟩ := h
  obtain ⟨e,he,me⟩ := d.tests_mono
  choose t ht mt using fun i => (hs i).tests_mono

  obtain ⟨s,sm,sl⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  have claim : ∃ n, Ev (∀ y, y ∈ v → e n y ∨ ∃ i ∈ s n, t i n y) := by
    apply uniformize (fun n y => y ∈ v → e n y ∨ ∃ i ∈ s n, t i n y)
    · apply Ev.of_forall
      intro _ y a b le h hy
      rcases h hy with h|⟨i,hi,h⟩
      · exact .inl (me _ le h)
      · exact .inr ⟨i, sm le hi, mt i _ le h⟩
    · intro y
      by_cases hy : Ev (y ∈ v)
      · obtain ⟨a,ha,r⟩ := m.sound hy
        by_cases au : a ∈ U
        · obtain ⟨i,hi⟩ := hc a au
          obtain ⟨n,hn⟩ := (ht i au r).mp hi
          obtain ⟨k,le,sk⟩ := ((eventually_ge_atTop n).and
            (sl.eventually (eventually_ge_atTop {i}))).exists
          exact ⟨k, hn.mono fun h _ => .inr ⟨i, sk (Finset.mem_singleton_self i), mt i _ le h⟩⟩
        · obtain ⟨n,hn⟩ := (he ha r).mp au
          exact ⟨n,hn.mono fun h _ => .inl h⟩
      · exact ⟨0, (ev_not.mpr hy).mono fun h g => (h g).elim⟩
  obtain ⟨n,hn⟩ := claim
  refine ⟨s n, fun a ha => ?_⟩
  obtain ⟨y, hy, r⟩ := m.complete (hu ha)
  rcases ev_or.mp ((hn.and hy).mono fun h => h.1 y h.2) with g|g
  · exact ((he (hu ha) r).mpr ⟨n,g⟩ ha).elim
  by_contra! bad
  have f : Ev (∀ i ∈ s n, ¬ t i n y) :=
    (eventually_all_finite (s n).finite_toSet).mpr fun i hi =>
      ev_not.mpr fun h => bad i hi ((ht i ha r).mpr ⟨n,h⟩)
  obtain ⟨_,⟨i,hi,w⟩,b⟩ := (g.and f).exists_point
  exact b i hi w

lemma subcover_price [Zoom] [IntegrationTheory]
    {A R ι : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [Countable ι]
    {U : Set A} (b : ℝ) (hb : ∀ a ∈ U, Price b a)
    (d : DetectOn Set.univ (fun a => a ∉ U))
    (P : ι → A → Prop) (hs : ∀ i, DetectOn U (P i))
    (hc : ∀ a ∈ U, ∃ i, P i a) :
    ∃ s : Finset ι, ∀ a ∈ U, ∃ i ∈ s, P i a := by
  classical
  obtain ⟨_,m,_,h⟩ := hasCompactSupportZ_iff_bound.mpr
    (show BoundSupportZ (fun a => if a ∈ U then 1 else 0) from
      ⟨b,fun x hx => hb x (by by_contra e; exact hx (ite_eq_right e))⟩)
  exact subcover m (fun x hx => h x trivial (by simp [hx]))
    (d.mono (Set.subset_univ _)) P hs hc

/-- Standard frequency. -/
abbrev Note := Fin 2 → ℤ

def castFreq [Zoom] : Note →+ KV 2 where
  toFun k i := (k i : K)
  map_zero' := funext fun _ => Int.cast_zero
  map_add' _ _ := funext fun _ => Int.cast_add _ _

section

variable [Zoom]

lemma freq_inj : Function.Injective castFreq :=
  fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)

lemma integer {x : KV 2} : CartInt x ↔ ∀ i, IntK (x i) := by
  simp [cartInt_pi]

lemma freq_int (k : Note) : CartInt (castFreq k) := integer.mpr fun _ => IntK.intCast _

lemma freq_of {x : KV 2} (h : CartInt x) (g : Limited x) : ∃ k, x = castFreq k :=
  let ⟨k,hk⟩ := Classical.axiomOfChoice fun i =>
    (limited_pi_iff.mp g i).exists_int (integer.mp h i)
  ⟨k,funext hk⟩

lemma freq_unique {x y : KV 2} (h : CartInt x) (k : CartInt y) (e : High 0 (x-y)) : x = y := by
  funext i
  have g : |x i - y i| < 1 := by simpa using (e.apply i).abs_lt_mon
  rcases lt_trichotomy (x i) (y i) with l|l|l
  · exact absurd ((integer.mp h i).add_one_le (integer.mp k i) l)
      (by linarith [(abs_lt.mp g).1])
  · exact l
  · exact absurd ((integer.mp k i).add_one_le (integer.mp h i) l)
      (by linarith [(abs_lt.mp g).2])

end

section

variable [Request] [Design] [Block]

private def domain : Set (KV 2 × KV 2) :=
  {a | Luma.Ring a.1 ∧ Price 0 a.2 ∧ CartInt a.2}

private lemma detect :
    DetectOn Set.univ (fun a => a ∉ domain) := by
  let u : Set (KV 2 × KV 2) := Set.univ
  have gap : LiftsOn (fun a => Luma.gap a.1) u :=
    (LiftsOn.sum (fun i _ => (.mul (LiftsOn.id.fst.apply i)
      (LiftsOn.id.fst.apply i)))).sub (.const _)
  have lattice : DetectOn u (fun a => ¬ CartInt a.2) :=
    (DetectOn.exists_countable (fun i =>
      DetectOn.ne (LiftsOn.id.snd.apply i).wave (LiftsOn.const 1))).congr
        (fun _ _ => by simp only [integer, ne_eq, KC.wave_eq_one_iff, not_forall])
  exact ((DetectOn.not_price gap (2*τVal)).or
    ((DetectOn.not_price LiftsOn.id.snd 0).or lattice)).congr
      (fun _ _ => by simp only [domain, Set.mem_ofPred_eq, Zone.ring, not_and_or])

end
end RawVac

namespace Luma.Reg

open RawVac

variable [Request] [Design] [Block]
variable {wind : KV 2} {D : Set (KV 2)} {f : KV 2 → KV 2 → KC}
variable [FourierTheory] [IntegrationTheory]

theorem uniform (h : Luma.Reg wind D f)
    (hD : ∀ Z, Ring Z → Z ∈ D)
    (hl : LiftsOn (Function.uncurry f) (D ×ˢ Set.univ)) (p : ℝ) :
    ∃ s : Finset Note, ∀ Z ∈ D, ∀ k, k ∉ s → Price p (fourierCoeffZ (f Z) (castFreq k)) := by
  classical
  let F := fun a : KV 2 × KV 2 => fourierCoeffZ (f a.1) a.2
  have L : LiftsOn F domain :=
    liftsOn_fourierCoeffZ (hl.comp
      (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun a ha => ⟨hD _ ha.1.1,trivial⟩)) LiftsOn.id.snd
  let P := fun k a => High p (F a) ∨ High 0 (a.2 - castFreq k)
  have cover : ∀ a ∈ domain, ∃ k, P k a := by
    intro a ha
    by_cases e : F a = 0
    · exact ⟨0,.inl (by rw [e]; exact .zero)⟩
    obtain ⟨k,ek⟩ := freq_of ha.2.2 ((h.trig (hD _ ha.1)).finite LinearMap.id ha.2.2 e)
    exact ⟨k,.inr (by rw [ek, sub_self]; exact .zero)⟩
  obtain ⟨s,hs⟩ := subcover_price 0
    (fun _ ha => (Zone.price (Zone.ring_in ha.1)).pair ha.2.1) detect P
    (fun _ => (DetectOn.high L p).or (DetectOn.high (LiftsOn.id.snd.sub (.const _)) 0)) cover
  refine ⟨insert 0 s, fun Z hz k hk => ?_⟩
  by_cases b : Ring Z
  · obtain ⟨i,si,hp|e⟩ := hs (Z,castFreq k)
      ⟨b,fun _ => Price.intCast _, freq_int k⟩
    · exact hp.price
    · cases freq_inj (freq_unique (freq_int k) (freq_int i) e)
      exact (hk (Finset.mem_insert_of_mem si)).elim
  · have ne : castFreq k ≠ 0 := fun e =>
      hk (by rw [freq_inj (e.trans (map_zero castFreq).symm)]; simp)
    rw [funext (h.soft hz b), fourierCoeffZ_const _ (freq_int k), ite_eq_right ne]
    exact .zero

end Luma.Reg

namespace RawVac

variable [Request] [Design] [Block] [FourierTheory]

/-- One Fourier mode. -/
def mode (k : Note) (f : KV 2 → KC) (ψ : KV 2) : KC :=
  waveZ (castFreq k) ψ * fourierCoeffZ f (castFreq k)

lemma mode_coeff (k : Note) (f : KV 2 → KC) {x : KV 2} (hx : CartInt x) :
    fourierCoeffZ (mode k f) x =
      if x = castFreq k then fourierCoeffZ f x else 0 := by
  classical
  change fourierCoeffZ (fun ψ => waveZ _ ψ • fourierCoeffZ f _) _ = _
  rw [fourierCoeffZ_waveZ_smul _ (freq_int k) hx]
  split <;> simp_all

lemma coeff_control (f : KV 2 → KC)
    (l : Lifts f) (g : PeriodicZ f)
    (b : ∀ x, CartInt x → fourierCoeffZ f x ≠ 0 → Price 0 x)
    {p : ℝ} (h : ∀ x, CartInt x → Price p (fourierCoeffZ f x)) :
    Price p f := by
  intro ψ
  rw [← synthZ_fourierCoeffZ l g ⟨0,b⟩]
  simpa using price_synthZ
    ((lifts_fourierCoeffZ l).mono (Set.subset_univ _)) b h ψ

lemma truncate {f : KV 2 → KC} (hf : Luma.Trig f) {p : ℝ} {s : Finset Note}
    (h : ∀ k ∉ s, Price p (fourierCoeffZ f (castFreq k))) :
    Price p (f - ∑ k ∈ s, mode k f) := by
  classical
  have co {x} (hx : CartInt x) :
      fourierCoeffZ (f - ∑ k ∈ s, mode k f) x =
        if ∃ k ∈ s, x = castFreq k then 0 else fourierCoeffZ f x := by
    rw [← fourierCoeffZLinear_apply, map_sub, map_sum]
    simp only [Pi.sub_apply, Finset.sum_apply, fourierCoeffZLinear_apply, mode_coeff _ _ hx]
    split
    · next e =>
        obtain ⟨k,hk,rfl⟩ := e
        simp [freq_inj.eq_iff, hk]
    · next e =>
        rw [Finset.sum_eq_zero (fun i hi => ite_eq_right fun he => e ⟨i,hi,he⟩), sub_zero]
  apply coeff_control
  · exact LiftsOn.sub (hf.scalar LinearMap.id)
      ((LiftsOn.sum (fun k _ =>
        ((LiftsOn.const (castFreq k)).pairZ LiftsOn.id).wave.mul
          (LiftsOn.const (fourierCoeffZ f (castFreq k))))).congr
            (fun x _ => (Finset.sum_apply x s (fun k => mode k f)).symm))
  · intro x y hy
    simp only [Pi.sub_apply, Finset.sum_apply, mode, hf.periodic x y hy]
    simp_rw [periodicZ_waveZ (freq_int _) x y hy]
  · intro x hx
    rw [co hx]
    split
    · exact fun e => (e rfl).elim
    · exact fun e => (hf.finite LinearMap.id hx e).price
  · intro x hx
    rw [co hx]
    split
    · exact .zero
    · next e =>
        by_cases hz : fourierCoeffZ f x = 0
        · rw [hz]; exact .zero
        obtain ⟨k,rfl⟩ := freq_of hx (hf.finite LinearMap.id hx hz)
        exact h k (fun hk => e ⟨k,hk,rfl⟩)

end RawVac

open RawVac

/-- Uniform approximation by finite frequency subsets (scalar case). -/
theorem Luma.Reg.approx [Request] [Design] [Block] [FourierTheory] [IntegrationTheory]
    {wind : KV 2} {D : Set (KV 2)} {f : KV 2 → KV 2 → KC}
    (h : Luma.Reg wind D f) (hD : ∀ Z, Luma.Ring Z → Z ∈ D)
    (hl : LiftsOn (Function.uncurry f) (D ×ˢ Set.univ)) (p : ℝ) :
    ∃ s : Finset Note, ∀ t, s ⊆ t → ∀ Z ∈ D, ∀ ψ,
      Price p (f Z ψ - ∑ k ∈ t, waveZ (fun i => (k i : K)) ψ *
        fourierCoeffZ (f Z) (fun i => (k i : K))) := by
  obtain ⟨s,hs⟩ := h.uniform hD hl p
  refine ⟨s,fun t ht Z hz ψ => ?_⟩
  have e := truncate (s := t) (h.trig hz) (fun k hk =>
    hs Z hz k (fun mem => hk (ht mem))) ψ
  rw [Pi.sub_apply, Finset.sum_apply] at e
  exact e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
