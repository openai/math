module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Aperture
public import OAI.NumberTheory.Langlands.Profile.Mask
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidSize
import OAI.NumberTheory.Langlands.Profile.ContactGeom
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.LieInstance
import OAI.LieTheory.Langlands.Ops

/-!
# Twins: realizing carrier sequences with a common thin source
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Profile _root_.MeasureTheory Set Function Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] {R : Arith} {P : PrimePlaces R}
  {L : ℝ} {t : Tape P L} {l : t.Label G} {m : PrimeMotion P G}
  {w : ℝ} {b d : Profile G} {A B : ℕ → Profile G}

private structure Lens (l : t.Label G) (w : ℝ) (A : ℕ → Profile G) : Prop where
  positive (n) : 0 < (A n).mass
  small (n) : (A n).mass < 1
  smooth (n) : IsGroupTest (A n).toFun
  shrink : ShrinksTo (fun n => (A n).shadow) atTop {(1,0)}
  focus (ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, ∀ B, l.BraidOK w 0 (A n) B →
    (l.braidReplica w 0 (A n) B).target.Focused w ε

private theorem lens (g : l.Mechanic) (f : l.Aperture) (hw : 0 < w)
    {K : ℕ → Set (TimeGroup G × ℝ)} (k : ∀ n, K n ∈ 𝓝 (1,0)) :
    ∃ A, Lens l w A ∧ ∀ n, (A n).shadow ⊆ K n := by
  obtain ⟨U,h⟩ := (𝓝 ((1,0) : TimeGroup G × ℝ)).exists_antitone_basis
  obtain ⟨d,-,pos,z⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose A p a sh sm sharp using fun n => f w hw _ (inter_mem (h.mem n) (k n)) _
    (lt_min (pos n) zero_lt_one)
  refine ⟨A,⟨p,fun n => (lt_min_iff.mp (a n)).2,sm,?_,?_⟩,
    fun n => (sh n).trans inter_subset_right⟩
  · intro V v s
    obtain ⟨n,hn⟩ := h.mem_iff.mp (v.mem_nhds (s rfl))
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (sh m).trans (inter_subset_left.trans ((h.antitone hm).trans hn))
  intro ε he
  filter_upwards [z.eventually (ge_mem_nhds he)] with n hn
  intro B ok
  have rk : 0 ≤ (l.braidReplica w 0 (A n) B).target.rank :=
    (mul_nonneg g.tape.mult_pos.le (p n).le).trans_eq (g.rank ok).symm
  have u := mul_le_mul_of_nonneg_right ((min_le_left (d n) 1).trans hn) rk
  exact ⟨fun S => ((sharp n B ok).1 S).trans u, (sharp n B ok).2.trans u⟩

omit [Group G] [BorelSpace G] [IsCompactLie G] in
private theorem apart {x y : Profile G} (h : Disjoint (tsupport x) (tsupport y)) :
    x ⊓ y = 0 := by
  ext z
  rw [Profile.inf_apply,Profile.zero_apply]
  by_cases he : x z = 0
  · rw [he,min_eq_left (y.nonneg_apply _)]
  rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp h (subset_tsupport _ he)),
    min_eq_right (x.nonneg_apply _)]

private theorem guide (g : l.Mechanic) (toll : l.Toll m)
    (hf : FiniteOffOne m.intensity) (q : Mask b B m.intensity)
    (wok : b.mass + 2 ≤ w) :
    ∃ K : ℕ → Set (TimeGroup G × ℝ), (∀ n, K n ∈ 𝓝 (1,0)) ∧
      ∀ A, Lens l w A → (∀ n, (A n).shadow ⊆ K n) → l.Carrier m b w A B := by
  obtain ⟨d,-,pos,z⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose V v vc using fun n => durable (q.test n) (q.cover n)
  choose U u pay using fun n => thin_integral hf _ (q.test n).continuous (q.test n).off (pos n)
  refine ⟨fun n => V n ∩ Prod.fst ⁻¹' (U n ∩ (tsupport (B n))ᶜ),fun n =>
    inter_mem (v n) (continuous_fst.continuousAt (inter_mem (u n)
      ((isClosed_tsupport _).isOpen_compl.mem_nhds (q.test n).off))), ?_⟩
  intro A r s
  have stamp (n) : l.Stamp w b (A n) (B n) := by
    have sep : Disjoint (tsupport (A n)) (tsupport (B n)) :=
      Set.disjoint_left.mpr fun _ hx =>
        (s n (shadow_peak (r.smooth n).smooth.continuous hx)).2.2
    refine ⟨⟨g.zero,g.smooth (r.smooth n),g.smooth (q.smooth n),apart sep,?_⟩,
      r.positive n,fun p hp => vc n p (grow_mono ((s n).trans inter_subset_left)
      Set.Subset.rfl hp), r.smooth n,q.smooth n, sep⟩
    rw [zero_add,mass_add]
    linarith only [wok,r.small n,q.small n]
  refine ⟨stamp,q.upper_shrink r.shrink, q.payment.congr_dist ?_,fun ε he =>
    (r.focus ε he).mono fun n h => h _ (stamp n).ok⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) z
  rw [dist_comm, dist_eq_norm, Replica.mass]
  change ‖R.deg (l.BraidCost w 0 (A n) (B n)) /
    (l.slots.grade w 0 (0 + A n)).rank - _‖ ≤ _
  rw [g.rank (stamp n).ok, toll.cost (stamp n).ok,
    mul_div_mul_left _ _ g.tape.mult_pos.ne']
  apply le_of_mul_le_mul_left _ (r.positive n)
  rw [← Real.norm_of_nonneg (r.positive n).le, ← norm_mul]
  rw [Real.norm_of_nonneg (r.positive n).le,mul_sub,mul_div_cancel₀ _ (r.positive n).ne']
  exact pay n _ (fun x hx => (s n (shadow_mem (((A n).nonneg x).lt_of_ne
    (Ne.symm hx)))).2.1)

theorem Mechanic.twins (g : l.Mechanic) (f : l.Aperture) (toll : l.Toll m)
    (hf : FiniteOffOne m.intensity) : l.Twins m := by
  intro b d hb hd
  obtain ⟨B,q⟩ := hb.mask hf
  obtain ⟨D,r⟩ := hd.mask hf
  let w := b.mass + d.mass + 3
  obtain ⟨K,k,u⟩ := guide (w := w) g toll hf q (by unfold w; linarith only [d.mass_nonneg])
  obtain ⟨J,j,v⟩ := guide (w := w) g toll hf r (by unfold w; linarith only [b.mass_nonneg])
  obtain ⟨A,a,s⟩ := lens (w := w) g f (by
    unfold w; linarith only [b.mass_nonneg,d.mass_nonneg]) (fun n => inter_mem (k n) (j n))
  have x := u A a (fun n => (s n).trans inter_subset_left)
  have y := v A a (fun n => (s n).trans inter_subset_right)
  refine ⟨w,A,B,D,x,y,?_⟩
  intro n
  have p := x.stamp n
  have c := y.stamp n
  refine ⟨⟨g.zero,p.ok.left,g.regAdd p.ok.right c.ok.right,apart ?_,?_⟩,
    paired_cover hb.continuous hd.continuous p.cover c.cover⟩
  · exact (Set.disjoint_union_right.mpr ⟨p.separated,c.separated⟩).mono_right
      (tsupport_add (B n) (D n))
  · rw [zero_add,mass_add,mass_add]
    unfold w
    linarith only [q.small n,r.small n,a.small n]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
