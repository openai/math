module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Loupe
import OAI.NumberTheory.Langlands.BlochKato.Transverse.VarianceLaw
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Distribution

/-! Triangle estimate also for visible gap. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


variable {g : Gap F} {p : Nat.Primes} {s t : ℝ} {x y : F}

lemma visibleGap_le : visibleGap g p x y ≤ g x y :=
  iSup_le fun _ => g.anti_right le_sup_left

lemma Berth.visible {Y r e} (b : Berth g p x Y s r e) (ht : 0 < t)
    (tail : Tendsto (fun a => buoy g p x Y s a - r*a) atTop (𝓝 e)) :
    0 ≤ (visibleGap g p x (Y t)).toReal - r*t^2/(2*s) + t/s*e := by
  refine ge_of_tendsto (tendsto_const_nhds.add (tail.const_mul (t/s))) ?_
  refine Eventually.of_forall fun a => ?_
  let H u := F.triangle p s (u+a) x
  have k : Trail s (fun u => g x (Y u ⊔ H u)) r (-(buoy g p x Y s a - r*a)) :=
    (((b.film.intrinsic b.pos).shift a).drop (b.call a) (Eventually.of_forall fun u => by
      rw [← g.sup (Y u) _, g.add (sup_le (b.sub u) (F.triangle_le ..)) le_sup_right])).cast
        (sub_zero _) (by ring)
  have rolls : F.Rolls p s H := by
    rw [show H = roll (fun t => F.triangle p s t x) (-a) by ext; simp [H,roll]]
    exact (F.rolls_triangle p s x).roll (-a)
  refine le_trans (b.film.estimate b.pos (b.rolls.sup rolls) k ht).2 ?_
  refine add_le_add_left (sub_le_sub_right (ENNReal.toReal_mono
    (ne_top_of_le_ne_top (b.finite _) visibleGap_le) ?_) _) _
  obtain ⟨n,hn⟩ := exists_nat_gt (max (t+a) ((t+a)/s))
  refine le_iSup_of_le n (g.anti_right (sup_le_sup le_rfl ?_))
  obtain ⟨l,d⟩ := max_lt_iff.mp hn
  exact sup_le (F.monoCut_le_triangle _ _ (Nat.cast_nonneg _) le_rfl (by simpa using l.le) _)
    (F.monoCut_le_triangle _ _ le_rfl (Nat.cast_nonneg _) (by
      simpa [mul_comm] using (div_lt_iff₀ b.pos).mp d |>.le) _)

lemma Estimate.visible {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {r q f e} (h : Estimate μ s t r q f e)
    {g} (m : AEMeasurable g μ) (le : ∀ z, g z ≤ f z)
    (pos : ∀ᵐ z ∂μ, 0 ≤ (g z).toReal - r*t^2/(2*s) + t/s*e z) :
    Estimate μ s t r q g e := by
  have a := h.finite.mono fun z hz => ENNReal.toReal_mono hz (le z)
  have i : Integrable (fun z => (g z).toReal) μ := h.integrable.mono'
    m.ennreal_toReal.aestronglyMeasurable (a.mono fun z hz =>
      (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le hz)
  refine ⟨h.finite.mono (fun z hz => ne_top_of_le_ne_top hz (le z)), i, h.depth, fun A =>
    ⟨?_, le_trans ?_ (h.test A).2⟩⟩
  · rw [mul_comm _ (μ.real A), ← smul_eq_mul, ← setIntegral_const,
      ← integral_sub i.integrableOn (integrable_const _), ← integral_const_mul,
      ← integral_add (i.sub' (integrable_const _)).integrableOn
        (h.depth.const_mul _).integrableOn]
    exact setIntegral_nonneg_of_ae pos
  exact add_le_add_left (sub_le_sub_right
    (integral_mono_ae i.integrableOn h.integrable.integrableOn (ae_restrict_of_ae a)) _) _

lemma Shadow.Award.still_displacement {o : Shadow F} {C : FlagChain F.Generic n} {d}
    (h : o.Award C d) (hs : 0 < s) : o.Displacement s (o.still s) C := by
  let m : Mesh := ⟨{s},by simpa⟩
  let P : Curve m := ⟨fun _ => 1⟩
  have pos : ∀ i, 0 < P.curv i := fun _ => zero_lt_one
  exact (h.local_energy m _ 0 P 0 pos (h.still m P pos)).1 ⟨s,by simp [m]⟩

theorem visibleTests [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] {R : Radar F} (jet : R.JetLaws)
    {M : F.Model} (hm : M.Admissible) : VisibleTests R M := by
  intro n C hc p hp s hs t ht i
  refine ((triangleTests jet hm C hc p hp s hs t ht).step i).visible ?_ (fun _ => visibleGap_le) ?_
  · exact AEMeasurable.iSup fun n => jet.meas hp (M.sect (C.lo i) (C.hi i))
      (fragment M (C.lo i) (C.hi i) (F.triangle p s t M.val) ⊔
        F.rect p n n (M.sect (C.lo i) (C.hi i)))
  · filter_upwards [Shadow.clean_ae jet hm hc hp] with z c
    exact (c.berth (Shadow.still_floats c.film hs) hs i).visible ht
      ((c.award.still_displacement hs).right i)
