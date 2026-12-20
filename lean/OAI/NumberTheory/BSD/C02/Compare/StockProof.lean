module

public import OAI.NumberTheory.BSD.C02.Compare.Steam

/-!
# Bridge between sampled and mean readings

For bounded observations:
* Thermal readings converge in outer level to sample-mean observations.
* Each individual sample observation can be approached from below
  at almost every level by a reading in a fixed-positive stake of
  the thermal market for that level.
* Thus a level comparison for parts against wholes gives a sample
  comparison.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal
open RankCircuits Filter Topology

private theorem tends_lim {I : Type*} {f : I → ℝ} {u : Ultrafilter I}
    {C : ℝ} (h : ∀ᶠ i in u, |f i| ≤ C) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  obtain ⟨x,-,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f)
    (show Set.Icc (-C) C ∈ u.map f from h.mono fun _ => abs_le.mp)
  have h : Tendsto f u (𝓝 x) := hx
  rwa [h.limUnder_eq]

variable {B : Bench} {v : B.V}

namespace Stock

variable (S : Stock B) {f : Raw v → ℝ}

public theorem projects_time (s : S.run.sample v) :
    Tendsto (Sigma.fst : Raw v → Time) (S.run.filter v s).toFilter timeF :=
  le_of_eq (congrArg (fun u : Ultrafilter Time => (u : Filter Time)) (S.run.map_eq v s))

public theorem tends_see (h : RBdd f) (s : S.run.sample v) :
    Tendsto f (S.run.filter v s).toFilter (𝓝 (S.see f s)) := by
  obtain ⟨_,h⟩ := h
  exact tends_lim (((S.projects_time s).eventually h).mono fun _ h => h _)

/-- Despite totality of limits, the inner readings actually converge,
for almost all outer levels (uniformly in market as to convergence
itself). -/
public theorem tends_reading (h : RBdd f) :
    ∀ᶠ n in divF, ∀ m, Tendsto (observe m f n) divF (𝓝 (reading m f n)) := by
  obtain ⟨_,h⟩ := h
  exact (eventually_timeUF.mp h).mono fun _ hn m =>
    tends_lim (hn.mono fun t ht => (m.mean t).abs_avg_le_of_forall ht)

/-- The thermal average at a fixed time. -/
private def obs (S : Stock B) (f : Raw v → ℝ) (i : Time) :=
  (S.thermal v i.t).avg fun P => f ⟨i,P⟩

private theorem tends_obs' (h : Mean.Bounded f) :
    Tendsto (S.obs f) timeF (𝓝 ((S.run.mean v).avg (S.see f))) := by
  have eq : (S.run.mean v).avg (S.see f) = (S.rawMean v).avg f :=
    (S.rawMean v).supportMean_avg h
  rw [eq]
  exact Mean.tendsto_ofUltra_avg _ (h.sigmaAvg _)

private theorem tends_obs (h : RBdd f) :
    Tendsto (S.obs f) timeF (𝓝 ((S.run.mean v).avg (S.see f))) := by
  obtain ⟨C,hC⟩ := h
  let g (x : Raw v) : ℝ := if |f x| ≤ C then f x else 0
  have hg : Mean.Bounded g := ⟨max C 0, fun x => by
    unfold g; split
    · exact le_max_of_le_left ‹_›
    · rw [abs_zero]; exact le_max_right ..⟩
  have hfg : S.see f = S.see g := funext fun s => by
    unfold see
    unfold limUnder
    have he : f =ᶠ[((S.run.filter v s).toFilter : Filter (Raw v))] g :=
      ((S.projects_time s).eventually hC).mono fun _ h => (ite_eq_left (h _)).symm
    rw [Filter.map_congr he]
  rw [hfg]
  refine (S.tends_obs' hg).congr' ?_
  filter_upwards [hC] with i h
  unfold obs
  congr 1
  exact funext fun _ => ite_eq_left (h _)

public theorem tends_avg (h : RBdd f) :
    Tendsto (reading (S.bazaar v) f) divF (𝓝 ((S.run.mean v).avg (S.see f))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [tends_reading h, eventually_timeUF.mp
    (Metric.tendsto_nhds.mp (S.tends_obs h) (ε/2) (half_pos hε))] with n hn k
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact le_of_tendsto ((hn (S.bazaar v)).dist tendsto_const_nhds)
    (k.mono fun _ ht => ht.le)

end Stock

section Reweight
variable {I : Type*} (E : Mean I)

private def scaleMean (w : I → ℝ) (h : Mean.Bounded w) (hw : ∀ i, 0 ≤ w i)
    (hw' : E.avg w = 1) : Mean I where
  avg f := E.avg (fun i => w i * f i)
  const c := by rw [E.mul_const, hw', one_mul]
  add _ _ := by simp only [mul_add, E.add]
  const_mul c _ := by simp only [mul_left_comm _ c, E.const_mul]
  mono hf hg k := E.mono (h.mul hf) (h.mul hg) fun i =>
    mul_le_mul_of_nonneg_left (k i) (hw i)

private theorem split_mean (a : Set I) {c : ℝ}
    (hc : 0 < c) (ha : c < E.mass a) :
    ∃ L R : Mean I, (∀ f, E.avg f = c * L.avg f + (1-c) * R.avg f) ∧
      ∀ (f : I → ℝ), Mean.Bounded f → ∀ z, (∀ i ∈ a, z ≤ f i) → z ≤ L.avg f := by
  classical
  have hp := hc.trans ha
  have hd := sub_pos.mpr (ha.trans_le (E.mass_le_one a))
  let w (i : I) := (E.mass a)⁻¹ * a.indicator (fun _ => (1:ℝ)) i
  have h : Mean.Bounded w := ((Mean.Bounded.const 1).indicator _).const_mul _
  have hw : ∀ i, 0 ≤ w i := fun i =>
    mul_nonneg (inv_nonneg.mpr hp.le) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hw' : E.avg w = 1 := by rw [E.const_mul, ← Mean.mass, inv_mul_cancel₀ hp.ne']
  let q (i : I) := (1-c)⁻¹ * (1 - c * w i)
  have g : Mean.Bounded q := ((Mean.Bounded.const 1).sub (h.const_mul _)).const_mul _
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    refine mul_nonneg (inv_nonneg.mpr hd.le) (sub_nonneg.mpr ?_)
    dsimp [w]
    rw [← mul_assoc, ← div_eq_mul_inv]
    by_cases i ∈ a
    · simpa [*] using (div_le_one hp).mpr ha.le
    · simp [*]
  have hq' : E.avg q = 1 := by
    rw [E.const_mul, E.sub, E.const, E.const_mul, hw', mul_one, inv_mul_cancel₀ hd.ne']
  refine ⟨scaleMean E w h hw hw', scaleMean E q g hq hq', fun f => ?_, fun f hf z hz => ?_⟩
  · simp only [scaleMean, ← Mean.const_mul, ← Mean.add]
    congr 1
    ext i
    unfold q
    rw [← mul_assoc, ← mul_assoc (1-c), mul_inv_cancel_left₀ hd.ne', ← add_mul,
      add_sub_cancel, one_mul]
  · rw [← (scaleMean E w h hw hw').const z]
    refine E.mono (h.mul (.const z)) (h.mul hf) ?_
    intro i
    by_cases hi : i ∈ a
    · exact mul_le_mul_of_nonneg_left (hz i hi) (hw i)
    · simp [w, hi]

end Reweight

namespace Stock
variable (S : Stock B)

private theorem event_mass (s : S.run.sample v) (a : Set (Raw v))
    (ha : a ∈ S.run.filter v s) :
    ∃ c, 0 < c ∧ c < 1 ∧
      ∀ᶠ i in timeF,
        c < (S.pf.fin i.t v).mass {j | ⟨i,S.pf.hot i.t v j⟩ ∈ a} := by
  have hs : 0 < (S.rawMean v).mass a := s.prop a ha
  obtain ⟨c,hc,h⟩ := exists_between hs
  refine ⟨c, hc, h.trans_le ((S.rawMean v).mass_le_one a), ?_⟩
  unfold Mean.mass rawMean at h
  rw [Mean.bindSigma_avg] at h
  have e := (Mean.tendsto_ofUltra_avg timeUF
    (((Mean.Bounded.const 1).indicator a).sigmaAvg (fun i => S.thermal v i.t))).eventually
    (lt_mem_nhds h)
  filter_upwards [e] with i hi
  exact hi


public theorem high {f : Raw v → ℝ} (h : RBdd f)
    (s : S.run.sample v) {z : ℝ} (hz : z < S.see f s) :
    ∀ᶠ n in divF,
      ∃ m : S.pf.Stake v, S.pf.Part v m ∧ z ≤ reading (S.pf.market v m) f n := by
  obtain ⟨c,hc,hc',ha⟩ := S.event_mass s {x | z ≤ f x}
    ((S.tends_see h s).eventually (le_mem_nhds hz))
  filter_upwards [tends_reading h, eventually_timeUF.mp ha,
    eventually_timeUF.mp h.choose_spec] with n hn hm hf
  have e : ∀ᶠ t in divF, ∃ L R : Mean (S.pf.ζ t v),
      (∀ g, (S.pf.fin t v).avg g = c * L.avg g + (1-c) * R.avg g) ∧
      z ≤ L.avg (fun i => f ⟨⟨n,t⟩, S.pf.hot t v i⟩) := by
    filter_upwards [hm, hf] with t ht hb
    obtain ⟨L,R,hLR,k⟩ := split_mean _ _ hc ht
    exact ⟨L,R,hLR,k _ ⟨_, fun _ => hb _⟩ _ (fun _ h => h)⟩
  have hMean (t : ℕ+) : Nonempty (Mean (S.pf.ζ t v)) := ⟨S.pf.fin t v⟩
  obtain ⟨U,hU,e⟩ := eventually_iff_exists_mem.mp e
  choose! L R hLR using e
  refine ⟨L, ⟨R, c, hc, hc'.le, ?_⟩, ?_⟩
  · exact eventually_of_mem hU fun t ht g _ => (hLR t ht).1 g
  · exact ge_of_tendsto (hn _) (eventually_of_mem hU fun t ht => (hLR t ht).2)

private theorem tends_place {f : ℕ+ → B.V → ℝ} {g : B.V → ℝ}
    (h : ∀ w, Tendsto (fun n => f n w) divF (𝓝 (g w))) :
    Tendsto (fun n => B.placeMean.avg (f n)) divF (𝓝 (B.placeMean.avg g)) := by
  simp only [Bench.placeMean]
  exact (tendsto_finsetSum _ fun w _ => (h w).const_mul _).div_const _

public theorem see_le {f : Raw v → ℝ} {g : (w : B.V) → Raw w → ℝ}
    (hf : RBdd f) (hg : ∀ w, RBdd (g w)) (s : S.run.sample v) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in divF, ∀ m : S.pf.Stake v, S.pf.Part v m →
      reading (S.pf.market v m) f n ≤
        B.placeMean.avg (fun w => reading (S.bazaar w) (g w) n) + c + ε) :
    S.see f s ≤ S.run.allMean.avg (fun a => S.see (g a.1) a.2) + c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine le_of_forall_lt_imp_le_of_dense fun z hz => ?_
  have e := ((tends_place fun w => S.tends_avg (hg w)).add_const c).add_const ε
  refine ge_of_tendsto e ?_
  filter_upwards [S.high hf s hz, h ε hε] with n hn h
  obtain ⟨m,hm,hz⟩ := hn
  exact hz.trans (h m hm)

/-- Nonnegative observations going to zero on average die on every sample.
Here the bounds need only hold within the PF family. -/
public theorem tends_zero {f : Raw v → ℝ}
    (h : ∀ᶠ i in timeF,
      Mean.Bounded (fun j => f ⟨i,S.pf.hot i.t v j⟩) ∧
      ∀ j, 0 ≤ f ⟨i,S.pf.hot i.t v j⟩)
    (k : Tendsto (fun i : Time =>
      (S.pf.fin i.t v).avg (fun j => f ⟨i,S.pf.hot i.t v j⟩)) timeF (𝓝 0))
    (s : S.run.sample v) :
    Tendsto f (S.run.filter v s).toFilter (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  change {x | dist (f x) 0 < ε} ∈ S.run.filter v s
  by_contra hx
  obtain ⟨c,hc,-,ha⟩ := S.event_mass s _ (Ultrafilter.compl_mem_iff_notMem.mpr hx)
  obtain ⟨i,⟨hb,h0⟩,hi,hk⟩ :=
    (h.and (ha.and (k.eventually_lt_const (mul_pos hε hc)))).exists
  refine hk.not_ge ((mul_lt_mul_of_pos_left hi hε).le.trans ?_)
  rw [Mean.mass, ← Mean.const_mul]
  refine (S.pf.fin i.t v).mono (((Mean.Bounded.const 1).indicator _).const_mul _) hb ?_
  intro j
  rw [Set.indicator_apply]
  split
  · next e =>
    rw [mul_one]
    exact le_of_not_gt fun k => e (by
      change dist (f _) 0 < ε
      simpa [abs_of_nonneg (h0 j)] using k)
  · rw [mul_zero]; exact h0 j


public theorem image (s : S.run.sample v) :
    ∀ᶠ x : Raw v in (S.run.filter v s).toFilter, ∃ j, S.pf.hot x.1.t v j = x.2 := by
  by_contra h
  obtain ⟨c,hc,-,ha⟩ := S.event_mass s _ (Ultrafilter.compl_mem_iff_notMem.mpr h)
  obtain ⟨i,hi⟩ := ha.exists
  refine hi.not_ge (le_trans ?_ hc.le)
  rw [← (S.pf.fin i.t v).mass_empty]
  exact (S.pf.fin i.t v).mass_mono fun j h => h ⟨j,rfl⟩

end Stock
end OAI.NumberTheory.BSD.C02.Rehearsal
