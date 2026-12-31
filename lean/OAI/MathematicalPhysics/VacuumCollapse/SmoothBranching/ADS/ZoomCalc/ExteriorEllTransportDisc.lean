module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveEchoBoxChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Moving-disc change of variables

Analyticity of an integral over a disc, given pointwise analyticity of
the integrand **in moving coordinates**. We only consider integrands
compactly supported in the disc (slice by slice; no uniformity).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
public section

variable [Zoom]
  {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [ArcTheory]

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

open Set Filter

variable {p : ℝ} {x : A}

/-- A small analytic displacement is a disc automorphism. -/
theorem Hol.inverse_disc {f : A → A} (hf : Hol f (disc p x))
    {q : ℝ} (hq : p < q) (hb : ∀ y ∈ disc p x, Price q (f y)) :
    ∃ g, MapsTo (fun z => z + f z) (disc p x) (disc p x) ∧
      MapsTo g (disc p x) (disc p x) ∧
      LeftInvOn g (fun z => z + f z) (disc p x) ∧
      LeftInvOn (fun z => z + f z) g (disc p x) ∧ Hol g (disc p x) := by
  have map : MapsTo (fun z => z + f z) (disc p x) (disc p x) := by
    intro z hz
    change High p (z + f z - x)
    rw [add_sub_right_comm]
    exact High.add hz ((hb _ hz).high hq)
  let F (y z : A) := y - f z
  let T (n : ℕ) (y : A) := (F y)^[n] y
  have into {y} (hy : y ∈ disc p x) : MapsTo (F y) (disc p x) (disc p x) := by
    intro z hz
    change High p (y - f z - x)
    rw [sub_right_comm]
    exact High.sub hy ((hb _ hz).high hq)
  have iter (n) : MapsTo (T n) (disc p x) (disc p x) :=
    fun _ hy => (into hy).iterate n hy
  have lip (n : ℕ) {y} (hy : y ∈ disc p x) {u v} (hu : u ∈ disc p x) (hv : v ∈ disc p x) :
      Price (p + n*(q-p)) ((F y)^[n] u - (F y)^[n] v) := by
    induction n with
    | zero => simpa using (High.sub_trans hu (High.sub_symm hv)).price
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [F]
      rw [sub_sub_sub_cancel_left]
      exact (hf.price_sub_disc hb ((into hy).iterate n hv)
        ((into hy).iterate n hu) ih.sub_symm).mono (by push_cast; exact le_of_eq (by ring))
  have hits (r) : ∃ n : ℕ, r ≤ p + n*(q-p) := by
    obtain ⟨n, h⟩ := exists_nat_gt ((r-p)/(q-p))
    exact ⟨n, by linarith [(div_lt_iff₀ (sub_pos.mpr hq)).mp h]⟩
  have ex (y) (hy : y ∈ disc p x) : ∃ z, Convs (T · y) z := by
    apply PriceCauchy.complete
    intro r
    obtain ⟨n, hn⟩ := hits r
    refine ⟨n, ?_⟩
    rintro i hi j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [T, Function.iterate_add_apply]
    exact (lip n hy (iter i hy) (iter j hy)).mono hn
  choose! g hg using ex
  have maps : MapsTo g (disc p x) (disc p x) := by
    intro y hy
    obtain ⟨i, hi⟩ := (hg y hy q).exists
    exact (hi.high hq).sub_symm.sub_trans (iter i hy)
  have step (n y) : T (n+1) y = y - f (T n y) := Function.iterate_succ_apply' ..
  have fix (y) (hy : y ∈ disc p x) : F y (g y) = g y := by
    apply eq_of_price
    intro r
    have e := hg y hy r
    obtain ⟨i, hi, hj⟩ := (e.and ((tendsto_add_atTop_nat 1).eventually e)).exists
    apply Price.sub_trans _ hj
    beta_reduce
    rw [step]
    dsimp only [F]
    rw [sub_sub_sub_cancel_left]
    exact (hf.price_sub_disc hb (iter i hy) (maps hy) hi).mono (by linarith)
  refine ⟨g, map, maps, ?_, fun y hy => eq_sub_iff_add_eq.mp (fix y hy).symm, ?_⟩
  · intro z hz
    let y := z + f z
    have hy : y ∈ disc p x := map hz
    have fixz : F y z = z := add_sub_cancel_right _ _
    apply eq_of_price
    intro r
    obtain ⟨n, hn⟩ := hits r
    have h := (lip n hy (maps hy) hz).mono hn
    rwa [Function.iterate_fixed (fix y hy), Function.iterate_fixed fixz] at h
  · have a (n) : Hol (T n) (disc p x) := by
      induction n with
      | zero => exact Hol.id
      | succ n ih =>
        rw [funext (step n)]
        exact Hol.id.sub (hf.comp ih (iter n))
    intro φ hφ h
    exact arc_of_convs (fun n => a n hφ h) (fun _ ht => hg _ (h ht))

theorem Arc.abs_of_nonzero [IntegrationTheory] {f : K → K} (hf : Arc f)
    (h : ∀ t ∈ delta, f t ≠ 0) : Arc fun t => |f t| := by
  have gap {t} (ht : t ∈ delta) : (0:K) ∉ uIcc (f 0) (f t) := by
    have hs : uIcc 0 t ⊆ delta := by
      intro s hs
      apply High.of_abs_le ht
      rcases mem_uIcc.mp hs with e|e
      · rw [abs_of_nonneg e.1, abs_of_nonneg (e.1.trans e.2)]
        exact e.2
      · rw [abs_of_nonpos e.2, abs_of_nonpos (e.1.trans e.2)]
        exact neg_le_neg e.1
    intro he
    obtain ⟨s, hs', s0⟩ := intermediate_valueZ (hf.lifts_delta.mono hs) he
    exact h s (hs hs') s0
  rcases le_total (f 0) 0 with h|h
  · exact hf.neg.congr (fun t ht => (abs_of_nonpos (le_of_not_ge
      fun e => gap ht (mem_uIcc.mpr (.inl ⟨h, e⟩)))).symm)
  · exact hf.congr (fun t ht => (abs_of_nonneg (le_of_not_ge
      fun e => gap ht (mem_uIcc.mpr (.inr ⟨e, h⟩)))).symm)

theorem Hol.arc_jacZ {U : Set A} {f : K → A → A}
    (hf : Hol (Function.uncurry f) (delta ×ˢ U)) (hu : WideZ U) (hx : x ∈ U) :
    Arc fun t => jacZ (f t) x := by
  have hd (v : A) : Arc fun t => difZ (f t) x v := by
    apply (hf.arc_difZ (.prod .delta hu)
      (Arc.id.pair (.const x)) (.const (0, v)) (fun _ ht => ⟨ht, hx⟩)).congr
    exact fun _ _ => difZ_congr_line (.of_forall fun _ => by simp)
  classical
  let := Fintype.ofFinite (Cart.Index A)
  simp only [jacZ, Matrix.det_apply', Matrix.of_apply]
  exact Arc.sum fun _ _ => Arc.mul (.const _) (Arc.prod_finset
    (fun _ _ => ((hd _).linear Cart.coord.toLinearMap).apply _))

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

omit [ArcTheory] in
private theorem thick_disc : kThick p (disc p x) ⊆ disc p x :=
  fun _ ⟨_, hy, hz⟩ => High.sub_trans hz hy

theorem Hol.change_disc {f : A → A} (hf : Hol f (disc p x))
    {q : ℝ} (hq : p < q) (hb : ∀ y ∈ disc p x, Price q (f y)) :
    ∃ g, ChangeZ (fun z => z + f z) g (disc p x) (disc p x) ∧ Hol g (disc p x) := by
  have h {g : A → A} (hg : Hol g (disc p x)) : SmoothZ g (disc p x) :=
    ⟨p, hg.lifts_disc.mono thick_disc, fun y hy =>
      hg.mono (disc_eq hy).subset⟩
  obtain ⟨g, m, n, l, r, a⟩ := hf.inverse_disc hq hb
  exact ⟨g, ⟨.disc .., .disc .., m, n, l, r, h (Hol.id.add hf), h a⟩, a⟩

variable [IntegrationTheory] [GenericTheory] [ChangeTheory]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem arc_moving_disc {v : K → A → A} {f : K → A → B}
    (hv : Hol (Function.uncurry v) (delta ×ˢ disc p x))
    (small : ∀ t ∈ delta, ∃ q, p < q ∧ ∀ z ∈ disc p x, Price q (v t z))
    (lifts : ∀ t ∈ delta, LiftsOn (f t) (disc p x))
    (supp : ∀ t ∈ delta, PackedZ (f t) (disc p x))
    (moves : ∀ z ∈ disc p x, Arc fun t => f t (z + v t z)) :
    Arc fun t => integralZ volumeZ (f t) := by
  let φ := fun t z => z + v t z
  have slice (t) (ht : t ∈ delta) : Hol (v t) (disc p x) :=
    hv.comp ((Hol.const t).pair Hol.id) (fun _ hz => ⟨ht, hz⟩)
  have hol : Hol (Function.uncurry φ) (delta ×ˢ disc p x) := Hol.id.snd.add hv
  have change (t) (ht : t ∈ delta) :=
    (slice t ht).change_disc (small t ht).choose_spec.1 (small t ht).choose_spec.2
  let w t z := |jacZ (φ t) z| • f t (φ t z)
  let u t := (disc p x).indicator (w t)
  have arc (z) : Arc fun t => u t z := by
    by_cases hz : z ∈ disc p x
    · have jac : Arc fun t => |jacZ (φ t) z| := by
        apply (hol.arc_jacZ (.disc ..) hz).abs_of_nonzero
        intro t ht
        obtain ⟨_, c, -⟩ := change t ht
        exact right_ne_zero_of_mul_eq_one (c.mul_jac hz)
      exact (jac.smul (moves z hz)).congr (fun t _ => (indicator_of_mem hz (w t)).symm)
    exact (Arc.const 0).congr (fun _ _ => (indicator_of_notMem hz _).symm)
  have int (t) (ht : t ∈ delta) : IntegrableZ (u t) volumeZ := by
    obtain ⟨_, c, a⟩ := change t ht
    have l : LiftsOn (u t) (disc p x) :=
      (c.lifts_jac.abs.smul ((lifts t ht).comp (Hol.id.add (slice t ht)).lifts_disc c.maps)).congr
        (fun _ hz => (indicator_of_mem hz (w t)).symm)
    have pk : PackedZ (u t) (disc p x) := by
      apply (supp t ht).transport a.lifts_disc c.maps'
      intro z hn
      unfold u at hn
      by_cases hz : z ∈ disc p x
      · rw [indicator_of_mem hz] at hn
        refine ⟨φ t z, fun e => hn ?_, c.left hz⟩
        unfold w
        rw [e, smul_zero]
      exact (hn (indicator_of_notMem hz _)).elim
    refine integrableZ_volumeZ.mpr ⟨?_, hasCompactSupportZ_iff_bound.mp pk.compact⟩
    obtain ⟨s, hc, hs, hs'⟩ := pk
    apply LiftsOn.glue₂ (.high (.sub .id (.const x)) p)
      (.packed_forall (.ne (.fst .id) (.snd .id)) hc)
    · intro z _
      by_cases hz : z ∈ s
      · exact .inl (hs hz)
      · exact .inr fun a ha e => hz ((show z = a from e).symm ▸ ha)
    · exact l.mono fun _ h => h.2
    · exact (LiftsOn.const 0).congr fun z hz =>
        (not_ne_iff.mp fun h => hz.2 z (hs' _ h) rfl).symm
  apply (arc_integralZ (fun z _ => arc z) int).congr
  intro t ht
  obtain ⟨_, c, -⟩ := change t ht
  exact (c.cov (lifts t ht) (supp t ht)).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
