module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Etch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.ModelWash


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model

open NumberField P2 MeasureTheory Filter Twist

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : BoxShape p K} {P : Page} {s : Shell p}
variable {A : BandAlg (CPlus p)} {I : Type} [Finite I] {q : Plane}
variable {c : Twist (Ink p) K} {k : ℕ} {f : Plane → ℝ} {b : ℝ}

/-- Tests for a single letter. -/
def washOne (c : Twist (Ink p) K) (k : ℕ) (f : Plane → ℝ) :
    Etch p (Letter K ((p:ℕ)^k)) where
  ι := Idx K
  row := washRow c k
  threshold _ := f

lemma washOne_pass (h : Ink.Nib 0 a.σ a.m (f q) k c)
    (l : Listener (𝓞 K) A) :
    (washOne c k f).Pass a.page q (l.comp (stamp K _)) ↔
      A.GTint a.page q 0 a.σ a.m (f q) (l.readK id) := by
  rw [Listener.readK_eq, h.germ_twist (RingOfIntegers.basis K)]
  refine forall_congr' fun i => ?_
  rw [Listener.comp_font]
  exact l.gDepth_congr (fun x => washRow_read c k i x)

lemma washOne_pull (h : Ink.Nib 0 a.σ a.m b k c)
    (hf : ∀ q ∈ a.shell.region, f q ≤ b) :
    ((washOne c k f).gaze a.page a.shell).pull (stamp K _) =
      a.gaze id f := by
  apply Gaze.ext
  intro A l
  apply eventually_congr
  filter_upwards [a.shell.ae_region] with q hq
  exact washOne_pass (h.mono (hf _ hq)) l

lemma washTests_pass (l : Listener (Letters K I ((p:ℕ)^k)) A) :
    (washTests c k I f).Pass P q l ↔
      ∀ i, (washOne c k f).Pass P q (l.comp (fun x => x i)) := by
  simp only [Tests.Pass,Listener.comp_font]
  exact ⟨fun h i j => h (i,j),fun h i => h i.1 i.2⟩

lemma washTests_gaze :
    (washTests c k I f).gaze P s =
      ⨅ i, ((washOne c k f).gaze P s).pull (fun x => x i) := by
  apply Gaze.ext
  simp [Tests.gaze, washTests_pass]

lemma washTests_pull (h : Ink.Nib 0 a.σ a.m b k c)
    (hf : ∀ q ∈ a.shell.region, f q ≤ b) :
    ((washTests c k I f).gaze a.page a.shell).pull (record K I _) =
      ⨅ i, (a.gaze id f).pull (fun x => x i) := by
  rw [washTests_gaze,Gaze.iInf_pull,← washOne_pull h hf]
  rfl

/-! ## Folding to standard shell -/

variable {B : FreqBox} {t : ℝ → ℝ}

omit [Finite I] in
private lemma wet_test {j : jumps p B} {i : I} {u : Idx K} {e : Axis}
    (l : Listener (Letters K I ((p:ℕ)^k)) A) :
    let r := washSlot c k I i u
    let j' : ℤ := j
    let d := stretch p j'
    A.GDepth P q (r.twist (-j')).k (t (d * horizontal e q) / d)
      (l.font (r.twist (-j')).read) ↔
    A.GDepth P (d • q) r.k (t (horizontal e (d • q))) (l.font r.read) := by
  intro r j' d
  rw [show d = (p:ℝ)^j' from rfl, map_smul, smul_eq_mul, l.gDepth_dilate_iff,
    zpow_neg, div_eq_inv_mul]
  rfl

lemma wet_gaze (ha : s.a = B.a) (off : ∀ r ∉ Set.Ioo B.a B.b, t r = 0) :
    ((wet c k I B t).reindex (horizontal s.axis)).gaze P (.std p s.axis) =
      (washTests c k I (fun q => t (horizontal s.axis q))).gaze P s := by
  apply Gaze.ext
  intro A l
  let E := washTests c k I (fun q => t (horizontal s.axis q))
  change _ ↔ E.gaze P s _ l
  let S := Shell.std p s.axis
  have ef (q : Plane) (hq : horizontal s.axis q ∉ Set.Ioo B.a B.b) :
      ∀ i, E.threshold i q ≤ 0 := fun _ => (off _ hq).le
  have ef' (q : Plane) (n : q ∉ s.region) : ∀ i, E.threshold i q ≤ 0 := by
    apply ef
    intro h
    apply n
    rw [Shell.mem, abs_of_pos (B.a_pos.trans h.1), Shell.b, ha]
    exact ⟨h.1,h.2.trans (B.b_lt p)⟩
  rw [E.gaze_global_iff ef', S.ae_shell_iff, ← ae_all_iff]
  apply eventually_congr
  filter_upwards [S.ae_region] with q hq
  constructor
  · intro h j
    by_cases m : j ∈ jumps p B
    · rintro ⟨i,u⟩
      exact (wet_test (t := t) (c := c) (j := ⟨j,m⟩) (i := i) (u := u)
        (P := P) (q := q) (e := s.axis) l).mp (h (⟨j,m⟩,i,u))
    apply Tests.pass_nonpos
    apply ef
    rw [map_smul, smul_eq_mul]
    intro ht
    have hr := pos_of_mul_pos_right (B.a_pos.trans ht.1) (stretch_pos p j).le
    simp only [Shell.mem, S, Shell.std, abs_of_pos hr, Shell.b, mul_one] at hq
    exact m (jump_mem p B ⟨hq.1,hq.2.le⟩ ((mem_slice p B).mpr ⟨ht.1,ht.2.le⟩))
  · rintro h ⟨j,i,u⟩
    exact (wet_test (t := t) (c := c) (j := j) (i := i) (u := u)
      (P := P) (q := q) (e := s.axis) l).mpr (h j.val (i,u))

lemma wet_nice (ht : Continuous t) (e : Axis) :
    ((wet c k I B t).reindex (horizontal e)).Nice (.std p e) where
  lower i := by
    apply ContinuousOn.lowerSemicontinuousOn
    change ContinuousOn (fun q => t (stretch p i.1 * horizontal e q) / stretch p i.1) _
    apply Continuous.continuousOn
    fun_prop
  int i := by
    let g (r) := t (stretch p i.1 * r) / stretch p i.1
    have hg : Continuous g := by unfold g; fun_prop
    let s := Shell.std p e
    change Integrable (fun q => g (horizontal e q)) s.μ
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := -s.b) (b := s.b)).exists_bound_of_continuousOn
      hg.continuousOn
    refine (integrable_const C).mono' (by fun_prop) ?_
    filter_upwards [s.ae_region] with q hq
    exact hC _ (abs_le.mp hq.2.le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
