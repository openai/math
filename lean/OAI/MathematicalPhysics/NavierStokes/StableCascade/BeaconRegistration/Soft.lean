module

public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
public import OAI.Analysis.AsymptoticField.NI
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.WeakCalc
public import OAI.Analysis.NormEstimates.ScopedInstances

/-!
# Weak cost of a time signal

For our last few weak estimates we use signals on intervals in valuation
time, allowed to have jump edges (values queried on *hypertime*).
A `Channel` packages the local signal: there is a (modeled) càdlàg
extension. This gives product rules and FTC without having to lift
estimates back to ordinary time.

In contrast with `RotatingShear.Weak` (for shear cancellation), we do not modulate,
nor do we include a pointwise estimate in the definition of weak cost.
Here we allow jumps and ask just what is needed for the final gauge
elimination and probing. In particular the means and primitives in
the translation argument can be handled in this weaker setting.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.BeaconRegistration
open Analysis.AsymptoticField Set
open scoped FastNormed

-- Keep uniform hypotheses. We intend ModelNorm throughout, and
-- use integrals (so also Soft and Primitive) only with complete underlying
-- spaces. Some rules, e.g. for channels, don't need the full assumptions.

variable [Scale]
open Hyper
variable {X Y Z : Type} {E F G : ℕ → Type} [Model X E] [Model Y F] [Model Z G]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedAddCommGroup (G i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, NormedSpace ℝ (G i)]
  [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] [∀ i, CompleteSpace (G i)]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y] [NormedSpace 𝓡 Z]
  [ModelNorm X E] [ModelNorm Y F] [ModelNorm Z G]

/-! ## Admissible signals -/

section

variable {I : Set 𝓡} {a b : 𝓡} {f g : Hyper ℝ → X}

/-- A signal admitted on a time set. -/
def Channel (I : Set 𝓡) (f : Hyper ℝ → X) : Prop :=
  ∃ h : MCad X, EqOn h f (colRange I)

/-- Integrate a signal (when admitted). See `fold_eq`. -/
def fold (a b : 𝓡) (f : Hyper ℝ → X) : X :=
  MCad.ii a b <|
    Classical.epsilon fun h : MCad X => EqOn h f (colRange (uIcc a b))

section
omit [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]

section

omit [(i : ℕ) → NormedSpace ℝ (E i)] [NormedSpace 𝓡 X] [ModelNorm X E]

lemma channel (h : MCad X) : Channel I h := ⟨h, fun _ _ => rfl⟩

lemma Channel.congr (hf : Channel I f) (e : EqOn f g (colRange I)) : Channel I g :=
  let ⟨h, eh⟩ := hf
  ⟨h, eh.trans e⟩

lemma Channel.mono (hf : Channel I f) {J} (s : J ⊆ I) : Channel J f :=
  let ⟨h, eh⟩ := hf
  ⟨h, fun _ hx => eh ⟨hx.1, s hx.2⟩⟩

end

lemma Channel.curve {k : 𝓡 → X} (h : NearlyInternalOn k (uIcc a b)) :
    Channel (uIcc a b) (fun t => k t.col) :=
  ⟨_, MCad.traces_ofCurve h⟩

lemma Channel.const (x : X) : Channel I (fun _ => x) :=
  ⟨.const x, fun _ _ => MCad.const_apply ..⟩

lemma Channel.pair {k : Hyper ℝ → Y}
    (hf : Channel I f) (hk : Channel I k) : Channel I (fun t => (f t, k t)) := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := hk
  exact ⟨.prod v w, fun _ ht => by rw [MCad.prod_apply, hv ht, hw ht]⟩

lemma Channel.post {L : X → Y} (hf : Channel I f) (h : NearlyInternal L) :
    Channel I (fun t => L (f t)) :=
  let ⟨v, hv⟩ := hf
  ⟨v.post L, fun _ ht => by rw [MCad.post_apply h, hv ht]⟩

lemma Channel.add (hf : Channel I f) (hg : Channel I g) : Channel I (fun t => f t + g t) :=
  (hf.pair hg).post (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd)

lemma Channel.sub (hf : Channel I f) (hg : Channel I g) : Channel I (fun t => f t - g t) :=
  (hf.pair hg).post (NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd)

lemma Channel.smul {k : Hyper ℝ → 𝓡} (hk : Channel I k) (hf : Channel I f) :
    Channel I (fun t => k t • f t) :=
  (hk.pair hf).post (NearlyInternalOn.id.fst.smul NearlyInternalOn.id.snd)

lemma Channel.clm [FiniteDimensional 𝓡 X] (L : X →L[𝓡] Y) (hf : Channel I f) :
    Channel I (fun t => L (f t)) :=
  hf.post (ILinear.clm L).ni

end

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma fold_eq {h : MCad X} (e : EqOn h f (colRange (uIcc a b))) :
    fold a b f = MCad.ii a b h := by
  have s := Classical.epsilon_spec (p := fun h : MCad X => EqOn h f (colRange (uIcc a b))) ⟨h, e⟩
  exact MCad.ii_congr (s.trans e.symm)

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma Channel.fold_congr (hf : Channel (uIcc a b) f) (e : EqOn f g (colRange (uIcc a b))) :
    fold a b f = fold a b g :=
  let ⟨_, hv⟩ := hf
  (fold_eq hv).trans (fold_eq (hv.trans e)).symm

lemma fold_curve {k : 𝓡 → X} (h : NearlyInternalOn k (uIcc a b)) :
    fold a b (fun t => k t.col) = intervalIntegral a b k := by
  have ht := MCad.traces_ofCurve h
  exact (fold_eq ht).trans ht.ii_eq_intervalIntegral_colRange

section

omit [∀ (i : ℕ), CompleteSpace (E i)]

lemma fold_add (hf : Channel (uIcc a b) f) (hg : Channel (uIcc a b) g) :
    fold a b (fun t => f t + g t) = fold a b f + fold a b g := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := hg
  rw [fold_eq hv, fold_eq hw, ← map_add]
  exact fold_eq fun _ ht => by rw [MCad.add_apply, hv ht, hw ht]

lemma fold_sub (hf : Channel (uIcc a b) f) (hg : Channel (uIcc a b) g) :
    fold a b (fun t => f t - g t) = fold a b f - fold a b g := by
  rw [eq_sub_iff_add_eq, ← fold_add (hf.sub hg) hg]
  simp only [sub_add_cancel]

lemma fold_smul (c : 𝓡) (hf : Channel (uIcc a b) f) :
    fold a b (fun t => c • f t) = c • fold a b f := by
  obtain ⟨v, hv⟩ := hf
  rw [fold_eq hv, ← map_smul]
  exact fold_eq fun _ ht => by rw [MCad.smul_apply, hv ht]

end

lemma fold_clm [FiniteDimensional 𝓡 X] (L : X →L[𝓡] Y) (hf : Channel (uIcc a b) f) :
    fold a b (fun t => L (f t)) = L (fold a b f) := by
  obtain ⟨w, hw⟩ := hf.clm L
  obtain ⟨v, hv⟩ := hf
  rw [fold_eq hw, fold_eq hv]
  exact MCad.ii_map (ILinear.clm L) fun _ ht => by rw [hw ht, hv ht]

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma norm_fold {A : ℝ} (hf : Channel (uIcc a b) f)
    (h : ∀ t ∈ colRange (uIcc a b), ‖f t‖ ≤ A) :
    ‖fold a b f‖ ≤ ‖b - a‖ * A := by
  obtain ⟨v, hv⟩ := hf
  rw [fold_eq hv]
  exact MCad.norm_ii_le fun _ ht => by rw [hv ht]; exact h _ ht

omit [∀ (i : ℕ), CompleteSpace (E i)] in
/-- Restrict integration of a signal supported in a smaller interval. -/
lemma restrict_fold {l r : 𝓡} (al : a ≤ l) (lr : l ≤ r) (rb : r ≤ b)
    (hf : Channel (uIcc a b) f)
    (off : ∀ t ∈ colRange (uIcc a b), t.col ∉ Ioo l r → f t = 0) :
    fold a b f = fold l r f := by
  obtain ⟨v, hv⟩ := hf
  have hl : l ∈ uIcc a b := Icc_subset_uIcc ⟨al, lr.trans rb⟩
  have hr : r ∈ uIcc a b := Icc_subset_uIcc ⟨al.trans lr, rb⟩
  have van {x y} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b)
      (xy : x ≤ y) (e : Icc x y ⊆ (Ioo l r)ᶜ) : MCad.ii x y v = 0 := by
    rw [← map_zero (MCad.ii x y)]
    apply MCad.ii_congr
    intro t ht
    have h : t ∈ colRange (uIcc a b) := ⟨ht.1, uIcc_subset_uIcc hx hy ht.2⟩
    rw [hv h, off _ h (e ((uIcc_of_le xy).subset ht.2)), MCad.zero_apply]
  rw [fold_eq hv, ← MCad.ii_add a l, ← MCad.ii_add l r,
    van left_mem_uIcc hl al (fun _ h i => i.1.not_ge h.2),
    van hr right_mem_uIcc rb (fun _ h i => i.2.not_ge h.1), zero_add, add_zero]
  symm
  exact fold_eq fun _ ht => hv ⟨ht.1, uIcc_subset_uIcc hl hr ht.2⟩

/-! ## Primitive calculus -/

/-- The primitive relation on a time range (in use, always an interval). -/
def Primitive (I : Set 𝓡) (f g : Hyper ℝ → X) : Prop :=
  ∃ v w : MCad X, EqOn v f (colRange I) ∧ EqOn w g (colRange I) ∧ v.PrimOn w (colRange I)

namespace Primitive

omit [∀ (i : ℕ), CompleteSpace (E i)] [ModelNorm X E] in
lemma position (h : Primitive I f g) : Channel I f :=
  let ⟨v, _, hv, _⟩ := h
  ⟨v, hv⟩

omit [∀ (i : ℕ), CompleteSpace (E i)] [ModelNorm X E] in
lemma rate (h : Primitive I f g) : Channel I g :=
  let ⟨_, w, _, hw, _⟩ := h
  ⟨w, hw⟩

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma fold_zero (h : Primitive (uIcc a b) f g)
    (ha : ∀ t ∈ colRange {a}, f t = 0) (hb : ∀ t ∈ colRange {b}, f t = 0) :
    fold a b g = 0 := by
  obtain ⟨v, w, hv, hw, h⟩ := h
  obtain ⟨x, hx⟩ := exists_projectsTo a
  obtain ⟨y, hy⟩ := exists_projectsTo b
  have m := hx.mem_colRange (left_mem_uIcc (b := b))
  have n := hy.mem_colRange (right_mem_uIcc (a := a))
  rw [fold_eq hw, ← hx.col, ← hy.col, ← h x m y n,
    hv m, hv n, ha x (hx.mem_colRange rfl), hb y (hy.mem_colRange rfl), sub_zero]

omit [∀ (i : ℕ), CompleteSpace (E i)] [ModelNorm X E] in
lemma of_mcad {v w : MCad X} (h : v.PrimOn w (colRange I)) :
    Primitive I v w := ⟨_, _, fun _ _ => rfl, fun _ _ => rfl, h⟩

lemma of_regular {v : 𝓡 → X} (h : Regular v) :
    Primitive (uIcc a b) (fun t => v t.col) (fun t => RotatingShear.dt v t.col) :=
  have i := subset_univ (uIcc a b)
  have u := MCad.traces_ofCurve (h.ni.mono i)
  have du := MCad.traces_ofCurve ((RotatingShear.dt_regular h).ni.mono i)
  ⟨_, _, u, du, MCad.PrimOn.of_traces u du (ordConnected_colRange ordConnected_uIcc)
    (fun _ p => p.1) (fun _ _ => RotatingShear.dt_spec h _)⟩

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma sub {u v} (h : Primitive I f g) (k : Primitive I u v) :
    Primitive I (fun t => f t - u t) (fun t => g t - v t) := by
  obtain ⟨x, y, hx, hy, h⟩ := h
  obtain ⟨r, s, hr, hs, k⟩ := k
  exact ⟨_, _, (fun t ht => by rw [MCad.sub_apply, hx ht, hr ht]),
    (fun t ht => by rw [MCad.sub_apply, hy ht, hs ht]), h.sub k⟩

end Primitive

variable [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y]

omit [∀ (i : ℕ), CompleteSpace (E i)]
  [∀ (i : ℕ), CompleteSpace (F i)] [∀ (i : ℕ), CompleteSpace (G i)] in
lemma Channel.bilinear (B : X →L[𝓡] Y →L[𝓡] Z) {k : Hyper ℝ → Y}
    (hf : Channel I f) (hk : Channel I k) :
    Channel I (fun t => B (f t) (k t)) :=
  (hf.pair hk).post (NearlyInternalOn.id.fst.bilinear NearlyInternalOn.id.snd B)

lemma Primitive.bilinear {k k' : Hyper ℝ → Y} (h : Primitive I f g) (u : Primitive I k k')
    (hi : I.OrdConnected) (B : X →L[𝓡] Y →L[𝓡] Z) :
    Primitive I (fun t => B (f t) (k t))
      (fun t => B (g t) (k t) + B (f t) (k' t)) := by
  obtain ⟨x, hx⟩ := h.position.bilinear B u.position
  obtain ⟨y, hy⟩ := (h.rate.bilinear B u.position).add (h.position.bilinear B u.rate)
  obtain ⟨a, b, ha, hb, h⟩ := h
  obtain ⟨c, d, hc, hd, u⟩ := u
  exact ⟨x, y, hx, hy,
    h.bilinear u (ordConnected_colRange hi) (fun _ p => p.1) B
      (fun y => ILinear.clm (B.flip y)) (fun z => ILinear.clm (B z))
      (fun _ t => by rw [hx t, ha t, hc t])
      (fun _ t => by rw [hy t, ha t, hb t, hc t, hd t])⟩

end

/-!
## Bump tests

After continuation we only need bump tests, no shear carriers: the
reduced weak estimate still passes through operations including
products by slow profiles. This form is suited
to eliminating translation with a controlled inverse, rather than
tracking an entire adjoint family.
-/

open RotatingShear

/-- Pairing with a scalar test. -/
def hear (W : Window) (φ : 𝓡 → 𝓡) (f : Hyper ℝ → X) :=
  fold W.a W.b fun t => φ t.col • f t

/-- Weak cost, allowing jumps in the signal. -/
structure Soft (W : Window) (f : Hyper ℝ → X) (m : ℝ) : Prop where
  channel : Channel W.span f
  test : ∀ ⦃φ⦄, Bump W φ 1 → ‖hear W φ f‖ ≤ m

variable {W : Window} {f g : Hyper ℝ → X} {m n : ℝ}

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma hear_scale {φ : 𝓡 → 𝓡} (p : NearlyInternalOn φ W.span) (hf : Channel W.span f) (z : 𝓡) :
    hear W (fun t => z * φ t) f = z • hear W φ f := by
  simp only [hear, mul_smul]
  exact fold_smul _ ((Channel.curve p).smul hf)

lemma hear_curve {φ : 𝓡 → 𝓡} {v : 𝓡 → X}
    (p : NearlyInternalOn φ W.span) (h : NearlyInternalOn v W.span) :
    hear W φ (fun t => v t.col) = W.pair φ v :=
  fold_curve (p.smul h)

namespace Soft

omit [∀ (i : ℕ), CompleteSpace (E i)] in
/-- Read a test by integrating over any containing interval. -/
lemma probe (h : Soft W f m) {a b} (al : a ≤ W.a) (rb : W.b ≤ b)
    {φ} (p : Bump W φ 1) (g : MCad X)
    (e : ∀ t ∈ colRange (uIcc a b), g t = φ t.col • f t) :
    ‖MCad.ii a b g‖ ≤ m := by
  have c : Channel (uIcc a b) (fun t => φ t.col • f t) := ⟨g, fun t => e t⟩
  rw [← fold_eq (fun t => e t), restrict_fold al W.lt.le rb c]
  · exact h.test p
  · intro t _ ht
    rw [p.supp _ (fun hc => ht (W.core_Ioo hc)), zero_smul]

lemma lift {v : 𝓡 → X} (h : Weak W v m) : Soft W (fun t => v t.col) m :=
  ⟨Channel.curve h.ni, fun _ hp => by rw [hear_curve hp.ni h.ni]; exact h.test hp.test⟩

omit [∀ (i : ℕ), CompleteSpace (E i)] [ModelNorm X E] in
lemma nonneg (h : Soft W f m) : 0 ≤ m :=
  let ⟨_, p, _⟩ := W.mass
  (norm_nonneg _).trans (h.test p)

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma bound (h : Soft W f m) {φ} (p : Bump W φ n) :
    ‖hear W φ f‖ ≤ n * m := by
  obtain ⟨z, rfl, θ, b, rfl⟩ := p.factor
  rw [hear_scale b.ni h.channel, norm_smul]
  exact mul_le_mul_of_nonneg_left (h.test b) (norm_nonneg _)

omit [∀ (i : ℕ), CompleteSpace (E i)] [ModelNorm X E] in
lemma mono (h : Soft W f m) (mn : m ≤ n) : Soft W f n :=
  ⟨h.channel, fun _ p => (h.test p).trans mn⟩

section

omit [∀ (i : ℕ), CompleteSpace (E i)]

lemma of_bound (h : Channel W.span f)
    (c : ∀ t ∈ colRange W.span, ‖f t‖ ≤ m) : Soft W f m := by
  refine ⟨h, fun φ p => ?_⟩
  have e (t) (ht : t ∈ colRange W.span) : ‖φ t.col • f t‖ ≤ m :=
    (norm_smul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (p.test.norm _)).trans (c _ ht))
  simpa only [hear, W.length, one_mul] using norm_fold ((Channel.curve p.ni).smul h) e

lemma congr (h : Soft W f m) (e : EqOn f g (colRange W.span)) : Soft W g m := by
  refine ⟨h.channel.congr e, fun φ p => ?_⟩
  have eq : hear W φ f = hear W φ g :=
    ((Channel.curve p.ni).smul h.channel).fold_congr fun _ t => congrArg (_ • ·) (e t)
  exact eq ▸ h.test p

lemma add (h : Soft W f m) (k : Soft W g n) : Soft W (fun t => f t + g t) (max m n) := by
  refine ⟨h.channel.add k.channel, fun φ p => ?_⟩
  simp only [hear, smul_add]
  rw [fold_add ((Channel.curve p.ni).smul h.channel) ((Channel.curve p.ni).smul k.channel)]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact um_add' (h.test p) (k.test p)

end

lemma clm [FiniteDimensional 𝓡 X] (L : X →L[𝓡] Y) (h : Soft W f m) :
    Soft W (fun t => L (f t)) (‖L‖ * m) := by
  refine ⟨h.channel.clm L, fun φ p => ?_⟩
  simp only [hear, ← map_smul]
  rw [fold_clm L ((Channel.curve p.ni).smul h.channel)]
  exact L.le_opNorm (hear W φ f) |>.trans
    (mul_le_mul_of_nonneg_left (h.test p) (norm_nonneg _))

lemma contract [FiniteDimensional 𝓡 X] {L : X →L[𝓡] Y} (h : Soft W f m) (n : ‖L‖ ≤ 1) :
    Soft W (fun t => L (f t)) m :=
  (h.clm L).mono (mul_le_of_le_one_left h.nonneg n)

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma scalar (h : Soft W f m) {r} (hr : RotatingShear.Slow W r n) :
    Soft W (fun t => r t.col • f t) (n * m) := by
  refine ⟨(Channel.curve hr.reg.ni.onSet).smul h.channel, fun φ p => ?_⟩
  simpa only [hear, mul_smul, one_mul] using h.bound (p.mul hr)

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma sub (h : Soft W f m) (k : Soft W g n) : Soft W (fun t => f t - g t) (max m n) := by
  simpa [sub_eq_add_neg] using h.add (k.scalar (Slow.const (-1)))

lemma of_dual [FiniteDimensional 𝓡 X] (h : Channel W.span f)
    (k : ∀ l : X →L[𝓡] 𝓡, ‖l‖ ≤ 1 → Soft W (fun t => l (f t)) m) :
    Soft W f m := by
  refine ⟨h, fun φ p => ?_⟩
  obtain ⟨l, -, hl, e⟩ := ModelVectorSpace.dc_norming (hear W φ f)
  rw [← e, hear, ← fold_clm l ((Channel.curve p.ni).smul h)]
  simp only [map_smul]
  exact (k l hl).test p

lemma times [FiniteDimensional 𝓡 X] {u : Hyper ℝ → 𝓡} (h : Soft W u m)
    {v : 𝓡 → X} (hv : Regular v) (j : ∀ t ∈ W.span, JetBound W.dirs v t n) :
    Soft W (fun t => u t • v t.col) (n * m) := by
  refine of_dual (h.channel.smul (Channel.curve hv.ni.onSet)) ?_
  intro l hl
  have s : RotatingShear.Slow W (fun t => l (v t)) n :=
    ⟨hv.clm l, fun _ ht => (j _ ht).clm_same hl⟩
  exact (h.scalar s).congr (fun _ _ => by simp [mul_comm])

/-- Multiply a weak error by a slow profile of linear maps. It suffices by
a resolution of the identity to handle pure tensors (and then only
in the output dimension one by duality). -/
lemma operator [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y]
    (L : 𝓡 → X →L[𝓡] Y) (h : Soft W f m)
    (reg : ∀ x, Regular (fun t => L t x))
    (jet : ∀ x : X, ‖x‖ ≤ 1 → ∀ t ∈ W.span, JetBound W.dirs (fun t => L t x) t n) :
    Soft W (fun t => L t.col (f t)) (n * m) :=
  resolve_moving (f := f) (fun g => Soft W g (n * m)) (fun t => (L t.col).isLinear)
    (fun _ _ i j => (i.add j).mono (max_le le_rfl le_rfl))
    (fun x hx _ hl => (h.contract hl).times (reg x) (jet x hx))

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma transfer (h : Soft W f m) (le : m ≤ n) (k : Channel W.span g)
    (near : ∀ t ∈ colRange W.span, ‖g t - f t‖ ≤ n) : Soft W g n := by
  simpa only [sub_add_cancel, max_self] using
    (of_bound (k.sub h.channel) near).add (h.mono le)

variable
  [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y] [FiniteDimensional 𝓡 Z]

omit [∀ (i : ℕ), CompleteSpace (F i)] in
lemma bilinear (B : X →L[𝓡] Y →L[𝓡] Z) (h : Soft W f m)
    {v : 𝓡 → Y} (hv : Regular v) (j : ∀ t ∈ W.span, JetBound W.dirs v t n) :
    Soft W (fun t => B (f t) (v t.col)) (‖B‖ * n * m) := by
  refine h.operator (fun t => B.flip (v t)) (fun x => hv.clm (B x)) ?_
  intro x hx t ht
  have hb : ‖B x‖ ≤ ‖B‖ := B.unit_le_opNorm x hx
  exact ((j t ht).clm (B x)).mono (mul_le_mul_of_nonneg_right hb (j t ht).nonneg)

end Soft

/-! ## Calculus -/

variable [FiniteDimensional 𝓡 X] {φ : 𝓡 → 𝓡}

lemma parts (p : Bump W φ 1) (d : Primitive W.span f g) :
    hear W (dt φ) f + hear W φ g = 0 := by
  have c : Primitive W.span (fun t => φ t.col) (fun t => dt φ t.col) :=
    Primitive.of_regular p.reg
  rw [hear, hear, ← fold_add
    ((Channel.curve p.diff.ni).smul d.position) ((Channel.curve p.ni).smul d.rate)]
  apply (c.bilinear d ordConnected_uIcc (ContinuousLinearMap.lsmul 𝓡 𝓡)).fold_zero
  · intro t ht
    change φ t.col • f t = _
    rw [show t.col = _ from ht.2, p.supp _ W.core_left, zero_smul]
  · intro t ht
    change φ t.col • f t = _
    rw [show t.col = _ from ht.2, p.supp _ W.core_right, zero_smul]

lemma Soft.diff (h : Soft W f m) (d : Primitive W.span f g) : Soft W g (W.rate * m) := by
  refine ⟨d.rate, fun φ p => ?_⟩
  rw [← neg_eq_of_add_eq_zero_right (parts p d), norm_neg]
  simpa using h.bound p.diff

/-- A weakly small derivative implies weak smallness of the function, provided a
single test against a unit-mass envelope also passes. Subtract that envelope
to ensure we get a good test on integrating. -/
lemma Soft.integrate (h : Soft W g m) (d : Primitive W.span f g)
    (p : Bump W φ 1) (mass : intervalIntegral W.a W.b φ = 1) (avg : ‖hear W φ f‖ ≤ m) :
    Soft W f m := by
  refine ⟨d.position, fun ψ q => ?_⟩
  let c := intervalIntegral W.a W.b ψ
  let v := fun t => c * φ t
  obtain ⟨hc, pv, θ, b, e⟩ := p.split mass q
  change dt θ = fun t => ψ t - v t at e
  change Bump W v 1 at pv
  have id : hear W ψ f - hear W v f = -hear W θ g := by
    rw [neg_eq_of_add_eq_zero_left (parts b d), e]
    simp only [hear, sub_smul, fold_sub
      ((Channel.curve q.ni).smul d.position) ((Channel.curve pv.ni).smul d.position)]
  rw [← sub_add_cancel (hear W ψ f) (hear W v f), id]
  rw [hear_scale p.ni d.position]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  apply um_add (by simpa using h.test b)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans avg

/-- Charge the weak price to the primitive. -/
lemma Soft.of_primitive
    (hf : Channel W.span f)
    (small : ∀ t ∈ W.span, ‖fold W.a t f‖ ≤ m) :
    Soft W f (W.rate * m) := by
  obtain ⟨v, hv⟩ := hf
  let b := MCad.prim W.a W.b v
  have d : Primitive W.span b f :=
    ⟨_, _, (fun _ _ => rfl), hv, MCad.primOn_prim _ _ _⟩
  refine Soft.diff (Soft.of_bound d.position (fun t ht => ?_)) d
  have h : fold W.a t.col f = MCad.ii W.a t.col v :=
    fold_eq fun _ hh => hv ⟨hh.1, uIcc_subset_uIcc W.left_mem ht.2 hh.2⟩
  rw [MCad.traces_prim W.a W.b v t ht]
  dsimp
  rw [← h]
  exact small _ ht.2

end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
