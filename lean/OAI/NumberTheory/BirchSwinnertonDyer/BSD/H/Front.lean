module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DigitPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Rates


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField MeasureTheory Filter Twist

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {ι L D I : Type}

namespace DRow

variable [AddCommGroup D] (k : ℕ) (f : Bits p D →ₗ[Ink p] Ink p)

/-- Test given by an Ink-linear form. -/
def linear : DRow p D where
  k := k
  read x := f (Bits.inc p x)
  read_add x y := by simp

lemma fits_linear (x : Bits p D) :
    (linear k f).Fits x (f x) := by
  induction x using Bits.inductionOn with
  | inc a x => rw [map_smul]; exact ((linear k f).fits_inc x).smul a
  | add x y hx hy => rw [map_add]; exact hx.add hy

lemma ker_linear (b : ℝ) :
    (linear k f).ker b = Submodule.comap f (Ink.panel p k b) := by
  ext x; rw [(fits_linear ..).mem_ker, Submodule.mem_comap, Ink.mem_panel]; rfl

end DRow

namespace Front

/-- Coordinate panel tests on x, after multiplying by y (1 for a record,
or a nib multiplier to test a tint). -/
def panel (b : Module.Basis I ℤ (𝓞 K)) (k : ℕ) (y : Twist (Ink p) K)
    (f : Plane → ℝ) : Etch p (𝓞 K) where
  ι := I
  finite := Module.Finite.finite_basis b
  row i := DRow.linear k ((coeff b i).comp (LinearMap.mulLeft (Ink p) y))
  threshold _ := f

variable (b : Module.Basis I ℤ (𝓞 K)) {q : Plane} {A : BandAlg (CPlus p)}

lemma mem (k : ℕ) (y : Twist (Ink p) K) (f : Plane → ℝ)
    {x : Twist (Ink p) K} :
    x ∈ (panel b k y f).kernel q ↔ y * x ∈ Ink.twPanel p K k (f q) := by
  rw [Tests.mem_kernel, Ink.mem_twPanel b]
  refine forall_congr' fun i => ?_
  dsimp only [panel]
  rw [DRow.ker_linear, Submodule.mem_comap, Ink.mem_panel]
  rfl

lemma kernel_one (k : ℕ) (f : Plane → ℝ) :
    (panel b k (1 : Twist (Ink p) K) f).kernel q = Ink.twPanel p K k (f q) := by
  ext; rw [mem, one_mul]

variable {a : BoxShape p K} {f : Plane → ℝ} {k : ℕ} {y : Twist (Ink p) K}

lemma kernel_nib (h : Ink.Nib 0 a.σ a.m (f q) k y) :
    (panel b k y f).kernel q = Ink.tintSub 0 a.σ a.m (f q) := by
  ext; rw [mem, Ink.mem_tintSub, h.tint, base_self]
  rfl

lemma read (f : Plane → ℝ) (i : I) (x : 𝓞 K) :
    ((panel b k y f).row i).read x = coeff b i (y * inc (Ink p) x) := by
  simp only [panel, DRow.linear, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [show Bits.inc p x = inc (Ink p) x by rfl]

lemma pass_nib (h : Ink.Nib 0 a.σ a.m (f q) k y)
    (l : Listener (𝓞 K) A) :
    (panel b k y f).Pass a.page q l ↔
      A.GTint a.page q 0 a.σ a.m (f q) (l.readK id) := by
  rw [Listener.readK_eq, h.germ_twist b]
  refine forall_congr' fun i => ?_
  rw [funext (read b _ i)]
  rfl

lemma read_one (f : Plane → ℝ) (i : I) (x : 𝓞 K) :
    ((panel b k (1 : Twist (Ink p) K) f).row i).read x = b.repr x i := by
  rw [read, one_mul, coeff_inc]

lemma pass_one {P : Page} {l : Listener (𝓞 K) A}
    (h : A.GFull P q (f q) (l.readK id)) :
    (panel b k (1 : Twist (Ink p) K) f).Pass P q l := by
  intro i
  have d := h b i k
  rw [Listener.coeff_readK, Listener.readZ_eq] at d
  rw [funext (read_one b _ i)]
  exact d

lemma gaze (z : D → 𝓞 K) (h : ∀ q ∈ a.shell.region, Ink.Nib 0 a.σ a.m (f q) k y) :
    ((panel b k y f).gaze a.page a.shell).pull z = a.gaze z f := by
  apply Gaze.ext
  intro A l
  apply eventually_congr
  filter_upwards [a.shell.ae_region] with q hq
  rw [pass_nib b (h q hq), Listener.comp_readK]
  rfl

end Front

/-- Recording the residue of an integer signal detects its row condition. -/
lemma Detector.int [AddCommGroup D] (k : ℕ) (P : Page) (s : Shell p) (u : Base)
    (x : D →+ ℤ) (r : DRow p D) (hk : r.k = k) (hr : ∀ d, r.read d = x d) :
    Detector ((Tests.single r (pitch u)).gaze P s)
      (Reel.record (locs fun _ => u) (fun d => (x d : ZMod (p.val^k)))) := by
  let y : D →+ ZMod (p.val^k) := (Int.castAddHom _).comp x
  refine (Detector.cast_record k P s u y).congr ?_
  simp only [Tests.gaze_single, DRow.comp_k, DRow.cast_k, hk]
  exact fun l => eventually_congr (.of_forall fun q => l.gDepth_congr fun d => by
    rw [DRow.comp_read, DRow.cast_read, hr]
    simpa using DRow.Cast.dvd p k (y d).val (x d) (by simp [y]))

namespace Front

variable (b : Module.Basis I ℤ (𝓞 K))

def residue (N : ℕ) (x : 𝓞 K) (i : I) : ZMod N := b.repr x i

lemma detector (k : ℕ) (P : Page) (s : Shell p) (u : Base) :
    Detector ((panel b k 1 (pitch u)).gaze P s)
      (Reel.record (locs fun _ => u) (residue b (p.val^k))) := by
  let := Module.Finite.finite_basis b
  let := Fintype.ofFinite I
  let : Fintype (panel (p := p) b k 1 (pitch u)).ι := inferInstanceAs (Fintype I)
  rw [Reel.record_tuple]
  exact .rows _ (fun i => .int _ P s u (b.coord i).toAddMonoidHom _ rfl (read_one b _ i))

lemma fee [Finite L] [Nonempty L] {l : Lens ι (CPlus p)}
    {F : Reel ι (CPlus p) L} {c : ι → Base} {r : L → 𝓞 K}
    (k : ℕ) (P : Page) (s : Shell p) (u : Base)
    (good : l.Good F) (held : l.Holds F (locs c) r)
    {g : Plane → ℝ} (int : Integrable g s.μ)
    (bud : ∀ᵐ q ∂s.μ, ∃ o : Etch p (𝓞 K), o.Pass P q (l.mic F c r) ∧
      Ink.len (o.kernel q) (Ink.twPanel p K k (pitch u q)) ≤ g q) :
    l.inc F (Reel.record (locs (jog c u)) (fun i => residue b (p.val^k) (r i))) ≤
      ∫ q, g q ∂s.μ := by
  have h := Detector.fee (f := id) (detector b k P s u)
    (fun _ => (continuous_pitch u).continuousOn.lowerSemicontinuousOn) good held int
  rw [Zoom.play_record] at h
  simp_rw [kernel_one] at h
  exact h bud

end Front

/-! ## The branch condition -/

namespace RecordImpl

open Front

variable {l : Lens ι (CPlus p)} {F : Reel ι (CPlus p) L} {c : ι → Base} [Finite L] [Nonempty L]
variable {a : BoxShape p K}

lemma branch_fee {z : D → 𝓞 K} {s : L → D} {X : Reel Temp (CPlus p) D}
    {f j : Plane → ℝ}
    (hx : Detector (a.gaze z f) X)
    (hf : LowerSemicontinuousOn f a.shell.region)
    {B : ℝ} (hb : ∀ q ∈ a.shell.region, f q ∈ Set.Icc 0 B)
    (hi : Integrable f a.shell.μ) (hj : Integrable j a.shell.μ)
    (h : l.Good F) (hs : l.Holds F (locs c) s)
    (old : a.gaze z j _ (l.mic F c s)) :
    l.inc F (l.play c s X) ≤
      ∫ q, (a.m * max (f q - j q) 0) ∂a.shell.μ := by
  let b := RingOfIntegers.basis K
  obtain ⟨k,y,n⟩ := Ink.exists_some_nib 0 a.σ a.m B
  rw [← gaze b z (fun q m => n.mono (hb q m).2)] at hx
  refine hx.fee (fun _ => hf) h hs (((hi.sub hj).sup (integrable_zero ..)).const_mul _) ?_
  filter_upwards [old,a.shell.ae_region] with q tag m
  obtain ⟨k',y',n'⟩ := Ink.exists_some_nib 0 a.σ a.m (j q)
  refine ⟨panel b k' y' j, ?_, ?_⟩
  · rw [pass_nib b n', Listener.comp_readK]; exact tag
  · rw [kernel_nib b n',kernel_nib b (n.mono (hb q m).2),
      Ink.len_tintSub_tintSub, posPart_of_nonneg (hb q m).1]
    exact mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_left (le_posPart _) _) le_rfl) (by positivity)

/-! ## Low digits of the record -/

variable {r : L → 𝓞 K} {x : Stain}

def tail (a : BoxShape p K) (u : Base) :=
  a.m * ∫ q, (pitch u q - Real.log p)⁺ ∂a.shell.μ

omit [NumberField K] in
lemma tail_int (a : BoxShape p K) (u : Base) :
    Integrable (fun q => (pitch u q - Real.log p)⁺) a.shell.μ :=
  ((a.shell.integrable_pitch _).sub (integrable_const _)).pos_part

private lemma account (a : BoxShape p K) (A B z : ℝ) (hA : 0 ≤ A) :
    (Module.finrank ℚ K : ℝ) * a.m * (z⁺ - A⁺)⁺
      - a.m * ((min z (min B (Real.log p)))⁺ - A⁺)⁺ ≤
    a.γ (p.val^a.m) * (z-A)⁺ + a.m * (z-B)⁺ + a.m * (z - Real.log p)⁺ := by
  have alg (w : ℝ) : (w⁺ - A⁺)⁺ = (w-A)⁺ := by
    simp only [posPart_def]; grind
  have s : (z-A)⁺ ≤
      (min z (min B (Real.log p)) - A)⁺ + (z-B)⁺ + (z-Real.log p)⁺ := by
    simp only [posPart_def]; grind
  rw [alg,alg, BoxShape.γ, Nat.cast_pow, Real.log_pow, ← mul_assoc,
    mul_div_cancel_right₀ _ (Ink.logp_pos p).ne']
  linarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) a.m)]

lemma clear (old : l.Bounds F c r a x) (held : l.Holds F (locs c) r) :
    ∀ᵐ q ∂a.shell.μ, a.Clear q (x.h q) (x.j q) ((l.mic F c r).readK id) := by
  have d := old.mic (z := id) (u := 0) (by simpa)
  rw [jog_zero] at d
  simpa [BoxShape.Reads] using d

lemma low_fee (b : Module.Basis I ℤ (𝓞 K)) (u : Base)
    (good : l.Good F) (held : l.Holds F (locs c) r)
    (old : l.Bounds F c r a x) (fit : x.Fit a.shell) (nn : 0 ≤ᵐ[a.shell.μ] x.h) :
    l.inc F (Reel.record (locs (jog c u)) (fun i => residue b (p.val^a.m) (r i))) ≤
      a.diff (p.val^a.m) x (.linear u) + tail a u := by
  rw [BoxShape.diff, tail, ← integral_const_mul,
    ← integral_add (a.integrable_diff _ fit .linear) ((tail_int a u).const_mul _)]
  refine Front.fee b _ a.page _ u good held
    ((a.integrable_diff _ fit .linear).add ((tail_int _ _).const_mul _)) ?_
  filter_upwards [clear old held, nn] with q clear nn
  let v := min (pitch u q) (min (x.j q) (Real.log p))
  obtain ⟨y,nib⟩ : ∃ y, Ink.Nib 0 a.σ a.m v a.m y :=
    Ink.exists_nib (by simpa using show v ≤ Real.log p from min_le_of_right_le (min_le_right ..))
  refine ⟨(panel b a.m 1 x.h).concat (panel b a.m y (fun _ => v)), ?_, ?_⟩
  · rw [Tests.pass_concat, pass_nib b (f := fun _ => v) nib]
    exact ⟨pass_one b clear.full, clear.tint.mono le_rfl
      (min_le_of_right_le (min_le_left ..))⟩
  · rw [Tests.kernel_concat, kernel_one, kernel_nib b (f := fun _ => v) nib,
      nib.saving _ (min_le_left ..)]
    exact account a _ _ _ nn

end RecordImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
