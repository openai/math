module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Reel
public import OAI.Analysis.AsymptoticField.JetScale
public import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.FrequencyBand
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Signal calculus

Local phase compensation, aperture facts near a quiet point;
marker and signal calculus; locality in time and gluing footage.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VR
open Set Analysis.AsymptoticField Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]
variable {I J : Set 𝓡} {Ω : Set AsymptoticVector3}

theorem scope_open (i : IsOpen I) (o : IsOpen Ω) : IsOpen (scope I Ω) :=
  i.prod (o.prod isOpen_univ)

theorem scope_sub (i : J ⊆ I) : scope J Ω ⊆ scope I Ω :=
  prod_mono i Subset.rfl


theorem scope_spin {x} (h : x ∈ scope I Ω) (a : Ang) :
    x + (0, 0, a) ∈ scope I Ω := by
  simpa only [scope, mem_prod, Prod.fst_add, Prod.snd_add, add_zero, mem_univ] using h

/-! ## Phase compensation -/

def tone (s : Screen) (d : Lane) : AsymptoticVector3 →L[𝓡] Ang :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v i => s.K i * (s.axis d ⬝ᵥ hor v)
    map_add' := fun _ _ => funext fun i => by rw [map_add, dotProduct_add, mul_add]; rfl
    map_smul' := fun _ _ => funext fun i => by rw [map_smul, dotProduct_smul, mul_smul_comm]; rfl
  }

theorem phase_eq (s : Screen) (p v : AsymptoticVector3) :
    s.phase p v = tone s (s.lane (p 2)) v := rfl

def lab : Pt →L[𝓡] AsymptoticVector3 :=
  (ContinuousLinearMap.fst 𝓡 _ _).comp (ContinuousLinearMap.snd 𝓡 _ _)

/-- Keep the position and put on only the compensating angles. -/
def compensate (s : Screen) (p : AsymptoticVector3) : Pt →L[𝓡] Pt :=
  (ContinuousLinearMap.fst 𝓡 _ _).prod (lab.prod (-((tone s (s.lane (p 2))).comp lab)))

theorem compensate_eq (s : Screen) (p : AsymptoticVector3) (v : Pt) :
    compensate s p v = (v.1, v.2.1, -s.phase p v.2.1) := rfl

variable [k : Params] {s : Screen} {r v : ℝ}

omit [Scale] in
theorem angular_pos (i) : 0 < angular i := by
  unfold angular
  split_ifs <;> exact Real.exp_pos _

def air (r v : ℝ) : Set Pt :=
  {d | ‖d.1‖ ≤ Real.exp (-r) ∧
       ‖hor d.2.1‖ ≤ (κ 0.981)⁻¹ ∧
       ‖d.2.1 2‖ ≤ v⁻¹}

theorem compensate_maps (s : Screen) (p : AsymptoticVector3) :
    MapsTo (compensate s p) (air r v) (cap s r v p) := by
  rintro d ⟨a, b, c⟩
  rw [compensate_eq]
  exact ⟨a, b, c, fun i => by
    simp only [Pi.neg_apply, neg_add_cancel, norm_zero]
    exact inv_nonneg.mpr (angular_pos i).le⟩

theorem cap_zero (s : Screen) (p : AsymptoticVector3) (h : 0 ≤ v) :
    0 ∈ cap s r v p := by
  rw [← map_zero (compensate s p)]
  apply compensate_maps
  simp [air, h, κ, (Real.exp_pos _).le]

theorem cap_time {p : AsymptoticVector3} {r'} (h : r ≤ r') :
    cap s r' v p ⊆ cap s r v p :=
  fun _ hd => ⟨hd.1.trans (Real.exp_le_exp.mpr (neg_le_neg h)), hd.2⟩

/-! ## Marker neighborhoods -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

/-- Marker thresholds persist with very slight slack. -/
theorem Mark.move_ball {r : ℝ} {g : X → 𝓡} (h : Mark {v | ‖v‖ ≤ r} g)
    {x y} (d : ‖y-x‖ < r) :
    |g y - g x| < 0.001 := by
  have p := (norm_nonneg _).trans_lt d
  have b := h.reg.lip_of_cjet (x := x) (y := y) isOpen_univ (fun _ _ => trivial) p
    (fun z _ => (h.jet z).mono_set fun _ hv => mem_closedBall_zero_iff.mp hv)
  rw [← mul_div_assoc, mul_one] at b
  exact col_abs_lt (by norm_num) <| by
    norm_num
    exact b.trans_lt ((div_lt_one p).mpr d)

end

theorem Screen.Ok.hush_open (hs : s.Ok) :
    IsOpen {p | -0.9 < s.A p} :=
  isOpen_lt continuous_const (continuousOn_univ.mp hs.a_mark.reg.continuousOn)

theorem Screen.Ok.hush_near (hs : s.Ok) (o : IsOpen (scope I Ω))
    {x} (hx : x ∈ scope I Ω) (q : -0.9 < s.A x.2.1) :
    ∀ᶠ y in 𝓝 x, y ∈ scope I Ω ∧ -0.9 < s.A y.2.1 :=
  (eventually_mem_set.mpr (o.mem_nhds hx)).and (lab.continuous.tendsto x (hs.hush_open.mem_nhds q))

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

variable {f g : Pt → E}

/-- In a patch where all angles are quiet, a symbol has the full widths
even without phase compensation. -/
theorem air_of_quiet {x : Pt} {A} (h : JetBound (cap s r v x.2.1) f x A)
    (q : ∀ᶠ y in 𝓝 x, ∀ α, f (y.1, y.2.1, α) = f y) :
    JetBound (air r v) f x A := by
  let L := compensate s x.2.1
  refine (JetBound.comp_affine (g := f) (x - L x) L (by rwa [sub_add_cancel])
    (compensate_maps s x.2.1)).congr ?_
  filter_upwards [q] with y hy
  dsimp only [L]
  rw [compensate_eq, compensate_eq]
  rcases x with ⟨a, b, c⟩
  simp only [Prod.mk_sub_mk, sub_self, Prod.mk_add_mk, zero_add]
  exact (hy _).symm

/-! ## Superposition -/
section
variable [ModelVectorSpace E E₀]

theorem Rates.add (a : Rates s I Ω v f) (b : Rates s I Ω v g) :
    Rates s I Ω v (fun x => f x + g x) := by
  obtain ⟨r, A, h⟩ := a
  obtain ⟨t, B, k⟩ := b
  exact ⟨max r t, max A B, fun x hx => ((h x hx).mono_set (cap_time (le_max_left ..))).add
    ((k x hx).mono_set (cap_time (le_max_right ..)))⟩

theorem Signal.add (a : Signal s I Ω f) (b : Signal s I Ω g) :
    Signal s I Ω (fun x => f x + g x) where
  reg := a.reg.add b.reg
  rates := a.rates.add b.rates
  quiet _ _ ht hp hm α β :=
    congrArg₂ _ (a.quiet ht hp hm α β) (b.quiet ht hp hm α β)
  period x hx i :=
    congrArg₂ _ (a.period x hx i) (b.period x hx i)
end

abbrev fade := Real.exp (k.B 876 - k.B 900 / 2)

theorem decay_tail {A : ℝ} {a : 𝓡} (ha : ‖a‖ ≤ A) (m : ℤ) :
    ‖pcf 1 (fun _ => (a : 𝓒)) m‖ ≤ A * fade ^ m.natAbs := by
  rw [pcf_const one_ne_zero _ (by simp)]
  split
  · rename_i h
    simpa [Int.cast_eq_zero.mp h]
  · rw [norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans ha) (pow_nonneg (Real.exp_pos _).le _)

theorem Decay.const (a : 𝓡) (ha : ‖a‖ ≤ price) :
    Decay (fun _ => a) where
  band := .const a
  coeff := decay_tail ha

theorem Decay.add {f g : 𝓡 → 𝓡} (a : Decay f) (b : Decay g) :
    Decay (fun x => f x + g x) where
  band := .add a.band b.band
  coeff m := by
    simp only [map_add]
    rw [pcf_add a.band.niOn b.band.niOn]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (a.coeff _) (b.coeff _))

/-! ## Locality in time -/

theorem Rates.congr (h : Rates s I Ω v f)
    (e : ∀ x ∈ scope I Ω, g =ᶠ[𝓝 x] f) :
    Rates s I Ω v g :=
  let ⟨r, a, hf⟩ := h
  ⟨r, a, fun x hx => (hf x hx).congr (e x hx)⟩

theorem Rates.shrink (h : Rates s I Ω v f) (i : J ⊆ I) : Rates s J Ω v f :=
  let ⟨r, a, hf⟩ := h
  ⟨r, a, fun x hx => hf x (scope_sub i hx)⟩

theorem Signal.congr (h : Signal s I Ω f)
    (o : IsOpen (scope I Ω)) (e : EqOn g f (scope I Ω)) :
    Signal s I Ω g where
  reg := h.reg.congr e
  rates := h.rates.congr fun _ hx => e.eventuallyEq_of_mem (o.mem_nhds hx)
  quiet t p ht hp ha α β := by
    have m (α) : (t, p, α) ∈ scope I Ω := ⟨ht, hp, trivial⟩
    rw [e (m α), e (m β), h.quiet ht hp ha α β]
  period _ hx i := by rw [e (scope_spin hx _), e hx, h.period _ hx i]

theorem Signal.shrink (h : Signal s I Ω f) (i : J ⊆ I) : Signal s J Ω f where
  reg := h.reg.mono (scope_sub i)
  rates := h.rates.shrink i
  quiet _ _ ht := h.quiet (i ht)
  period x hx := h.period x (scope_sub i hx)

variable {y : Footage} {R R' : 𝓡 → ℝ}

theorem Look.shrink (h : Look s I Ω R y) (i : J ⊆ I) (d : EqOn R' R J) :
    Look s J Ω R' y where
  Y := h.Y.shrink i
  tight := h.tight.shrink i
  u := h.u.shrink i
  u_tight := h.u_tight.shrink i
  depth _ ht := d ht ▸ h.depth _ (i ht)
  inj ht := h.inj (i ht)
  decay x hx := h.decay x (scope_sub i hx)
  decay_dot x hx := h.decay_dot x (scope_sub i hx)
  cost x hx := d hx.1 ▸ h.cost x (scope_sub i hx)
  movement x hx := h.movement x (scope_sub i hx)

theorem LookBlue.shrink {active d} (h : LookBlue s I Ω R y active d)
    (i : J ⊆ I) (e : EqOn R' R J) :
    LookBlue s J Ω R' y active d where
  toLook := h.toLook.shrink i e
  passive := h.passive.shrink i
  flash x hx := e hx.1 ▸ h.flash x (scope_sub i hx)

/-! ## Finite pasting -/

variable {ι : Type} [Finite ι] (U : ι → Set 𝓡) (c : ∀ t ∈ I, ∃ i, t ∈ U i)

omit [Params] in
/-- Uniformize jet aperture and cost together. -/
theorem together {U : ι → Set Pt} {f : ι → Pt → E}
    (D : ℝ → Pt → Set Pt) (ant : Antitone D)
    (h : ∀ i, ∃ r A, ∀ x ∈ U i, JetBound (D r x) (f i) x A) :
    ∃ r, 0 ≤ r ∧ ∀ i, ∀ x ∈ U i, JetBound (D r x) (f i) x r := by
  refine ((eventually_ge_atTop 0).and (eventually_all.mpr fun i => ?_)).exists
  obtain ⟨r, A, j⟩ := h i
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop A] with t hr ha x hx
  exact ((j x hx).mono_set (ant hr x)).mono ha

include c

theorem Rates.paste (h : ∀ i, Rates s (U i) Ω v f) :
    Rates s I Ω v f := by
  obtain ⟨r, _, j⟩ := together (fun r x => cap s r v x.2.1) (fun _ _ a _ => cap_time a) h
  refine ⟨r, r, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := c x.1 hx.1
  exact j i x ⟨hi, hx.2⟩

variable (o : ∀ i, OpenRep (U i)) (op : OpenRep Ω)
include o op

theorem Signal.paste [ModelVectorSpace E E₀] (h : ∀ i, Signal s (U i) Ω f) :
    Signal s I Ω f where
  reg := by
    have u (i) : OpenRep (scope (U i) Ω) := (o i).prod (op.prod .univ)
    refine (regularOn_iUnion u (fun i => (h i).reg)).mono ?_
    intro x hx
    obtain ⟨i, hi⟩ := c _ hx.1
    exact mem_iUnion.mpr ⟨i, hi, hx.2⟩
  rates := Rates.paste U c (fun i => (h i).rates)
  quiet _ _ ht := let ⟨i, hi⟩ := c _ ht; (h i).quiet hi
  period x hx := let ⟨i, hi⟩ := c _ hx.1; (h i).period x ⟨hi, hx.2⟩

theorem Look.paste (h : ∀ i, Look s (U i) Ω R y) :
    Look s I Ω R y where
  Y := Signal.paste U c o op (fun i => (h i).Y)
  tight := Rates.paste U c (fun i => (h i).tight)
  u := Signal.paste U c o op (fun i => (h i).u)
  u_tight := Rates.paste U c (fun i => (h i).u_tight)
  depth _ ht := let ⟨i, hi⟩ := c _ ht; (h i).depth _ hi
  inj ht := let ⟨i, hi⟩ := c _ ht; (h i).inj hi
  decay x hx := let ⟨i, hi⟩ := c _ hx.1; (h i).decay x ⟨hi, hx.2⟩
  decay_dot x hx := let ⟨i, hi⟩ := c _ hx.1; (h i).decay_dot x ⟨hi, hx.2⟩
  cost x hx := let ⟨i, hi⟩ := c _ hx.1; (h i).cost x ⟨hi, hx.2⟩
  movement x hx := let ⟨i, hi⟩ := c _ hx.1; (h i).movement x ⟨hi, hx.2⟩

end PressureFeedback.VR

end

end OAI.MathematicalPhysics.NavierStokes
