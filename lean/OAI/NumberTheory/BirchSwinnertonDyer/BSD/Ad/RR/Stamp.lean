module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Vessel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note.KernelScore

/-! # Stamp, mode, readout

Acyclic splitting operations. `stamp x` projects one pole to a global
section (rectified). `mode z k` is the section for one local power.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
variable {R S : ℝ} {p : Gauge X} {f g : X → ℂ} {x y : X}
variable {m : ℂ → ℂ} {z w : ℂ} {k : ℤ} {N : ℕ}


namespace Gauge
variable (p : Gauge X)

def stamp (x : X) : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  p.a.project ∘ₗ LinearMap.single ℂ (fun _ : X => X → ℂ) x

lemma stamp_zero (hf : Depth x (p.d x) f) : p.stamp x f = 0 := by
  refine p.a.project_zero (m:=Pi.single x f) ?_
  intro y
  by_cases h : y=x
  · simpa [h]
  · simp [h,depth_zero]

lemma stamp_congr (h : Depth x (p.d x) (f-g)) : p.stamp x f = p.stamp x g := by
  rw [← sub_eq_zero, ← map_sub]; exact p.stamp_zero h

lemma stamp_fill (h : ∀ y, y ≠ x → Depth y (p.d y) f) : p.stamp x f = fill f := by
  refine p.a.eq_fill (m:=Pi.single x f) ?_
  intro y
  by_cases e : y=x
  · simp [e,depth_zero]
  · simpa [e] using h y e

lemma stamp_spec (hf : Mer x f) :
    (∀ y, Depth y (p.d y) (p.stamp x f - Pi.single (M:=fun _ => X → ℂ) x f y)) ∧ fill (p.stamp x f) = p.stamp x f := by
  have h y : Mer y (Pi.single (M:=fun _ => X → ℂ) x f y) := by
    by_cases e : y=x
    · simpa [e]
    · simpa [e] using! mer_const (x:=y) 0
  have fin : {y | ¬Depth y 0 (Pi.single (M:=fun _ => X → ℂ) x f y)}.Finite := by
    refine (finite_singleton x).subset ?_
    intro y hy
    by_contra! (e : y ≠ x)
    exact hy (by simp [e,depth_zero])
  exact ⟨p.a.solves h fin,p.a.project_filled h fin⟩

lemma stamp_here (hf : Mer x f) : Depth x (p.d x) (p.stamp x f - f) := by
  simpa using (p.stamp_spec hf).1 x

lemma stamp_away (hf : Mer x f) (h : y ≠ x) : Depth y (p.d y) (p.stamp x f) := by
  simpa [h] using (p.stamp_spec hf).1 y

lemma stamp_filled (hf : Mer x f) : fill (p.stamp x f) = p.stamp x f := (p.stamp_spec hf).2

lemma stamp_sum {ι : Type*} [Fintype ι] {b : ι → X} (hb : Function.Injective b)
    (h : ∀ x, (∀ i, x ≠ b i) → Depth x (p.d x) f) :
    ∑ i, p.stamp (b i) f = fill f := by
  change (∑ i, p.a.project (Pi.single (b i) f)) = _
  rw [← map_sum]
  refine p.a.eq_fill fun x => ?_
  rw [Finset.sum_apply]
  by_cases hx : ∃ i, x = b i
  · obtain ⟨i,rfl⟩ := hx
    simp [Pi.single_apply,hb.eq_iff,depth_zero]
  · push Not at hx
    simpa [hx] using h x hx

end Gauge

def offset (z : ℂ) : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun f w := f (z+w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma offset_zero (m : ℂ → ℂ) : offset 0 m = m := funext fun w => congrArg m (zero_add w)

lemma offset_angle : Depth z k m ↔ Starts k (offset z m) := by
  simpa using! (ét_add_left z 0).starts (f:=m) (n:=k)

lemma offset_congr {u : ℂ → ℂ} (h : m =ᶠ[𝓝[≠] z] u) :
    offset z m =ᶠ[𝓝[≠] 0] offset z u :=
  h.comp_tendsto (by simpa using (ét_add_left z 0).tendstoNE)

lemma offset_mul {u : ℂ → ℂ} : offset z (m*u) = offset z m * offset z u := rfl

def tone (z : ℂ) (k : ℤ) : ℂ → ℂ := fun w => (w-z)^k

@[simp] lemma tone_zero (k : ℤ) : tone 0 k = fun w => w^k := by ext; simp [tone]

@[simp] lemma tone_offset (z : ℂ) (k : ℤ) : offset z (tone z k) = fun w => w^k := by
  ext w; change (z+w-z)^k = _; simp

lemma tone_depth (z : ℂ) (k : ℤ) : Depth z k (tone z k) := by
  rw [offset_angle,tone_offset]; exact starts_zpow k

lemma tone_hol (hw : w ≠ z) (k : ℤ) : AnalyticAt ℂ (tone z k) w :=
  (analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hw)

lemma coeff_power (n k : ℤ) : coeff n (fun w => w^k) = if k=n then 1 else 0 := by
  simpa using coeff_term n k 1

lemma minus_neg (n : ℕ) : minus n < 0 := by unfold minus; omega

lemma minus_inj : Function.Injective minus := by intro _ _ h; unfold minus at h; omega

def negExp : Fin N → ℤ := fun i => minus i

lemma negExp_inj : Function.Injective (negExp (N:=N)) := minus_inj.comp Fin.val_injective

lemma negExp_span (h : -(N:ℤ) ≤ k) (h' : k<0) : ∃ i : Fin N, negExp i = k := by
  refine ⟨⟨(-k-1).toNat,by omega⟩,?_⟩
  unfold negExp minus; simp; omega

namespace Vessel
variable (q : Vessel p R)

/-- Centered readout in the vessel coordinate around z. -/
def look (z : ℂ) := offset z ∘ₗ q.read

def tap (z : ℂ) (k : ℤ) := coeff k ∘ₗ q.look z

lemma tap_coeff (z : ℂ) (k : ℤ) (f : X → ℂ) : q.tap z k f = coeff k (q.look z f) := rfl

@[simp] lemma look_zero (f : X → ℂ) : q.look 0 f = q.read f := offset_zero (q.read f)

lemma tap_congr (hz : ‖z‖ ≤ R) (h : f =ᶠ[𝓝[≠] q.c z] g) (k : ℤ) :
    q.tap z k f = q.tap z k g :=
  coeff_congr _ (offset_congr ((h.div .rfl).comp_tendsto (q.ét hz).tendstoNE))

lemma tap_fill (hz : ‖z‖ ≤ R) (hf : Mer (q.c z) f) (k : ℤ) :
    q.tap z k (fill f) = q.tap z k f := q.tap_congr hz hf.fill_eq k

lemma look_depth (hz : ‖z‖ ≤ R) :
    Starts k (q.look z f) ↔ Depth (q.c z) (k+p.d (q.c z)) f :=
  offset_angle.symm.trans (q.depth_read hz)

lemma look_regular (hz : ‖z‖ ≤ R) :
    Starts 0 (q.look z f) ↔ Depth (q.c z) (p.d (q.c z)) f :=
  offset_angle.symm.trans (q.regular hz)

lemma look_mul (f g : X → ℂ) (z : ℂ) :
    q.look z (f*g) = offset z (f ∘ q.c) * q.look z g :=
  funext fun _ => mul_div_assoc ..

/-- Fit check when the model singularity site is unique. -/
lemma fits_one (hz : ‖z‖ ≤ R) (hh : Depth z 0 (q.read f - m))
    (hf : ∀ x, x ≠ q.c z → Depth x (p.d x) f)
    (hm : ∀ w, ‖w‖ ≤ R → w ≠ z → Depth w 0 m) :
    q.Fits f m := by
  refine ⟨fun w hw => ?_,fun x hx => hf x (ne_of_mem_of_not_mem (q.mem hz) hx).symm⟩
  by_cases h : w=z
  · rwa [h]
  exact ((q.regular hw).mpr (hf _ (mt (q.inj hw hz) h))).sub (hm w hw h)

def mode (z : ℂ) (k : ℤ) := p.stamp (q.c z) (q.model (tone z k))

lemma mode_away (hz : ‖z‖ ≤ R) (hx : x ≠ q.c z) (k : ℤ) :
    Depth x (p.d x) (q.mode z k) :=
  p.stamp_away (q.model_mer hz (tone_depth z k).mer) hx

lemma mode_filled (hz : ‖z‖ ≤ R) (k : ℤ) : fill (q.mode z k) = q.mode z k :=
  p.stamp_filled (q.model_mer hz (tone_depth z k).mer)

lemma mode_fits (hz : ‖z‖ ≤ R) (k : ℤ) : q.Fits (q.mode z k) (tone z k) :=
  q.fits_one hz ((q.fits_local hz).mp (p.stamp_here (q.model_mer hz (tone_depth z k).mer)))
    (fun _ hx => q.mode_away hz hx k)
    (fun _ _ hw => (holAt_complex.mpr (tone_hol hw k)).depth)

lemma mode_look (hz : ‖z‖ ≤ R) (k : ℤ) :
    Starts 0 (q.look z (q.mode z k) - fun w => w^k) := by
  have h := (q.mode_fits hz k).inner z hz
  rw [offset_angle,map_sub,tone_offset] at h
  exact h

lemma stamp_poly {ι : Type*} [Fintype ι] (hz : ‖z‖ ≤ R) {e : ι → ℤ} {v : ι → ℂ}
    (hf : Starts 0 (q.look z f - poly e v)) :
    p.stamp (q.c z) f = ∑ i, v i • q.mode z (e i) := by
  unfold mode
  simp only [← map_smul, ← map_sum]
  apply p.stamp_congr
  rw [← q.look_regular hz,map_sub,map_sum]
  refine hf.congr (.sub .rfl (EventuallyEq.symm ?_))
  simp only [map_smul,poly_sum]
  have h i : q.look z (q.model (tone z (e i))) =ᶠ[𝓝[≠] 0] fun w => w ^ e i := by
    rw [← tone_offset z]
    exact offset_congr (q.read_model _ hz)
  unfold EventuallyEq at h
  filter_upwards [eventually_all.mpr h] with w hw
  simp [hw,mul_comm]

lemma stamp_neg (hz : ‖z‖ ≤ R) (hf : Starts (-(N:ℤ)) (q.look z f)) :
    p.stamp (q.c z) f = ∑ i : Fin N, q.tap z (minus i) f • q.mode z (minus i) :=
  q.stamp_poly hz (hf.tail negExp_inj fun _ => negExp_span)

lemma mode_starts (hz : ‖z‖ ≤ R) (hk : k ≤ 0) : Starts k (q.look z (q.mode z k)) := by
  simpa using ((q.mode_look hz k).weaken hk).add (starts_zpow k)

lemma mode_tap (hz : ‖z‖ ≤ R) (a b : ℕ) :
    q.tap z (minus a) (q.mode z (minus b)) = if a=b then 1 else 0 := by
  rw [tap_coeff,(q.mode_look hz (minus b)).coeff_ext (minus_neg a),
    coeff_power]
  simp only [minus_inj.eq_iff,eq_comm]

/-- Deriving a raw-frame value on an ordinary collar from the filled readout. -/
lemma raw_eval (hz : ‖z‖ ≤ R) (hd : p.d (q.c z) = 0) (hf : Depth z 0 (q.read f)) :
    fill (q.read f) z = (fill q.r (q.c z))⁻¹ * fill f (q.c z) := by
  have h := q.eval hz ((q.regular hz).mp hf)
  have hr := q.frame hz
  have hfd := (q.regular hz).mp hf
  rw [hd] at hr hfd
  rw [p.raw hd hfd,p.raw hd hr.depth,mul_assoc] at h
  rw [mul_left_cancel₀ (p.ne (one_frame hd)) h, inv_mul_cancel_left₀ (fill_ne hr)]

end Vessel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
