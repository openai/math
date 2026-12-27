module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.LensPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Detector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Shell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Germ


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField MeasureTheory Filter

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {ι L D E : Type}

@[instance_reducible]
def jog (c : ι → Base) (x : Base) : ι → Base := fun i => x + c i

@[simp] lemma jog_apply (c : ι → Base) (x i) : jog c x i = x + c i := rfl

@[simp] lemma jog_zero (c : ι → Base) : jog c 0 = c := by ext; simp
lemma zero_jog (x) : jog (0 : ι → Base) x = (fun _ => x) := by ext; simp

@[simp] lemma jog_jog (c : ι → Base) (x y) : jog (jog c x) y = jog c (y+x) := by
  ext; simp [add_assoc]

/-- A pair of profiles: full depth, branch depth. -/
@[ext]
structure Stain where
  h : Plane → ℝ
  j : Plane → ℝ

namespace Stain

variable (x y z : Stain)

instance : Zero Stain := ⟨⟨0,0⟩⟩

def both (f : Plane → ℝ) : Stain := ⟨f,f⟩
def linear (u : Base) : Stain := both (pitch u)
def branch (f : Plane → ℝ) : Stain := ⟨0,f⟩
def join : Stain := ⟨fun q => max (x.h q) (y.h q), fun q => max (x.j q) (y.j q)⟩
def meet : Stain := ⟨fun q => min (x.h q) (y.h q), fun q => min (x.j q) (y.j q)⟩
def shift (u : Base) : Stain := ⟨x.h + pitch u, x.j + pitch u⟩

@[simp] lemma zero_h : (0 : Stain).h = 0 := rfl
@[simp] lemma both_h (f) : (both f).h = f := rfl
@[simp] lemma linear_h (u) : (linear u).h = pitch u := rfl
@[simp] lemma branch_h (f) : (branch f).h = 0 := rfl
@[simp] lemma join_h (q) : (x.join y).h q = max (x.h q) (y.h q) := rfl
@[simp] lemma meet_h (q) : (x.meet y).h q = min (x.h q) (y.h q) := rfl
@[simp] lemma shift_h (u q) : (x.shift u).h q = x.h q + pitch u q := rfl

@[simp] lemma zero_j : (0 : Stain).j = 0 := rfl
@[simp] lemma both_j (f) : (both f).j = f := rfl
@[simp] lemma linear_j (u) : (linear u).j = pitch u := rfl
@[simp] lemma branch_j (f) : (branch f).j = f := rfl
@[simp] lemma join_j (q) : (x.join y).j q = max (x.j q) (y.j q) := rfl
@[simp] lemma meet_j (q) : (x.meet y).j q = min (x.j q) (y.j q) := rfl
@[simp] lemma shift_j (u q) : (x.shift u).j q = x.j q + pitch u q := rfl

@[simp] lemma linear_zero : linear 0 = 0 := by ext <;> simp
lemma join_comm : x.join y = y.join x := by ext <;> simp [max_comm]
lemma join_assoc : (x.join y).join z = x.join (y.join z) := by ext <;> simp [max_assoc]

@[simp] lemma shift_zero : x.shift 0 = x := by ext <;> simp
@[simp] lemma shift_shift (u v) : (x.shift u).shift v = x.shift (u+v) := by
  ext <;> simp [add_assoc]
@[simp] lemma shift_linear (u v) : (linear u).shift v = linear (u+v) := by ext <;> simp
lemma shift_join (u) : (x.join y).shift u = (x.shift u).join (y.shift u) := by
  ext <;> simp [max_add_add_right]

structure Fit (s : Shell p) : Prop where
  ih : Integrable x.h s.μ
  ij : Integrable x.j s.μ
  le : x.h ≤ᵐ[s.μ] x.j

variable {s : Shell p} {x y}

lemma Fit.both {f} (hf : Integrable f s.μ) : (both f).Fit s :=
  ⟨hf,hf,.of_forall fun _ => le_rfl⟩

lemma Fit.branch {f} (hf : Integrable f s.μ) (hf' : 0 ≤ᵐ[s.μ] f) :
    (branch f).Fit s :=
  ⟨integrable_zero ..,hf,hf'⟩

lemma Fit.linear {u} : (linear u).Fit s := .both (s.integrable_pitch u)

lemma Fit.zero : (0 : Stain).Fit s := .both (integrable_zero ..)

lemma Fit.join (hx : x.Fit s) (hy : y.Fit s) : (x.join y).Fit s :=
  ⟨hx.ih.sup hy.ih, hx.ij.sup hy.ij, hx.le.mp (hy.le.mono fun _ h g => max_le_max g h)⟩

lemma Fit.meet (hx : x.Fit s) (hy : y.Fit s) : (x.meet y).Fit s :=
  ⟨hx.ih.inf hy.ih, hx.ij.inf hy.ij, hx.le.mp (hy.le.mono fun _ h g => min_le_min g h)⟩

lemma Fit.shift (hx : x.Fit s) (u) : (x.shift u).Fit s :=
  ⟨hx.ih.add (s.integrable_pitch u), hx.ij.add (s.integrable_pitch u),
    hx.le.mono fun _ h => add_le_add h le_rfl⟩

end Stain

structure BoxShape (p : Nat.Primes) (K : Type) [Field K] where
  shell : Shell p
  page : Page
  σ : K →+* CPlus p
  m : ℕ

namespace BoxShape

variable (a : BoxShape p K)

structure Width (M : ℕ) : Prop where
  pos : 0 < M
  dvd : p.val ^ a.m ∣ M

def γ (M : ℕ) : ℝ := Module.finrank ℚ K * Real.log M / Real.log p - a.m

def area (M : ℕ) (x : Stain) : ℝ :=
  ∫ q, (a.γ M * x.h q + a.m * x.j q) ∂a.shell.μ

/-- Cost of going from x to y (asymmetric distance). -/
def diff (M : ℕ) (x y : Stain) : ℝ :=
  ∫ q, (a.γ M * max (y.h q - x.h q) 0 + a.m * max (y.j q - x.j q) 0) ∂a.shell.μ

end BoxShape

/-- Full germ depth (in all integral basis coordinates and all digits). -/
def BandAlg.GFull (A : BandAlg (CPlus p)) (P : Page) (q : Plane)
    (h : ℝ) (w : Twist (Font p A) K) : Prop :=
  ∀ ⦃ι : Type⦄ (b : Module.Basis ι ℤ (𝓞 K)) (i : ι) (k : ℕ),
    A.GDepth P q k h (Twist.coeff b i w)

namespace BoxShape

variable (a : BoxShape p K)

structure Clear {A : BandAlg (CPlus p)} (q : Plane) (h j : ℝ)
    (w : Twist (Font p A) K) : Prop where
  full : A.GFull a.page q h w
  tint : A.GTint a.page q 0 a.σ a.m j w

/-- Reads a stain relative to an anchor, at displacement u from the anchor. -/
def Reads {A : BandAlg (CPlus p)} (w : Twist (Font p A) K)
    (u : Base) (x : Stain) : Prop :=
  ∀ᵐ q ∂a.shell.μ, a.Clear q (x.h q - pitch u q) (x.j q - pitch u q) w

/-- Branch depth condition. -/
def gaze (z : D → 𝓞 K) (f : Plane → ℝ) : Gaze (CPlus p) D :=
  fun A l => ∀ᵐ q ∂a.shell.μ, A.GTint a.page q 0 a.σ a.m (f q) (l.readK z)

end BoxShape

/-- Depth profiles at a formal center c. Can be read at any fixed offset
where the signal is held. -/
structure Zoom.Bounds [Finite L] [Nonempty L] (Z : Zoom ι) (F : Reel ι (CPlus p) L)
    (c : ι → Base) (s : L → 𝓞 K) (a : BoxShape p K) (x : Stain) : Prop where
  live : Z.Live F
  somewhere : ∃ u : Base, Z.Holds F (locs (jog c u)) s
  read {u : Base} (h : Z.Holds F (locs (jog c u)) s) :
    a.Reads ((Z.eval F (jog c u)).readK s) u x

/-- An observation with known spectral effect and incremental price guarantee. -/
structure BoxOp (a : BoxShape p K) (z : D → 𝓞 K) (X : Reel Temp (CPlus p) D)
    (u : Base) (x : Stain) : Prop where
  injective : Function.Injective z
  fit : x.Fit a.shell
  floor : pitch u ≤ᵐ[a.shell.μ] x.h
  held (t : Temp) : (X t).Holds u.place id
  enforce {ι L : Type} [Finite L] [Nonempty L]
    {Z : Zoom ι} {F : Reel ι (CPlus p) L} {c : ι → Base} {s : L → D}
    (live : Z.Live F) (dvd : ∀ᶠ i in Z.ul, Z.play c s X i ∣ F i) :
    Z.Bounds F c (fun l => z (s l)) a x
  safe {ι L : Type} [Finite L] [Nonempty L]
    {l : Lens ι (CPlus p)} {F : Reel ι (CPlus p) L} {c : ι → Base} {s : L → D}
    {v : Base} (h : l.Good F) (held : l.Holds F (locs (jog c v)) s) :
    l.Good (F * l.play c s X) ∧ 0 ≤ l.inc F (l.play c s X)
  fee {ι L : Type} [Finite L] [Nonempty L]
    {l : Lens ι (CPlus p)} {F : Reel ι (CPlus p) L} {c : ι → Base} {s : L → D}
    {y : Stain} (h : l.Good F)
    (old : l.Bounds F c (fun i => z (s i)) a y) (fy : y.Fit a.shell)
    {M : ℕ} (hM : a.Width M) {I : Type} {b : Module.Basis I ℤ (𝓞 K)}
    (cube : ∀ i, InCube b M (z (s i))) :
    l.inc F (l.play c s X) ≤ a.diff M y x

/-! ### Profile arithmetic -/

namespace BoxShape

variable (a : BoxShape p K) (M : ℕ) (x y z : Stain)

lemma gamma_add : a.γ M + a.m = Module.finrank ℚ K * Real.log M / Real.log p :=
  sub_add_cancel ..

variable {x y}

lemma integrable_area (hx : x.Fit a.shell) :
    Integrable (fun q => a.γ M * x.h q + a.m * x.j q) a.shell.μ :=
  (hx.ih.const_mul _).add (hx.ij.const_mul _)

lemma integrable_diff (hx : x.Fit a.shell) (hy : y.Fit a.shell) :
    Integrable (fun q => a.γ M * max (y.h q - x.h q) 0 +
      a.m * max (y.j q - x.j q) 0) a.shell.μ :=
  (((hy.ih.sub hx.ih).sup (integrable_zero ..)).const_mul _).add
    (((hy.ij.sub hx.ij).sup (integrable_zero ..)).const_mul _)

lemma area_linear (u : Base) : a.area M (.linear u) = 0 := by
  simp [area, ← add_mul, integral_const_mul, Shell.integral_pitch]

lemma area_pair (u v : Base) :
    a.area M ((Stain.linear u).join (.linear v)) =
      dist u v * (Module.finrank ℚ K * Real.log M) := by
  have hp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast p.property.one_lt)).ne'
  simp only [area, Stain.join_h, Stain.join_j, Stain.linear_h, Stain.linear_j,
    ← add_mul, gamma_add, integral_const_mul, Shell.integral_max_pitch]
  field_simp

lemma diff_eq (hx : x.Fit a.shell) (hy : y.Fit a.shell) :
    a.diff M x y = a.area M (x.join y) - a.area M x := by
  rw [diff, area, area, ← integral_sub (a.integrable_area M (hx.join hy))
    (a.integrable_area M hx)]
  congr 1; ext q
  have alg (r s : ℝ) : max (s-r) 0 = max r s - r := by
    rw [← max_sub_sub_right, sub_self, max_comm]
  simp only [Stain.join_h, Stain.join_j, alg]
  ring

lemma diff_eq_of_le (hx : x.Fit a.shell) (hy : y.Fit a.shell)
    (h : x.h ≤ᵐ[a.shell.μ] y.h) (j : x.j ≤ᵐ[a.shell.μ] y.j) :
    a.diff M x y = a.area M y - a.area M x := by
  rw [diff_eq a M hx hy]
  congr 1; apply integral_congr_ae
  filter_upwards [h,j] with q h j
  simp [max_eq_right h, max_eq_right j]

lemma diff_shift (x y : Stain) (u : Base) :
    a.diff M (x.shift u) (y.shift u) = a.diff M x y := by
  simp [diff]

variable {a M}

lemma Width.gamma_nonneg (hw : a.Width M) : 0 ≤ a.γ M := by
  have hp : (0:ℝ) < p := by exact_mod_cast p.property.pos
  have hlog := Real.log_pos (show (1:ℝ) < p by exact_mod_cast p.property.one_lt)
  have hpM : (p:ℝ)^a.m ≤ M := by exact_mod_cast Nat.le_of_dvd hw.pos hw.dvd
  have hd : (1:ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [γ, sub_nonneg, le_div_iff₀ hlog]
  refine le_trans ?_ (le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hw.pos)) hd)
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos hp _) hpM

lemma Width.diff_nonneg (hw : a.Width M) (x y : Stain) :
    0 ≤ a.diff M x y :=
  integral_nonneg (fun _ => by have := hw.gamma_nonneg; positivity)

end BoxShape

open scoped Topology

lemma dist_jog (c : ι → Base) (u v : Base) (i) :
    dist (locs (jog c u) i) (locs (jog c v) i) = dist u v := by
  have e : Isometry Base.place := Space.isometry_ofBase
  simp [e.dist_eq]

variable {c : ι → Base} {v : Base} [Finite L] {s : L → D} in
lemma Lens.Good.record_safe {R : Type} [NormedField R] {l : Lens ι R} {F : Reel ι R L}
    (h : l.Good F) (hs : l.Holds F (locs (jog c v)) s) (u) :
    l.Good (F * Reel.record (locs (jog c u)) s) ∧
      0 ≤ l.inc F (Reel.record (locs (jog c u)) s) :=
  have r := h.record_range hs (.of_forall fun i => (dist_jog c v u i).le)
  ⟨r.1,r.2⟩

lemma Shell.exists_opposites (s : Shell p) :
    ∃ d : ℕ → Base, ∀ q ∈ s.region,
      Tendsto (fun n => max (pitch (d n) q) (pitch (-d n) q)) atTop atTop := by
  refine ⟨fun n => (n:ℝ) • s.axis.val, fun q hq => ?_⟩
  simpa [← abs_eq_max_neg, abs_mul] using
    (tendsto_natCast_atTop_atTop.atTop_mul_const
      (s.pos.trans hq.1 : 0 < |horizontal s.axis q|))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
