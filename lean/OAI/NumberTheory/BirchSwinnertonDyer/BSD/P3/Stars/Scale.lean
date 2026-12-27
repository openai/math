module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry

/-!
# Scaling the axes of a star

Change units independently on each axis: time subtracts `μ i` and
depth is multiplied by `exp (μ i)`, so depth in common units
(`exp time * depth`) is unchanged. Translate and scale the windows
accordingly. Thus mixed-scale lists have exactly the same star geometry
in nominal coordinates, and restriction to a constant-scale sublist
has the usual homogeneous scaling rule.

We scale even off-face windows, to commute literally with growing the
face; scales that agree on the face give mutually comparable stars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
open Real

variable {ι G : Type}

/-- Change units on the leaf (log scale `p`) and root (log scale `q`). -/
def Window.scale (w : Window) (p q : ℝ) : Window where
  toFun x := exp p * w (x + (p - q))
  nonneg' _ := mul_nonneg (exp_pos _).le (w.nonneg _)
  smooth' := contDiff_const.mul (w.smooth.comp (contDiff_id.add contDiff_const))
  compact' := (w.compact.comp_homeomorph (Homeomorph.addRight (p-q))).mul_left

@[simp] theorem Window.scale_apply (w : Window) (p q x) :
    w.scale p q x = exp p * w (x + (p-q)) := rfl

def scaleWind (w : G → Window) (p q : ℝ) : G → Window :=
  fun g ↦ (w g).scale p q

@[simp] theorem scaleWind_apply (w : G → Window) (p q g) :
    scaleWind w p q g = (w g).scale p q := rfl

@[simp] theorem scaleWind_zero (w : G → Window) :
    scaleWind w 0 0 = w := by
  funext g; apply Window.ext; funext; simp

theorem scaleWind_add (w : G → Window) (p q r s : ℝ) :
    scaleWind w (p+r) (q+s) = scaleWind (scaleWind w p q) r s := by
  funext g; apply Window.ext; funext x
  simp only [scaleWind_apply, Window.scale_apply, exp_add,
    show x + (p+r - (q+s)) = x + (r-s) + (p-q) by ring]
  ring

theorem scaleWind_mono {v w : G → Window} (h : v ≤ w) (p q) :
    scaleWind v p q ≤ scaleWind w p q :=
  fun g _ ↦ mul_le_mul_of_nonneg_left (h g _) (exp_pos _).le

theorem ShortWind.scale {w : G → Window} {l} (h : ShortWind l w) (p q) :
    ShortWind l (scaleWind w p q) := by
  obtain ⟨a,b,len,h⟩ := h
  refine ⟨a-(p-q), b-(p-q), by linarith, ?_⟩
  intro g t pos
  rw [scaleWind_apply, Window.scale_apply] at pos
  obtain ⟨A,B⟩ := h g _ (pos_of_mul_pos_right pos (exp_pos _).le)
  exact ⟨by linarith, by linarith⟩

theorem Super.scale {w : G → Window} {l bw} (h : Super l bw w) (p q) :
    Super l (exp p * bw) (scaleWind w p q) := by
  obtain ⟨short,r,large,c⟩ := h
  let s : Bar := ⟨r.lo-(p-q), r.hi-(p-q), exp p * r.height,
    by linarith [r.lt], mul_pos (exp_pos _) r.pos⟩
  have e : s.hi - s.lo = r.hi-r.lo := by dsimp [s]; ring
  refine ⟨short.scale .., s, ⟨e.trans_lt large.1, ?_⟩, ?_⟩
  · unfold Bar.area; rw [e]
    calc
      _ < exp p * r.area := mul_lt_mul_of_pos_left large.2 (exp_pos _)
      _ = _ := by dsimp [s, Bar.area]; ring
  · rintro g t ⟨a,b⟩
    dsimp [s] at a b
    exact mul_le_mul_of_nonneg_left
      (c g (t+(p-q)) ⟨by linarith, by linarith⟩) (exp_pos _).le

theorem Separated.scale {u v : G → Window} (h : Separated u v) (p q) :
    Separated (scaleWind u p q) (scaleWind v p q) := by
  obtain ⟨d,pos,h⟩ := h
  refine ⟨d,pos, fun g t s i j ↦ ?_⟩
  rw [scaleWind_apply, scaleWind_apply, Window.scale_apply, Window.scale_apply,
    mul_lt_mul_iff_right₀ (exp_pos _)] at i j
  simpa using h _ _ _ i j

namespace Box

variable (x : Box ι G) (μ ν : ι → ℝ)

def scale : Box ι G where
  t i := x.t i - μ i
  a i := exp (μ i) * x.a i
  g := x.g

@[simp] theorem scale_t (i) : (x.scale μ).t i = x.t i - μ i := rfl
@[simp] theorem scale_a (i) : (x.scale μ).a i = exp (μ i) * x.a i := rfl
@[simp] theorem scale_g : (x.scale μ).g = x.g := rfl

@[simp] theorem scale_zero : x.scale 0 = x := by ext <;> simp

theorem scale_add : x.scale (μ+ν) = (x.scale μ).scale ν := by
  ext
  · simp; ring
  · simp [exp_add]; ring
  · rfl

end Box

/-- Scale all windows with respect to root `r`. -/
def scaleAll (w : ι → G → Window) (r : ι) (μ : ι → ℝ) (i) :=
  scaleWind (w i) (μ i) (μ r)

theorem scaleAll_mono {v w : ι → G → Window} (h : v ≤ w) (r μ) :
    scaleAll v r μ ≤ scaleAll w r μ := fun i ↦ scaleWind_mono (h i) _ _

namespace Aster

variable (s : Aster ι G) (μ ν : ι → ℝ)

/-- Change units, axis by axis. -/
def scale : Aster ι G :=
  { s with wind := scaleAll s.wind s.root μ }

@[simp] theorem scale_face : (s.scale μ).face = s.face := rfl
@[simp] theorem scale_root : (s.scale μ).root = s.root := rfl
@[simp] theorem scale_Leaf (i) : (s.scale μ).Leaf i ↔ s.Leaf i := Iff.rfl

@[simp] theorem scale_wind (i) :
    (s.scale μ).wind i = scaleWind (s.wind i) (μ i) (μ s.root) := rfl

theorem scale_wind_congr {μ ν : ι → ℝ} (e : ∀ i ∈ s.face, μ i = ν i) {i}
    (hi : i ∈ s.face) : (s.scale μ).wind i = (s.scale ν).wind i := by
  rw [scale_wind, scale_wind, e i hi, e s.root s.root_mem]

@[simp] theorem scale_zero : s.scale 0 = s := by
  refine Aster.ext rfl rfl ?_; funext i; simp

theorem scale_add : s.scale (μ+ν) = (s.scale μ).scale ν :=
  Aster.ext rfl rfl (funext fun _ ↦ scaleWind_add ..)

@[simp] theorem single_scale (i : ι) :
    (single i).scale μ = (single i : Aster ι G) := by
  refine Aster.ext rfl rfl ?_
  funext j g; apply Window.ext; funext
  simp [single]

theorem grow_scale (I) : (s.grow I).scale μ = (s.scale μ).grow I := rfl

theorem setWind_scale (i w) :
    (s.setWind i w).scale μ = (s.scale μ).setWind i (scaleWind w (μ i) (μ s.root)) := by
  refine Aster.ext rfl rfl ?_
  funext j
  by_cases e : j = i
  · subst j; simp
  simp [setWind_wind_of_ne _ e]

theorem shrink_scale (v I) :
    (s.shrink v I).scale μ = (s.scale μ).shrink (scaleAll v s.root μ) I := by
  classical
  refine Aster.ext rfl rfl ?_
  funext j
  by_cases h : j ∈ I <;> simp [shrink_wind, scaleAll, h]

variable [Group G]

@[simp] theorem scale_mem_mask (x : Box ι G) :
    x.scale μ ∈ (s.scale μ).mask ↔ x ∈ s.mask := by
  simp only [mask, _root_.Set.mem_ofPred_eq, scale_face, Box.scale_a, Box.scale_t,
    Box.scale_g, scale_Leaf, scale_root, scale_wind, scaleWind_apply, Window.scale_apply]
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_) ?_
  · exact mul_pos_iff_of_pos_left (exp_pos _)
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  rw [show x.t i - μ i - (x.t s.root - μ s.root) + (μ i - μ s.root) =
        x.t i - x.t s.root by ring,
      ← mul_assoc, ← exp_add,
      show x.t s.root - μ s.root - (x.t i - μ i) + μ s.root =
        μ i + (x.t s.root - x.t i) by ring,
      exp_add, mul_assoc, ← mul_add,
      mul_lt_mul_iff_right₀ (exp_pos _)]

theorem mem_scale_mask (x : Box ι G) :
    x ∈ (s.scale μ).mask ↔ x.scale (-μ) ∈ s.mask := by
  simpa [← Box.scale_add] using scale_mem_mask s μ (x.scale (-μ))

theorem scale_mask_empty_iff :
    (s.scale μ).mask = ∅ ↔ s.mask = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx ↦ h _ ((s.scale_mem_mask μ x).mpr hx),
    fun h x hx ↦ h _ ((s.mem_scale_mask μ x).mp hx)⟩

theorem scale_congr {μ ν : ι → ℝ} (e : ∀ i ∈ s.face, μ i = ν i) :
    s.scale μ ≤ s.scale ν :=
  le_root le_rfl rfl (fun _ hi ↦ (s.scale_wind_congr e hi.1).ge)

@[simp] theorem scale_le_scale {s t : Aster ι G} :
    s.scale μ ≤ t.scale μ ↔ s ≤ t :=
  ⟨fun h ↦ ⟨h.1, fun x hx ↦ (s.scale_mem_mask μ x).mp (h.2 ((t.scale_mem_mask μ x).mpr hx))⟩,
   fun h ↦ ⟨h.1, fun x hx ↦ (s.mem_scale_mask μ x).mpr (h.2 ((t.mem_scale_mask μ x).mp hx))⟩⟩

theorem scale_mono : Monotone (fun s : Aster ι G ↦ s.scale μ) :=
  fun _ _ h ↦ (scale_le_scale μ).mpr h

theorem delay_scale (t : Aster ι G) (d) :
    Delay d (s.scale μ) (t.scale μ) ↔ Delay (d + μ s.root - μ t.root) s t := by
  constructor
  · intro h x hx
    have q := h _ ((t.scale_mem_mask μ x).mpr hx)
    simp only [scale_root, Box.scale_t] at q; linarith
  · intro h x hx
    have q := h _ ((t.mem_scale_mask μ x).mp hx)
    simp only [Box.scale_t, Pi.neg_apply] at q
    rw [scale_root,scale_root]; linarith

end Aster

theorem Base.Valid.scale {s : Aster ι G} {b : Base ι G} (h : b.Valid s)
    (μ) : b.Valid (s.scale μ) :=
  ⟨h.1, fun i ↦ b.palette.map (h.2 i) (Window.scale · (μ i) (μ s.root))⟩

theorem Base.Short.scale {s : Aster ι G} {b : Base ι G} {l} (h : b.Short l s)
    (μ) : b.Short l (s.scale μ) :=
  ⟨h.1.scale _, fun i hi ↦ (h.2 i hi).scale ..⟩

namespace BinaryCut

variable (c : BinaryCut ι G) (μ : ι → ℝ)

def scale : BinaryCut ι G where
  parent := c.parent.scale μ
  i := c.i
  leaf := c.leaf
  u := scaleWind c.u (μ c.i) (μ c.parent.root)
  v := scaleWind c.v (μ c.i) (μ c.parent.root)
  both := scaleWind c.both (μ c.i) (μ c.parent.root)
  hi g t := by
    simp only [Aster.scale_wind,scaleWind_apply,Window.scale_apply,c.hi]
    rw [mul_max_of_nonneg _ _ (exp_pos _).le]
  lo g t := by
    simp only [scaleWind_apply,Window.scale_apply,c.lo]
    rw [mul_min_of_nonneg _ _ (exp_pos _).le]
  sep := c.sep.scale ..

@[simp] theorem scale_parent : (c.scale μ).parent = c.parent.scale μ := rfl
@[simp] theorem scale_left : (c.scale μ).left = c.left.scale μ :=
  (Aster.setWind_scale ..).symm
@[simp] theorem scale_right : (c.scale μ).right = c.right.scale μ :=
  (Aster.setWind_scale ..).symm
@[simp] theorem scale_meet : (c.scale μ).meet = c.meet.scale μ :=
  (Aster.setWind_scale ..).symm

end BinaryCut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
