module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.Subrank

/-!
# Cellar

Common lattice to work in for **all** the specializations at one place,
with the specialized slot tape and evaluated length functions. Obtained using
`Place.Lat` (later).

We work in lattice coordinates rather than categories. See also `Cellar.Triangle`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

structure Cellar (F : GField) where
  r : ℝ
  hr : 0 ≤ r
  w : ℝ
  hw : 0 ≤ w
  L : Type
  [lat : Lattice L]
  [rank : Ranked L]
  S : ℝ → Profile F.G → L
  mono (H) : Monotone (S H)
  cap : ℝ → L
  cap_mono : Monotone cap
  lower {H} (h : 0 ≤ H) (f) : cap 0 ≤ S H f
  upper (H f) : S H f ≤ cap H
  lift : ℝ → L ≃o L
  inf_cap {p H} (hp : 0 ≤ p) (h : p ≤ H) (f) : S H f ⊓ cap p = S p f
  sup_cap {p H} (hp : 0 ≤ p) (h : p ≤ H) (f) : S H f ⊔ cap p = lift p (S (H-p) f)

  E : Type
  val : E → Subrank L
  val_S (e) {H} (h : 0 ≤ H) (f) : val e (S H f) = H * (r * min w f.mass)
  lift_val (e p x) : val e (lift p x) = val e x + r * w * p
  sector : E
  val_sector (x) : val sector x = rk x
  squeeze {x : L} {t : ℝ} (lo : ∀ e, t ≤ val e x) (hi : val sector x ≤ t) :
    ∀ e, val e x = t

namespace Cellar

attribute [instance] lat rank

variable {F : GField} (C : Cellar F) (e : C.E)
  {f g a b : Profile F.G} {p H : ℝ}

lemma S_mono (hp : 0 ≤ p) (h : p ≤ H) (f) : C.S p f ≤ C.S H f := by
  rw [← C.inf_cap hp h]
  exact inf_le_left

lemma S_zero (f) : C.S 0 f = C.cap 0 :=
  le_antisymm (C.upper ..) (C.lower le_rfl _)

lemma S_add (H f a) : C.S H f ≤ C.S H (f+a) :=
  C.mono H (le_add_of_nonneg_right bot_le)

lemma S_add₂ (H f a b) : C.S H (f+b) ≤ C.S H (f+a+b) :=
  C.mono H (add_le_add (le_add_of_nonneg_right bot_le) le_rfl)

lemma val_of_mass (hp : 0 ≤ p) (hf : f.mass ≤ C.w) :
    C.val e (C.S p f) = p * (C.r * f.mass) := by
  rw [C.val_S _ hp, min_eq_right hf]

lemma eq {x y : C.L} (h : x ≤ y) (hv : C.val C.sector y ≤ C.val C.sector x) :
    x = y :=
  eq_of_le_of_rk_ge h (by rwa [C.val_sector,C.val_sector] at hv)

def m (H : ℝ) (f g : Profile F.G) : ℝ :=
  C.val C.sector (C.S H f ⊓ C.S H g) - C.r*C.w*min 0 H

lemma le_of_m (hp : 0 ≤ p) (h : p*(C.r*f.mass) ≤ C.m p f g) : C.S p f ≤ C.S p g := by
  rw [m, min_eq_left hp, mul_zero, sub_zero] at h
  apply inf_eq_left.mp
  apply C.eq inf_le_left
  rw [C.val_S _ hp]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (min_le_right _ _) C.hr) hp).trans h

/-- Evaluated excess in the diamond (base f). -/
def excess (e : C.E) (H : ℝ) (f a b : Profile F.G) : ℝ :=
  C.val e (C.S H (f+a) ⊓ C.S H (f+b)) - C.val e (C.S H f)

lemma excess_comm (H f a b) : C.excess e H f a b = C.excess e H f b a := by
  rw [excess, excess, inf_comm]

lemma excess_nonneg (H f a b) : 0 ≤ C.excess e H f a b :=
  sub_nonneg.mpr ((C.val e).mono (le_inf (C.S_add ..) (C.S_add ..)))

@[simp] lemma excess_zero_left (H f b) : C.excess e H f 0 b = 0 := by
  rw [excess, add_zero, inf_eq_left.mpr (C.S_add ..), sub_self]

@[simp] lemma excess_zero_right (H f a) : C.excess e H f a 0 = 0 := by
  rw [excess_comm, excess_zero_left]

private lemma excess_project (hp : 0 ≤ p) (h : p ≤ H) (f a b) :
    C.excess e H f a b - C.excess e p f a b =
      C.val e ((C.S H (f+a) ⊓ C.S H (f+b)) ⊔ C.cap p) -
        C.val e (C.S H f ⊔ C.cap p) := by
  have h₁ := (C.val e).mod (C.S H (f+a) ⊓ C.S H (f+b)) (C.cap p)
  rw [show ∀ x y z : C.L, x ⊓ y ⊓ z = (x ⊓ z) ⊓ (y ⊓ z)
    from fun _ _ _ => by rw [inf_inf_inf_comm, inf_idem],
    C.inf_cap hp h, C.inf_cap hp h] at h₁
  have h₂ := (C.val e).mod (C.S H f) (C.cap p)
  rw [C.inf_cap hp h] at h₂
  unfold excess
  linarith only [h₁,h₂]

lemma excess_mono (hp : 0 ≤ p) (h : p ≤ H) (f a b) :
    C.excess e p f a b ≤ C.excess e H f a b := by
  rw [← sub_nonneg, C.excess_project _ hp h]
  exact sub_nonneg.mpr ((C.val e).mono
    (sup_le_sup (le_inf (C.S_add ..) (C.S_add ..)) le_rfl))

/-- Confinement in depth p modulo base. -/
lemma bottom (hp : 0 ≤ p) (h : p ≤ H)
    (he : C.excess C.sector H f a b ≤ C.excess C.sector p f a b) :
    C.S H (f+a) ⊓ C.S H (f+b) ≤ C.S H f ⊔ C.cap p := by
  rw [← sub_nonpos, C.excess_project _ hp h, sub_nonpos] at he
  rw [C.eq (sup_le_sup (le_inf (C.S_add ..) (C.S_add ..)) le_rfl) he]
  exact le_sup_left

lemma squeeze_excess {t : ℝ} (h : 0 ≤ H)
    (lo : ∀ e, t ≤ C.excess e H f a b) (hi : C.excess C.sector H f a b ≤ t) :
    C.excess e H f a b = t := by
  simp only [excess, C.val_S _ h, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_iff_eq_add]
    at lo hi ⊢
  exact C.squeeze lo hi e

lemma excess_upper (h : 0 ≤ H) (hf : f.mass ≤ C.w) {x : ℝ}
    (hi : C.m H (f+a) (f+b) ≤ H * (C.r*f.mass) + x) :
    C.excess C.sector H f a b ≤ x := by
  rw [excess, sub_le_iff_le_add', C.val_of_mass _ h hf]
  simpa [m,min_eq_left h] using hi

lemma inf_of_zero (he : C.excess C.sector H f a b ≤ 0) :
    C.S H (f+a) ⊓ C.S H (f+b) = C.S H f :=
  (C.eq (le_inf (C.S_add ..) (C.S_add ..)) (sub_nonpos.mp he)).symm

lemma excess_sup (h : 0 ≤ H) (hw : (f+a+b).mass ≤ C.w) :
    C.excess e H f a b =
      C.val e (C.S H (f+a+b)) - C.val e (C.S H (f+a) ⊔ C.S H (f+b)) := by
  have ha := (Profile.mass_le_mass (le_add_of_nonneg_right bot_le)).trans hw
  have hb : (f+b).mass ≤ C.w := (Profile.mass_le_mass
    (add_le_add (le_add_of_nonneg_right bot_le) le_rfl)).trans hw
  have hf := (Profile.mass_le_mass (le_add_of_nonneg_right bot_le)).trans ha
  have h₁ := (C.val e).mod (C.S H (f+a)) (C.S H (f+b))
  rw [C.val_of_mass _ h ha, C.val_of_mass _ h hb] at h₁
  rw [excess, C.val_of_mass _ h hf, C.val_of_mass _ h hw]
  simp only [Profile.mass_add] at h₁ ⊢
  linarith only [h₁]

lemma sup_of_zero (h : 0 ≤ H) (hw : (f+a+b).mass ≤ C.w)
    (he : C.excess C.sector H f a b ≤ 0) :
    C.S H (f+a) ⊔ C.S H (f+b) = C.S H (f+a+b) := by
  rw [C.excess_sup _ h hw] at he
  exact C.eq (sup_le (C.S_add ..) (C.S_add₂ ..)) (sub_nonpos.mp he)

/-- Stabilization also confines the cokernel of generation — from the top. -/
lemma top (hp : 0 ≤ p) (h : p ≤ H) (hw : (f+a+b).mass ≤ C.w)
    (he : C.excess C.sector H f a b ≤ C.excess C.sector (H-p) f a b) :
    C.S H (f+a+b) ⊓ C.cap p ≤ C.S H (f+a) ⊔ C.S H (f+b) := by
  let u := C.S H (f+a) ⊔ C.S H (f+b)
  let z := C.S H (f+a+b)
  have hm := (C.val C.sector).mod z (C.cap p)
  rw [show z ⊔ C.cap p = _ from C.sup_cap hp h _, C.lift_val] at hm
  have hn := (C.val C.sector).mod u (C.cap p)
  have hu : u ⊔ C.cap p = C.lift p (C.S (H-p) (f+a) ⊔ C.S (H-p) (f+b)) := by
    rw [map_sup, ← C.sup_cap hp h, ← C.sup_cap hp h, sup_sup_sup_comm,
      sup_idem]
  rw [hu, C.lift_val] at hn
  have hz : u ⊓ C.cap p = z ⊓ C.cap p := by
    apply C.eq (inf_le_inf (sup_le (C.S_add ..) (C.S_add₂ ..)) le_rfl)
    rw [C.excess_sup _ (hp.trans h) hw, C.excess_sup _ (sub_nonneg.mpr h) hw] at he
    linarith only [he,hm,hn]
  exact hz.ge.trans inf_le_left

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cellar

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cellar

variable {F : GField} (C : Cellar F) (e : C.E)
  {f a b a' b' : Profile F.G} {p H : ℝ}

private lemma excess_split_identity (H f a a' b) :
    C.excess e H f (a+a') b =
      C.excess e H f a b +
      (C.val e ((C.S H (f+a) ⊔ C.S H (f+b)) ⊓ C.S H (f+a+a')) - C.val e (C.S H (f+a))) := by
  let x := C.S H (f+a)
  let y := C.S H (f+b)
  let z := C.S H (f+a+a')
  have h : x ≤ z := C.S_add ..
  have m := (C.val e).mod x (y ⊓ z)
  rw [← sup_inf_assoc_of_le _ h, ← inf_assoc,
    inf_eq_left.mpr (inf_le_left.trans h), inf_comm y z] at m
  rw [excess, excess, ← add_assoc]
  linarith only [m]

/-- Splitting costs an inequality. -/
lemma excess_add_le (H f a a' b) :
    C.excess e H f (a+a') b ≤ C.excess e H f a b + C.excess e H (f+a) a' b := by
  rw [C.excess_split_identity]
  unfold excess
  exact add_le_add le_rfl (sub_le_sub ((C.val e).mono (le_inf inf_le_right
    (inf_le_left.trans (sup_le (C.S_add ..) (C.S_add₂ ..))))) le_rfl)

/-- Splitting exact in stable range. -/
lemma excess_add (hp : 0 ≤ p) (h : p ≤ H) (hw : (f + (a+a') + b).mass ≤ C.w)
    (h₁ : C.excess C.sector H f a b ≤ C.excess C.sector (H-p) f a b)
    (h₂ : C.excess C.sector H (f+a) a' b ≤ C.excess C.sector p (f+a) a' b) :
    C.excess e H f (a+a') b = C.excess e H f a b + C.excess e H (f+a) a' b := by
  apply le_antisymm (C.excess_add_le ..)
  rw [C.excess_split_identity]
  unfold excess
  refine add_le_add le_rfl (sub_le_sub ((C.val e).mono (le_inf ?_ inf_le_left)) le_rfl)
  have hb := C.bottom hp h h₂
  apply (le_inf hb inf_le_right).trans
  rw [sup_inf_assoc_of_le _ (C.S_add ..), inf_comm (C.cap p)]
  exact sup_le le_sup_left (C.top hp h
    ((Profile.mass_le_mass (add_le_add
      (add_le_add le_rfl (le_add_of_nonneg_right bot_le)) le_rfl)).trans hw) h₁)

lemma excess_mono' (H f) (ha : a ≤ a') (hb : b ≤ b') :
    C.excess e H f a b ≤ C.excess e H f a' b' :=
  sub_le_sub ((C.val e).mono (inf_le_inf
    (C.mono H (add_le_add le_rfl ha)) (C.mono H (add_le_add le_rfl hb)))) le_rfl

/-- Parallel splitting for two blocks separated by zero excess. -/
lemma excess_parallel (h : 0 ≤ H) (hw : (f + (a+a') + (b+b')).mass ≤ C.w)
    (h₀ : C.excess C.sector H f (a+b) (a'+b') ≤ 0) :
    C.excess e H f (a+a') (b+b') = C.excess e H f a b + C.excess e H f a' b' := by
  have e₀ : f + (a+a') + (b+b') = f + (a+b) + (a'+b') := by ac_rfl
  rw [C.excess_sup e h hw,e₀]
  rw [e₀] at hw
  have split {u v} (hu : u ≤ a+b) (hv : v ≤ a'+b') :
      C.S H (f + (u+v)) = C.S H (f+u) ⊔ C.S H (f+v) := by
    rw [← add_assoc]
    exact (C.sup_of_zero h
      ((Profile.mass_le_mass (add_le_add (add_le_add le_rfl hu) hv)).trans hw)
      ((C.excess_mono' C.sector H f hu hv).trans h₀)).symm
  rw [← C.sup_of_zero h hw h₀, split (u := a) (v := a')
        (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_right bot_le),
    split (u := b) (v := b')
        (le_add_of_nonneg_left bot_le) (le_add_of_nonneg_left bot_le),
    sup_sup_sup_comm (C.S H (f+a))]

  rw [← add_assoc f a b, ← add_assoc f a' b']
  have ha := (Profile.mass_le_mass (le_add_of_nonneg_right bot_le)).trans hw
  have hb : (f+(a'+b')).mass ≤ C.w := (Profile.mass_le_mass
    (add_le_add (le_add_of_nonneg_right bot_le) le_rfl)).trans hw
  rw [← add_assoc] at ha hb
  rw [C.excess_sup e h ha, C.excess_sup e h hb]
  have e₁ := C.inf_of_zero h₀
  rw [← add_assoc, ← add_assoc] at e₁
  let x := C.S H (f+a) ⊔ C.S H (f+b)
  let y := C.S H (f+a') ⊔ C.S H (f+b')
  have e₂ : x ⊓ y = C.S H f := le_antisymm
    ((inf_le_inf (sup_le (C.S_add ..) (C.S_add₂ ..))
      (sup_le (C.S_add ..) (C.S_add₂ ..))).trans_eq e₁)
    (le_inf ((C.S_add ..).trans le_sup_left) ((C.S_add ..).trans le_sup_left))
  have m := (C.val e).mod (C.S H (f+a+b)) (C.S H (f+a'+b'))
  have n := (C.val e).mod x y
  rw [e₁] at m
  rw [e₂] at n
  linarith only [m,n]

open Filter Topology

variable {ι : Type*} {l : Filter ι}

lemma dist_tendsto (h : 0 ≤ H)
    {p : ι → ℝ} (hp : Tendsto p l (𝓝 H)) (hn : ∀ᶠ i in l, 0 ≤ p i)
    {g : ι → Profile F.G} (hg : Tendsto g l (𝓝 f)) :
    Tendsto (fun i => (C.val e).dist (C.S (p i) (g i)) (C.S H f)) l (𝓝 0) := by
  let t := H * (C.r * min C.w f.mass)
  have h₁ : Tendsto (fun i => p i * (C.r * min C.w (g i).mass)) l (𝓝 t) :=
    hp.mul (tendsto_const_nhds.mul
      (tendsto_const_nhds.min ((Profile.continuous_mass.tendsto _).comp hg)))
  have h₂ : Tendsto (fun i => (p i ⊔ H) * (C.r * min C.w (g i ⊔ f).mass)) l (𝓝 t) := by
    have h₃ : Tendsto (fun i => g i ⊔ f) l (𝓝 f) := by
      simpa using hg.sup_nhds (tendsto_const_nhds (x := f))
    simpa [t] using (hp.max (tendsto_const_nhds (x := H))).mul
      ((tendsto_const_nhds (x := C.r)).mul ((tendsto_const_nhds (x := C.w)).min
        ((Profile.continuous_mass.tendsto _).comp h₃)))

  have hi := (h₂.sub h₁).add (h₂.sub (tendsto_const_nhds (x := t)))
  rw [sub_self,add_zero] at hi
  refine squeeze_zero' (Eventually.of_forall fun _ => Subrank.dist_nonneg ..) ?_ hi
  filter_upwards [hn] with i hi
  apply ((C.val e).dist_triangle _ (C.S (p i ⊔ H) (g i ⊔ f)) _).trans
  rw [Subrank.dist_of_le _ ((C.S_mono hi le_sup_left _).trans (C.mono _ le_sup_left)),
    Subrank.dist_comm, Subrank.dist_of_le _
      ((C.S_mono h le_sup_right _).trans (C.mono _ le_sup_right)),
    C.val_S _ (hi.trans le_sup_left), C.val_S _ hi, C.val_S _ h]

lemma inf_tendsto (h : 0 ≤ H)
    {p : ι → ℝ} (hp : Tendsto p l (𝓝 H)) (hn : ∀ᶠ i in l, 0 ≤ p i)
    {x y : ι → Profile F.G} (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => C.val e (C.S (p i) (x i) ⊓ C.S (p i) (y i))) l
      (𝓝 (C.val e (C.S H a ⊓ C.S H b))) := by
  have hi := (C.dist_tendsto e h hp hn hx).add (C.dist_tendsto e h hp hn hy)
  rw [add_zero] at hi
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hi

  intro i
  refine le_trans ?_ ((C.val e).dist_sup_inf ..)
  apply le_add_of_nonneg_of_le ((C.val e).dist_nonneg ..)
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · exact le_trans ((C.val e).sub_le_gap ..) ((C.val e).gap_le_dist ..)
  · rw [Subrank.dist_comm]
    exact le_trans ((C.val e).sub_le_gap ..) ((C.val e).gap_le_dist ..)

lemma excess_tendsto (h : 0 ≤ H) {g x y : ι → Profile F.G}
    (hg : Tendsto g l (𝓝 f)) (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => C.excess e H (g i) (x i) (y i)) l (𝓝 (C.excess e H f a b)) := by
  refine (C.inf_tendsto e h tendsto_const_nhds (Eventually.of_forall fun _ => h)
    (hg.add hx) (hg.add hy)).sub ?_
  simpa using C.inf_tendsto e h tendsto_const_nhds (Eventually.of_forall fun _ => h) hg hg

lemma S_le_of_tendsto (h : 0 ≤ H) [l.NeBot]
    {p : ι → ℝ} (hp : Tendsto p l (𝓝 H)) (hn : ∀ᶠ i in l, 0 ≤ p i)
    {x y : ι → Profile F.G} (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b))
    (he : ∀ᶠ i in l, C.S (p i) (x i) ≤ C.S (p i) (y i)) :
    C.S H a ≤ C.S H b := by
  refine inf_eq_left.mp (C.eq inf_le_left ?_)
  have h₁ := C.inf_tendsto C.sector h hp hn hx hx
  simp only [inf_idem] at h₁
  refine le_of_tendsto_of_tendsto h₁ (C.inf_tendsto C.sector h hp hn hx hy) ?_
  filter_upwards [he] with i hi using by rw [inf_eq_left.mpr hi]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cellar
