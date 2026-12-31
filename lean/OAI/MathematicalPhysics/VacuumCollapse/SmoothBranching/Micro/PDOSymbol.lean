module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Elementary symbol calculus

`SymOn` methods apply to its abbreviations `Symb`, `RawSym` and `HighJet`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter Topology Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I J K : Type} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {b : Budget} {ρ δ m l : ℝ} {k : ℕ∞}
variable {P : Prop} {D : Hy (PS n) → Prop} {a c : Hy (PS n → E)}

namespace SymOn

/-! ## Restrictions and elementary operations -/

theorem restrict (ha : SymOn b P D ρ δ m k a)
    {P' : Prop} {D' : Hy (PS n) → Prop} (hp : P' → P) (hD : ∀ z : Hy (PS n), D' z → D z) :
    SymOn b P' D' ρ δ m k a :=
  ⟨fun h => ha.periodic (hp h), fun z hz => ha.jetAt z (hD z hz)⟩

theorem on (ha : RawSym b ρ δ m k a) : SymOn b P D ρ δ m k a :=
  ha.restrict (fun _ => trivial) (fun _ _ => trivial)

theorem high (ha : RawSym b ρ δ m k a) : HighJet b ρ δ m k a := ha.on

theorem mono_budget (ha : SymOn b P D ρ δ m k a) {b' : Budget} (hb : b ≤ b') :
    SymOn b' P D ρ δ m k a :=
  ⟨ha.periodic, fun z hz j hj => (ha.jetAt z hz j hj).mono_budget hb⟩

theorem high_mono_budget (ha : HighJet b ρ δ m k a) {b' : Budget} (hb : b ≤ b') :
    HighJet b' ρ δ m k a :=
  (ha.mono_budget hb).restrict id (fun _ h g => h (g.mono hb))

theorem of_le (ha : SymOn b P D ρ δ m k a) {k' : ℕ∞} (hk : k' ≤ k) :
    SymOn b P D ρ δ m k' a :=
  ⟨ha.periodic, fun z hz j hj => ha.jetAt z hz j (hj.trans hk)⟩

theorem cong_order (ha : SymOn b P D ρ δ m k a) (h : m = l) :
    SymOn b P D ρ δ l k a := h ▸ ha

theorem change_order (ha : SymOn b P D ρ δ m k a)
    (h : ∀ z : Hy (PS n), D z → brk z.2 ^ m ≲[b] brk z.2 ^ l) :
    SymOn b P D ρ δ l k a :=
  ⟨ha.periodic, fun z hz j hj => (ha.jetAt z hz j hj).mono (h z hz)⟩

theorem raw (ha : Symb b ρ δ m a) (k) : RawSym b ρ δ m k a := ha.of_le le_top

theorem per (ha : SymOn b True D ρ δ m k a) : Ev (∀ ξ, TPer fun x => a (x, ξ)) :=
  ha.periodic trivial

theorem jet (ha : RawSym b ρ δ m k a) (z : Hy (PS n)) (j : ℕ) (hj : j ≤ k) :
    JetAt b j (brk z.2 ^ m) (fun h => a (symZoom ρ δ z h)) 0 :=
  ha.jetAt z trivial j hj

theorem allJetAt (ha : SymOn b P D ρ δ m ⊤ a) (z : Hy (PS n)) (hz : D z) :
    AllJetAt b (brk z.2 ^ m) (fun h => a (symZoom ρ δ z h)) 0 :=
  fun j => ha.jetAt z hz j le_top

theorem allJet (ha : Symb b ρ δ m a) (z : Hy (PS n)) :
    AllJetAt b (brk z.2 ^ m) (fun h => a (symZoom ρ δ z h)) 0 :=
  ha.allJetAt z trivial

theorem of_nat {j : ℕ}
    (hp : P → Ev (∀ ξ, TPer fun x => a (x, ξ)))
    (h : ∀ z : Hy (PS n), D z →
      JetAt b j (brk z.2 ^ m) (fun h => a (symZoom ρ δ z h)) 0) :
    SymOn b P D ρ δ m j a :=
  ⟨hp, fun z hz _ hj => (h z hz).of_le (.of_forall (by exact_mod_cast hj))⟩

theorem top_of_nat (h : ∀ j : ℕ, SymOn b P D ρ δ m j a) : SymOn b P D ρ δ m ⊤ a :=
  ⟨(h 0).periodic, fun z hz j _ => (h j).jetAt z hz j le_rfl⟩

theorem congr (ha : SymOn b P D ρ δ m k a) (he : Ev (a = c)) :
    SymOn b P D ρ δ m k c where
  periodic hp := by
    filter_upwards [he, ha.periodic hp] with _ h hh
    rwa [← h]
  jetAt z hz j hj := (ha.jetAt z hz j hj).congr (he.mono fun h => by rw [h])

theorem zero : SymOn b P D ρ δ m k (fun _ => (0 : E)) where
  periodic _ := .of_forall (fun _ _ _ => rfl)
  jetAt _ _ _ _ := .zero

theorem const_bound {w : Hy E} (h : ‖w‖ ≲[b] 1) :
    SymOn b P D ρ δ 0 k (fun _ => w) where
  periodic _ := .of_forall (fun _ _ _ => rfl)
  jetAt _ _ _ _ := JetAt.const (by simpa only [Real.rpow_zero] using h)

theorem const (w : E) : SymOn b P D ρ δ 0 k (fun _ => w) :=
  const_bound (.const _)

theorem add (ha : SymOn b P D ρ δ m k a) (hc : SymOn b P D ρ δ m k c) :
    SymOn b P D ρ δ m k (a + c) where
  periodic hp := ((ha.periodic hp).and (hc.periodic hp)).mono fun h _ _ _ =>
    congrArg₂ (· + ·) (h.1 ..) (h.2 ..)
  jetAt z hz j hj := (ha.jetAt z hz j hj).add (hc.jetAt z hz j hj)

theorem neg (ha : SymOn b P D ρ δ m k a) : SymOn b P D ρ δ m k (-a) where
  periodic hp := (ha.periodic hp).mono fun h _ _ _ => congrArg (-·) (h ..)
  jetAt z hz j hj := (ha.jetAt z hz j hj).neg

theorem sub (ha : SymOn b P D ρ δ m k a) (hc : SymOn b P D ρ δ m k c) :
    SymOn b P D ρ δ m k (a - c) := by simpa only [sub_eq_add_neg] using ha.add hc.neg

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → PS n → E)}
    (h : ∀ i ∈ s, SymOn b P D ρ δ m k (f i)) :
    SymOn b P D ρ δ m k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem sum_apply {ι : Type*} {s : Finset ι} {f : Hy (ι → PS n → E)}
    (h : ∀ i ∈ s, SymOn b P D ρ δ m k (f i)) :
    SymOn b P D ρ δ m k (fun z => ∑ i ∈ s, f i z) :=
  (sum (f := f) h).congr (.of_forall (funext fun _ => Finset.sum_apply ..))

theorem prodMk {d : Hy (PS n → F)}
    (ha : SymOn b P D ρ δ m k a) (hd : SymOn b P D ρ δ m k d) :
    SymOn b P D ρ δ m k (fun z => (a z, d z)) where
  periodic hp := ((ha.periodic hp).and (hd.periodic hp)).mono fun h _ _ _ =>
    Prod.ext (h.1 ..) (h.2 ..)
  jetAt z hz j hj := (ha.jetAt z hz j hj).prodMk (hd.jetAt z hz j hj)

theorem map (L : E →L[ℝ] F) (ha : SymOn b P D ρ δ m k a) :
    SymOn b P D ρ δ m k (fun z => L (a z)) where
  periodic hp := (ha.periodic hp).mono fun h _ _ _ => congrArg L (h ..)
  jetAt z hz j hj := (ha.jetAt z hz j hj).map L

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {d : Hy (PS n → F)}
    (ha : SymOn b P D ρ δ m k a) (hd : SymOn b P D ρ δ l k d) :
    SymOn b P D ρ δ (m + l) k (fun z => L (a z) (d z)) where
  periodic hp := ((ha.periodic hp).and (hd.periodic hp)).mono fun h _ _ _ =>
    congrArg₂ (fun u v => L u v) (h.1 ..) (h.2 ..)
  jetAt z hz j hj := by
    simp only [Real.rpow_add (brk_pos _)]
    exact (ha.jetAt z hz j hj).bilinear L (hd.jetAt z hz j hj) (.const _)

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
variable {f g : Hy (PS n → R)}

theorem mul (hf : SymOn b P D ρ δ m k f) (hg : SymOn b P D ρ δ l k g) :
    SymOn b P D ρ δ (m + l) k (fun z => f z * g z) :=
  hf.bilinear (ContinuousLinearMap.mul ℝ R) hg

variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem smul (hf : SymOn b P D ρ δ m k f) (ha : SymOn b P D ρ δ l k a) :
    SymOn b P D ρ δ (m + l) k (fun z => f z • a z) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ R) ha

theorem const_smul_of_bound (ha : SymOn b P D ρ δ m k a) {r : Hy R}
    (hr : ‖r‖ ≲[b] 1) : SymOn b P D ρ δ m k (r • a) :=
  ((const_bound hr).smul ha).cong_order (zero_add _)

theorem const_smul (ha : SymOn b P D ρ δ m k a) (r : R) : SymOn b P D ρ δ m k (r • a) :=
  ha.const_smul_of_bound (.const _)
end

section Pi
variable {ι : Type*} [Fintype ι] {W : ι → Type*}
variable [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
variable {f : Hy (PS n → (i : ι) → W i)}

theorem apply (hf : SymOn b P D ρ δ m k f) (i : ι) :
    SymOn b P D ρ δ m k (fun z => f z i) where
  periodic hp := (hf.periodic hp).mono fun h _ _ _ => congrFun (h ..) i
  jetAt z hz j hj := (hf.jetAt z hz j hj).apply i

theorem pi (hf : ∀ i, SymOn b P D ρ δ m k (fun z => f z i)) :
    SymOn b P D ρ δ m k f where
  periodic hp := by
    have h : Ev (∀ i ξ, TPer fun x => f (x, ξ) i) :=
      eventually_all.mpr fun i => (hf i).periodic hp
    exact h.mono fun h _ _ _ => funext (fun i => h i ..)
  jetAt z hz j hj := JetAt.pi fun i => (hf i).jetAt z hz j hj
end Pi

section Matrix
variable [Fintype I] [Fintype J]
variable {f : Hy (MSym n I J)}

theorem matrix (hf : ∀ j i, SymOn b P D ρ δ m k (fun z => f z j i)) :
    SymOn b P D ρ δ m k f :=
  pi (f := fun z j i => f z j i) fun j => pi (hf j)

theorem entry (hf : SymOn b P D ρ δ m k f) (j : J) (i : I) :
    SymOn b P D ρ δ m k (fun z => f z j i) :=
  (apply (f := fun z j i => f z j i) hf j).apply i

theorem mat_mul [Fintype K] {f : Hy (MSym n J K)} {g : Hy (MSym n I J)}
    (hf : SymOn b P D ρ δ m k f) (hg : SymOn b P D ρ δ l k g) :
    SymOn b P D ρ δ (m + l) k (fun z => f z * g z) :=
  matrix fun i j => sum_apply (s := Finset.univ)
    (f := fun t z => f z i t * g z t j) fun t _ => (hf.entry i t).mul (hg.entry t j)

theorem conjTranspose (hf : SymOn b P D ρ δ m k f) :
    SymOn b P D ρ δ m k (fun z => (f z)ᴴ) :=
  matrix fun i j => (hf.entry j i).map Complex.conjCLE.toContinuousLinearMap

end Matrix

end SymOn

/-! ## Zoom maps -/

def boxScale (s t : ℝ) : PS n →L[ℝ] PS n :=
  (s • ContinuousLinearMap.id ℝ (V n)).prodMap (t • ContinuousLinearMap.id ℝ (V n))

section
variable {s t : ℝ} {z : PS n} {k : ℕ∞ω}

theorem zoom_cd : ContDiff ℝ k (zoom s t z) :=
  (contDiff_const (c := z)).add (boxScale s t).contDiff

theorem zoom_zero (s t) (z : PS n) : zoom s t z 0 = z := by simp [zoom]

theorem symZoom_cd : ContDiff ℝ k (symZoom ρ δ z) := zoom_cd

theorem symZoom_zero (ρ δ) (z : PS n) : symZoom ρ δ z 0 = z := zoom_zero ..

def unzoom (ρ δ : ℝ) (z y : PS n) : PS n :=
  boxScale (brk z.2 ^ δ) (brk z.2 ^ (-ρ)) (y - z)

theorem unzoom_cd : ContDiff ℝ k (unzoom ρ δ z) :=
  (boxScale ..).contDiff.comp (contDiff_id.sub contDiff_const)

theorem unzoom_self (ρ δ) (z : PS n) : unzoom ρ δ z z = 0 := by simp [unzoom]

theorem sym_unzoom (ρ δ) (z y : PS n) : symZoom ρ δ z (unzoom ρ δ z y) = y := by
  apply Prod.ext <;>
    simp [symZoom, zoom, unzoom, boxScale, smul_smul, ← Real.rpow_add (brk_pos _)]

theorem un_symZoom (ρ δ) (z h : PS n) : unzoom ρ δ z (symZoom ρ δ z h) = h := by
  apply Prod.ext <;>
    simp [symZoom, zoom, unzoom, boxScale, smul_smul, ← Real.rpow_add (brk_pos _)]

private theorem deriv_from_zoom {f : PS n → E} {h : PS n}
    (hf : DifferentiableAt ℝ (fun y => f (symZoom ρ δ z y)) h) (v : PS n) :
    fderiv ℝ f (symZoom ρ δ z h) v =
      fderiv ℝ (fun y => f (symZoom ρ δ z y)) h (brk z.2 ^ δ • v.1, brk z.2 ^ (-ρ) • v.2) := by
  have hd : HasFDerivAt (unzoom ρ δ z) (boxScale (brk z.2 ^ δ) (brk z.2 ^ (-ρ)))
      (symZoom ρ δ z h) :=
    (boxScale ..).hasFDerivAt.comp _ ((hasFDerivAt_id ..).sub_const z)
  have eq := ((un_symZoom ρ δ z h).symm ▸ hf.hasFDerivAt).comp _ hd
  simpa only [Function.comp_def, sym_unzoom, un_symZoom] using! DFunLike.congr_fun eq.fderiv v

end

namespace SymOn

/-! ## Tests and consequences -/

variable {j : ℕ} {z : Hy (PS n)}

theorem valAt (ha : SymOn b P D ρ δ m k a) (hz : D z) :
    ‖a z‖ ≲[b] brk z.2 ^ m := by
  simpa only [symZoom_zero] using (ha.jetAt z hz 0 (by simp)).val

theorem val (ha : RawSym b ρ δ m k a) (z : Hy (PS n)) :
    ‖a z‖ ≲[b] brk z.2 ^ m :=
  ha.valAt trivial

theorem highBd (ha : HighJet b ρ δ m k a) : HighBd b m a :=
  fun _ => ha.valAt

theorem germ_congr (ha : SymOn b P D ρ δ m k a)
    (hp : P → Ev (∀ ξ, TPer fun x => c (x, ξ)))
    (he : ∀ z : Hy (PS n), D z → Ev (c =ᶠ[𝓝 z] a)) :
    SymOn b P D ρ δ m k c where
  periodic := hp
  jetAt z hz j hj := (ha.jetAt z hz j hj).congr (by
    filter_upwards [he z hz] with i hi
    exact (show Tendsto (symZoom ρ δ z) (𝓝 0) (𝓝 z) by
      simpa only [symZoom_zero] using (symZoom_cd (k := ∞)).continuous.tendsto 0).eventually hi)

theorem cdAt (ha : SymOn b P D ρ δ m k a) (hz : D z) (hj : j ≤ k) :
    Ev (ContDiffAt ℝ j a z) := by
  filter_upwards [(ha.jetAt z hz j hj).cd] with i hi
  rw [← unzoom_self ρ δ z] at hi
  simpa only [Function.comp_def, sym_unzoom] using hi.comp z unzoom_cd.contDiffAt

theorem cd (ha : RawSym b ρ δ m k a) (hj : j ≤ k) : Ev (ContDiff ℝ j a) := by
  have h : Ev (∀ z, ContDiffAt ℝ j a z) := ev_forall.mpr fun _ => ha.cdAt trivial hj
  exact h.mono contDiff_iff_contDiffAt.mpr

theorem continuous (ha : RawSym b ρ δ m k a) : Ev (Continuous a) :=
  (ha.cd (j := 0) (by simp)).mono ContDiff.continuous

theorem of_continuous
    (hp : P → Ev (∀ ξ, TPer fun x => a (x, ξ))) (hc : Ev (Continuous a))
    (h : ∀ z : Hy (PS n), D z → ‖a z‖ ≲[b] brk z.2 ^ m) :
    SymOn b P D ρ δ m 0 a := by
  refine of_nat (j := 0) hp fun z hz => .of_order_zero ?_ ?_
  · filter_upwards [hc] with i hi
    exact ((contDiff_zero.mpr hi).comp symZoom_cd).contDiffAt
  · simpa only [symZoom_zero] using h z hz

/-- Pull back to any box: test a phase-space parametrization whose increments
are controlled at symbol scales. -/
theorem test (ha : SymOn b P D ρ δ m k a) (hz : D z) (hj : j ≤ k)
    {w : Hy (F → PS n)} {y : Hy F} (he : Ev (w y = z))
    (hx : JetAt b j (brk z.2 ^ (-δ)) (fun t => (w t).1 - z.1) y)
    (hv : JetAt b j (brk z.2 ^ ρ) (fun t => (w t).2 - z.2) y) :
    JetAt b j (brk z.2 ^ m) (fun t => a (w t)) y := by
  have hw : JetAt b j 1 (fun t => unzoom ρ δ z (w t)) y := by
    have hx := hx.const_smul (c := brk z.2 ^ δ) .rfl
    have hv := hv.const_smul (c := brk z.2 ^ (-ρ)) .rfl
    simp only [← Real.rpow_add (brk_pos _), add_neg_cancel, neg_add_cancel, Real.rpow_zero] at hx hv
    exact hx.prodMk hv
  have he' : Ev (0 = unzoom ρ δ z (w y)) := he.mono fun hi => by rw [hi, unzoom_self]
  simpa only [sym_unzoom] using hw.comp_left ((ha.jetAt z hz j hj).congr_point he') (.const _)

private theorem sub_self_jet (b : Budget) (j : ℕ) (y : Hy E) :
    JetAt b j 1 (fun t => t - y) y := by
  have h : JetAt b j 1 (fun x : E => x) (-y + y) :=
    JetAt.id (by simpa only [neg_add_cancel] using (Budget.Bound.const (b := b) ‖(0 : E)‖))
  exact (h.comp_add_left _).congr (.of_forall (.of_forall fun _ => sub_eq_neg_add ..))

theorem zoom_at (ha : SymOn b P D ρ δ m k a) (hz : D z) (hj : j ≤ k)
    {s t : Hy ℝ} {w h : Hy (PS n)} (he : Ev (zoom s t w h = z))
    (hs : s ≲[b] brk z.2 ^ (-δ)) (ht : t ≲[b] brk z.2 ^ ρ) :
    JetAt b j (brk z.2 ^ m) (fun y => a (zoom s t w y)) h := by
  have hh := sub_self_jet b j h
  refine ha.test hz hj he ?_ ?_
  · have hx := hh.fst.const_smul hs
    simp only [mul_one] at hx
    refine hx.congr (he.mono fun hi => .of_forall fun _ => ?_)
    rw [← hi]
    simp only [zoom, Prod.fst_sub, smul_sub, add_sub_add_left_eq_sub]
  · have hv := hh.snd.const_smul ht
    simp only [mul_one] at hv
    refine hv.congr (he.mono fun hi => .of_forall fun _ => ?_)
    rw [← hi]
    simp only [zoom, Prod.snd_sub, smul_sub, add_sub_add_left_eq_sub]

end SymOn

theorem tper_xy_fderiv {f : PS n → E} (hp : ∀ ξ, TPer fun x => f (x, ξ)) (ξ : V n) :
    TPer fun x => fderiv ℝ f (x, ξ) := by
  intro x k
  have he : (fun z => f (z + (grid k, 0))) = f := by
    funext ⟨y, η⟩
    simpa using hp η y k
  simpa using (show fderiv ℝ f ((x, ξ) + (grid k, 0)) = fderiv ℝ f (x, ξ) by
    rw [← fderiv_comp_add_right, he])

namespace SymOn

variable {k' : ℕ∞}

private theorem deriv (ha : SymOn b P D ρ δ m k a) (hk : k' + 1 ≤ k) {v : Hy (PS n)}
    (hv : ∀ z : Hy (PS n), D z → ‖(brk z.2 ^ δ • v.1, brk z.2 ^ (-ρ) • v.2)‖ ≲[b] brk z.2 ^ l) :
    SymOn b P D ρ δ (m + l) k' (fun z => fderiv ℝ a z v) where
  periodic hp := (ha.periodic hp).mono fun h _ _ _ => DFunLike.congr_fun (tper_xy_fderiv h ..) v
  jetAt z hz j hj := by
    have ja := ha.jetAt z hz (j + 1) (by simpa using (add_le_add_left hj 1).trans hk)
    rw [add_comm m]
    simp only [Real.rpow_add (brk_pos _)]
    refine (ja.fderiv.clm_apply_const (hv z hz)).congr (ja.cd.mono fun h => ?_)
    exact (h.eventually (by simp)).mono fun _ hy => deriv_from_zoom (hy.differentiableAt (by simp)) v

theorem px_of_le (ha : SymOn b P D ρ δ m k a) (i : Fin n) (hk : k' + 1 ≤ k) :
    SymOn b P D ρ δ (m + δ) k' (px i a) := by
  refine ha.deriv hk fun z _ => ?_
  exact .of_ev_eq (.of_forall (by simp [Pi.norm_single, Prod.norm_def, norm_smul, abs_of_pos
    (Real.rpow_pos_of_pos (brk_pos _) _), (Real.rpow_pos_of_pos (brk_pos _) _).le]))

theorem pξ_of_le (ha : SymOn b P D ρ δ m k a) (i : Fin n) (hk : k' + 1 ≤ k) :
    SymOn b P D ρ δ (m - ρ) k' (pξ i a) := by
  rw [sub_eq_add_neg]
  refine ha.deriv hk fun z _ => ?_
  exact .of_ev_eq (.of_forall (by simp [Pi.norm_single, Prod.norm_def, norm_smul, abs_of_pos
    (Real.rpow_pos_of_pos (brk_pos _) _), (Real.rpow_pos_of_pos (brk_pos _) _).le]))

protected theorem px (ha : SymOn b P D ρ δ m ⊤ a) (i : Fin n) :
    SymOn b P D ρ δ (m + δ) ⊤ (px i a) :=
  ha.px_of_le i le_top

protected theorem pξ (ha : SymOn b P D ρ δ m ⊤ a) (i : Fin n) :
    SymOn b P D ρ δ (m - ρ) ⊤ (pξ i a) :=
  ha.pξ_of_le i le_top

end SymOn

/-! ## Comparing bracket powers -/

private theorem stdPowers (b : Budget) : b.StdPowers 0 := by
  intro d hd x hx
  obtain ⟨n, he⟩ := std_zero_iff.mp hd
  refine (Budget.Bound.of_ev_eq (he.mono fun h => congrArg (fun i => x ^ i) h)).trans ?_
  simpa only [one_pow] using hx.pow n

theorem rpow_bound {x y : Hy ℝ} (h : x ≲[b] y) (hy : Ev (0 ≤ y)) (hm : 0 ≤ m) :
    x ^ m ≲[b] y ^ m :=
  h.rpow (stdPowers _) (.const _) (.of_forall hm) hy

theorem rpow_strict {x y : Hy ℝ} (h : x ≺[b] y) (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    (hm : 0 < m) : x ^ m ≺[b] y ^ m :=
  mt (Budget.bound_rpow_iff (stdPowers _) (.const _) (.of_forall hm) hy hx).mp h

theorem rpow_same {x y : Hy ℝ} (h : x ≐[b] y) (hx : Ev (0 < x)) (hy : Ev (0 < y)) (m : ℝ) :
    x ^ m ≐[b] y ^ m :=
  h.rpow (stdPowers _) (.const _) hx hy

section
variable {ι : Type} [Fintype ι] {ξ η : Hy (ι → ℝ)}

theorem brk_ev (ξ : Hy (ι → ℝ)) : Ev (0 < brk ξ) := .of_forall (brk_pos _)

theorem brk_pow_pos (ξ : Hy (ι → ℝ)) (m : ℝ) : Ev (0 < brk ξ ^ m) :=
  .of_forall (Real.rpow_pos_of_pos (brk_pos _) _)

theorem brk_pow_mono (ξ : Hy (ι → ℝ)) (hm : m ≤ l) :
    brk ξ ^ m ≲[b] brk ξ ^ l :=
  .of_le ((brk_pow_pos ..).mono le_of_lt)
    (.of_forall (Real.rpow_le_rpow_of_exponent_le (one_le_brk _) hm))

theorem brk_pow_same (h : brk ξ ≐[b] brk η) (m : ℝ) :
    brk ξ ^ m ≐[b] brk η ^ m :=
  rpow_same h (brk_ev _) (brk_ev _) _

theorem one_bound_brk (ξ : Hy (ι → ℝ)) : 1 ≲[b] brk ξ :=
  .of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _))

theorem brk_pow_low (h : brk ξ ≲[b] 1) (m : ℝ) : brk ξ ^ m ≐[b] 1 := by
  simpa only [Real.one_rpow] using
    rpow_same ⟨h, one_bound_brk _⟩ (brk_ev _) (.of_forall one_pos) m

theorem brk_pow_strict (h : 1 ≺[b] brk ξ) (hm : m < l) :
    brk ξ ^ m ≺[b] brk ξ ^ l := by
  have hh := rpow_strict h (.of_forall zero_le_one) (.of_forall (brk_pos _).le) (sub_pos.mpr hm)
  simp only [Real.one_rpow, Real.rpow_sub (brk_pos _)] at hh
  ugrow [hh]

end

namespace SymOn

theorem mono_order (ha : SymOn b P D ρ δ m k a) (h : m ≤ l) :
    SymOn b P D ρ δ l k a :=
  ha.change_order (fun _ _ => brk_pow_mono _ h)

theorem weaken (ha : SymOn b P D ρ δ m k a) {ρ' δ' : ℝ}
    (hρ : ρ' ≤ ρ) (hδ : δ ≤ δ') :
    SymOn b P D ρ' δ' m k a where
  periodic := ha.periodic
  jetAt _ hz _ hj := ha.zoom_at hz hj (.of_forall (zoom_zero ..))
    (brk_pow_mono _ (neg_le_neg hδ)) (brk_pow_mono _ hρ)

end SymOn

/-! ## Pointwise bounds

They can also be viewed as `HighJet` of regularity zero when continuity is
available. These methods don't require that.
-/

namespace HighBd

section
omit [NormedSpace ℝ E]

theorem mono_budget (ha : HighBd b m a) {b' : Budget} (hb : b ≤ b') :
    HighBd b' m a :=
  fun z hz => (ha z (fun g => hz (g.mono hb))).mono hb

theorem cong_order (ha : HighBd b m a) (h : m = l) : HighBd b l a := h ▸ ha

theorem mono_order (ha : HighBd b m a) (h : m ≤ l) : HighBd b l a :=
  fun z hz => (ha z hz).trans (brk_pow_mono _ h)

theorem val_all (ha : HighBd b m a)
    (h : ∀ z : Hy (PS n), brk z.2 ≲[b] 1 → ‖a z‖ ≲[b] 1) (z : Hy (PS n)) :
    ‖a z‖ ≲[b] brk z.2 ^ m := by
  by_cases hz : brk z.2 ≲[b] 1
  · exact (h z hz).trans (brk_pow_low hz _).2
  · exact ha z hz

theorem congr_high (ha : HighBd b m a)
    (he : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (a z = c z)) :
    HighBd b m c :=
  fun z hz =>
    (Budget.Bound.of_ev_eq ((he z hz).mono fun h => congrArg _ h.symm)).trans (ha z hz)

theorem congr (ha : HighBd b m a) (he : Ev (a = c)) : HighBd b m c :=
  ha.congr_high (fun _ _ => he.mono fun h => congrFun h _)

theorem zero : HighBd (n := n) b m (fun _ => (0 : E)) := by
  intro _ _
  simp only [norm_zero]
  exact .zero

theorem add (ha : HighBd b m a) (hc : HighBd b m c) : HighBd b m (a + c) :=
  fun z hz =>
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))).trans
      ((ha z hz).add (hc z hz))

theorem neg (ha : HighBd b m a) : HighBd b m (-a) := by
  intro z hz
  simpa only [Pi.neg_apply, norm_neg] using ha z hz

theorem sub (ha : HighBd b m a) (hc : HighBd b m c) : HighBd b m (a - c) := by
  simpa only [sub_eq_add_neg] using ha.add hc.neg

end

theorem val_sym (ha : HighBd b m a) (hs : RawSym b ρ δ l k a) (z : Hy (PS n)) :
    ‖a z‖ ≲[b] brk z.2 ^ m :=
  ha.val_all (fun y hy => (hs.val y).trans (brk_pow_low hy _).1) z

theorem high (ha : HighBd b m a) (hc : Ev (Continuous a)) : HighJet b ρ δ m 0 a :=
  SymOn.of_continuous False.elim hc ha

theorem const_bound {w : Hy E} (h : ‖w‖ ≲[b] 1) :
    HighBd (n := n) b 0 (fun _ => w) :=
  (SymOn.const_bound (ρ := 0) (δ := 0) (k := 0) h).highBd

theorem map (L : E →L[ℝ] F) (ha : HighBd b m a) :
    HighBd b m (fun z => L (a z)) :=
  fun z hz => ((JetAt.const (E := ℝ) (x := 0) (k := 0) (ha z hz)).map L).val

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {d : Hy (PS n → F)}
    (ha : HighBd b m a) (hd : HighBd b l d) :
    HighBd b (m + l) (fun z => L (a z) (d z)) := by
  intro z hz
  simp only [Real.rpow_add (brk_pos _)]
  exact ((JetAt.const (E := ℝ) (x := 0) (k := 0) (ha z hz)).bilinear L
    (.const (hd z hz)) (.const _)).val

section Pi
variable {ι : Type*} [Fintype ι] {W : ι → Type*}
variable [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
variable {f : Hy (PS n → (i : ι) → W i)}

theorem apply (hf : HighBd b m f) (i : ι) : HighBd b m (fun z => f z i) :=
  hf.map (ContinuousLinearMap.proj i)

theorem pi (hf : ∀ i, HighBd b m (fun z => f z i)) : HighBd b m f :=
  fun z hz =>
    (JetAt.pi (E := ℝ) (x := 0) (k := 0) (p := fun _ => f z)
      (fun i => .const (hf i z hz))).val

end Pi

section
omit [NormedSpace ℝ E]

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → PS n → E)}
    (h : ∀ i ∈ s, HighBd b m (f i)) :
    HighBd b m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem sum_apply {ι : Type*} {s : Finset ι} {f : Hy (ι → PS n → E)}
    (h : ∀ i ∈ s, HighBd b m (f i)) :
    HighBd b m (fun z => ∑ i ∈ s, f i z) :=
  (sum (f := f) h).congr (.of_forall (funext fun _ => Finset.sum_apply ..))

end

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
variable {f g : Hy (PS n → R)}

theorem mul (hf : HighBd b m f) (hg : HighBd b l g) :
    HighBd b (m + l) (fun z => f z * g z) :=
  hf.bilinear (ContinuousLinearMap.mul ℝ R) hg

variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem smul (hf : HighBd b m f) (ha : HighBd b l a) :
    HighBd b (m + l) (fun z => f z • a z) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ R) ha

theorem const_smul_of_bound (ha : HighBd b m a) {r : Hy R}
    (hr : ‖r‖ ≲[b] 1) : HighBd b m (r • a) :=
  ((const_bound hr).smul ha).cong_order (zero_add _)

theorem const_smul (ha : HighBd b m a) (r : R) : HighBd b m (r • a) :=
  ha.const_smul_of_bound (.const _)
end

section Matrix
variable [Fintype I] [Fintype J]
variable {f : Hy (MSym n I J)}

theorem matrix (hf : ∀ j i, HighBd b m (fun z => f z j i)) :
    HighBd b m f :=
  pi (f := fun z j i => f z j i) fun j => pi (hf j)

theorem entry (hf : HighBd b m f) (j : J) (i : I) :
    HighBd b m (fun z => f z j i) :=
  (apply (f := fun z j i => f z j i) hf j).apply i

theorem mat_mul [Fintype K] {f : Hy (MSym n J K)} {g : Hy (MSym n I J)}
    (hf : HighBd b m f) (hg : HighBd b l g) :
    HighBd b (m + l) (fun z => f z * g z) :=
  matrix fun i j => sum_apply (s := Finset.univ)
    (f := fun t z => f z i t * g z t j) fun t _ => (hf.entry i t).mul (hg.entry t j)

theorem conjTranspose (hf : HighBd b m f) :
    HighBd b m (fun z => (f z)ᴴ) :=
  matrix fun i j => (hf.entry j i).map Complex.conjCLE.toContinuousLinearMap

end Matrix

end HighBd

/-! ## Powers -/

section
variable {j : ℕ} {x : Hy E} {f : Hy (E → ℝ)}

/-- Real powers of a positive scalar hyperfunction whose value also
controls its derivatives at the point of evaluation. -/
theorem jetAt_rpow (hf : JetAt b j (f x) f x) (hp : Ev (0 < f x)) (r : ℝ) :
    JetAt b j (f x ^ r) (fun y => f y ^ r) x := by
  have hn : JetAt b j 1 (fun y => (f x)⁻¹ * f y) x :=
    (hf.const_smul (c := (f x)⁻¹) .rfl).mono (.of_ev_eq (hp.mono fun h => inv_mul_cancel₀ h.ne'))
  have hw : JetAt b j 1 (fun t : ℝ => t ^ r) 1 :=
    .of_near (contDiffAt_id.rpow_const_of_ne one_ne_zero) tendsto_const_nhds
  have hw' := hw.congr_point (hp.mono fun h => (inv_mul_cancel₀ h.ne').symm)
  have hj := (hn.comp_left hw' (.const _)).const_smul (c := f x ^ r) .rfl
  simp only [mul_one] at hj
  refine hj.congr ?_
  filter_upwards [hp, hf.cd] with i h hc
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
  change f y ^ r = _ * _
  rw [← Real.mul_rpow h.le (mul_nonneg (inv_pos.mpr h).le hy.le), mul_inv_cancel_left₀ h.ne']

end

/-- Real powers of a positive elliptic scalar symbol. -/
theorem SymOn.rpow {f : Hy (PS n → ℝ)} (hf : SymOn b P D ρ δ m k f)
    (hp : ∀ z : Hy (PS n), D z → Ev (0 < f z))
    (hl : ∀ z : Hy (PS n), D z → brk z.2 ^ m ≲[b] f z)
    (r : ℝ) : SymOn b P D ρ δ (m * r) k (fun z => f z ^ r) where
  periodic h := (hf.periodic h).mono fun h _ _ _ => congrArg (· ^ r) (h ..)
  jetAt z hz _ hj := by
    have j := hf.jetAt z hz _ hj
    have low : brk z.2 ^ m ≲[b] f (symZoom ρ δ z 0) := by
      simpa only [symZoom_zero] using hl z hz
    have pos : Ev (0 < f (symZoom ρ δ z 0)) := by simpa only [symZoom_zero] using hp z hz
    simp only [Real.rpow_mul (brk_pos _).le]
    exact (jetAt_rpow (j.mono low) pos r).mono
      (rpow_same ⟨by ugrow [j.val], low⟩ pos (brk_pow_pos ..) r).1

namespace SymOn

theorem frequency (hρ : ρ ≤ 1) :
    SymOn b P D ρ δ 1 k (fun z => z.2) where
  periodic _ := .of_forall (fun _ _ _ => rfl)
  jetAt z _ j _ := by
    have i : JetAt b j 1 (fun u : PS n => u) 0 := .id (.const _)
    have k := i.snd.const_smul (brk_pow_mono z.2 hρ)
    simp only [mul_one, Real.rpow_one] at k ⊢
    exact (JetAt.const (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _)))).add k

theorem brk_power (hρ : ρ ≤ 1) (m : ℝ) :
    SymOn b P D ρ δ m k (fun z => brk z.2 ^ m) := by
  have q : SymOn b P D ρ δ 2 k (fun z => brk z.2 ^ (2 : ℝ)) := by
    simp only [Real.rpow_two, brk_sq]
    simp only [sq]
    have s := sum_apply (b := b) (P := P) (D := D) (δ := δ) (k := k)
      (s := Finset.univ) (f := fun i z => z.2 i * z.2 i)
      (fun i _ => ((frequency hρ).apply i).mul ((frequency hρ).apply i))
    exact ((const (1 : ℝ)).mono_order (by norm_num)).add (s.cong_order (by norm_num))
  convert q.rpow (fun _ _ => brk_pow_pos ..) (fun _ _ => .rfl) (m / 2) using 1
  · ring
  · funext i z
    rw [← Real.rpow_mul (brk_pos _).le, show 2*(m/2) = m by ring]

protected theorem brk (hρ : ρ ≤ 1) : SymOn b P D ρ δ 1 k (fun z => brk z.2) := by
  simpa only [Real.rpow_one] using brk_power (b := b) (P := P) (D := D)
    (δ := δ) (k := k) hρ 1

theorem normed_iff (hρ : ρ ≤ 1) :
    SymOn b P D ρ δ m k a ↔
      SymOn b P D ρ δ 0 k (fun z => brk z.2 ^ (-m) • a z) := by
  refine ⟨fun h => ((brk_power hρ _).smul h).cong_order (neg_add_cancel _), fun h => ?_⟩
  simpa only [add_zero, smul_smul, ← Real.rpow_add (brk_pos _), add_neg_cancel, Real.rpow_zero,
    one_smul] using (brk_power hρ m).smul h

/-! ## More ways of constructing symbols -/

/-- Post-composition with a map with controlled derivatives at the attained points. -/
theorem post {g : Hy (E → F)} (ha : SymOn b P D ρ δ 0 k a)
    (hg : ∀ z : Hy (PS n), D z → ∀ j : ℕ, j ≤ k → JetAt b j (brk z.2 ^ m) g (a z)) :
    SymOn b P D ρ δ m k (fun z => g (a z)) where
  periodic h := (ha.periodic h).mono fun h _ _ _ => congrArg _ (h ..)
  jetAt z hz j hj := by
    have h := ha.jetAt z hz j hj
    simp only [Real.rpow_zero] at h
    exact h.comp_left (by simpa only [symZoom_zero] using hg z hz j hj) (.const _)

theorem post_compact {g : E → F} (ha : SymOn b P D ρ δ 0 k a)
    {s : Set E} (hs : IsCompact s) (hg : ∀ x ∈ s, ContDiffAt ℝ k g x)
    (hm : ∀ z : Hy (PS n), D z → Ev (a z ∈ s)) :
    SymOn b P D ρ δ 0 k (fun z => g (a z)) := by
  refine ha.post fun z hz _ hj => ?_
  simp only [Real.rpow_zero]
  exact JetAt.of_compact hs (fun _ h => (hg _ h).of_le (by exact_mod_cast hj)) (hm z hz)

/-- A function of position only. -/
theorem position {f : Hy (V n → E)} (hδ : 0 ≤ δ) (hp : P → Ev (TPer f))
    (hf : ∀ x : Hy (V n), ∀ j : ℕ, j ≤ k → JetAt b j 1 f x) :
    SymOn b P D ρ δ 0 k (fun z => f z.1) := by
  suffices h : SymOn b P D ρ 0 0 k (fun z => f z.1) from h.weaken le_rfl hδ
  refine ⟨fun h => (hp h).mono fun h _ => h, fun z _ j hj => ?_⟩
  simp only [Real.rpow_zero, symZoom, zoom, neg_zero, one_smul]
  have i : JetAt b j 1 (fun u : PS n => u) 0 := .id (.const _)
  exact i.fst.comp_left ((hf _ _ hj).comp_add_left _) (.const _)

/-- Frequency reversal. -/
theorem freq_neg (ha : SymOn b P D ρ δ m k a)
    {D' : Hy (PS n) → Prop} (h : ∀ z : Hy (PS n), D' z → D (z.1, -z.2)) :
    SymOn b P D' ρ δ m k (fun z => a (z.1, -z.2)) where
  periodic hp := (ha.periodic hp).mono fun h ξ => h (-ξ)
  jetAt z hz j hj := by
    have g := ha.jetAt _ (h z hz) _ hj
    have i : JetAt b j 1 (fun u : PS n => u) 0 := .id (.const _)
    have k := (i.fst.prodMk i.snd.neg).comp_left
      (g.congr_point (.of_forall (Prod.ext rfl (neg_zero.symm)))) (.const _)
    simpa only [symZoom, zoom, brk_neg, smul_neg, neg_add] using k

theorem freq_neg_raw (ha : RawSym b ρ δ m k a) :
    RawSym b ρ δ m k (fun z => a (z.1, -z.2)) :=
  ha.freq_neg (fun _ _ => trivial)

theorem freq_neg_high (ha : HighJet b ρ δ m k a) :
    HighJet b ρ δ m k (fun z => a (z.1, -z.2)) :=
  ha.freq_neg (fun _ h => by simpa only [brk_neg] using h)

end SymOn

section
variable {j : ℕ} {x : Hy E} {f : Hy (E → V n)}

theorem jetAt_brk_power (hf : JetAt b j (brk (f x)) f x) (m : ℝ) :
    JetAt b j (brk (f x) ^ m) (fun y => brk (f y) ^ m) x := by
  have s : Symb b 1 0 m (fun z : PS n => brk z.2 ^ m) :=
    SymOn.brk_power le_rfl _
  refine s.test (z := (0, f x)) trivial le_top (w := fun y => (0, f y)) (.of_forall rfl) ?_ ?_
  · simp only [sub_self]; exact .zero
  · simp only [Real.rpow_one]
    exact hf.sub (.const hf.val)

theorem jetAt_brk (hf : JetAt b j (brk (f x)) f x) :
    JetAt b j (brk (f x)) (fun y => brk (f y)) x := by
  simpa only [Real.rpow_one] using jetAt_brk_power hf 1

theorem allJetAt_brk_power (hf : AllJetAt b (brk (f x)) f x) (m : ℝ) :
    AllJetAt b (brk (f x) ^ m) (fun y => brk (f y) ^ m) x :=
  fun j => jetAt_brk_power (hf j) m

end

/-! ## High frequencies -/

/-- A property on the high frequency region holds also in a neighborhood.
For example a symbol can be replaced with any other agreeing at high frequency. -/
theorem high_eventually {q : Hy (PS n → Prop)}
    (h : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (q z))
    (z : Hy (PS n)) (hz : 1 ≺[b] brk z.2) :
    Ev (∀ᶠ w in 𝓝 z, q w) := by
  have hall : Ev (∀ w : PS n, brk z.2 < 2 * brk w.2 → q w) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw => h _ ?_
    have hp := brk_ev z.2
    ugrow [hz, hw, hp]
  refine hall.mono fun g => ?_
  have hb : Continuous (fun w : PS n => 2 * brk w.2) := by
    unfold brk
    fun_prop
  exact ((hb.tendsto z).eventually (lt_mem_nhds (lt_two_mul_self (brk_pos _)))).mono g

theorem SymOn.congr_high (ha : HighJet b ρ δ m k a)
    (he : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (a z = c z)) :
    HighJet b ρ δ m k c :=
  ha.germ_congr False.elim (high_eventually (q := fun z => c z = a z)
    (fun _ hz => (he _ hz).mono Eq.symm))

theorem SymOn.change_high (ha : RawSym b ρ δ m k a) {ρ' δ' : ℝ}
    (h : HighJet b ρ' δ' l k a) : RawSym b ρ' δ' l k a where
  periodic := ha.periodic
  jetAt z _ j hj := by
    by_cases hz : brk z.2 ≲[b] 1
    · have le (x y : ℝ) : brk z.2 ^ x ≲[b] brk z.2 ^ y :=
        (brk_pow_low hz _).1.trans (brk_pow_low hz _).2
      exact (ha.zoom_at trivial hj (.of_forall (zoom_zero ..)) (le ..) (le ..)).mono (le ..)
    · exact h.jetAt z hz j hj

/-! ## Words of partial derivatives -/

abbrev PhaseDir (n : ℕ) := Fin n ⊕ Fin n

def phaseVec : PhaseDir n → PS n
  | .inl i => (Pi.single i 1, 0)
  | .inr i => (0, Pi.single i 1)

/-- A phase-space partial; at `.inl` this is `px`, at `.inr` it is `pξ`. -/
def pz (d : PhaseDir n) (f : PS n → E) (z : PS n) := fderiv ℝ f z (phaseVec d)

theorem pz_inl (i : Fin n) (f : PS n → E) : pz (.inl i) f = px i f := rfl

theorem pz_inr (i : Fin n) (f : PS n → E) : pz (.inr i) f = pξ i f := rfl

def pzs : List (PhaseDir n) → (PS n → E) → PS n → E
  | [], f => f
  | d :: t, f => pz d (pzs t f)

theorem pzs_append (s t : List (PhaseDir n)) (f : PS n → E) :
    pzs (s ++ t) f = pzs s (pzs t f) := by
  induction s with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, pzs, ih]; rfl

/-- Cost in symbolic order. -/
def phaseOrder (ρ δ : ℝ) (t : List (PhaseDir n)) : ℝ :=
  (t.map (Sum.elim (fun _ => δ) (fun _ => -ρ))).sum

theorem phaseOrder_append (s t : List (PhaseDir n)) :
    phaseOrder ρ δ (s ++ t) = phaseOrder ρ δ s + phaseOrder ρ δ t := by
  simp [phaseOrder]

theorem SymOn.pzs_of_le (ha : SymOn b P D ρ δ m k a)
    (t : List (PhaseDir n)) {k' : ℕ∞} (hk : k' + t.length ≤ k) :
    SymOn b P D ρ δ (m + phaseOrder ρ δ t) k' (pzs t a) := by
  induction t generalizing k' with
  | nil =>
    simpa only [phaseOrder, List.map_nil, List.sum_nil, add_zero] using! ha.of_le
      (show k' ≤ k by simpa using hk)
  | cons d t ih =>
    have ht := ih (k' := k' + 1) (by rw [add_assoc, add_comm 1]; simpa using hk)
    cases d with
    | inl i => exact (ht.px_of_le i le_rfl).cong_order (by
        rw [add_right_comm, add_assoc]; simp [phaseOrder])
    | inr i => exact (ht.pξ_of_le i le_rfl).cong_order (by
        rw [sub_eq_add_neg, add_right_comm, add_assoc]; simp [phaseOrder])

protected theorem SymOn.pzs (ha : SymOn b P D ρ δ m ⊤ a) (t : List (PhaseDir n)) :
    SymOn b P D ρ δ (m + phaseOrder ρ δ t) ⊤ (pzs t a) :=
  ha.pzs_of_le t le_top

section
variable {f g : PS n → E} {z : PS n} {k k' : ℕ∞ω}

theorem tper_xy_pz (hf : ∀ ξ, TPer fun x => f (x, ξ)) (d : PhaseDir n) :
    ∀ ξ, TPer fun x => pz d f (x, ξ) :=
  fun _ _ _ => DFunLike.congr_fun (tper_xy_fderiv hf ..) _

theorem tper_xy_pzs (hf : ∀ ξ, TPer fun x => f (x, ξ)) (t : List (PhaseDir n)) :
    ∀ ξ, TPer fun x => pzs t f (x, ξ) := by
  induction t with
  | nil => exact hf
  | cons d _ ih => exact tper_xy_pz ih d

theorem pzs_germ (he : f =ᶠ[𝓝 z] g) (t : List (PhaseDir n)) :
    pzs t f =ᶠ[𝓝 z] pzs t g := by
  induction t with
  | nil => exact he
  | cons d _ ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun _ h => DFunLike.congr_fun h _

theorem pz_cda (hf : ContDiffAt ℝ k f z) (hk : k' + 1 ≤ k) (d : PhaseDir n) :
    ContDiffAt ℝ k' (pz d f) z :=
  (hf.fderiv_right hk).clm_apply contDiffAt_const

theorem pz_cd (hf : ContDiff ℝ k f) (hk : k' + 1 ≤ k) (d : PhaseDir n) :
    ContDiff ℝ k' (pz d f) :=
  (hf.fderiv_right hk).clm_apply contDiff_const

theorem pzs_cda (hf : ContDiffAt ℝ k f z) (t : List (PhaseDir n)) (hk : k' + t.length ≤ k) :
    ContDiffAt ℝ k' (pzs t f) z := by
  induction t generalizing k' with
  | nil => exact hf.of_le (by simpa using hk)
  | cons d _ ih => exact pz_cda (ih (by rw [add_assoc, add_comm 1]; simpa using hk)) le_rfl d

theorem pzs_cd (hf : ContDiff ℝ k f) (t : List (PhaseDir n)) (hk : k' + t.length ≤ k) :
    ContDiff ℝ k' (pzs t f) :=
  contDiff_iff_contDiffAt.mpr fun _ => pzs_cda hf.contDiffAt t hk

theorem px_cd (hf : ContDiff ℝ k f) (hk : k' + 1 ≤ k) (i : Fin n) :
    ContDiff ℝ k' (px i f) :=
  pz_cd hf hk (.inl i)

theorem pξ_cd (hf : ContDiff ℝ k f) (hk : k' + 1 ≤ k) (i : Fin n) :
    ContDiff ℝ k' (pξ i f) :=
  pz_cd hf hk (.inr i)

end

/-! ## Partial derivatives criterion -/

/-- Expand in the phase coordinate basis. -/
theorem phase_sum (z : PS n) :
    (∑ i, z.1 i • phaseVec (.inl i)) + (∑ i, z.2 i • phaseVec (.inr i)) = z := by
  apply Prod.ext <;> funext i <;>
    simp [phaseVec, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem phase_apply (L : PS n →L[ℝ] E) (z : PS n) :
    L z = (∑ i, z.1 i • L (phaseVec (.inl i))) + (∑ i, z.2 i • L (phaseVec (.inr i))) := by
  simp only [← map_smul, ← map_sum, ← map_add, phase_sum]

theorem fderiv_phase (f : PS n → E) (z u : PS n) :
    fderiv ℝ f z u = (∑ i, u.1 i • px i f z) + (∑ i, u.2 i • pξ i f z) :=
  phase_apply _ _

open ContinuousLinearMap in
theorem jetAt_phase_clm {j : Hy ℕ} {A : Hy ℝ} {x : Hy F}
    {L : Hy (F → PS n →L[ℝ] E)}
    (h : ∀ d : PhaseDir n, JetAt b j A (fun y => L y (phaseVec d)) x) :
    JetAt b j A L x := by
  let r i := smulRightL ℝ (PS n) E ((proj i).comp (fst ℝ _ _))
  let s i := smulRightL ℝ (PS n) E ((proj i).comp (snd ℝ _ _))
  refine ((JetAt.sum (f := fun i y => r i (L y (phaseVec (.inl i))))
    (s := Finset.univ) (fun i _ => (h (.inl i)).map _)).add
    (JetAt.sum (f := fun i y => s i (L y (phaseVec (.inr i))))
      (s := Finset.univ) (fun i _ => (h (.inr i)).map _))).congr
        (.of_forall (.of_forall fun y => ?_))
  apply ContinuousLinearMap.ext
  intro z
  rw [add_apply, sum_apply, sum_apply]
  exact phase_apply _ _

theorem hasFDerivAt_zoom (s t) (z h : PS n) :
    HasFDerivAt (zoom s t z) (boxScale s t) h :=
  (boxScale ..).hasFDerivAt.const_add z

section
variable {z : Hy (PS n)} {j : ℕ}

private def zoomDeriv (ρ δ : ℝ) (z : PS n) (f : PS n → E) (h : PS n) :
    PS n →L[ℝ] E :=
  (fderiv ℝ f (symZoom ρ δ z h)).comp (boxScale (brk z.2 ^ (-δ)) (brk z.2 ^ ρ))

theorem jet_zoom_succ
    (hd : Ev (∀ᶠ w in 𝓝 z, DifferentiableAt ℝ a w))
    (hv : ‖a z‖ ≲[b] brk z.2 ^ m)
    (hx : ∀ i, JetAt b j (brk z.2 ^ (m + δ)) (fun h => px i a (symZoom ρ δ z h)) 0)
    (hξ : ∀ i, JetAt b j (brk z.2 ^ (m - ρ)) (fun h => pξ i a (symZoom ρ δ z h)) 0) :
    JetAt b (j+1) (brk z.2 ^ m) (fun h => a (symZoom ρ δ z h)) 0 := by
  refine JetAt.of_hasFDerivAt (g := zoomDeriv ρ δ z a) (jetAt_phase_clm ?_)
    (by simpa only [symZoom_zero]) ?_
  · rintro (i|i)
    · have h := (hx i).const_smul (c := brk z.2 ^ (-δ)) .rfl
      simp only [← Real.rpow_add (brk_pos _), neg_add_eq_sub, add_sub_cancel_right] at h
      refine h.congr (.of_forall (.of_forall fun _ => ?_))
      simp only [zoomDeriv, ContinuousLinearMap.comp_apply, px, ← map_smul]
      simp [phaseVec, boxScale]
    · have h := (hξ i).const_smul (c := brk z.2 ^ ρ) .rfl
      simp only [← Real.rpow_add (brk_pos _), show ρ+(m-ρ) = m by abel] at h
      refine h.congr (.of_forall (.of_forall fun _ => ?_))
      simp only [zoomDeriv, ContinuousLinearMap.comp_apply, pξ, ← map_smul]
      simp [phaseVec, boxScale]
  · filter_upwards [hd] with i hd
    have ht : Tendsto (symZoom ρ δ z) (𝓝 0) (𝓝 z) := by
      simpa only [symZoom_zero] using (symZoom_cd (k := ∞)).continuous.tendsto 0
    filter_upwards [ht.eventually hd] with h hh
    exact hh.hasFDerivAt.comp _ (hasFDerivAt_zoom ..)

theorem jet_zoom_of_pzs
    (hd : Ev (ContDiffAt ℝ j a z))
    (h : ∀ t : List (PhaseDir n), t.length ≤ j →
      ‖pzs t a z‖ ≲[b] brk z.2 ^ (m + phaseOrder ρ δ t)) :
    JetAt b j (brk z.2 ^ m) (fun u => a (symZoom ρ δ z u)) 0 := by
  induction j generalizing a m with
  | zero =>
    apply JetAt.of_order_zero
    · filter_upwards [hd] with _ hd
      exact (show ContDiffAt ℝ 0 a (symZoom ρ δ z 0) by simpa [symZoom_zero] using hd).comp _
        symZoom_cd.contDiffAt
    · simpa [phaseOrder, pzs, symZoom_zero] using h [] le_rfl
  | succ j ih =>
    have step (d : PhaseDir n) :
        JetAt b j (brk z.2 ^ (m + phaseOrder ρ δ [d]))
          (fun u => pz d a (symZoom ρ δ z u)) 0 := by
      refine ih (hd.mono fun g => pz_cda g (by simp) d) fun t ht => ?_
      rw [add_right_comm, add_assoc, ← phaseOrder_append]
      simpa only [pzs_append, pzs] using h (t ++ [d]) (by simpa)
    refine jet_zoom_succ ?_ ?_ ?_ ?_
    · exact hd.mono fun g => (g.eventually (by simp)).mono fun _ hy =>
        hy.differentiableAt (by simp)
    · simpa [phaseOrder, pzs] using h [] (by simp)
    · intro i; simpa [phaseOrder, pz_inl] using step (.inl i)
    · intro i; simpa [phaseOrder, pz_inr, sub_eq_add_neg] using step (.inr i)

end

theorem SymOn.of_pzs
    (hp : P → Ev (∀ ξ, TPer fun x => a (x, ξ)))
    (hd : ∀ z : Hy (PS n), D z → ∀ j : ℕ, j ≤ k → Ev (ContDiffAt ℝ j a z))
    (h : ∀ z : Hy (PS n), D z → ∀ t : List (PhaseDir n), t.length ≤ k →
      ‖pzs t a z‖ ≲[b] brk z.2 ^ (m + phaseOrder ρ δ t)) :
    SymOn b P D ρ δ m k a where
  periodic := hp
  jetAt z hz j hj := jet_zoom_of_pzs (hd z hz j hj) (fun _ ht => h z hz _ (le_trans
    (by exact_mod_cast ht) hj))

theorem SymOn.pzs_bound (ha : SymOn b P D ρ δ m k a)
    (z : Hy (PS n)) (hz : D z) (t : List (PhaseDir n)) (ht : t.length ≤ k) :
    ‖pzs t a z‖ ≲[b] brk z.2 ^ (m + phaseOrder ρ δ t) :=
  (ha.pzs_of_le (k' := 0) t (by simpa)).valAt hz

/-! ## Expanding the iterated bracket

We index the summands by traces, recording on each step which of the four
terms and which coordinate. A trace distributes `2j` differentiations between
the two symbols and always gains `j * (ρ - δ)` in total.
-/

abbrev MixStep (n : ℕ) := Fin n × Fin 4

abbrev MixTrace (n j : ℕ) := Fin j → MixStep n

namespace MixStep

def coeff (u : MixStep n) (σ : Mix) : ℂ :=
  (![σ.s, σ.t, σ.u, σ.v] u.2 : ℝ) / Complex.I

def left (u : MixStep n) : List (PhaseDir n) :=
  ![[.inl u.1, .inr u.1], [.inr u.1], [.inl u.1], []] u.2

def right (u : MixStep n) : List (PhaseDir n) :=
  ![[], [.inl u.1], [.inr u.1], [.inl u.1, .inr u.1]] u.2

theorem lengths (u : MixStep n) : u.left.length + u.right.length = 2 := by
  rcases u with ⟨i, j⟩
  fin_cases j <;> rfl

theorem order (u : MixStep n) :
    phaseOrder ρ δ u.left + phaseOrder ρ δ u.right = δ - ρ := by
  rcases u with ⟨i, j⟩
  fin_cases j <;> simp [phaseOrder, left, right, sub_eq_add_neg, add_comm]

end MixStep

namespace MixTrace
variable {j : ℕ}

def left : {j : ℕ} → MixTrace n j → List (PhaseDir n)
  | 0, _ => []
  | _+1, t => (t 0).left ++ left (Fin.tail t)

def right : {j : ℕ} → MixTrace n j → List (PhaseDir n)
  | 0, _ => []
  | _+1, t => (t 0).right ++ right (Fin.tail t)

def coeff (t : MixTrace n j) (σ : Mix) : ℂ := ∏ i, (t i).coeff σ

theorem lengths (t : MixTrace n j) : t.left.length + t.right.length = 2*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [left, right, List.length_append, List.length_append, add_add_add_comm,
      MixStep.lengths, ih, add_comm, Nat.mul_succ]

theorem left_le (t : MixTrace n j) : t.left.length ≤ 2*j := by
  rw [← t.lengths]; exact Nat.le_add_right ..

theorem right_le (t : MixTrace n j) : t.right.length ≤ 2*j := by
  rw [← t.lengths]; exact Nat.le_add_left ..

theorem order (t : MixTrace n j) :
    phaseOrder ρ δ t.left + phaseOrder ρ δ t.right = j * (δ - ρ) := by
  induction j with
  | zero => simp [phaseOrder, left, right]
  | succ j ih =>
    rw [left, right, phaseOrder_append, phaseOrder_append, add_add_add_comm,
      MixStep.order, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

theorem coeff_succ (t : MixTrace n (j+1)) (σ : Mix) :
    t.coeff σ = (t 0).coeff σ * coeff (Fin.tail t) σ :=
  Fin.prod_univ_succ _

end MixTrace

section
variable {X : Type*} [AddCommMonoid X] [Module ℂ X]
variable (σ : Mix) (W : (PS n → E) → (PS n → F) → X)

theorem mixD_eq (f g) :
    mixD σ W f g = ∑ u : MixStep n, u.coeff σ • W (pzs u.left f) (pzs u.right g) := by
  rw [mixD, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fin.sum_univ_four]
  rfl

theorem mixIter_zero : mixIter σ 0 W = W := by rw [mixIter]; rfl

theorem mixIter_succ (j) : mixIter σ (j+1) W = mixIter σ j (mixD σ W) := by
  rw [mixIter, mixIter, Function.iterate_succ]; rfl

theorem mixIter_succ' (j) : mixIter σ (j+1) W = mixD σ (mixIter σ j W) := by
  rw [mixIter, mixIter, Function.iterate_succ']; rfl

theorem mixIter_eq (j) (f g) :
    mixIter σ j W f g = ∑ t : MixTrace n j, t.coeff σ • W (pzs t.left f) (pzs t.right g) := by
  induction j generalizing W with
  | zero =>
    rw [mixIter_zero, Fintype.sum_unique]
    simp [MixTrace.left, MixTrace.right, MixTrace.coeff, pzs]
  | succ j ih =>
    rw [mixIter_succ, ih, ← (Fin.consEquiv (fun _ : Fin (j+1) => MixStep n)).sum_comp]
    simp only [mixD_eq, Finset.smul_sum]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
    rw [smul_smul, mul_comm]
    simp only [MixTrace.coeff_succ, MixTrace.left, MixTrace.right, Fin.consEquiv_apply,
      Fin.cons_zero, pzs_append]
    rw [show Fin.tail ((Fin.consEquiv (fun _ => MixStep n)) (u, t)) = t from Fin.tail_cons _ _]

end

section
variable [Fintype I] [Fintype J] [Fintype K]

theorem mixTerm_eq (σ : Mix) (j) (f : MSym n J K) (g : MSym n I J) (z) :
    mixTerm σ j f g z = (j.factorial : ℂ)⁻¹ •
      ∑ t : MixTrace n j, t.coeff σ • (pzs t.left f z * pzs t.right g z) := by
  rw [mixTerm, mixIter_eq]

theorem mixTerm_zero (σ : Mix) (f : MSym n J K) (g : MSym n I J) :
    mixTerm σ 0 f g = fun z => f z * g z := by
  funext z
  simp [mixTerm, mixIter_zero]

variable {f : Hy (MSym n J K)} {g : Hy (MSym n I J)} {k' : ℕ∞}

theorem SymOn.mixTerm_of_le (hf : SymOn b P D ρ δ m k f)
    (hg : SymOn b P D ρ δ l k g) (σ : Mix) (j : ℕ) (hk : k' + 2*j ≤ k) :
    SymOn b P D ρ δ (m + l - j * (ρ - δ)) k' (mixTerm σ j f g) := by
  let r : Hy (MixTrace n j → MSym n I K) :=
    fun t z => t.coeff σ • (pzs t.left f z * pzs t.right g z)
  refine ((SymOn.sum_apply (s := Finset.univ) (f := r) (fun t _ => ?_)).const_smul
    (j.factorial : ℂ)⁻¹).congr (.of_forall (funext fun _ => (mixTerm_eq ..).symm))
  have h {q : ℕ} (hq : q ≤ 2*j) : k' + q ≤ k :=
    (add_le_add_right (by exact_mod_cast hq) _).trans hk
  refine (((hf.pzs_of_le _ (h t.left_le)).mat_mul
    (hg.pzs_of_le _ (h t.right_le))).const_smul (t.coeff σ)).cong_order ?_
  rw [add_add_add_comm, t.order]
  ring

protected theorem SymOn.mixTerm (hf : SymOn b P D ρ δ m ⊤ f)
    (hg : SymOn b P D ρ δ l ⊤ g) (σ : Mix) (j : ℕ) :
    SymOn b P D ρ δ (m + l - j * (ρ - δ)) ⊤ (mixTerm σ j f g) :=
  hf.mixTerm_of_le hg σ j le_top

theorem SymOn.pbracket_of_le (hf : SymOn b P D ρ δ m k f)
    (hg : SymOn b P D ρ δ l k g) (hk : k' + 1 ≤ k) :
    SymOn b P D ρ δ (m + l - (ρ - δ)) k' (pbracket f g) :=
  sum_apply (f := fun i z => pξ i f z * px i g z - px i f z * pξ i g z)
    (s := Finset.univ) fun i _ =>
      (((hf.pξ_of_le i hk).mat_mul (hg.px_of_le i hk)).cong_order (by ring)).sub
        (((hf.px_of_le i hk).mat_mul (hg.pξ_of_le i hk)).cong_order (by ring))

protected theorem SymOn.pbracket (hf : SymOn b P D ρ δ m ⊤ f)
    (hg : SymOn b P D ρ δ l ⊤ g) :
    SymOn b P D ρ δ (m + l - (ρ - δ)) ⊤ (pbracket f g) :=
  hf.pbracket_of_le hg le_top

end

section
variable [Fintype I] [Fintype J] [Fintype K]
variable {f : MSym n J K} {g : MSym n I J}

theorem tper_xy_mixTerm (hf : ∀ ξ, TPer fun x => f (x, ξ)) (hg : ∀ ξ, TPer fun x => g (x, ξ))
    (σ : Mix) (j : ℕ) : ∀ ξ, TPer fun x => mixTerm σ j f g (x, ξ) := by
  intro ξ x k
  simp only [mixTerm_eq]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by
    rw [show pzs t.left f _ = _ from tper_xy_pzs hf _ ξ x k,
        show pzs t.right g _ = _ from tper_xy_pzs hg _ ξ x k]

theorem mixTerm_cd {k k' : ℕ∞ω} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (σ : Mix) (j : ℕ) (hk : k' + 2*j ≤ k) : ContDiff ℝ k' (mixTerm σ j f g) := by
  have h {q : ℕ} (hq : q ≤ 2*j) : k' + q ≤ k :=
    (add_le_add_right (by exact_mod_cast hq) _).trans hk
  rw [funext (mixTerm_eq σ j f g)]
  apply ContDiff.const_smul
  refine ContDiff.sum fun t _ => ?_
  apply ContDiff.const_smul
  have hl : ContDiff ℝ k' (fun z i a => pzs t.left f z i a) := pzs_cd hf _ (h t.left_le)
  have hr : ContDiff ℝ k' (fun z a j => pzs t.right g z a j) := pzs_cd hg _ (h t.right_le)
  change ContDiff ℝ k' (fun z i j => ∑ a, pzs t.left f z i a * pzs t.right g z a j)
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ContDiff.sum fun a _ =>
    (contDiff_pi.mp (contDiff_pi.mp hl i) a).mul (contDiff_pi.mp (contDiff_pi.mp hr a) j)

end

section
variable [Fintype I] [Fintype J] [Fintype K]
variable (f : MSym n J K) (g : MSym n I J)

theorem mixTerm_one (σ : Mix) (z) :
    mixTerm σ 1 f g z = mixD σ (fun a c => a z * c z) f g := by
  rw [mixTerm, mixIter_succ, mixIter_zero]
  simp

theorem mixTerm_one_weyl :
    mixTerm (.comp (1/2) (1/2) (1/2)) 1 f g =
      (2 * Complex.I)⁻¹ • pbracket f g := by
  funext z
  rw [mixTerm_one, mixD, Pi.smul_apply, pbracket, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Mix.comp, show (1:ℝ) - 1/2 = 1/2 by norm_num, sub_self]
  simp [neg_div, sub_eq_add_neg, mul_comm Complex.I]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
