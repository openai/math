module

public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAndSupportConstructions
public import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Chain

/-!
# A jet tariff allowing finitely many full-scale derivatives

Auxiliary to Paper III support kernels and calibration (`Moments`).
Input width in time may be arbitrarily narrow, even zero. For composing
with kernels we routinely need *both* actual derivatives and full jet
bounds. `Charge` asks for the full jet **through** a list of extra
derivatives; distinct slots can have distinct directions. Used here with
at most two slots.

`Charge.after_raw` is the main estimate. Because each extra slot is used
at most once, the cost only has degree the number of extra slots.
`Fan` packages the step directions, a distinguished derivative
(typically time), and one optional extra slot set.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Moments
open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

open Filter
open scoped Topology

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable {X₀ Y₀ Z₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] [Model Z Z₀]

/-- Slots cons-on nearest to the function. -/
def Strings (P : Set X) : List (Set X) → List X → Prop
  | [], w => ∀ v ∈ w, v ∈ P
  | E :: D, w => Strings P D w ∨
      ∃ v ∈ E, ∃ us, Strings P D us ∧ w = us ++ [v]

structure Charge (P : Set X) (D : List (Set X)) (f : X → Y) (x : X) (A : ℝ) : Prop where
  reg : RegularAt f x
  bound : ∀ w, Strings P D w → ‖cds univ w f x‖ ≤ A

namespace Charge

variable {P : Set X} {D : List (Set X)} {E : Set X}
  {f g : X → Y} {x : X} {A B : ℝ}

theorem nil (hf : JetBound P f x A) : Charge P [] f x A := ⟨hf.reg, hf.bound⟩

theorem pop (hf : Charge P (E :: D) f x A) : Charge P D f x A :=
  ⟨hf.reg, fun w hw => hf.bound w (.inl hw)⟩

theorem derive (hf : Charge P (E :: D) f x A) {v} (hv : v ∈ E) :
    Charge P D (dirDerivWithin univ v f) x A := by
  refine ⟨hf.reg.cd v, fun w hw => ?_⟩
  rw [← cds_singleton, ← cds_append]
  exact hf.bound _ (.inr ⟨v, hv, w, hw, rfl⟩)

theorem push (hf : Charge P D f x A) (h : ∀ v ∈ E, Charge P D (dirDerivWithin univ v f) x A) :
    Charge P (E :: D) f x A := by
  refine ⟨hf.reg, ?_⟩
  rintro w (hw | ⟨v, hv, u, hu, rfl⟩)
  · exact hf.bound _ hw
  rw [cds_append, cds_singleton]
  exact (h v hv).bound _ hu

theorem jet (hf : Charge P D f x A) : JetBound P f x A := by
  induction D with
  | nil => exact ⟨hf.reg, hf.bound⟩
  | cons _ _ ih => exact ih hf.pop

theorem norm (hf : Charge P D f x A) : ‖f x‖ ≤ A := hf.jet.norm

theorem nonneg (hf : Charge P D f x A) : 0 ≤ A := hf.jet.nonneg

theorem mono (hf : Charge P D f x A) (h : A ≤ B) : Charge P D f x B :=
  ⟨hf.reg, fun w hw => (hf.bound w hw).trans h⟩

theorem congr (hf : Charge P D f x A) (h : g =ᶠ[𝓝 x] f) : Charge P D g x A := by
  refine ⟨hf.reg.congr h, fun w hw => ?_⟩
  rw [cds_congr_nhds h]
  exact hf.bound w hw

theorem const (c : Y) : Charge P D (fun _ => c) x ‖c‖ := by
  refine ⟨.const _, fun w _ => ?_⟩
  rcases eq_or_ne w [] with rfl | hw
  · exact le_rfl
  rw [cds_const _ hw, norm_zero]
  exact norm_nonneg _

-- Linear operations, following Scales.Col.Jet.

section
variable {f : X → Y} {g : X → Z}

theorem prod (hf : Charge P D f x A) (hg : Charge P D g x B) :
    Charge P D (fun y => (f y, g y)) x (max A B) := by
  refine ⟨hf.reg.prod hg.reg, fun vs hv => ?_⟩
  rw [hf.reg.cdr.cds_prod hg.reg.cdr, Prod.norm_def]
  exact max_le_max (hf.bound _ hv) (hg.bound _ hv)

theorem fst {f : X → Y × Z} (hf : Charge P D f x A) :
    Charge P D (fun y => (f y).1) x A := by
  refine ⟨hf.reg.fst, fun vs hv => ?_⟩
  rw [hf.reg.cdr.cds_fst]
  exact (norm_fst_le _).trans (hf.bound _ hv)

theorem snd {f : X → Y × Z} (hf : Charge P D f x A) :
    Charge P D (fun y => (f y).2) x A := by
  refine ⟨hf.reg.snd, fun vs hv => ?_⟩
  rw [hf.reg.cdr.cds_snd]
  exact (norm_snd_le _).trans (hf.bound _ hv)
end

section
variable {ι : Type} {H : ι → Type} {H₀ : ι → ℕ → Type} [∀ j, Model (H j) (H₀ j)]
variable [Fintype ι] [∀ j, NormedAddCommGroup (H j)] [∀ j, NormedSpace 𝓡 (H j)]
variable {f : X → ∀ j, H j}

theorem pi (h : 0 ≤ A) (hf : ∀ j, Charge P D (fun y => f y j) x A) :
    Charge P D (fun y j => f y j) x A := by
  have hr : RegularAt f x := .pi fun j => (hf j).reg
  refine ⟨hr, fun vs hv => (pi_norm_le_iff_of_nonneg h).mpr fun j => ?_⟩
  rw [← hr.cdr.cds_apply]
  exact (hf j).bound _ hv

theorem apply (hf : Charge P D f x A) (j : ι) : Charge P D (fun y => f y j) x A := by
  refine ⟨hf.reg.apply j, fun vs hv => ?_⟩
  rw [hf.reg.cdr.cds_apply]
  exact (norm_le_pi_norm ..).trans (hf.bound _ hv)
end

variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]

section
variable {f g : X → Y}

theorem add (hf : Charge P D f x A) (hg : Charge P D g x B) :
    Charge P D (fun y => f y + g y) x (max A B) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine ⟨hf.reg.add hg.reg, fun vs hv => ?_⟩
  rw [hf.reg.cdr.cds_add hg.reg.cdr]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (hf.bound _ hv) (hg.bound _ hv))

theorem neg (hf : Charge P D f x A) : Charge P D (fun y => -f y) x A := by
  refine ⟨hf.reg.neg, fun vs hv => ?_⟩
  rw [hf.reg.cdr.cds_neg, norm_neg]
  exact hf.bound _ hv

theorem sub (hf : Charge P D f x A) (hg : Charge P D g x B) :
    Charge P D (fun y => f y - g y) x (max A B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type} {s : Finset ι} {F : ι → X → Y} (h : 0 ≤ A)
    (hf : ∀ i ∈ s, Charge P D (F i) x A) : Charge P D (fun y => ∑ i ∈ s, F i y) x A := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction _ (fun f => Charge P D f x A)
    (fun _ _ hf hg => (hf.add hg).mono (max_self _).le)
    ((Charge.const 0).mono (by simpa)) hf

theorem clm [FiniteDimensional 𝓡 Y] (hf : Charge P D f x A) (L : Y →L[𝓡] Z) :
    Charge P D (fun y => L (f y)) x (‖L‖ * A) := by
  refine ⟨hf.reg.clm L, fun vs hv => ?_⟩
  rw [hf.reg.cdr.cds_clm]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.bound _ hv) (norm_nonneg _))

end

theorem smul {f : X → 𝓡} (hf : Charge P D f x A) (hg : Charge P D g x B) :
    Charge P D (fun y => f y • g y) x (A * B) := by
  induction D generalizing f g with
  | nil => exact .nil (hf.jet.smul hg.jet)
  | cons E D ih =>
    refine push (ih hf.pop hg.pop) fun v hv => ?_
    refine (((ih (hf.derive hv) hg.pop).add (ih hf.pop (hg.derive hv))).mono (max_self _).le).congr ?_
    filter_upwards [hf.reg.eventually, hg.reg.eventually] with y hfy hgy
    exact hfy.cdr.dirDerivWithin_smul hgy.cdr v

theorem mul {f g : X → 𝓡} (hf : Charge P D f x A) (hg : Charge P D g x B) :
    Charge P D (fun y => f y * g y) x (A * B) := hf.smul hg

end Charge

theorem Charge.after_raw [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]
    {P D} {f : X → Y} {g : Y → Z} {x A B r}
    (hf : Charge P D f x A) (hg : JetBound (steps r) g (f x) B) (hr : 0 < r)
    (ha : r ≤ A) (hm : PositiveOrderJetBound P f x (steps r)) :
    Charge P D (fun y => g (f y)) x ((A / r) ^ D.length * B) := by
  have hp := hr.trans_le ha
  induction D generalizing Y Y₀ with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul]
    exact .nil (hg.comp hm)
  | cons E D ih =>
    have hb := hg.nonneg
    refine Charge.push ((ih hf.pop hg hm).mono (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ((one_le_div hr).mpr ha) (by simp)) hb)) fun v hv => ?_
    -- Lift to tangent data after discounting one extra slot.
    obtain ⟨c, hc⟩ := exists_norm_col_eq (div_pos hr hp)
    let d y := c • dirDerivWithin univ v f y
    have hd : Charge P D d x r :=
      ((Charge.const c).smul (hf.derive hv)).mono (by rw [hc, div_mul_cancel₀ _ hp.ne'])
    have hg' : JetBound (steps r ×ˢ steps r) (cdir g) (f x, d x) B := by
      have : IsUltrametricDist Z := ModelVectorSpace.ultraDist
      refine ⟨hg.reg.cdir _, fun vs hv => cds_cdir_mem (R := {z | ‖z‖ ≤ B}) hg.reg
        (fun _ h _ h' => um_add h h') hd.norm vs hv
          (fun _ hw _ _ _ => hg.bound _ hw)⟩
    have hz : (steps r : Set (Y × Y)) = steps r ×ˢ steps r := by
      ext; simp [steps, Prod.norm_def]
    have h := ih ((hf.pop.prod hd).mono (max_le le_rfl ha)) (hz ▸ hg') (hz ▸ hm.prod hd.jet.map)
    rw [List.length_cons, pow_succ', mul_assoc]
    refine (((Charge.const c⁻¹).smul h).mono (by rw [norm_inv, hc, inv_div])).congr ?_
    filter_upwards [hf.reg.eventually, hf.reg.diff.continuousAt.eventually hg.reg.eventually]
      with z hfz hgz
    rw [hgz.cdr.dirDerivWithin_after hfz.cdr, cdir]
    dsimp [d]
    rw [dirDerivWithin_smul_dir, inv_smul_smul₀ (norm_pos_iff.mp (hc.symm ▸ div_pos hr hp))]

structure Fan (X : Type) where
  step : Set X
  e : X
  slot : Set X

def Fan.slots (F : Fan X) := [F.slot, {F.e}]

/-- Charges jet, derivative in distinguished direction,
slot derivatives, distinguished derivatives of slot derivatives. -/
abbrev Pay (F : Fan X) (f : X → Y) (x : X) (A : ℝ) :=
  Charge F.step F.slots f x A

/-- Steps test like linear combinations of the distinguished and slot
directions with coefficients of norm at most `μ`. -/
def Fan.Tiny (F : Fan X) (μ : ℝ) : Prop :=
  ∀ {T : Type} [NormedAddCommGroup T] [NormedSpace 𝓡 T] [IsUltrametricDist T]
    (L : X →L[𝓡] T) {C : ℝ},
    ‖L F.e‖ ≤ C → (∀ u ∈ F.slot, ‖L u‖ ≤ C) → ∀ v ∈ F.step, ‖L v‖ ≤ μ * C

variable {F : Fan X} {f : X → Y} {x : X} {A : ℝ}

theorem Charge.dot (hf : Pay F f x A) : JetBound F.step (dirDerivWithin univ F.e f) x A :=
  (hf.pop.derive (mem_singleton _)).jet

theorem Charge.paid {d : Prop} (hf : Pay F f x A) (h : d → F.e ∈ F.slot) :
    Paid d F.step F.e f x A :=
  ⟨hf.jet, hf.dot, fun hd => ((hf.derive (h hd)).derive (mem_singleton _)).jet⟩

theorem Charge.map [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
    {μ} (hf : Pay F f x A) (ht : F.Tiny μ) :
    PositiveOrderJetBound F.step f x (steps (μ * A)) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine ⟨hf.reg, ?_⟩
  rintro (_ | ⟨v, w⟩) hv hn
  · exact (hn rfl).elim
  let L := fderivWithin 𝓡 (cds univ w f) univ x
  have h (u) (hj : JetBound F.step (dirDerivWithin univ u f) x A) : ‖L u‖ ≤ A := by
    change ‖cds univ ([u] ++ w) f x‖ ≤ A
    rw [hf.reg.cds_perm List.perm_append_comm, cds_append]
    exact hj.bound w fun i hi => hv i (List.mem_cons_of_mem _ hi)
  exact ht L (h _ hf.dot) (fun u hu => h u (hf.derive hu).jet) v (hv v (by simp))

theorem Charge.after
    [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀] {g : Y → Z} {B r μ}
    (hf : Pay F f x A) (ht : F.Tiny μ) (hg : JetBound (steps r) g (f x) B)
    (hr : 0 < r) (ha : r ≤ A) (hm : μ * A ≤ r) :
    Pay F (fun y => g (f y)) x ((A / r) ^ 2 * B) :=
  hf.after_raw hg hr ha ((hf.map ht).mono fun _ hu => le_trans hu hm)

theorem Charge.after_shift [FiniteDimensional 𝓡 Y]
    [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
      [ModelVectorSpace Z Z₀] {g : Y → Z} {B r μ} {c : Y}
    (hf : Pay F (fun y => f y - c) x A) (ht : F.Tiny μ) (hg : JetBound (steps r) g (f x) B)
    (hr : 0 < r) (ha : r ≤ A) (hm : μ * A ≤ r) :
    Pay F (fun y => g (f y)) x ((A / r) ^ 2 * B) := by
  have he (z : X) : c + (f z - c) = f z := by abel
  have hc : JetBound (steps r) (fun z => g (c + z)) (f x - c) B :=
    JetBound.comp_affine c (ContinuousLinearMap.id _ _)
      (by simpa only [ContinuousLinearMap.id_apply, he] using hg) fun _ => id
  simpa only [he] using hf.after ht hc hr ha hm

omit [Scale] in
private theorem strings_map {U V : Type} {p : U → V} {P Q} {D : List (Set U)} {D' w}
    (h : Strings P D w) (hp : MapsTo p P Q) (hd : List.Forall₂ (MapsTo p) D D') :
    Strings Q D' (w.map p) := by
  induction hd generalizing w with
  | nil =>
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact hp (h u hu)
  | cons he _ ih =>
    rcases h with h | ⟨v, hv, u, hu, rfl⟩
    · exact .inl (ih h)
    · exact .inr ⟨_, he hv, _, ih hu, List.map_append⟩

theorem Charge.pull_affine [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]
    {G : Fan Y} (a : Y) (L : X →L[𝓡] Y) {g : Y → Z}
    (hg : Pay G g (a + L x) A) (hp : MapsTo L F.step G.step)
    (he : L F.e = G.e) (hd : MapsTo L F.slot G.slot) :
    Pay F (fun y => g (a + L y)) x A := by
  refine ⟨hg.reg.comp (f := fun y => a + L y) ((RegularAt.const a).add (.clm .id L)), fun w hw => ?_⟩
  rw [hg.reg.cdr.cds_comp_affine a L]
  exact hg.bound _ (strings_map hw hp (.cons hd (.cons (by simpa) .nil)))

theorem Charge.pull [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]
    {G : Fan Y} (L : X →L[𝓡] Y) {g : Y → Z}
    (hg : Pay G g (L x) A) (hp : MapsTo L F.step G.step)
    (he : L F.e = G.e) (hd : MapsTo L F.slot G.slot) :
    Pay F (fun y => g (L y)) x A := by
  rw [← zero_add (L x)] at hg
  simpa only [zero_add] using hg.pull_affine 0 L hp he hd

theorem Charge.single {P e} (hj : JetBound P f x A) (hd : JetBound P (dirDerivWithin univ e f) x A) :
    Charge P [{e}] f x A :=
  (Charge.nil hj).push (by rintro _ rfl; exact .nil hd)

structure Fan.Unit (F : Fan X) : Prop where
  step : F.step ⊆ steps 1
  axis : ‖F.e‖ ≤ 1
  slot : F.slot ⊆ steps 1

theorem Fan.Unit.centered [ModelVectorSpace X X₀] (h : F.Unit) : Pay F (fun y => y - x) x 1 := by
  have he (v : X) : dirDerivWithin univ v (fun y => y - x) = fun _ => v := by
    funext y
    rw [dirDerivWithin_sub_const, dirDerivWithin_id_univ]
  refine Charge.push (.single ?_ ?_) ?_
  · refine JetBound.of_dirDerivWithin (.sub .id (.const x)) (by simp) fun v hv => ?_
    rw [he]
    exact .const_of (h.step hv)
  · rw [he]
    exact .const_of h.axis
  · intro v hv
    rw [he]
    exact (Charge.const v).mono (h.slot hv)

theorem Charge.unshift [ModelVectorSpace Y Y₀] {c : Y} {B} (hf : Pay F (fun y => f y - c) x A)
    (ha : A ≤ B) (hc : ‖c‖ ≤ B) : Pay F f x B := by
  simpa only [sub_add_cancel] using (hf.add (.const c)).mono (max_le ha hc)

/-- The time-only fan. Slot set always includes zero, making projections easier. -/
def tick (d : Prop) (a : ℝ) : Fan 𝓡 :=
  ⟨steps a, 1, {v | v = 0 ∨ d ∧ v = 1}⟩

/-- Spacetime with spatial first derivatives, optionally second time derivative. -/
def dial (d : Prop) (a : ℝ) (S : Set X) : Fan (𝓡 × X) where
  step := steps a ×ˢ S
  e := (1, 0)
  slot := {p | (p.1 = 0 ∧ ‖p.2‖ ≤ 1) ∨ (d ∧ p = (1, 0))}

theorem Paid.to_fan {d : Prop}
    (h : Paid d F.step F.e f x A) (hs : F.slot ⊆ {v | v = 0 ∨ d ∧ v = F.e}) : Pay F f x A := by
  refine Charge.push (.single h.jet h.dot) fun v hv => ?_
  rcases hs hv with rfl | ⟨hd, rfl⟩
  · rw [show dirDerivWithin univ 0 f = fun _ => 0 from funext fun _ => dirDerivWithin_zero_dir ..]
    exact (Charge.const 0).mono (by simpa using h.jet.nonneg)
  exact .single h.dot (h.ddot hd)

theorem tick_paid {d : Prop} {t a} {f : 𝓡 → Y}
    (h : Pay (tick d a) f t A) : Paid d (steps a) 1 f t A :=
  h.paid (fun h => .inr ⟨h, rfl⟩)

theorem dial_paid {d : Prop} {x a} {S : Set X} {f : 𝓡 × X → Y}
    (h : Pay (dial d a S) f x A) : Paid d (steps a ×ˢ S) (1, 0) f x A :=
  h.paid (fun h => .inr ⟨h, rfl⟩)

theorem tick_unit {d : Prop} {a} (ha : a ≤ 1) : (tick d a).Unit where
  step _ hv := le_trans hv ha
  axis := norm_one.le
  slot := by
    rintro _ (rfl | ⟨_, rfl⟩) <;> simp [steps]

theorem tick_tiny {d : Prop} {a μ} (ha : a ≤ μ) : (tick d a).Tiny μ := by
  intro _ _ _ _ L C h _ v hv
  have hv' : ‖v‖ ≤ μ := le_trans hv ha
  rw [← smul_eq_mul v (1 : 𝓡) |>.trans (mul_one v), map_smul, norm_smul]
  exact mul_le_mul hv' h (norm_nonneg _) ((norm_nonneg _).trans hv')

omit [NormedSpace 𝓡 X] [Model X X₀] in
theorem dial_unit {d : Prop} {a} {S : Set X} (ha : a ≤ 1) (hs : S ⊆ steps 1) :
    (dial d a S).Unit := by
  have he : ‖((1, 0) : 𝓡 × X)‖ ≤ 1 := by simp [Prod.norm_def]
  refine ⟨fun _ hv => max_le (le_trans hv.1 ha) (hs hv.2), he, ?_⟩
  rintro v (⟨h, h'⟩ | ⟨_, rfl⟩)
  · exact max_le (by simp [h]) h'
  · exact he

omit [Model X X₀] in
theorem dial_tiny {d : Prop} {a μ} {S : Set X} (hμ : 0 < μ) (ha : a ≤ μ) (hs : S ⊆ steps μ) :
    (dial d a S).Tiny μ := by
  obtain ⟨r, hr⟩ := exists_norm_col_eq hμ
  intro _ _ _ _ L C he hd v hv
  have eq : v = v.1 • (1, 0) + r • (0, r⁻¹ • v.2) := by
    ext <;> simp [smul_inv_smul₀ (norm_pos_iff.mp (hr.symm ▸ hμ))]
  rw [eq, map_add, map_smul, map_smul]
  apply um_add
  · rw [norm_smul]; exact mul_le_mul (le_trans hv.1 ha) he (norm_nonneg _) hμ.le
  rw [norm_smul, hr]
  refine mul_le_mul_of_nonneg_left (hd _ (.inl ⟨rfl, ?_⟩)) hμ.le
  dsimp only
  rw [norm_smul, norm_inv, hr, inv_mul_le_iff₀ hμ, mul_one]
  exact hs hv.2

theorem Paid.pay {d : Prop} {t a} {f : 𝓡 → Y}
    (h : Paid d (steps a) 1 f t A) : Pay (tick d a) f t A := h.to_fan Subset.rfl

theorem Paid.clock [ModelVectorSpace X X₀] {d : Prop} {t a} {S : Set X} {f : 𝓡 × X → Y}
    (h : Paid d (steps a ×ˢ S) (1, 0) f (t, x) A) (hs : 0 ∈ S) :
    Pay (tick d a) (fun v => f (v, x)) t A := by
  let G : Fan (𝓡 × X) := ⟨steps a ×ˢ S, (1, 0), {v | v = 0 ∨ d ∧ v = (1, 0)}⟩
  let L := ContinuousLinearMap.inl 𝓡 𝓡 X
  have he (v) : (0, x) + L v = (v, x) := by ext <;> simp [L]
  rw [show (fun v => f (v, x)) = (fun v => f ((0, x) + L v)) from funext fun v => by rw [he]]
  refine Charge.pull_affine (G := G) _ _ ?_ (fun _ hv => ⟨hv, hs⟩) rfl ?_
  · rw [he]; exact h.to_fan Subset.rfl
  · rintro v (rfl | ⟨hd, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨hd, rfl⟩

theorem Charge.extend [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    {d : Prop} {t a} {S : Set X} {f : 𝓡 → Y} (hf : Pay (tick d a) f t A) :
    Pay (dial d a S) (fun p => f p.1) (t, x) A := by
  refine hf.pull (F := dial d a S) (x := (t, x))
    (ContinuousLinearMap.fst ..) (fun _ hv => hv.1) rfl ?_
  rintro v (⟨hv, _⟩ | ⟨hd, rfl⟩)
  · exact .inl hv
  · exact .inr ⟨hd, rfl⟩

theorem Charge.zero {A F} {f : X → Y} {x}
    (hz : f =ᶠ[𝓝 x] fun _ => 0) (ha : 0 ≤ A) : Pay F f x A :=
  ((Charge.const 0).mono (norm_zero.trans_le ha)).congr hz

theorem Charge.dotProduct {A C F} {f g : X → AsymptoticVector3} {x}
    (hf : Pay F f x A) (hg : Pay F g x C) :
    Pay F (fun y => f y ⬝ᵥ g y) x (A * C) :=
  .sum (mul_nonneg hf.nonneg hg.nonneg) fun i _ => (hf.apply i).mul (hg.apply i)

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes
