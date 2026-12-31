module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeBell
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Central time rings API

* Pointwise algebra.
* The `BellTheory` contract for the periodic time integration
  operators, and regularity under motions and differentiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Echo Wave

section

variable [Request] [Design] [Block] [Loom]

variable {A S B T : Type} [Prices A] [Arcs A] [Reps A S] [Prices B] [Arcs B] [Reps B T]
variable {P : Plan} {v w : ℝ} {X R : Type} [Reps X R] {F : Family X}
variable {ι : Type} {C U : ι → Type} [∀ i, Prices (C i)] [∀ i, Arcs (C i)]
  [∀ i, Reps (C i) (U i)]

namespace Bell

theorem pair {f : K → A} {g : K → B}
    (h : Bell P v f) (k : Bell P v g) :
    Bell P v (fun t => (f t, g t)) where
  price t := (h.price t).pair (k.price t)
  lifts := h.lifts.pair k.lifts
  hol t := (h.hol t).pair (k.hol t)
  period t j hj := by rw [h.period t j hj, k.period t j hj]

theorem fst {f : K → A × B}
    (h : Bell P v f) :
    Bell P v (fun t => (f t).1) where
  price t := (h.price t).fst
  lifts := h.lifts.fst
  hol t := (h.hol t).fst
  period t j hj := by rw [h.period t j hj]

theorem snd {f : K → A × B}
    (h : Bell P v f) :
    Bell P v (fun t => (f t).2) where
  price t := (h.price t).snd
  lifts := h.lifts.snd
  hol t := (h.hol t).snd
  period t j hj := by rw [h.period t j hj]

theorem apply {f : K → (i : ι) → C i}
    (h : Bell P v f) (i : ι) :
    Bell P v (fun t => f t i) where
  price t := (h.price t).apply i
  lifts := h.lifts.apply i
  hol t := (h.hol t).apply i
  period t j hj := by rw [h.period t j hj]

theorem pi {f : K → (i : ι) → C i}
    (h : ∀ i, Bell P v (fun t => f t i)) :
    Bell P v f where
  price t i := (h i).price t
  lifts := .pi fun i => (h i).lifts
  hol t _ a b i := (h i).hol t a b
  period t j hj := funext (fun i => (h i).period t j hj)

theorem zero [AddCommGroup A] [PriceGroup A] :
    Bell P v (fun _ => (0 : A)) :=
  .const .zero

variable [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem add {f : K → A} {g : K → A}
    (h : Bell P v f) (k : Bell P v g) :
    Bell P v (fun t => f t + g t) where
  price t := (h.price t).add (k.price t)
  lifts := h.lifts.add k.lifts
  hol t := (h.hol t).add (k.hol t)
  period t j hj := by rw [h.period t j hj, k.period t j hj]

theorem sub {f : K → A} {g : K → A}
    (h : Bell P v f) (k : Bell P v g) :
    Bell P v (fun t => f t - g t) where
  price t := (h.price t).sub (k.price t)
  lifts := h.lifts.sub k.lifts
  hol t := (h.hol t).sub (k.hol t)
  period t j hj := by rw [h.period t j hj, k.period t j hj]

theorem neg {f : K → A}
    (h : Bell P v f) :
    Bell P v (fun t => -f t) where
  price t := (h.price t).neg
  lifts := h.lifts.neg
  hol t := (h.hol t).neg
  period t j hj := by rw [h.period t j hj]

theorem smul {f : K → K} {g : K → A}
    (h : Bell P v f) (k : Bell P w g) :
    Bell P (v+w) (fun t => f t • g t) where
  price t := (h.price t).smul (k.price t)
  lifts := h.lifts.smul k.lifts
  hol t := (h.hol t).smul (k.hol t)
  period t j hj := by rw [h.period t j hj, k.period t j hj]

theorem mul {f g : K → K} (h : Bell P v f) (k : Bell P w g) :
    Bell P (v+w) (fun t => f t * g t) :=
  h.smul k

theorem sum {s : Finset ι} {f : ι → K → A}
    (h : ∀ i ∈ s, Bell P v (f i)) :
    Bell P v (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact .zero
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h _ (Finset.mem_insert_self ..)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem coord_iff {f : K → A} :
    Bell P v f ↔ ∀ i, Bell P v (fun t => Cart.coord (f t) i) :=
  ⟨fun h i =>
    { price := fun t => Cart.price_iff.mp (h.price t) i
      lifts := LiftsOn.coord_iff.mp h.lifts i
      hol := fun t _ a b => Cart.arc_iff.mp (h.hol t a b) i
      period := fun t j hj => by rw [h.period t j hj] },
    fun h =>
    { price := fun t => Cart.price_iff.mpr fun i => (h i).price t
      lifts := LiftsOn.coord_iff.mpr fun i => (h i).lifts
      hol := fun t _ a b => Cart.arc_iff.mpr fun i => (h i).hol t a b
      period := fun t j hj =>
        Cart.coord.injective (funext fun i => (h i).period t j hj) }⟩

end Bell

namespace Rings

theorem pair {f : X → K → A} {g : X → K → B}
    (h : Rings F v f) (k : Rings F v g) :
    Rings F v (fun x t => (f x t, g x t)) where
  bell x hx := (h.bell x hx).pair (k.bell x hx)
  lifts := h.lifts.pair k.lifts
  arc hp t := (h.arc hp t).pair (k.arc hp t)

theorem fst {f : X → K → A × B}
    (h : Rings F v f) :
    Rings F v (fun x t => (f x t).1) where
  bell x hx := (h.bell x hx).fst
  lifts := h.lifts.fst
  arc hp t := (h.arc hp t).fst

theorem snd {f : X → K → A × B}
    (h : Rings F v f) :
    Rings F v (fun x t => (f x t).2) where
  bell x hx := (h.bell x hx).snd
  lifts := h.lifts.snd
  arc hp t := (h.arc hp t).snd

theorem apply {f : X → K → (i : ι) → C i}
    (h : Rings F v f) (i : ι) :
    Rings F v (fun x t => f x t i) where
  bell x hx := (h.bell x hx).apply i
  lifts := h.lifts.apply i
  arc hp t := (h.arc hp t).apply i

theorem pi {f : X → K → (i : ι) → C i}
    (h : ∀ i, Rings F v (fun x t => f x t i)) :
    Rings F v f where
  bell x hx := .pi (fun i => (h i).bell x hx)
  lifts := .pi fun i => (h i).lifts
  arc hp t i := (h i).arc hp t

theorem zero [AddCommGroup A] [PriceGroup A] :
    Rings F v (fun _ _ => (0 : A)) :=
  .const .zero

variable [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem add {f : X → K → A} {g : X → K → A}
    (h : Rings F v f) (k : Rings F v g) :
    Rings F v (fun x t => f x t + g x t) where
  bell x hx := (h.bell x hx).add (k.bell x hx)
  lifts := h.lifts.add k.lifts
  arc hp t := (h.arc hp t).add (k.arc hp t)

theorem sub {f : X → K → A} {g : X → K → A}
    (h : Rings F v f) (k : Rings F v g) :
    Rings F v (fun x t => f x t - g x t) where
  bell x hx := (h.bell x hx).sub (k.bell x hx)
  lifts := h.lifts.sub k.lifts
  arc hp t := (h.arc hp t).sub (k.arc hp t)

theorem neg {f : X → K → A}
    (h : Rings F v f) :
    Rings F v (fun x t => -f x t) where
  bell x hx := (h.bell x hx).neg
  lifts := h.lifts.neg
  arc hp t := (h.arc hp t).neg

theorem smul {f : X → K → K} {g : X → K → A}
    (h : Rings F v f) (k : Rings F w g) :
    Rings F (v+w) (fun x t => f x t • g x t) where
  bell x hx := (h.bell x hx).smul (k.bell x hx)
  lifts := h.lifts.smul k.lifts
  arc hp t := (h.arc hp t).smul (k.arc hp t)

theorem mul {f g : X → K → K} (h : Rings F v f) (k : Rings F w g) :
    Rings F (v+w) (fun x t => f x t * g x t) :=
  h.smul k

theorem sum {s : Finset ι} {f : ι → X → K → A}
    (h : ∀ i ∈ s, Rings F v (f i)) :
    Rings F v (fun x t => ∑ i ∈ s, f i x t) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact .zero
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h _ (Finset.mem_insert_self ..)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem coord_iff {f : X → K → A} :
    Rings F v f ↔ ∀ i, Rings F v (fun x t => Cart.coord (f x t) i) :=
  ⟨fun h i =>
    { bell := fun x hx => Bell.coord_iff.mp (h.bell x hx) i
      lifts := LiftsOn.coord_iff.mp h.lifts i
      arc := fun hp t => Cart.arc_iff.mp (h.arc hp t) i },
    fun h =>
    { bell := fun x hx => Bell.coord_iff.mpr fun i => (h i).bell x hx
      lifts := LiftsOn.coord_iff.mpr fun i => (h i).lifts
      arc := fun hp t => Cart.arc_iff.mpr fun i => (h i).arc hp t }⟩

end Rings

theorem Rings.congr {f g : X → K → A}
    (h : Rings F v f) (hF : F.Valid) (hfg : ∀ x ∈ F.dom, ∀ t, f x t = g x t) :
    Rings F v g where
  bell x hx := (funext (hfg x hx)) ▸ h.bell x hx
  lifts := h.lifts.congr (fun _ hx => hfg _ hx.1 _)
  arc hp t := (h.arc hp t).congr (fun _ hx => hfg _ (hF.mapsTo hp hx) _)

/-- Change other plan settings; only the width discs matter. -/
theorem Bell.changePlan {f : K → A} {Q : Plan} (h : Bell P v f)
    (hL : Q.s.L = P.s.L) (hp : P.p ≤ Q.p) :
    Bell Q v f := by
  refine { h with hol := ?_ }
  rw [hL]
  exact fun t => (h.hol t).mono fun _ ht => High.mono ht hp

variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem Bell.limit {f : K → A}
    (h : ∀ p, ∃ g, Bell P v g ∧ ∀ t, Price p (g t - f t)) :
    Bell P v f where
  price t :=
    let ⟨_, hg, he⟩ := h v
    by simpa only [sub_add_cancel] using (he t).sub_symm.add (hg.price t)
  lifts := .limit fun p =>
    let ⟨_, hg, he⟩ := h p
    ⟨_, hg.lifts, fun t _ => he t⟩
  hol t _ a b := arc_of_approx fun _ _ p =>
    let ⟨_, hg, he⟩ := h p
    ⟨_, hg.hol t a b, fun _ _ => (he _).sub_symm⟩
  period t j hj := eq_of_price fun p =>
    let ⟨_, hg, he⟩ := h p
    (he _).sub_symm.sub_trans (by rw [hg.period t j hj]; exact he t)

theorem Rings.limit {f : X → K → A} (hF : F.Valid)
    (h : ∀ p, ∃ g, Rings F v g ∧ ∀ x ∈ F.dom, ∀ t, Price p (g x t - f x t)) :
    Rings F v f where
  bell x hx := .limit fun p =>
    let ⟨_, hg, he⟩ := h p
    ⟨_, hg.bell x hx, he x hx⟩
  lifts := .limit fun p =>
    let ⟨_, hg, he⟩ := h p
    ⟨_, hg.lifts, fun _ hx => he _ hx.1 _⟩
  arc hp t := arc_of_approx fun _ hr p =>
    let ⟨_, hg, he⟩ := h p
    ⟨_, hg.arc hp t, fun _ hz => (he _ (hF.mapsTo hp (hz.high hr)) _).sub_symm⟩

end

namespace Bell

variable [Zoom] {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  (f g : K → A)

theorem mean_add : mean (fun t => f t + g t) = mean f + mean g := by
  simp only [mean, integralZ_add, smul_add]

theorem mean_smul (c : K) : mean (fun t => c • f t) = c • mean f := by
  simp only [mean, integralZ_smul, smul_comm _ c]

theorem mean_sub : mean (fun t => f t - g t) = mean f - mean g := by
  simp only [mean, integralZ_sub, smul_sub]

theorem mean_const (c : A) : mean (fun _ => c) = c := by
  rw [mean, integralZ_const, boxZ_mass, Cart.content_k, sub_zero, inv_smul_smul₀ K.pi_ne_zero]

theorem mean_map (L : A →ₗ[K] B) : mean (fun t => L (f t)) = L (mean f) := by
  simp only [mean, map_smul, map_integralZ]

theorem part_add (t : K) :
    part (fun s => f s + g s) t = part f t + part g t := by
  simp only [part, mean_add, add_sub_add_comm (f _) (g _), integralZ_add]
  rw [add_sub_add_comm]

theorem part_sub (t : K) :
    part (fun s => f s - g s) t = part f t - part g t := by
  simp only [part, mean_sub, sub_sub_sub_comm (f _) (g _), integralZ_sub]
  rw [sub_sub_sub_comm]

theorem part_map (L : A →ₗ[K] B) (t : K) : part (fun s => L (f s)) t = L (part f t) := by
  simp only [part, mean_map, ← map_sub, ← map_integralZ]

theorem part_smul (c t : K) : part (fun s => c • f s) t = c • part f t :=
  part_map f (LinearMap.lsmul K A c) t

theorem part_const (c : A) (t : K) : part (fun _ => c) t = 0 := by
  simp only [part, mean_const, sub_self, integralZ_zero]

theorem mean_part : mean (part f) = 0 := by
  unfold part
  rw [mean_sub, mean_const, sub_self]

theorem lute_zero (ω : K) : lute ω (fun _ => 0) = fun _ => 0 := by
  let w : K → KV 2 := fun _ => 0
  have j0 : ![(0 : K), 0] = 0 := by ext i; fin_cases i <;> simp
  have base : pluck ω w 0 = 0 := by
    funext t
    simp only [pluck, w, Pi.zero_apply, mean_const, j0, smul_zero, sub_self,
      part_const, neg_zero, add_zero]
  have it (n : ℕ) : (pluck ω w)^[n] 0 = 0 := Function.iterate_fixed base _
  funext t
  change lute ω w t = 0
  have h : Convs (fun n => (pluck ω w)^[n] 0 t) 0 := by
    simp only [it]
    exact .const _
  exact (Classical.epsilon_spec ⟨_, h⟩).uniq h

end Bell

/-! ## Time calculus contract -/

variable [Request] [Design] [Block] [Loom]

local macro "∀shape " A:ident ", " e:term : term =>
  `(∀ {$A T : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
    [Reps $A T] [AddCommGroup T] [Module ℝ T] [RepsCart $A T], $e)

local macro "∀fam " X:ident F:ident ", " e:term : term =>
  `(∀ {$X R : Type} [Reps $X R] {$F : Family $X}, $e)

class BellTheory : Prop where
  regularZ : ∀ {A T : Type} [Prices A] [Arcs A] [Reps A T] {P v k} {u : K → A},
    Bell P v u → P.Valid k → RegularZ (2*k) u Set.univ

  width : ∀fam X F, F.Valid →
    Rings F (3 * Jj) (fun x => (F.plan x).s.L)

  arc_wide : ∀shape A, ∀fam X F, ∀ {v} {u : X → K → A},
    Rings F v u → F.Valid →
    ∀ {x f}, F.paths x f →
    ∀ {p}, (∀ z ∈ delta, (F.plan (x z)).p ≤ p) →
    ∀ {t} {b : K → K}, Arc b →
    (∀ z ∈ delta, High p ((b z - f z t) / (F.plan (x 0)).s.L t)) →
    Arc (fun z => u (x z) (b z))

  dif : ∀shape A, ∀fam X F, ∀ {v} {u : X → K → A},
    Rings F v u → F.Valid → Rings F (v - 2*F.k) (fun x t => difZ (u x) t 1)

  mean : ∀shape A, ∀fam X F, ∀ {v} {u : X → K → A},
    Rings F v u → F.Valid → F.Item v (fun x => Bell.mean (u x))
  part : ∀shape A, ∀fam X F, ∀ {v} {u : X → K → A},
    Rings F v u → F.Valid → Rings F v (fun x => Bell.part (u x))
  dif_part : ∀shape A, ∀ {P v k} {u : K → A}, Bell P v u → P.Valid k → ∀ t,
    difZ (Bell.part u) t 1 = u t - Bell.mean u

  lute : ∀fam X F, ∀ {v} {w : X → K → KV 2}, Rings F v w → F.Valid →
    ∀ {ω : X → K} {d : ℝ}, F.Item 1 ω → (∀ x ∈ F.dom, ω x ≠ 0) →
    F.Item (-d) (fun x => (ω x)⁻¹) →
    Rings F (v - d) (fun x => Bell.lute (ω x) (w x))

  lute_spec : ∀ {P v k} {w : K → KV 2}, Bell P v w → P.Valid k →
    ∀ {ω}, ω ≠ 0 → Price 1 ω → ∀ t,
    let a := Bell.lute ω w
    difZ a t 1 + ω • ![-a t 1, a t 0] = w t

namespace Rings

export BellTheory (width arc_wide dif mean part lute)

end Rings

namespace Bell

export BellTheory (regularZ dif_part lute_spec)

variable [BellTheory] {P : Plan} {v k : ℝ}

theorem width (hP : P.Valid k) :
    Bell P (3 * Jj) P.s.L :=
  rings_singleton.mp (Rings.width (Family.valid_singleton.mpr hP))

variable {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
  {u : K → A}

theorem dif (h : Bell P v u) (hP : P.Valid k) : Bell P (v - 2*k) (fun t => difZ u t 1) :=
  rings_singleton.mp ((rings_singleton.mpr h).dif (Family.valid_singleton.mpr hP))

theorem price_mean (h : Bell P v u) (hP : P.Valid k) : Price v (mean u) :=
  Family.item_singleton.mp ((rings_singleton.mpr h).mean (Family.valid_singleton.mpr hP))

theorem bell_part (h : Bell P v u) (hP : P.Valid k) : Bell P v (part u) :=
  rings_singleton.mp ((rings_singleton.mpr h).part (Family.valid_singleton.mpr hP))

theorem bell_lute {w : K → KV 2} (hw : Bell P v w) (hP : P.Valid k)
    {ω : K} {d : ℝ} (ho : Price 1 ω) (hne : ω ≠ 0) (hi : Price (-d) ω⁻¹) :
    Bell P (v - d) (lute ω w) :=
  rings_singleton.mp ((rings_singleton.mpr hw).lute (Family.valid_singleton.mpr hP)
    (Family.item_singleton.mpr ho) (fun _ _ => hne) (Family.item_singleton.mpr hi))

end Bell

/-! ## Contracting iteration -/

variable {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
  {X R : Type} [Reps X R] {F : Family X} {v : ℝ}

/-- Limit of iterates, pointwise, with arbitrary fallback. -/
def Bell.fix (f : (K → A) → K → A) : K → A :=
  fun t => Classical.epsilon (Convs (fun n => f^[n] 0 t))

namespace Rings

def Close (F : Family X) (p : ℝ) (u w : X → K → A) : Prop :=
  ∀ x ∈ F.dom, ∀ t, Price p (u x t - w x t)

open Filter

theorem picard {f : X → (K → A) → K → A} (hF : F.Valid)
    (step : ∀ {u}, Rings F v u → Rings F v (fun x => f x (u x)))
    (gain : ∀ {u w}, Rings F v u → Rings F v w → ∀ {p : ℝ}, Close F p u w →
      Close F (p+1) (fun x => f x (u x)) (fun x => f x (w x))) :
    Rings F v (fun x => Bell.fix (f x)) ∧
      ∀ x ∈ F.dom, f x (Bell.fix (f x)) = Bell.fix (f x) := by
  let z x := Bell.fix (f x)
  let g n x := (f x)^[n] 0
  have succ n : g (n+1) = fun x => f x (g n x) :=
    funext fun _ => Function.iterate_succ_apply' ..

  have hg n : Rings F v (g n) := by
    induction n with
    | zero => exact Rings.zero
    | succ n ih => rw [succ]; exact step ih
  have bound (n : ℕ) {i j} (hi : n ≤ i) (hj : n ≤ j) : Close F (v+n) (g i) (g j) := by
    induction n generalizing i j with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact fun x hx t => ((hg _).price x hx t).sub ((hg _).price x hx t)
    | succ n ih =>
      obtain (_|i) := i; · exact (Nat.not_succ_le_zero _ hi).elim
      obtain (_|j) := j; · exact (Nat.not_succ_le_zero _ hj).elim
      rw [Nat.cast_succ, ← add_assoc, succ i, succ j]
      exact gain (hg _) (hg _) (ih (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj))
  have large (p : ℝ) : ∃ n : ℕ, p ≤ v+n :=
    let ⟨_, h⟩ := exists_nat_gt (p-v)
    ⟨_, sub_le_iff_le_add'.mp h.le⟩
  have cv x (hx : x ∈ F.dom) t : Convs (fun n => g n x t) (z x t) := by
    refine Classical.epsilon_spec (PriceCauchy.complete fun p => ?_)
    obtain ⟨n, hn⟩ := large p
    exact ⟨n, fun _ hi _ hj => (bound n hi hj x hx t).mono hn⟩
  have err (n : ℕ) : Close F (v+n) z (g n) := fun x hx t =>
    (cv x hx t).sub_price ((eventually_ge_atTop n).mono fun _ hi => bound n hi le_rfl x hx t)
  have hz : Rings F v z := limit hF fun p =>
    let ⟨n, hn⟩ := large p
    ⟨_, hg n, fun x hx t => (err n x hx t).sub_symm.mono hn⟩
  refine ⟨hz, fun x hx => funext fun t => eq_of_price fun p => ?_⟩
  obtain ⟨n, hn⟩ := large p
  have e := err (n+1)
  rw [succ, Nat.cast_add, Nat.cast_one, ← add_assoc] at e
  exact ((gain hz (hg _) (err n) x hx t).sub_trans (e x hx t).sub_symm).mono
    (hn.trans (le_add_of_nonneg_right zero_le_one))

end Rings

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
