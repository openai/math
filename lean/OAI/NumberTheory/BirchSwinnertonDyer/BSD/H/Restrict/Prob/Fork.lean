module
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Logic.Function.DependsOn

/-!
# Fork lemma

Whenever a forkable subfamily has at least two leaves, split it
on an event measurable from the observations they share. Use one
branch's credit on the event and the other's on its complement.
For a finite family in which each leaf fits the budget, the initial
budget must cover the sum of the leaf masses (`Forkable.spend`).
The leaves can have separate laws without a joint probability space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Set

namespace BSD.H.Restrict.Prob

variable {K : Type*}

/-- A history lists the most recent test first.
`true` means weakly *above* threshold. -/
abbrev History (K : Type*) := List (K × ℝ × Bool)

namespace History

/-- Event of following this history. -/
def box : History K → Set (K → ℝ)
  | [] => univ
  | (k,t,true)::l => box l ∩ {x | t ≤ x k}
  | (k,t,false)::l => box l ∩ {x | t ≤ x k}ᶜ

/-- All observations on a footprint. -/
def On (h : History K) (S : Set K) : Prop := ∀ a ∈ h, a.1 ∈ S

variable {h : History K} {S : Set K} {q : K × ℝ × Bool}

@[simp] lemma on_cons : On (q :: h) S ↔ q.1 ∈ S ∧ On h S := by simp [On]
@[simp] lemma on_nil : On [] S := by simp [On]

lemma measurable_box (h : History K) : MeasurableSet (box h) := by
  induction h with
  | nil => exact MeasurableSet.univ
  | cons q h ih =>
    rcases q with ⟨k,t,b⟩
    have p : MeasurableSet {x : K → ℝ | t ≤ x k} :=
      measurableSet_le measurable_const (measurable_pi_apply k)
    cases b
    · exact ih.inter p.compl
    · exact ih.inter p

lemma depends_box (w : On h S) : DependsOn (· ∈ box h) S := by
  induction h with
  | nil => intro x y _; simp [box]
  | cons q h ih =>
    rcases q with ⟨k,t,b⟩
    obtain ⟨hk,hh⟩ := on_cons.mp w
    intro x y e
    cases b <;> simp [box, e k hk, ih hh e]

end History

open History

/-- Nonnegative tree budget, superadditive along threshold branches. -/
structure Budget (g : History K → ℝ) : Prop where
  nonneg : ∀ h, 0 ≤ g h
  split : ∀ h k t, g ((k,t,true)::h) + g ((k,t,false)::h) ≤ g h

/-- A credit, expressed as potentially signed mass on events, fits
the budget at this footprint if its claims on all corresponding
histories are covered. -/
def Fits (g : History K → ℝ) (S : Set K)
    (c : Set (K → ℝ) → ℝ) : Prop :=
  ∀ h : History K, On h S → c (box h) ≤ g h

open Topology

private structure Charge {Ω : Type*} [MeasurableSpace Ω] (c : Set Ω → ℝ) : Prop where
  empty : c ∅ = 0
  union : ∀ {A B}, MeasurableSet A → MeasurableSet B → Disjoint A B →
    c (A ∪ B) = c A + c B
  lim : ∀ {A : ℕ → Set Ω}, (∀ i, MeasurableSet (A i)) → Monotone A →
    Tendsto (fun i => c (A i)) atTop (𝓝 (c (⋃ i, A i)))

namespace Charge

variable {Ω : Type*} [MeasurableSpace Ω] {c d : Set Ω → ℝ}

private lemma measure (μ : Measure Ω) [IsFiniteMeasure μ] : Charge μ.real where
  empty := measureReal_empty
  union _ hb hd := measureReal_union hd hb
  lim _ h := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop h)

private lemma zero : Charge (fun _ : Set Ω => 0) :=
  ⟨rfl, fun _ _ _ => (add_zero _).symm, fun _ _ => tendsto_const_nhds⟩

private lemma add (hc : Charge c) (hd : Charge d) : Charge (fun a => c a + d a) where
  empty := by simp [hc.empty, hd.empty]
  union ha hb h := by rw [hc.union ha hb h, hd.union ha hb h]; abel
  lim ha h := (hc.lim ha h).add (hd.lim ha h)

private lemma sub (hc : Charge c) (hd : Charge d) : Charge (fun a => c a - d a) where
  empty := by simp [hc.empty, hd.empty]
  union ha hb h := by rw [hc.union ha hb h, hd.union ha hb h]; abel
  lim ha h := (hc.lim ha h).sub (hd.lim ha h)

private lemma sum {ι : Type*} {c : ι → Set Ω → ℝ} (hc : ∀ i, Charge (c i))
    (s : Finset ι) : Charge (fun a => ∑ i ∈ s, c i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | @insert i s h ih => simpa [h] using (hc i).add ih

private lemma cut (hc : Charge c) {E} (he : MeasurableSet E) :
    Charge (fun a => c (a ∩ E)) where
  empty := by simp [hc.empty]
  union ha hb h := by
    rw [union_inter_distrib_right]
    exact hc.union (ha.inter he) (hb.inter he)
      (h.mono inter_subset_left inter_subset_left)
  lim ha h := by
    rw [iUnion_inter]
    exact hc.lim (fun i => (ha i).inter he)
      (fun _ _ hij => inter_subset_inter_left _ (h hij))

private lemma split (hc : Charge c) {A B} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    c (A ∩ Bᶜ) = c A - c (A ∩ B) := by
  rw [eq_sub_iff_add_eq, ← hc.union (ha.inter hb.compl) (ha.inter hb)]
  · simp [← inter_union_distrib_left]
  · exact disjoint_compl_left.mono inter_subset_right inter_subset_right

end Charge

/-! ## Splicing -/

variable {g : History K → ℝ} {S : Set K}

private structure Switch (g : History K → ℝ) (S : Set K) (A : Set (K → ℝ)) : Prop where
  meas : MeasurableSet A
  fits : ∀ {c d}, Charge c → Charge d → Fits g S c → Fits g S d →
    Fits g S (fun b => c (b ∩ A) + d (b ∩ Aᶜ))

namespace Switch

variable {A B : Set (K → ℝ)}

private lemma empty : Switch g S ∅ :=
  ⟨MeasurableSet.empty, by
    intro c d hc hd fc fd h on
    simpa [hc.empty] using fd h on⟩

private lemma compl (hA : Switch g S A) : Switch g S Aᶜ where
  meas := hA.meas.compl
  fits hc hd fc fd h on := by
    dsimp only
    rw [compl_compl, add_comm]
    exact hA.fits hd hc fd fc h on

private lemma inter (hA : Switch g S A) (hB : Switch g S B) :
    Switch g S (A ∩ B) where
  meas := hA.meas.inter hB.meas
  fits {c d} hc hd fc fd h on := by
    dsimp only
    have p : c (box h ∩ A ∩ B) + d (box h ∩ A ∩ Bᶜ) + d (box h ∩ Aᶜ) ≤ g h :=
      hA.fits ((hc.cut hB.meas).add (hd.cut hB.meas.compl))
        hd (hB.fits hc hd fc fd) fd h on
    have hm := measurable_box h
    rw [hd.split (hm.inter hA.meas) hB.meas, hd.split hm hA.meas] at p
    rw [hd.split hm (hA.meas.inter hB.meas), ← inter_assoc]
    linarith

private lemma union (hA : Switch g S A) (hB : Switch g S B) :
    Switch g S (A ∪ B) := by simpa [compl_inter] using (hA.compl.inter hB.compl).compl

private lemma lim {A : ℕ → Set (K → ℝ)} (m : Monotone A)
    (h : ∀ i, Switch g S (A i)) : Switch g S (⋃ i, A i) where
  meas := MeasurableSet.iUnion fun i => (h i).meas
  fits {c d} hc hd fc fd l on := by
    dsimp only
    have hl := measurable_box l
    rw [hd.split hl (MeasurableSet.iUnion fun i => (h i).meas), inter_iUnion]
    have hm : Monotone (fun i => box l ∩ A i) :=
      fun _ _ hij => inter_subset_inter_right _ (m hij)
    have hs := fun i => hl.inter (h i).meas
    refine le_of_tendsto
      ((hc.lim hs hm).add (tendsto_const_nhds.sub (hd.lim hs hm))) ?_
    filter_upwards with i
    rw [← hd.split hl (h i).meas]
    exact (h i).fits hc hd fc fd l on

@[instance_reducible] private def sigma (g : History K → ℝ) (S : Set K) :
    MeasurableSpace (K → ℝ) where
  MeasurableSet' := Switch g S
  measurableSet_empty := empty
  measurableSet_compl _ := compl
  measurableSet_iUnion A ha := by
    rw [← iUnion_accumulate]
    refine lim monotone_accumulate fun i => ?_
    induction i with
    | zero => simpa using ha 0
    | succ i ih => rw [accumulate_succ]; exact ih.union (ha _)

private lemma cut (hg : Budget g) {k} (hk : k ∈ S) (t : ℝ) :
    Switch g S {x | t ≤ x k} where
  meas := measurableSet_le measurable_const (measurable_pi_apply k)
  fits _ _ fc fd h on := le_trans
    (add_le_add
      (fc ((k,t,true)::h) (on_cons.mpr ⟨hk,on⟩))
      (fd ((k,t,false)::h) (on_cons.mpr ⟨hk,on⟩)))
    (hg.split h k t)

private lemma of_visible (hg : Budget g) (ha : MeasurableSet A)
    (dep : DependsOn (· ∈ A) S) : Switch g S A := by
  classical
  let p := fun x : K → ℝ => fun k => if k ∈ S then x k else 0
  have hm : Measurable[sigma g S] p := by
    let := sigma g S
    refine _root_.Measurable.of_eval fun k => ?_
    by_cases hk : k ∈ S
    · simp only [p, hk, _root_.ite_true]
      exact measurable_of_Ici fun t => cut hg hk t
    · simp [p, hk]
  have he : p ⁻¹' A = A := Set.ext fun x =>
    Iff.of_eq (dep (x := p x) (fun k hk => by simp [p,hk]))
  rw [← he]
  exact hm ha

end Switch

/-- Localization lemma. Positive and negative contributions can use
different laws and even look at queries beyond the observation footprint.
If their difference fits, we can gate them *both* on a footprint-visible
event and the result still fits. In use, choose this event so gated negative
contributions vanish. -/
lemma Fits.localize (hg : Budget g)
    {μ ν : Measure (K → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {P Q A : Set (K → ℝ)}
    (fit : Fits g S (fun b => μ.real (b ∩ P) - ν.real (b ∩ Q)))
    (hp : MeasurableSet P) (hq : MeasurableSet Q)
    (ha : MeasurableSet A) (dep : DependsOn (· ∈ A) S) :
    Fits g S (fun b => μ.real (b ∩ A ∩ P) - ν.real (b ∩ A ∩ Q)) := by
  intro h on
  have hz : Fits g S (fun _ => 0) := fun h _ => hg.nonneg h
  simpa using (Switch.of_visible hg ha dep).fits
    (((Charge.measure μ).cut hp).sub ((Charge.measure ν).cut hq))
    Charge.zero fit hz h on

/-! ## Forkable families -/

variable {L : Type*}

/-- Common footprint. -/
def shared (s : L → Set K) (v : Finset L) : Set K :=
  {k | ∀ l ∈ v, k ∈ s l}

lemma shared_anti {s : L → Set K} {u v : Finset L} (h : u ⊆ v) :
    shared s v ⊆ shared s u := fun _ hk l hl => hk l (h hl)

/-- A binary split of this finite family of leaves is readable from common
observations, each event going wholly to its designated side. Both subfamilies
are strict; no need that the events themselves be nonempty. -/
def Fork (s : L → Set K) (E : L → Set (K → ℝ)) (v : Finset L) : Prop :=
  ∃ (A : Set (K → ℝ)) (w : Set L),
    MeasurableSet A ∧ DependsOn (· ∈ A) (shared s v) ∧
    (∃ l ∈ v, l ∈ w) ∧ (∃ l ∈ v, l ∉ w) ∧
    ∀ l ∈ v, ∀ x ∈ E l, x ∈ A ↔ l ∈ w

/-- Existence of readable splitting classifiers on every finite subfamily. -/
def Forkable (s : L → Set K) (E : L → Set (K → ℝ)) : Prop :=
  ∀ (v : Finset L), 1 < v.card → Fork s E v

namespace Fork

variable {s : L → Set K} {E : L → Set (K → ℝ)} {v : Finset L}

/-- Helper when a statistic on the common observations decodes a label. -/
lemma of_label {α : Type*} (f : L → α)
    (hne : ∃ l ∈ v, ∃ l' ∈ v, f l ≠ f l')
    (read : ∀ a, ∃ A, MeasurableSet A ∧ DependsOn (· ∈ A) (shared s v) ∧
      ∀ l ∈ v, ∀ x ∈ E l, x ∈ A ↔ f l = a) : Fork s E v := by
  obtain ⟨l,hl,l',hl',h⟩ := hne
  obtain ⟨A,m,d,hA⟩ := read (f l')
  exact ⟨A,{i | f i = f l'},m,d,⟨_,hl',rfl⟩,⟨_,hl,h⟩,hA⟩

lemma of_stat {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : L → α) (hne : ∃ l ∈ v, ∃ l' ∈ v, f l ≠ f l')
    (stat : (K → ℝ) → α) (hm : Measurable stat) (hd : DependsOn stat (shared s v))
    (read : ∀ l ∈ v, ∀ x ∈ E l, stat x = f l) : Fork s E v := by
  refine of_label f hne fun a =>
    ⟨stat ⁻¹' {a}, hm (measurableSet_singleton a), ?_, ?_⟩
  · intro x y e
    simp [hd e]
  · intro l hl x hx
    simp [read l hl x hx]

end Fork

namespace Forkable

variable {s : L → Set K} {E : L → Set (K → ℝ)}

lemma mono (hf : Forkable s E) {F : L → Set (K → ℝ)} (h : ∀ l, F l ⊆ E l) :
    Forkable s F := by
  intro v hv
  obtain ⟨A,w,ma,d,he,he',p⟩ := hf v hv
  exact ⟨A,w,ma,d,he,he',fun l hl x hx => p l hl x (h l hx)⟩

theorem spend (hf : Forkable s E) (hg : Budget g)
    (μ : L → Measure (K → ℝ)) [∀ l, IsFiniteMeasure (μ l)]
    (m : ∀ l, MeasurableSet (E l)) (v : Finset L)
    (fit : ∀ l ∈ v, Fits g (s l) (fun b => (μ l).real (b ∩ E l))) :
    ∑ l ∈ v, (μ l).real (E l) ≤ g [] := by
  classical
  let c (u : Finset L) (b : Set (K → ℝ)) := ∑ l ∈ u, (μ l).real (b ∩ E l)
  have ch (u) : Charge (c u) :=
    Charge.sum (fun l => (Charge.measure (μ l)).cut (m l)) u
  suffices hu : ∀ u ⊆ v, Fits g (shared s u) (c u) by
    simpa [box,c] using hu v (by rfl) [] on_nil
  intro u
  refine Finset.strongInductionOn u ?_
  intro z ih hz
  rcases lt_trichotomy 1 z.card with hb | hb | hb
  · obtain ⟨A,w,ma,d,he,he',p⟩ := hf z hb
    have part (y : Finset L) (hy : y ⊂ z) : Fits g (shared s z) (c y) := by
      intro h on
      exact ih y hy (hy.1.trans hz) h (fun a ha => shared_anti hy.1 (on a ha))
    let t := z.filter (· ∈ w)
    let t' := z.filter (¬ · ∈ w)
    have ht : t ⊂ z := Finset.filter_ssubset.mpr he'
    have ht' : t' ⊂ z := Finset.filter_ssubset.mpr (by simpa using he)
    have eq : c z = fun b => c t (b ∩ A) + c t' (b ∩ Aᶜ) := by
      funext b
      unfold c
      rw [← Finset.sum_filter_add_sum_filter_not z (· ∈ w)]
      refine congrArg₂ (·+·) (Finset.sum_congr rfl fun l hl => ?_)
        (Finset.sum_congr rfl fun l hl => ?_)
      · obtain ⟨hz,hw⟩ := Finset.mem_filter.mp hl
        have sub : E l ⊆ A := fun x hx => (p l hz x hx).mpr hw
        rw [inter_assoc, inter_eq_self_of_subset_right sub]
      · obtain ⟨hz,hw⟩ := Finset.mem_filter.mp hl
        have sub : E l ⊆ Aᶜ := fun x hx hx' => hw ((p l hz x hx).mp hx')
        rw [inter_assoc, inter_eq_self_of_subset_right sub]
    rw [eq]
    exact (Switch.of_visible hg ma d).fits (ch _) (ch _) (part t ht) (part t' ht')
  · obtain ⟨l,rfl⟩ := Finset.card_eq_one.mp hb.symm
    intro h on
    have mem : l ∈ ({l} : Finset L) := by simp
    simpa [c] using fit l (hz mem) h (fun a ha => on a ha l mem)
  · have := Finset.card_eq_zero.mp (show z.card = 0 by omega)
    subst z
    intro h _
    simpa [c] using hg.nonneg h

/-- Kraft bound. Leaf probabilities need only agree on the overlap
of observation footprints. -/
theorem kraft (hf : Forkable s E)
    (μ : L → Measure (K → ℝ)) [∀ l, IsProbabilityMeasure (μ l)]
    (m : ∀ l, MeasurableSet (E l)) (v : Finset L)
    (agree : ∀ l ∈ v, ∀ i ∈ v, ∀ A, MeasurableSet A →
      DependsOn (· ∈ A) (s l ∩ s i) → μ l A = μ i A) :
    ∑ l ∈ v, (μ l).real (E l) ≤ 1 := by
  classical
  let covered (h : History K) := ∃ l ∈ v, On h (s l)
  let g (h : History K) :=
    if hc : covered h then (μ hc.choose).real (box h) else 0
  have aux (l) (hl : l ∈ v) (h) (on : On h (s l)) : g h = (μ l).real (box h) := by
    have hc : covered h := ⟨_,hl,on⟩
    obtain ⟨hi,on'⟩ := hc.choose_spec
    rw [show g h = _ from _root_.dite_eq_left hc]
    exact congrArg ENNReal.toReal (agree _ hi _ hl _ (measurable_box h)
      (depends_box (fun a ha => ⟨on' a ha,on a ha⟩)))
  have nn : ∀ h, 0 ≤ g h := by intro h; unfold g; split <;> simp [measureReal_nonneg]
  have hg : Budget g := by
    refine ⟨nn,fun h k t => ?_⟩
    by_cases hc : ∃ l ∈ v, k ∈ s l ∧ On h (s l)
    · obtain ⟨l,hl,hk,on⟩ := hc
      rw [aux l hl h on, aux l hl _ (on_cons.mpr ⟨hk,on⟩)]
      rw [aux l hl _ (on_cons.mpr ⟨hk,on⟩), ← measureReal_union _ (measurable_box _)]
      · simp [box, ← inter_union_distrib_left]
      · exact disjoint_compl_right.mono inter_subset_right inter_subset_right
    · have van (b) : g ((k,t,b)::h) = 0 := by
        refine _root_.dite_eq_right ?_
        simpa [covered] using hc
      rw [van, van, add_zero]
      exact nn _
  have hi : g [] ≤ 1 := by unfold g; split <;> simp [box]
  refine (hf.spend hg μ m v ?_).trans hi
  intro l hl h on
  rw [aux l hl h on]
  exact measureReal_mono inter_subset_left

end Forkable
end BSD.H.Restrict.Prob

end OAI.NumberTheory.BirchSwinnertonDyer
