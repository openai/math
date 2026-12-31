module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Estimates
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Mixed control and recovery

Besides the spatial HB and YB bounds, we need pointwise control on mixed
spacetime derivatives to a fixed order or to a band cost. These are stated by
`JB` and `Strip` respectively, also at a slice.

* For a wave solution we recover this control from the spatial norms plus the
  equation. The temporal cost is explicit in `recover_point`; for band use
  (as in `Gentle.band_strip`) one can keep the slope exactly when the
  principal coefficients are subpower.
* For EXUltra, which requires a mixed-norm reduction, see `UB` for field and
  `AB` for source, and short-step `Ready.step`. Also mixed-norm perturbation
  and commutators of equation against scalar cutoff, notably `ab_comm`.
* Finally some constructions with cutoffs: time switch `riseTime`, inlet
  cutoff `gate`, `wrap` for time periodization, `blend` for gluing in time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive FastFinite

@[expose] public section
noncomputable section
open scoped Price

section

open Slab Slab.SM
variable {ι : Type} [Fintype ι]
    {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Jet bound at slice. -/
def JB (k : Scale) (t : ℋ ℝ) (n : ℕ) (b : ℝ) (u : ℋ (St E)) : Prop :=
  ∀ w : List (Fin 4), w.length ≤ n →
    ∀ z : ℋ (X 3), k.Bd b (derivs w u (X.cons t z))

/-- All jets at slice, with band cost at slope `x`. -/
def Strip (k : Scale) (t : ℋ ℝ) (x b : ℝ) (u : ℋ (St E)) : Prop :=
  ∀ n, JB k t n (b + x*n) u

variable {k : Scale} {t : ℋ ℝ} {n m : ℕ} {a b x y : ℝ}
variable {u v : ℋ (St E)}

open Filter
open scoped Topology

/-- Equal as germs around the slice. -/
def Around (t : ℝ) (u v : St E) : Prop :=
  ∀ z, u.val =ᶠ[𝓝 (X.cons t z)] v.val

theorem Around.refl (t) (u : St E) : Around t u u := fun _ => .refl _ _

theorem Around.slice_eq {t} {u v : St E} (h : Around t u v) : slice t u = slice t v :=
  SM.ext fun z => (h z).eq_of_nhds

theorem Around.data_eq {t} {u v : St E} (h : Around t u v) : data t u = data t v :=
  Prod.ext h.slice_eq (SM.ext fun z => derivs_congr [0] (h z))

namespace JB

theorem mono (h : JB k t n a u) (hab : a ≤ b) : JB k t n b u :=
  fun w hw z => (h w hw z).mono hab

theorem lower (h : JB k t n a u) (hm : m ≤ n) : JB k t m a u :=
  fun w hw => h w (hw.trans hm)

theorem zero : JB k t n b (0 : ℋ (St E)) :=
  fun w _ _ => Scale.Bd.zero.congr (Ev.all (by intro; rw [map_zero]; rfl))

theorem germ (h : JB k t n b u) (e : Ev (Around t u v)) : JB k t n b v :=
  fun w hw z => (h w hw z).congr (e.mono fun e => derivs_congr w (e z))

theorem congr (h : JB k t n b u) (e : Ev (u = v)) : JB k t n b v :=
  h.germ (e.mono fun e => by rw [e]; exact Around.refl t v)

theorem add (h : JB k t n b u) (g : JB k t n b v) : JB k t n b (u+v) := by
  intro w hw z; simp only [map_add]; exact (h w hw z).add (g w hw z)

theorem sub (h : JB k t n b u) (g : JB k t n b v) : JB k t n b (u-v) := by
  intro w hw z; simp only [map_sub]; exact (h w hw z).sub (g w hw z)

theorem neg (h : JB k t n b u) : JB k t n b (-u) := by
  intro w hw z; simp only [map_neg]; exact (h w hw z).neg

theorem sum {I : Type*} {f : ℋ (I → St E)} (s : Finset I)
    (h : ∀ i ∈ s, JB k t n b (f i)) : JB k t n b (∑ i ∈ s, f i) := by
  intro w hw z
  simp only [map_sum, SM.sum_apply]
  exact Scale.Bd.sum _ fun i hi => h i hi w hw z

theorem hsum {I : Type*} {f : ℋ (I → St E)} {s : ℋ (Finset I)}
    (hs : k.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → JB k t n b (f i)) :
    JB k t n (a+b) (∑ i ∈ s, f i) := by
  intro w hw z
  simp only [map_sum, SM.sum_apply]
  exact hs.hsum fun i hi => h i hi w hw z

theorem diff (h : JB k t n b u) (w : List (Fin 4)) (hw : m+w.length ≤ n) :
    JB k t m b (derivs w u) := by
  intro i hi z
  simp only [← derivs_append]
  exact h _ (by simpa using (Nat.add_le_add_right hi w.length).trans hw) z

theorem time_shift {s : ℋ ℝ} (h : JB k (t+s) n b u) :
    JB k t n b (shift (X.cons s 0) u) := by
  intro w hw z
  simp only [derivs_shift, shift_apply, ← X.cons_add, add_zero]
  exact h w hw z

theorem slice_bd [FiniteDimensional ℝ E] (h : JB k t n b u) :
    HB k n b (slice t u) := HB.of_slice h

end JB

lemma price_derivs_bil
    (B : E →L[ℝ] F →L[ℝ] G) {v : ℋ (St F)}
    {w : List (Fin 4)} {z : ℋ (X 4)}
    (h : ∀ i j : List (Fin 4), (i++j).Perm w →
      k.Bd b (B (derivs i u z) (derivs j v z))) :
    k.Bd b (derivs w (bil B u v) z) := by
  simp only [derivs_bil, list_sum_apply, List.map_map]
  exact .of_dom (.list_sum _ fun p hp => (h _ _ (splits_perm hp)).dom)

theorem bd_bil (B : E →L[ℝ] F →L[ℝ] G) {v : ℋ E} {w : ℋ F}
    (h : k.Bd a v) (g : k.Bd b w) : k.Bd (a+b) (B v w) :=
  Scale.of_dom_bd (h.dom.bilinear g.dom B) ((k.pow_mag a).bd.mul (k.pow_mag b).bd)

theorem JB.bil {v : ℋ (St F)} (h : JB k t n a u) (g : JB k t n b v)
    (B : E →L[ℝ] F →L[ℝ] G) :
    JB k t n (a+b) (SM.bil B u v) := by
  intro w hw z
  refine price_derivs_bil B fun i j hp => ?_
  have len := hp.length_eq; rw [List.length_append] at len
  exact bd_bil B (h i (by omega) z) (g j (by omega) z)

theorem Quiet.strip {δ : ℝ} (h : Quiet k δ u) (hδ : 0 ≤ δ) : Strip k t δ δ u :=
  fun _ w hw _ => (h.derivs w _).mono (by price only [hw, hδ])

namespace Strip

theorem grow (h : Strip k t x a u) (hx : x ≤ y) (ha : a ≤ b) : Strip k t y b u :=
  fun n => (h n).mono (by price only [hx, ha])

theorem mono (h : Strip k t x a u) (ha : a ≤ b) : Strip k t x b u := h.grow le_rfl ha

theorem zero : Strip k t x b (0 : ℋ (St E)) := fun _ => JB.zero

theorem germ (h : Strip k t x b u) (e : Ev (Around t u v)) : Strip k t x b v :=
  fun n => (h n).germ e

theorem congr (h : Strip k t x b u) (e : Ev (u = v)) : Strip k t x b v :=
  fun n => (h n).congr e

theorem add (h : Strip k t x b u) (g : Strip k t x b v) : Strip k t x b (u+v) :=
  fun n => (h n).add (g n)

theorem sub (h : Strip k t x b u) (g : Strip k t x b v) : Strip k t x b (u-v) :=
  fun n => (h n).sub (g n)

theorem neg (h : Strip k t x b u) : Strip k t x b (-u) := fun n => (h n).neg

theorem sum {I : Type*} {f : ℋ (I → St E)} (s : Finset I)
    (h : ∀ i ∈ s, Strip k t x b (f i)) : Strip k t x b (∑ i ∈ s, f i) :=
  fun n => JB.sum s (fun i hi => h i hi n)

theorem hsum {I : Type*} {f : ℋ (I → St E)} {s : ℋ (Finset I)}
    (hs : k.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → Strip k t x b (f i)) :
    Strip k t x (a+b) (∑ i ∈ s, f i) :=
  fun n => (JB.hsum hs (fun i hi => h i hi n)).mono (by price only)

theorem diff (h : Strip k t x b u) (w) : Strip k t x (b+x*w.length) (derivs w u) :=
  fun n => ((h _).diff w le_rfl).mono (by price only)

theorem time_shift {s : ℋ ℝ} (h : Strip k (t+s) x b u) :
    Strip k t x b (shift (X.cons s 0) u) :=
  fun n => (h n).time_shift

theorem spacelike [FiniteDimensional ℝ E] (h : Strip k t x b u) :
    HBand k x b (slice t u) :=
  fun n => (h n).slice_bd

theorem bil {v : ℋ (St F)} (h : Strip k t x a u) (g : Strip k t x b v)
    (B : E →L[ℝ] F →L[ℝ] G) (hx : 0 ≤ x) : Strip k t x (a+b) (SM.bil B u v) := by
  intro n w hw z
  refine price_derivs_bil B fun i j hp =>
    (bd_bil B (h _ i le_rfl z) (g _ j le_rfl z)).mono ?_
  have len := hp.length_eq; rw [List.length_append] at len
  price only [hx, hw, len]

theorem mult {g : ℋ (St ℝ)} (h : Strip k t x a g) (hu : Strip k t x b u)
    (hx : 0 ≤ x) : Strip k t x (a+b) (SM.mult g u) :=
  h.bil hu _ hx

end Strip

section Views

/-- Unweighted view of all space over a set of times. -/
def over (k : Scale) (T : ℋ (Set ℝ)) : View k (X 4) :=
  View.of k {y | y 0 ∈ T}

variable {T : ℋ (Set ℝ)}

theorem low_over :
    (over k T).Low n b u ↔
    ∀ t : ℋ ℝ, Ev (t ∈ T) → JB k t n b u := by
  constructor
  · intro h t ht w hw z
    exact (View.bd_of.mp (h.jet w hw) (X.cons t z) ht).congr
      (Ev.all (derivs_apply ..).symm)
  · intro h
    refine View.Low.intro (fun _ _ _ _ => Ev.all u.cat)
      fun w hw => View.bd_of.mpr fun y hy => ?_
    exact (h (y 0) hy w hw y.tail).congr
      (Ev.all (by intro; rw [X.cons_tail, derivs_apply]))

theorem band_over (hx : 0 ≤ x) :
    (over k T).Band 0 x b u ↔
    ∀ t : ℋ ℝ, Ev (t ∈ T) → Strip k t x b u := by
  simp only [View.Band, Nat.sub_zero, max_eq_left hx, low_over]
  constructor
  · exact fun h t ht n => (h n t ht).mono (by price only)
  · exact fun h n t ht => (h t ht n).mono (by price only)

private theorem over_univ : over k Set.univ = View.all k (X 4) := by
  unfold over View.of View.all
  congr 1
  funext _
  exact eq_true (Ev.all trivial)

theorem low_all :
    (View.all k _).Low n b u ↔ ∀ t : ℋ ℝ, JB k t n b u := by
  rw [← over_univ, low_over]
  exact ⟨fun h _ => h _ (Ev.all trivial), fun h t _ => h t⟩

theorem band_all (hx : 0 ≤ x) :
    (View.all k _).Band 0 x b u ↔ ∀ t : ℋ ℝ, Strip k t x b u := by
  rw [← over_univ, band_over hx]
  exact ⟨fun h _ => h _ (Ev.all trivial), fun h t _ => h t⟩

end Views

/-! ## Temporal derivatives from spatial estimates -/

private lemma bound_principal (s : Wave.AccSlot) (hs : s.part.length = 2)
    {P : ℋ (Wave.Coeff ι)} {v : ℋ (ι → E)}
    (hp : k.Bd a P.p) (hv : k.Bd b v) :
    k.Bd (a+b) (s.form (E := E) (ι := ι) P v) := by
  let Q : ℋ (Wave.Coeff ι) := (P.p, 0)
  have hq : k.Bd a Q := .of_dom (hp.dom.prodMk .zero)
  refine (bd_bil s.form hq hv).congr (Ev.all ?_)
  intro
  rw [s.form_apply, s.form_apply]
  rcases s with _ | _ | (_ | _)
  · rfl
  · rfl
  · cases hs
  · cases hs

private lemma perm_00 (w : List (Fin 4)) (hw : 2 ≤ w.count 0) :
    ∃ w', w.Perm (w' ++ [0, 0]) := by
  obtain ⟨w', p⟩ := (List.replicate_sublist_iff.mpr hw).exists_perm_append
  exact ⟨w', p.trans List.perm_append_comm⟩

/-- Pointwise recovery with a temporal surcharge β. We have base
slope x throughout. Coefficients cost slowly; β must cover only
the principal value.

Here we are given jet bounds when there is at most one time derivative
(`YB.point` supplies them from spatial Sobolev estimates). Induct on number
of time derivatives to recover all jets through order `n` at this point. -/
theorem recover_point {P : ℋ (Medium ι)} {u f : ℋ (St (ι → E))}
    (he : Ev (applyOp P u = f))
    {z : ℋ (X 4)} {β : ℝ} (hβ : 0 ≤ β) (hx : 1 ≤ x)
    (hc : ∀ w : List (Fin 4), w.length + 2 ≤ n →
      k.Bd ((w.length + 1 : ℝ)/2) (derivs w P z))
    (hp : k.Bd β (P z).p)
    (hf : ∀ w : List (Fin 4), w.length + 2 ≤ n →
      k.Bd (b + x*w.length) (derivs w f z))
    (hi : ∀ w : List (Fin 4), w.length ≤ n → w.count 0 ≤ 1 →
      k.Bd (b + x*w.length) (derivs w u z))
    (m : ℕ) :
    ∀ w : List (Fin 4), w.length ≤ n → w.count 0 ≤ m →
      k.Bd (b + x*w.length + β*m) (derivs w u z) := by
  induction m with
  | zero => exact fun w hl ht => (hi w hl (by omega)).mono (by price only)
  | succ m ih =>
    intro w hl ht
    rcases le_or_gt (w.count 0) 1 with h | h
    · exact (hi w hl h).mono (by price only [hβ])
    obtain ⟨w', p⟩ := perm_00 w h
    have len : w.length = w'.length + 2 := by simpa using p.length_eq
    have cnt : w.count 0 = w'.count 0 + 2 := by simpa using p.count_eq 0
    have acc : k.Bd (b + x*w.length + β*(m.succ:ℝ))
        (derivs w' (accel P u) z) := by
      simp only [accel_eq, map_sum, SM.sum_apply]
      apply Scale.Bd.sum
      intro s _
      let B := s.form (E := E) (ι := ι)
      refine price_derivs_bil B fun i j pij => ?_
      have lij : i.length + j.length = w'.length := by simpa using pij.length_eq
      have cij := pij.count_eq 0; rw [List.count_append] at cij
      have size := s.length_part
      have total : i.length + j.length + s.part.length ≤ w.length := by omega
      -- Two time derivatives eliminated; slot restores at most one.
      have hu := ih (j ++ s.part) (by rw [List.length_append]; omega)
        (by rw [List.count_append]; have := s.count_time; omega)
      simp only [derivs_append, List.length_append] at hu
      rcases (show j.length + s.part.length ≤ w.length by omega).eq_or_lt with top | gap
      · have nil : i = [] := List.length_eq_zero_iff.mp (by omega)
        subst i
        exact (bound_principal s (by omega) hp hu).mono (by price only [top])
      -- Otherwise unused derivatives (at least one) pay for coefficient.
      exact (bd_bil B (hc i (by omega)) hu).mono
        (by price only [total, gap, hx, hβ])
    refine (((hf w' (by omega)).mono (by price only [len, hx, hβ])).add acc).congr ?_
    evt [he]
    have e : derivs [0, 0] u = f + accel P u := sub_eq_iff_eq_add.mp he
    rw [derivs_perm p, derivs_append, e, map_add, SM.add_apply]

variable [FiniteDimensional ℝ E]

theorem YB.point {w : List (Fin 4)} (h : YB k n b (data t u))
    (hl : w.length + 2 ≤ n) (hc : w.count 0 ≤ 1) (z : ℋ (X 3)) :
    k.Bd b (derivs w u (X.cons t z)) :=
  (h.slice_derivs hc (show 2 + _ ≤ n by omega)).eval le_rfl z

variable {P : ℋ (Medium ι)}

theorem recover_strip {u f : ℋ (St (ι → E))}
    (he : Ev (applyOp P u = f))
    {β : ℝ} (hβ : 0 ≤ β) (hx : 1 ≤ x)
    (hc : Quiet k 0.000001 P)
    (hp : ∀ z : ℋ (X 3), k.Bd β (P (X.cons t z)).p)
    (hf : Strip k t x b f)
    (hi : YBand k x b (data t u)) :
    Strip k t (x+β) (b + 2*x) u := by
  intro n w hl z
  have h := recover_point (n := n) (b := b+2*x) he hβ hx
    (fun w _ => (hc.derivs w _).mono (by price only))
    (hp z) (fun w _ => (hf _ w le_rfl z).mono (by price only [hx]))
    (fun w _ h => ((hi.bound (n := w.length+2) (by omega)).point le_rfl h z).mono (by price only))
    n w hl ((List.count_le_length ..).trans hl)
  exact h.mono (by price only [hx, hl])

theorem Gentle.band_strip {k₀ : Scale} {T : ℋ (Set ℝ)} {s : ℋ ℝ}
    (h : Gentle k k₀ P) (hst : Span k₀ T s t)
    {u f : ℋ (St (ι → E))} (he : Ev (applyOp P u = f))
    {β : ℝ} (hβ : 0 ≤ β) (hx : 1 ≤ x)
    (hp : ∀ z : ℋ (X 3), k.Bd β (P (X.cons t z)).p)
    (hi : YBand k x b (data s u))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Set.Icc s t) → Strip k r x b f) :
    Strip k t (x+β) (b + 1 + 2*x) u :=
  recover_strip he hβ hx h.quiet hp
    ((hf t (by evt [hst]; exact ⟨hst.1, le_rfl⟩)).mono (by price only))
    (h.band hst hx he hi (fun r hr => (hf r hr).spacelike))

/-- Acceleration bound. -/
structure AB (k : Scale) (t : ℋ ℝ) (n : ℕ) (b : ℝ) (u : ℋ (St E)) : Prop where
  spatial : HB k (n-1) b (slice t u)
  jet : JB k t (n-5) b u

/-- Field bound. -/
structure UB (k : Scale) (t : ℋ ℝ) (n : ℕ) (b : ℝ) (u : ℋ (St E)) : Prop where
  spatial : YB k n b (data t u)
  jet : JB k t (n-4) b u

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

namespace AB

theorem all : SourceBd k n b u ↔ ∀ t : ℋ ℝ, AB k t n b u := by
  rw [SourceBd, low_all]
  exact ⟨fun h t => ⟨h.1 t, h.2 t⟩, fun h => ⟨fun t => (h t).spatial, fun t => (h t).jet⟩⟩

theorem mono (h : AB k t n a u) (ha : a ≤ b) : AB k t n b u :=
  ⟨h.spatial.mono ha, h.jet.mono ha⟩

theorem zero : AB k t n b (0 : ℋ (St E)) :=
  ⟨PowerBall.Bd.zero.congr (Ev.all (map_zero _).symm), JB.zero⟩

theorem germ (h : AB k t n a u) (e : Ev (Around t u v)) : AB k t n a v :=
  ⟨h.spatial.congr (e.mono fun e => e.slice_eq), h.jet.germ e⟩

theorem congr (h : AB k t n a u) (e : Ev (u = v)) : AB k t n a v :=
  ⟨h.spatial.congr (e.mono fun e => by rw [e]), h.jet.congr e⟩

theorem add (h : AB k t n b u) (g : AB k t n b v) : AB k t n b (u+v) :=
  ⟨(h.spatial.add g.spatial).congr (Ev.all (map_add ..).symm), h.jet.add g.jet⟩

theorem sub (h : AB k t n b u) (g : AB k t n b v) : AB k t n b (u-v) :=
  ⟨(h.spatial.sub g.spatial).congr (Ev.all (map_sub ..).symm), h.jet.sub g.jet⟩

theorem neg (h : AB k t n b u) : AB k t n b (-u) :=
  ⟨h.spatial.neg.congr (Ev.all (map_neg ..).symm), h.jet.neg⟩

theorem hsum {I : Type*} {f : ℋ (I → St E)} {s : ℋ (Finset I)}
    (hs : k.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → AB k t n b (f i)) :
    AB k t n (a+b) (∑ i ∈ s, f i) := by
  constructor
  · simp only [map_sum]
    exact HB.sum hs fun i hi => (h i hi).spatial
  · exact JB.hsum hs fun i hi => (h i hi).jet

end AB

namespace UB

theorem all : FieldBd k n b u ↔ ∀ t : ℋ ℝ, UB k t n b u := by
  rw [FieldBd, low_all]
  exact ⟨fun h t => ⟨h.1 t, h.2 t⟩, fun h => ⟨fun t => (h t).spatial, fun t => (h t).jet⟩⟩

theorem mono (h : UB k t n a u) (ha : a ≤ b) : UB k t n b u :=
  ⟨h.spatial.mono ha, h.jet.mono ha⟩

theorem zero : UB k t n b (0 : ℋ (St E)) :=
  ⟨PowerBall.Bd.zero.congr (Ev.all (map_zero _).symm), JB.zero⟩

theorem germ (h : UB k t n a u) (e : Ev (Around t u v)) : UB k t n a v :=
  ⟨h.spatial.congr (e.mono fun e => e.data_eq), h.jet.germ e⟩

theorem congr (h : UB k t n a u) (e : Ev (u = v)) : UB k t n a v :=
  ⟨h.spatial.congr (e.mono fun e => by rw [e]), h.jet.congr e⟩

theorem add (h : UB k t n b u) (g : UB k t n b v) : UB k t n b (u+v) :=
  ⟨(h.spatial.add g.spatial).congr (Ev.all (map_add ..).symm), h.jet.add g.jet⟩

theorem sub (h : UB k t n b u) (g : UB k t n b v) : UB k t n b (u-v) :=
  ⟨(h.spatial.sub g.spatial).congr (Ev.all (map_sub ..).symm), h.jet.sub g.jet⟩

theorem neg (h : UB k t n b u) : UB k t n b (-u) :=
  ⟨h.spatial.neg.congr (Ev.all (map_neg ..).symm), h.jet.neg⟩

theorem hsum {I : Type*} {f : ℋ (I → St E)} {s : ℋ (Finset I)}
    (hs : k.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → UB k t n b (f i)) :
    UB k t n (a+b) (∑ i ∈ s, f i) := by
  constructor
  · simp only [map_sum]
    exact YB.sum hs fun i hi => (h i hi).spatial
  · exact JB.hsum hs fun i hi => (h i hi).jet

end UB

theorem AB.sum {I : Type*} {f : ℋ (I → St E)} (s : Finset I)
    (h : ∀ i ∈ s, AB k t n b (f i)) : AB k t n b (∑ i ∈ s, f i) := by
  constructor
  · simp only [map_sum]
    exact PowerBall.Bd.sum _ fun i hi => (h i hi).spatial
  · exact JB.sum s fun i hi => (h i hi).jet

theorem AB.time_shift {s : ℋ ℝ} (h : AB k (t+s) n b u) :
    AB k t n b (shift (X.cons s 0) u) :=
  ⟨h.spatial.congr (Ev.all (slice_time_shift ..).symm), h.jet.time_shift⟩

omit [FiniteDimensional ℝ E] in
theorem data_time_shift (t s) (u : St E) :
    data t (shift (X.cons s 0) u) = data (t+s) u := by
  refine Prod.ext (slice_time_shift ..) ?_
  change slice t (SM.deriv 0 _) = _
  rw [deriv_shift, slice_time_shift]; rfl

theorem UB.time_shift {s : ℋ ℝ} (h : UB k (t+s) n b u) :
    UB k t n b (shift (X.cons s 0) u) :=
  ⟨h.spatial.congr (Ev.all (data_time_shift ..).symm), h.jet.time_shift⟩

theorem AB.bil {v : ℋ (St F)} (h : AB k t n a u) (g : AB k t n b v)
    (B : E →L[ℝ] F →L[ℝ] G) (hn : 3 ≤ n) :
    AB k t n (a+b) (SM.bil B u v) :=
  ⟨h.spatial.bil g.spatial B (by omega), h.jet.bil g.jet B⟩

theorem UB.toAB (h : UB k t n b u) : AB k t n b u :=
  ⟨h.spatial.fst.lower (by omega), h.jet.lower (by omega)⟩

theorem UB.diff (h : UB k t n b u) (w : List (Fin 4)) (hw : w.length ≤ 1)
    (hn : 5 ≤ n) :
    AB k t n b (derivs w u) :=
  ⟨h.spatial.slice_derivs ((List.count_le_length ..).trans hw) (by omega),
    h.jet.diff w (by omega)⟩

theorem UB.bil {v : ℋ (St F)} (h : UB k t n a u) (g : UB k t n b v)
    (B : E →L[ℝ] F →L[ℝ] G) (hn : 3 ≤ n) :
    UB k t n (a+b) (SM.bil B u v) := by
  refine ⟨yb (h.spatial.fst.bil g.spatial.fst B (by omega)) ?_, h.jet.bil g.jet B⟩
  change HB _ _ _ (slice t (SM.deriv 0 (SM.bil _ _ _)))
  simp only [deriv_bil, map_add, slice_bil]
  exact (h.spatial.snd.bil g.toAB.spatial B (by omega)).add
    (h.toAB.spatial.bil g.spatial.snd B (by omega))

theorem UB.mult {f : ℋ (St ℝ)} (hf : UB k t n a f) (h : UB k t n b u)
    (hn : 3 ≤ n) :
    UB k t n (a+b) (SM.mult f u) := hf.bil h _ hn

theorem AB.mult {f : ℋ (St ℝ)} (hf : AB k t n a f) (h : AB k t n b u)
    (hn : 3 ≤ n) :
    AB k t n (a+b) (SM.mult f u) := hf.bil h _ hn

theorem JB.toUB (h : JB k t n b u) (hn : 1 ≤ n) : UB k t n b u :=
  ⟨yb h.slice_bd ((h.diff [0] (by change n-1+1 ≤ n; omega)).slice_bd), h.lower (by omega)⟩

theorem JB.toAB (h : JB k t (n-1) b u) : AB k t n b u :=
  ⟨h.slice_bd, h.lower (by omega)⟩

theorem AB.accel_diff {u : ℋ (St (ι → E))}
    (h : AB k t n a P) (hu : JB k t (n+1) b u) (hn : 3 ≤ n) :
    AB k t n (a+b) (accel P u) := by
  simp only [accel_eq]
  refine AB.sum _ fun s _ =>
    h.bil ((hu.diff s.part ?_).toAB) (s.form (E := E) (ι := ι)) hn
  have := s.length_part
  omega

omit [FiniteDimensional ℝ E] in
theorem Strip.accel_bd {u : ℋ (St (ι → E))}
    (h : Strip k t x a P) (hu : Strip k t x b u) (hx : 0 ≤ x) :
    Strip k t x (a+(b+2*x)) (accel P u) := by
  simp only [accel_eq]
  exact Strip.sum _ fun s _ =>
    (h.bil (hu.diff s.part) (s.form (E := E) (ι := ι)) hx).mono
      (by price only [hx, s.length_part])

omit [FiniteDimensional ℝ E] in
theorem Strip.op_bd {u : ℋ (St (ι → E))}
    (h : Strip k t x a P) (hu : Strip k t x b u) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    Strip k t x (a+(b+2*x)) (applyOp P u) :=
  ((hu.diff [0, 0]).mono (by change b + x*(2:ℕ) ≤ _; price only [ha])).sub (h.accel_bd hu hx)

/-! ## Mixed propagation for X -/

/-- Medium estimates needed to propagate UB at level `n`. -/
structure Ready (k : Scale) (P : ℋ (Medium ι)) (n : ℕ) : Prop where
  level : 10 ≤ n
  budget : Budget k k Set.univ P n
  jets (t : ℋ ℝ) (j : ℕ) : j ≤ n-4 → JB k t j ((j+1:ℝ)/2) P

variable {Q : ℋ (Medium ι)}

theorem Admissible.jet
    (h : Admissible k n (n-4) a Q Set.univ P) (t : ℋ ℝ) :
    JB k t (n-4) (-a) (P-Q) :=
  fun _ hw _ => h.derivs (Ev.all trivial) hw

theorem Admissible.coeff
    (h : Admissible k n (n-4) a Q Set.univ P) (t : ℋ ℝ) :
    AB k t n (-a) (P-Q) :=
  ⟨h.highHB (Ev.all trivial), (h.jet t).lower (by omega)⟩

theorem Gentle.ready (hg : Gentle k k Q) (hn : 10 ≤ n)
    (h : Admissible k n (n-4) a Q Set.univ P) (ha : 10 ≤ a) :
    Ready k P n := by
  refine ⟨hn, (hg.budget (by omega)).perturb (h.mono (by omega) ha), fun t j hj => ?_⟩
  have base := hg.quiet.strip (t := t) (by price only) j
  exact ((((h.jet t).lower hj).mono (by price only [ha])).add (base.mono (by price only))).congr
    (Ev.all (sub_add_cancel ..))

theorem Ready.coeff (h : Ready k P n) (t : ℋ ℝ) :
    AB k t n n P :=
  ⟨(h.budget.high t (Ev.all trivial)).mono (by price only),
   (h.jets t (n-5) (by omega)).mono (by price only [h.level])⟩

namespace Ready

theorem recover (h : Ready k P n) {u f : ℋ (St (ι → E))}
    (he : Ev (applyOp P u = f))
    (hi : YB k n b (data t u)) (hf : AB k t n b f) :
    UB k t n (b + 2*n) u := by
  refine ⟨hi.mono (by price only), fun w hl z => ?_⟩
  refine (recover_point (b := b) (β := 1) (x := 1) he (by price only) le_rfl
    (fun i hl => h.jets _ _ (by omega) i le_rfl z)
    ((h.budget.toCalm.small (Ev.all trivial)).mono (by price only))
    (fun i hl => (hf.jet i (by omega) z).mono (by price only))
    (fun i hl hc => (hi.point ?_ hc z).mono (by price only))
    (n-4) w hl ((List.count_le_length ..).trans hl)).mono (by price only [hl])
  have := h.level; omega

variable {s : ℋ ℝ}

theorem step (h : Ready k P n) (hst : Span k Set.univ s t)
    {u f : ℋ (St (ι → E))}
    (he : Ev (applyOp P u = f)) (hi : YB k n b (data s u))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Set.Icc s t) → AB k r n b f) :
    UB k t n (b + 3*n) u := by
  have hn := h.level
  have spatial := h.budget.step (by omega) hst he hi (fun r hr => (hf r hr).spatial)
  have last := hf t (by evt [hst]; exact ⟨hst.1, le_rfl⟩)
  exact (h.recover he spatial (last.mono (by price only))).mono (by price only)

theorem solve_step (h : Ready k P n) (hst : Span k Set.univ s t)
    {p : ℋ (Datum ι)} {f : ℋ (Fld ι)}
    (hp : YB k n b p)
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Set.Icc s t) → AB k r n b f) :
    UB k t n (b + 3*n) (solve P s (p, f)) :=
  h.step hst (solve_eq h.budget.wave ..)
    (hp.congr ((solve_data h.budget.wave ..).mono Eq.symm)) hf

theorem carry_step (h : Ready k P n) (hst : Span k Set.univ s t)
    {p : ℋ (Datum ι)} (hp : YB k n b p) :
    UB k t n (b + 3*n) (carry P s p) :=
  h.solve_step hst hp fun _ _ => AB.zero

/-- Compare two homogeneous waves if the reference wave has extra regularity. -/
theorem vs_ref (h : Ready k P n) (hst : Span k Set.univ s t)
    (adm : Admissible k n (n-4) a Q Set.univ P)
    (hw : Ev (IsWave Q)) {p q : ℋ (Datum ι)}
    (hi : YB k n (-a+b) (p-q))
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ Set.Icc s t) →
      JB k r (n+1) b (carry Q s q)) :
    UB k t n (-a + b + 3*n) (carry P s p - carry Q s q) := by
  have hn := h.level
  refine h.step hst (f := accel (P-Q) (carry Q s q)) ?_ (hi.congr ?_)
    (fun r hr => (adm.coeff r).accel_diff (hv r hr) (by omega))
  · evt [h.budget.wave, hw] with hp hw
    have pu : applyOp P (carry P s p) = 0 := op_eq_iff.mp (carry_spec hp s p).2
    have qv : applyOp Q (carry Q s q) = 0 := op_eq_iff.mp (carry_spec hw s q).2
    rw [map_sub, pu, ← applyOp_change, qv]
  · evt [h.budget.wave, hw] with hp hw
    rw [map_sub, (carry_spec hp ..).1, (carry_spec hw ..).1]

end Ready

theorem Gentle.carry_strip {s : ℋ ℝ} {p : ℋ (Datum ι)}
    (h : Gentle k k Q) (hst : Span k Set.univ s t)
    (hx : 1 ≤ x) (hp : YBand k x b p) :
    Strip k t (x+1) (b + 1 + 2*x) (carry Q s p) := by
  apply h.band_strip hst (solve_eq h.calm.wave s p 0) (by price only) hx
    (fun z => (h.calm.small (Ev.all trivial)).mono (by price only)) _ (fun _ _ => Strip.zero)
  exact fun m hm => ((hp.bound hm).congr ((solve_data h.calm.wave ..).mono Eq.symm))

end

/-!
# Cutoffs, commutators and time localization
-/

open scoped Dominance
open Slab Slab.SM
open Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {a b : ℝ} {k k₀ : Scale} {t : ℋ ℝ}

section Comm

/-- Commutator of op with a cutoff. -/
def comm (P : Medium ι) :
    St ℝ →ₗ[ℝ] St (ι → E) →ₗ[ℝ] St (ι → E) :=
  let L : Module.End ℝ (St (ι → E)) := applyOp P
  (LinearMap.mulLeft ℝ L - LinearMap.mulRight ℝ L).comp mult

theorem comm_eq (P : Medium ι) (c : St ℝ) (u : St (ι → E)) :
    comm P c u = applyOp P (mult c u) - mult c (applyOp P u) := rfl

section Local
variable (P : Medium ι) {c d : St ℝ} {u v : St (ι → E)}

theorem comm_congr {z : X 4} (hc : c.val =ᶠ[𝓝 z] d.val) (hu : u.val =ᶠ[𝓝 z] v.val) :
    comm P c u z = comm P d v z := by
  simp only [comm_eq, SM.sub_apply, mult_apply, applyOp_apply]
  rw [op_congr rfl hu, hc.eq_of_nhds]
  have e : (mult c u).val =ᶠ[𝓝 z] (mult d v).val := by
    filter_upwards [hc, hu] with x hx hx'
    rw [mult_apply, mult_apply, hx, hx']
  rw [op_congr rfl e]

theorem comm_const (a : ℝ) (u : St (ι → E)) :
    comm P (const a) u = 0 := by
  have scale (v : St (ι → E)) : mult (const a) v = a • v := rfl
  rw [comm_eq, scale, scale, map_smul, sub_self]

theorem comm_off {z : X 4} {a : ℝ} (hc : ∀ᶠ y in 𝓝 z, c y = a) :
    comm P c u z = 0 :=
  (comm_congr P (d := const a) hc (EventuallyEq.refl _ _)).trans
    (by rw [comm_const]; rfl)

end Local

private def dComm (w : List (Fin 4)) (c : St ℝ) (u : St (ι → E)) :=
  derivs w (mult c u) - mult c (derivs w u)

private lemma pull_scalar (s : Wave.AccSlot) (P : Medium ι) (c : St ℝ) (u : St (ι → E)) :
    bil s.form P (mult c u) = mult c (bil s.form P u) := by
  apply SM.ext
  intro x
  simp only [bil_apply, mult_apply, map_smul]

private lemma comm_slots (P : Medium ι) (c : St ℝ) (u : St (ι → E)) :
    comm P c u = dComm [0, 0] c u -
      ∑ s : Wave.AccSlot, bil s.form P (dComm s.part c u) := by
  simp only [dComm, map_sub, pull_scalar, Finset.sum_sub_distrib, ← map_sum, ← accel_eq]
  rw [comm_eq]
  simp only [applyOp, LinearMap.sub_apply, map_sub]
  abel

private lemma single (i : Fin 4) (c : St ℝ) (u : St (ι → E)) :
    dComm [i] c u = mult (derivs [i] c) u := by
  simp [dComm, derivs_cons, derivs_nil, deriv_mult]

private lemma double (i j : Fin 4) (c : St ℝ) (u : St (ι → E)) :
    dComm [i, j] c u = mult (derivs [i, j] c) u +
      mult (derivs [j] c) (derivs [i] u) + mult (derivs [i] c) (derivs [j] u) := by
  simp [dComm, derivs_cons, derivs_nil, deriv_mult, ← add_assoc]

variable [FiniteDimensional ℝ E]
variable {P Q : ℋ (Medium ι)} {c : ℋ (St ℝ)} {u : ℋ (St (ι → E))} {x d : ℝ}

private lemma ab_dComm (hn : 5 ≤ n)
    (hc : JB k t (n+1) a c) (hu : UB k t n b u)
    (w : List (Fin 4)) (hw : w.length ≤ 2) :
    AB k t n (a+b) (dComm w c u) := by
  have cb (w : List (Fin 4)) (hw : w.length ≤ 2) : AB k t n a (derivs w c) :=
    (hc.diff w (by omega)).toAB
  have h3 : 3 ≤ n := by omega
  match w with
  | [] => simp only [dComm, derivs_nil, sub_self]; exact AB.zero
  | [i] =>
    simp only [single]
    exact (cb _ hw).mult hu.toAB h3
  | [i, j] =>
    simp only [double]
    exact (((cb _ hw).mult hu.toAB h3).add
      ((cb _ (by simp)).mult (hu.diff _ le_rfl hn) h3)).add
      ((cb _ (by simp)).mult (hu.diff _ le_rfl hn) h3)
  | _ :: _ :: _ :: _ => simp at hw

/-- Bound commutator in acceleration norm, with only field norm on `u`
(high terms cancel, only one derivative needed). -/
theorem ab_comm (hn : 5 ≤ n) (hd : 0 ≤ d) (hp : AB k t n d P)
    (hc : JB k t (n+1) a c) (hu : UB k t n b u) :
    AB k t n (d+(a+b)) (comm P c u) := by
  simp only [comm_slots]
  exact ((ab_dComm hn hc hu _ le_rfl).mono (by price only [hd])).sub
    (AB.sum _ fun s _ => hp.bil (ab_dComm hn hc hu _ s.length_part)
      (s.form (ι := ι) (E := E)) (by omega))

theorem ab_comm_change (hn : 5 ≤ n) (hp : AB k t n d (P-Q))
    (hc : JB k t (n+1) a c) (hu : JB k t (n+1) b u) :
    AB k t n (d+(a+b)) (comm P c u - comm Q c u) := by
  have h3 : 3 ≤ n := by omega
  have hcu : JB k t (n+1) (a+b) (mult c u) := hc.bil hu _
  refine ((((hc.lower (by omega)).toAB.mult (hp.accel_diff hu h3) h3).mono
    (by price only)).sub (hp.accel_diff hcu h3)).congr (Ev.all ?_)
  intro
  rw [comm_eq, comm_eq, ← applyOp_change, ← applyOp_change, map_sub]
  abel

omit [FiniteDimensional ℝ E] in
theorem Strip.comm_bd (hp : Strip k t x d P)
    (hc : Strip k t x a c) (hu : Strip k t x b u)
    (hx : 0 ≤ x) (hd : 0 ≤ d) :
    Strip k t x (d+(a+b+2*x)) (comm P c u) := by
  simp only [comm_eq]
  exact (hp.op_bd (hc.mult hu hx) hx hd).sub
    ((hc.mult (hp.op_bd hu hx hd) hx).mono (by price only))

end Comm

/-! ## Cutoffs -/

def clock : St ℝ where
  val y := y 0
  smooth := by fun_prop
  per y _ := by simp [stepT]

def ramp (w : St ℝ) (K a : ℝ) : St ℝ where
  val y := Real.smoothTransition (4*K*(w y - a) - 1)
  smooth := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (w.smooth.sub contDiff_const)).sub contDiff_const)
  per _ _ := by rw [w.per]

/-- Smooth switch from 0 to 1 strictly within time interval `[a, a + 1/K]`, for `K > 0`. -/
def riseTime (K a : ℝ) := ramp clock K a

section
variable {K : ℝ} {w : St ℝ} {y : X 4}

theorem ramp_left (h : 4*K*(w y - a) < 1) :
    ∀ᶠ z in 𝓝 y, ramp w K a z = 0 := by
  have c : Continuous (fun z => 4*K*(w z - a)) :=
    .const_mul (.sub w.smooth.continuous continuous_const) _
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds h)] with z hz
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.le)

theorem ramp_right (h : 2 < 4*K*(w y - a)) :
    ∀ᶠ z in 𝓝 y, ramp w K a z = 1 := by
  have c : Continuous (fun z => 4*K*(w z - a)) :=
    .const_mul (.sub w.smooth.continuous continuous_const) _
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds h)] with z hz
  exact Real.smoothTransition.one_of_one_le (by price only [hz])

private lemma ramp_start (hK : 0 < K) (h : w y ≤ a) :
    ∀ᶠ z in 𝓝 y, ramp w K a z = 0 :=
  ramp_left (by price only [hK, h])

private lemma ramp_end (hK : 0 < K) (h : a + 1/K ≤ w y) :
    ∀ᶠ z in 𝓝 y, ramp w K a z = 1 :=
  ramp_right (by price only [hK, h])

theorem rise_left (hK : 0 < K) (h : y 0 ≤ a) :
    ∀ᶠ z in 𝓝 y, riseTime K a z = 0 :=
  ramp_start hK h

theorem rise_right (hK : 0 < K) (h : a + 1/K ≤ y 0) :
    ∀ᶠ z in 𝓝 y, riseTime K a z = 1 :=
  ramp_end hK h

end

private lemma ramp_strip (w : ℋ (St ℝ)) (K a : ℋ ℝ) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ y : ℋ (X 4),
      k.g.Drift ⊤ (fun z => 4*K*w z) y (fun _ => k.val ^ x) 1) :
    Strip k t x 0 (ramp w K a) := by
  refine (band_all hx).mp ((View.band_zero_all hx).mpr fun y => ?_) t
  simp only [Real.rpow_zero]
  have drift : k.g.Drift ⊤ (fun z => 4*K*(w z-a)-1) y (fun _ => k.val ^ x) 1 := by
    simp only [mul_sub]
    exact ((h y).sub (.const _)).sub (.const _)
  exact drift.smoothTransition

theorem rise_strip (k : Scale) {K : ℋ ℝ} (hK : k.Bd 1 K) (a : ℋ ℝ) :
    Strip k t 1 0 (riseTime K a) := by
  refine ramp_strip clock K a 1 (by price only) fun y => ?_
  refine Gauge.Drift.of_linear
    ((4*K) • (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ)) fun i => ?_
  change k.g.Dom (4*K*(axis (X 4) i 0)) (1*(k.val ^ (1:ℝ)))
  dominance only [hK]

/-- Cut off at an inlet. The ramp starts beyond `K^(-8)`
and finishes before `K^(-6)` for large K. -/
def gate (K : ℝ) (w : St ℝ) : St ℝ :=
  ramp w (K ^ (7:ℝ)) (K ^ (-8:ℝ))

theorem gate_strip {w : ℋ (St ℝ)} (h : Quiet k 0.000001 w) :
    Strip k t 8 0 (gate k.val w) := by
  refine ramp_strip w _ _ 8 (by price only) fun y => ?_
  change k.g.Drift _ ((4*(k.val ^ (7:ℝ))) • w : St ℝ).val ..
  refine ⟨fun _ _ => Ev.all (SM.cat _), fun v hv _ _ => ?_⟩
  have e : 1 ≤ v.length := List.length_pos_iff.mpr hv
  simp only [← derivs_apply, map_smul, SM.smul_apply, one_mul, List.map_const',
    List.prod_replicate]
  dominance only [e, h.derivs v y]

def GateGood (K : ℝ) (w : St ℝ) : Prop :=
  (∀ y, w y < K ^ (-10:ℝ) → gate K w y = 0) ∧
  (∀ y, K ^ (-6:ℝ) ≤ w y → gate K w y = 1)

theorem gate_good (k : Scale) (w : ℋ (St ℝ)) : Ev (GateGood k.val w) := by
  have h1 : Ev (k.val ^ (-10:ℝ) < k.val ^ (-8:ℝ)) := by dominance only
  have h2 : Ev (k.val ^ (-8:ℝ) + 1/k.val ^ (7:ℝ) < k.val ^ (-6:ℝ)) := by dominance only
  evt [h1, h2]
  have p : 0 < k.val ^ (7:ℝ) := Real.rpow_pos_of_pos k.pos _
  exact ⟨fun _ h => (ramp_start p (h.trans h1).le).self_of_nhds,
    fun _ h => (ramp_end p (h2.le.trans h)).self_of_nhds⟩

/-! ## Time periodization -/

section Periodize

def lap (T t : ℝ) (i : ℕ) : ℤ := ⌊-t/T⌋ - 3 + i
def offset (T : ℝ) (j : ℤ) : X 4 := X.cons (j*T) 0

def unfoldLaps (T : ℝ) (M : ℕ) (t : ℝ) (u : St E) : St E :=
  ∑ i ∈ Finset.range (M+8), shift (offset T (lap T t i)) u

/-- Time periodization with local finite sum formula. -/
structure Wrapped (T : ℝ) (M : ℕ) (u v : St E) : Prop where
  periodic : Periodic T v
  formula (t : ℝ) : Around t (unfoldLaps T M t u) v

variable {T : ℝ} {M : ℕ}

private theorem offset_add (T : ℝ) (j k : ℤ) :
    offset T (j+k) = offset T j + offset T k := by
  unfold offset
  rw [Int.cast_add, add_mul, ← X.cons_add, add_zero]

theorem Periodic.lap {u : St E} (h : Periodic T u) (j : ℤ) (y : X 4) :
    u (y + offset T j) = u y := by
  have e : offset T j = j • X.cons T 0 := by
    ext i; cases i using Fin.cases <;> simp [offset, zsmul_eq_mul]
  rw [e]; exact Function.Periodic.zsmul h j y

private theorem floor_lap (t : ℝ) (hT : 1 ≤ T) :
    t + (⌊-t/T⌋:ℝ) * T ∈ Icc (-T) 0 := by
  constructor <;> price only [Int.floor_le (-t/T), Int.lt_floor_add_one (-t/T), hT]

private theorem lap_range (t : ℝ) (hT : 1 ≤ T) (j : ℤ)
    (h : t + j*T ∈ Icc (-2) ((M:ℝ)+1)) :
    j ∈ (Finset.range (M+8)).image (lap T t) := by
  obtain ⟨l, r⟩ := floor_lap t hT
  let i := j - ⌊-t/T⌋ + 3
  have ilo : 0 ≤ i := by unfold i; price only [h.1, r, hT]
  have ihi : i < M + 8 := by unfold i; price only [h.2, l, hT]
  refine Finset.mem_image.mpr ⟨i.toNat, Finset.mem_range.mpr (by omega), ?_⟩
  rw [lap, Int.toNat_of_nonneg ilo]; unfold i; omega

/-- Time-periodize `u` (supported in times `[-1, M]`). The sum over
integer shifts locally reduces to an explicit finite one; this also makes
it easy to apply the estimates. -/
theorem wrap (hT : 1 ≤ T) {u : St E}
    (hs : ∀ y, y 0 ∉ Icc (-1) (M:ℝ) → u y = 0) :
    ∃ v : St E, Wrapped T M u v := by
  let v (y : X 4) := ∑' j : ℤ, u (y + offset T j)
  have form (t : ℝ) (y : X 4) (e : y 0 = t) :
      v =ᶠ[𝓝 y] (unfoldLaps T M t u).val := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (Ioo_mem_nhds (by price only [e] : t-1 < y 0) (by price only [e] : y 0 < t+1))] with z hz
    have zero (j) (hj : j ∉ (Finset.range (M+8)).image (lap T t)) :
        u (z + offset T j) = 0 := by
      apply hs; intro h
      simp only [Pi.add_apply, offset, X.cons_zero] at h
      exact hj (lap_range t hT j (by constructor <;> price only [hz.1, hz.2, h.1, h.2]))
    simp only [v, tsum_eq_sum zero, unfoldLaps, SM.sum_apply, shift_apply]
    rw [Finset.sum_image]
    intro i _ j _ e; unfold lap at e; omega
  refine ⟨⟨v, ?_, ?_⟩, ?_, fun t z => (form t _ rfl).symm⟩
  · exact contDiff_iff_contDiffAt.mpr fun y =>
      (unfoldLaps T M _ u).smooth.contDiffAt.congr_of_eventuallyEq (form _ y rfl)
  · intro y k
    unfold v; exact tsum_congr fun j => by rw [add_right_comm, u.per]
  intro y
  change v (y + _) = v y
  unfold v
  rw [← (Equiv.addLeft (1:ℤ)).tsum_eq (fun j => u (y + offset T j))]
  apply tsum_congr
  intro j
  change _ = u (y + offset T (1+j))
  rw [offset_add, ← add_assoc]
  simp [offset]

private lemma sum_lap (hT : 1 ≤ T) (M : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (y : X 4) :
    ∑ i ∈ Finset.range (M+8),
      (riseTime K 0 - riseTime K T) (y + offset T (lap T (y 0) i)) = 1 := by
  let z i := y + offset T (lap T (y 0) i)
  let b i := riseTime K T (z i)
  let a := y 0 + (⌊-y 0/T⌋:ℝ)*T
  have Z (i : ℕ) : z i 0 = a + ((i:ℝ)-3)*T := by
    simp only [z, a, Pi.add_apply, offset, lap, X.cons_zero, Int.cast_add,
      Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    ring
  have e (i : ℕ) : riseTime K 0 (z i) = b (i+1) :=
    have h : z i 0 - 0 = z (i+1) 0 - T := by price only [Z i, Z (i+1)]
    congrArg (fun a => Real.smoothTransition (4*K*a - 1)) h
  change ∑ i ∈ _, (riseTime K 0 (z i) - b i) = _
  simp only [e, Finset.sum_range_sub]
  obtain ⟨l, r⟩ : a ∈ Icc (-T) 0 := floor_lap (y 0) hT
  have hk : 0 < K := by price only [hK]
  have e0 : b 0 = 0 := (rise_left hk (by price only [Z 0, r, hT])).self_of_nhds
  have e1 : b (M+8) = 1 :=
    (rise_right hk (by price only [Z (M+8), l, hT, hK])).self_of_nhds
  rw [e0, e1, sub_zero]

/-- Cut a periodic `f` to support in times `[0, T + 1/K]`; the finite
shift sum restores `f`. -/
theorem unfold_partition (hT : 1 ≤ T) (M : ℕ) {K : ℝ} (hK : 1 ≤ K)
    {f : St E} (hf : Periodic T f) (y : X 4) :
    unfoldLaps T M (y 0) (mult (riseTime K 0 - riseTime K T) f) y = f y := by
  simp only [unfoldLaps, SM.sum_apply, shift_apply, mult_apply, hf.lap]
  rw [← Finset.sum_smul, sum_lap hT M hK, one_smul]

theorem Wrapped.eval {u v : St E} (h : Wrapped T M u v) (y : X 4) :
    v y = ∑ i ∈ Finset.range (M+8), u (y + offset T (lap T (y 0) i)) := by
  have e := (h.formula (y 0) y.tail).eq_of_nhds
  rw [X.cons_tail] at e
  simp only [← e, unfoldLaps, SM.sum_apply, shift_apply]

theorem Wrapped.vanish {u v : St E} (h : Wrapped T M u v)
    {w : St ℝ} (hw : Periodic T w) (hz : ∀ y, w y < b → u y = 0) :
    ∀ y, w y < b → v y = 0 := by
  intro y hy
  rw [h.eval]
  exact Finset.sum_eq_zero fun _ _ => hz _ (by rw [hw.lap]; exact hy)

theorem Wrapped.operator {u v : St (ι → E)}
    (h : Wrapped T M u v) {P : Medium ι} (hp : Periodic T P) (y : X 4) :
    op P v y =
      ∑ i ∈ Finset.range (M+8), op P u (y + offset T (lap T (y 0) i)) := by
  have e := h.formula (y 0) y.tail; rw [X.cons_tail] at e
  rw [op_congr rfl e.symm, ← applyOp_apply, unfoldLaps, map_sum, SM.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [applyOp_apply, ← op_shift]
  have eP (j) : shift (offset T j) P = P := SM.ext fun z => hp.lap j z
  rw [eP]

end Periodize

section
variable {T : ℋ ℝ} {M : ℋ ℕ}

theorem Strip.wrap {x : ℝ} {u v : ℋ (St E)}
    (h : Ev (Wrapped T M u v))
    (hc : k.Bd a ((Finset.range (M+8)).card : ℋ ℝ))
    (hu : ∀ s : ℋ ℝ, Strip k s x b u) :
    Strip k t x (a+b) v := by
  refine germ ?_ (h.mono fun h => h.formula t)
  unfold unfoldLaps
  exact hsum hc fun _ _ => (hu _).time_shift

variable [FiniteDimensional ℝ E]

theorem AB.wrap {u v : ℋ (St E)}
    (h : Ev (Wrapped T M u v))
    (hc : k.Bd a ((Finset.range (M+8)).card : ℋ ℝ))
    (hu : ∀ s : ℋ ℝ, AB k s n b u) :
    AB k t n (a+b) v := by
  refine germ ?_ (h.mono fun h => h.formula t)
  unfold unfoldLaps
  exact hsum hc fun _ _ => (hu _).time_shift

theorem UB.wrap {u v : ℋ (St E)}
    (h : Ev (Wrapped T M u v))
    (hc : k.Bd a ((Finset.range (M+8)).card : ℋ ℝ))
    (hu : ∀ s : ℋ ℝ, UB k s n b u) :
    UB k t n (a+b) v := by
  refine germ ?_ (h.mono fun h => h.formula t)
  unfold unfoldLaps
  exact hsum hc fun _ _ => (hu _).time_shift

end

/-! ## Interpolation on a time grid -/

section Blend

/-- Piece indexed by j in ℤ, between u_j and u_{j+1}
on the slab starting j/K. -/
def piece (K : ℝ) (u : ℤ → St E) (j : ℤ) : St E :=
  u j + mult (riseTime K (j/K)) (u (j+1) - u j)

private lemma piece_seam {K : ℝ} (hK : 0 < K) (u : ℤ → St E) (j : ℤ)
    (y : X 4) (hy : y 0 = j/K) :
    (piece K u (j-1)).val =ᶠ[𝓝 y] (piece K u j).val := by
  have hr := rise_right hK (show ((j-1:ℤ):ℝ)/K + 1/K ≤ y 0 by price only [hy])
  filter_upwards [rise_left hK (show y 0 ≤ j/K from hy.le), hr] with z h0 h1
  push_cast at h1
  simp [piece, mult_apply, h0, h1]

/-- Blend fields indexed on the time grid `j/K`. -/
theorem blend {K : ℝ} (hK : 0 < K) (u : ℤ → St E) :
    ∃ v : St E, ∀ t : ℝ, Around t (piece K u ⌊t*K⌋) v := by
  let v (y : X 4) := piece K u ⌊y 0*K⌋ y
  have germ (y : X 4) : v =ᶠ[𝓝 y] (piece K u ⌊y 0*K⌋).val := by
    let j := ⌊y 0*K⌋
    have up : y 0*K < (j:ℝ)+1 := Int.lt_floor_add_one _
    have lo : (j:ℝ) ≤ y 0*K := Int.floor_le _
    have c : Continuous (fun z : X 4 => z 0*K) := by fun_prop
    change v =ᶠ[𝓝 y] (piece K u j).val
    rcases lo.eq_or_lt with e | h
    · have seam := piece_seam hK u j y (by price only [hK, up, e])
      have low : (j:ℝ)-1 < y 0*K := by price only [e]
      filter_upwards [c.continuousAt.eventually (Ioo_mem_nhds low up), seam] with z hz seam
      unfold v
      rcases le_or_gt (j:ℝ) (z 0*K) with h | h
      · rw [Int.floor_eq_iff.mpr ⟨h, hz.2⟩]
      · have e : ⌊z 0*K⌋ = j-1 := Int.floor_eq_iff.mpr
          ⟨by simpa using hz.1.le, by price only [h]⟩
        rw [e]; exact seam
    · filter_upwards [c.continuousAt.eventually (Ioo_mem_nhds h up)] with z hz
      unfold v
      rw [Int.floor_eq_iff.mpr ⟨hz.1.le, hz.2⟩]
  refine ⟨⟨v, ?_, ?_⟩, fun _ _ => (germ _).symm⟩
  · exact contDiff_iff_contDiffAt.mpr fun y =>
      (piece K u _).smooth.contDiffAt.congr_of_eventuallyEq (germ y)
  · intro y k
    unfold v
    rw [SM.per]
    simp [stepT]

end Blend

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
