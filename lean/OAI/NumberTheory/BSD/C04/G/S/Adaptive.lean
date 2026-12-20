module

public import OAI.NumberTheory.BSD.C04.G.S.Plane
public import OAI.NumberTheory.HeckeWeil.M.Game
import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Search

open ShaFiniteness HeckeWeil.AR HeckeWeil.M HeckeWeil.M.Gauss MeasureTheory Set Filter

variable {J K : Type*} [RankLat J]

/-- Grade: on yes meet with the already graded threshold cut, on no join with it. -/
def grade (G : K → F J) : History K → J → J
  | [], U => U
  | q :: h, U =>
      let D := grade G h (cut (G q.key) q.t)
      if q.yes then grade G h U ⊓ D else grade G h U ⊔ D

lemma grade_mono (G : K → F J) (h : History K) : Monotone (grade G h) := by
  induction h with
  | nil => intro _ _ l; simpa [grade]
  | cons q h ih =>
    intro _ _ l
    simp only [grade]
    split
    · exact inf_le_inf (ih l) le_rfl
    · exact sup_le_sup (ih l) le_rfl

/-- Seeking a lower bound on rank gap U mod N. -/
def hunt (G : K → F J) (U N : J) : HeckeWeil.M.Game K where
  budget h := gap (grade G h U) (grade G h N)
  nonneg h := gap_nonneg _ _
  branch h i t := by
    simp only [grade, ↓reduceIte, Bool.false_eq_true]
    simpa using gap_sort (grade G h U) (grade G h (cut (G i) t))
      (grade G h N) (grade G h (cut (G i) t))

variable {G : K → F J}

lemma hunt_nil (G : K → F J) (U N : J) :
    (hunt G U N).budget [] = gap U N := by simp [hunt, grade]

/-- Version on events; after `dye` differences of events become differences restricted to
the history. -/
private def dye : History K → Set (Sample K) → Set (Sample K)
  | [], s => s
  | q :: h, s =>
      let d := dye h {ω | q.t ≤ ω q.key}
      if q.yes then dye h s ∩ d else dye h s ∪ d

private lemma dye_diff (h : History K) (s t : Set (Sample K)) :
    dye h s \ dye h t = h.event ∩ (s \ t) := by
  induction h generalizing s t with
  | nil => simp [dye, History.event]
  | cons q h ih =>
    ext ω
    have H (s t : Set (Sample K)) := Set.ext_iff.mp (ih s t) ω
    have st := H s t
    have sd := H s {ω | q.t ≤ ω q.key}
    have dt := H {ω | q.t ≤ ω q.key} t
    simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq] at st sd dt
    simp only [History.event, Ask.event, dye]
    split <;> simp only [mem_inter_iff, Set.mem_sdiff, mem_union, mem_compl_iff, mem_ofPred_eq] <;>
      clear ih H <;> grind only

private lemma dye_read {Q : Set K} (h : History K) (ok : h.uses Q) {U s}
    (r : Reads G Q U s) : Reads G Q (grade G h U) (dye h s) := by
  induction h generalizing U s with
  | nil => simpa [grade, dye]
  | cons q h ih =>
    have o : History.uses h Q := fun v hv => ok v (by simp [hv])
    have a := ih o r
    have b := ih o (.cut (ok q (by simp)) q.t)
    simp only [grade, dye]
    split
    · exact .inf a b
    · exact .sup a b

/-- Rank above graded bottom = event probability restricted to history. -/
lemma grade_mass {q} (W : Plane G q) {U s} (r : Reads G q U s)
    (h : History K) (ok : h.uses q) :
    len (grade G h U) - len (grade G h ⊥) = W.P.real (h.event ∩ s) := by
  rw [← gap_of_ge (grade_mono G h (bot_le (a := U))),
    W.gap_mass (dye_read h ok r) (dye_read h ok .bot),
    dye_diff, sdiff_empty]

lemma hunt_event {q q'} (W : Plane G q) (V : Plane G q')
    {U N U' : J} {a b c}
    (sub : U' ≤ U)
    (win : Reads G q U' a)
    (loss : Reads G q' N b)
    {Q : Set K} (hw : Q ⊆ q) (hv : Q ⊆ q')
    (m : MeasurableSet[fields Q] c)
    (decode : ∀ᵐ ω ∂W.P, ω ∈ c → ω ∈ a) :
    (hunt G U N).Gets Q (fun s => V.P.real ((s ∩ c) \ b)) := by
  let p s := V.P.real (s ∩ c) - V.P.real (s ∩ b)
  have cp : Charge p :=
    ((Charge.measure V.P).restrict c).sub ((Charge.measure V.P).restrict b)
  have get : (hunt G U N).Gets Q p := by
    intro h ok
    dsimp only [p]
    rw [V.agree W hv hw ((History.meas ok).inter m)]
    have ac : W.P.real (h.event ∩ c) ≤ W.P.real (h.event ∩ a) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [decode] with ω hω
      exact fun h => ⟨h.1, hω h.2⟩
    refine (sub_le_sub ac le_rfl).trans ?_
    rw [← grade_mass W win h (fun q hq => hw (ok q hq)),
      ← grade_mass V loss h (fun q hq => hv (ok q hq)),
      sub_sub_sub_cancel_right]
    exact (sub_le_gap _ _).trans (gap_mono (grade_mono G h sub) le_rfl)
  convert! get.restrict m cp using 1
  funext s
  dsimp only [p]
  rw [inter_assoc, inter_self]
  exact (eq_sub_iff_add_eq').mpr (measureReal_inter_add_sdiff loss.meas)

variable {L : Type*}

/-- A family of successful leaves whose events can be checked adaptively.
Each leaf comes with a finite set of query keys. Any nontrivial subfamily
can be split so that leaves on opposite sides differ in observations common
to that subfamily. -/
structure Adaptive (obs : L → Set K) (E : L → Set (Sample K)) : Prop where
  finite l : (obs l).Finite
  meas l : MeasurableSet[fields (obs l)] (E l)
  separate (s : Set L) : s.Nontrivial → ∃ B : Set L, (s ∩ B).Nonempty ∧ (s \ B).Nonempty ∧
    ∀ l ∈ s ∩ B, ∀ l' ∈ s \ B, ∀ ω ∈ E l, ∀ ω' ∈ E l',
      ∃ k, (∀ x ∈ s, k ∈ obs x) ∧ ω k ≠ ω' k

namespace Adaptive

variable {obs : L → Set K} {E : L → Set (Sample K)} (h : Adaptive obs E)

include h in
lemma translate (d : Sample K) : Adaptive obs (fun l => (· + d) ⁻¹' E l) where
  finite := h.finite
  meas l := by
    obtain ⟨c, hc, he⟩ := h.meas l
    rw [← he]
    let f (x : Sample (obs l)) (k : obs l) := x k + d k
    exact ⟨f ⁻¹' c, (show Measurable f by unfold f; fun_prop) hc, rfl⟩
  separate s hs := by
    obtain ⟨B, left, right, sep⟩ := h.separate s hs
    refine ⟨B, left, right, fun l hl l' hl' ω hω ω' hω' => ?_⟩
    obtain ⟨k, hk, diff⟩ := sep l hl l' hl' (ω + d) hω (ω' + d) hω'
    exact ⟨k, hk, fun e => diff (congrArg (· + d k) e)⟩

/-- Observation projection of a cylinder is analytic. -/
private lemma analytic {p q : Set K} (fin : p.Finite) (sub : q ⊆ p)
    {s : Set (Sample K)} (m : MeasurableSet[fields p] s) :
    AnalyticSet ((fun ω k => ω (k : q).val) '' s) := by
  classical
  have : Finite p := fin
  obtain ⟨c, hc, rfl⟩ := m
  let f (x : Sample p) (k : q) := x ⟨k, sub k.2⟩
  have h : AnalyticSet (f '' c) :=
    hc.analyticSet.image_of_continuous (continuous_pi fun _ => continuous_apply _)
  convert h using 1
  apply Subset.antisymm
  · rintro _ ⟨ω, hω, rfl⟩
    exact ⟨fun k => ω k.val, hω, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    let ω (k : K) := if h : k ∈ p then x ⟨k, h⟩ else 0
    have r : (fun k : p => ω k) = x := funext (fun k => dite_eq_left k.2)
    exact ⟨ω, show (fun k : p => ω k) ∈ c by rwa [r], congrArg f r⟩

private def common (obs : L → Set K) (s : Finset L) : Set K :=
  {k | ∀ x ∈ s, k ∈ obs x}

include h

private lemma classifier {s : Finset L} (hs : (s : Set L).Nontrivial) :
    ∃ B : Set L, ((s : Set L) ∩ B).Nonempty ∧ ((s : Set L) \ B).Nonempty ∧
      ∃ c : Set (Sample K), MeasurableSet[fields (common obs s)] c ∧
        ∀ l ∈ s, ∀ ω ∈ E l, ω ∈ c ↔ l ∈ B := by
  obtain ⟨B, left, right, sep⟩ := h.separate s hs
  let q := common obs s
  have : Finite q := by
    obtain ⟨l, hl, _⟩ := left
    exact (h.finite l).subset (show q ⊆ obs l from fun _ hk => hk l hl)
  let p (ω : Sample K) (k : q) := ω k
  let A (b : Set L) := ⋃ l : ↥((s : Set L) ∩ b), p '' E l
  have ana (b : Set L) : AnalyticSet (A b) := by
    have : Finite ↥((s : Set L) ∩ b) := s.finite_toSet.inter_of_left b
    exact .iUnion (fun l => analytic (q := q) (h.finite l) (fun _ hk => hk l l.2.1) (h.meas l))
  have disj : Disjoint (A B) (A Bᶜ) := by
    rw [Set.disjoint_left]
    intro _ hx hy
    obtain ⟨l, ω, hω, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨l', ω', hω', eq⟩ := mem_iUnion.mp hy
    obtain ⟨k, hk, ne⟩ := sep l l.2 l' l'.2 ω hω ω' hω'
    exact ne (congrFun eq.symm ⟨k, hk⟩)
  obtain ⟨c, sub, dj, m⟩ := (ana B).measurablySeparable (ana Bᶜ) disj
  refine ⟨B, left, right, p ⁻¹' c, ⟨c, m, rfl⟩, fun l hl ω hω => ⟨?_, ?_⟩⟩
  · intro hc
    by_contra hn
    exact Set.disjoint_left.mp dj
      (mem_iUnion.mpr ⟨⟨l, hl, hn⟩, ω, hω, rfl⟩ : p ω ∈ A Bᶜ) hc
  · exact fun hb => sub (mem_iUnion.mpr ⟨⟨l, hl, hb⟩, ω, hω, rfl⟩ : p ω ∈ A B)

private lemma paste {g : HeckeWeil.M.Game K} {f : L → Set (Sample K) → ℝ}
    (cp : ∀ l, Charge (f l))
    (get : ∀ l, g.Gets (obs l) (fun t => f l (t ∩ E l))) (s : Finset L) :
    g.Gets (common obs s) (fun t => ∑ l ∈ s, f l (t ∩ E l)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : (s : Set L).Nontrivial
    · obtain ⟨B, left, right, c, m, decide⟩ := h.classifier hs
      let v := s.filter (· ∈ B)
      let w := s.filter (· ∉ B)
      have vl : v ⊂ s := by
        obtain ⟨l, hl, hn⟩ := right
        exact ⟨Finset.filter_subset .., fun sub => hn (Finset.mem_filter.mp (sub hl)).2⟩
      have wl : w ⊂ s := by
        obtain ⟨l, hl, hn⟩ := left
        exact ⟨Finset.filter_subset .., fun sub => (Finset.mem_filter.mp (sub hl)).2 hn⟩
      let p (u : Finset L) (t : Set (Sample K)) := ∑ l ∈ u, f l (t ∩ E l)
      have ch u : Charge (p u) := Charge.sum (fun l _ => (cp l).restrict _)
      have get' u (hu : u ⊂ s) : g.Gets (common obs s) (p u) :=
        (ih u hu).mono (fun _ hk l hl => hk l (hu.1 hl))
      convert! HeckeWeil.M.Game.fork m (ch v) (ch w) (get' v vl) (get' w wl) using 1
      funext t
      rw [← Finset.sum_filter_add_sum_filter_not s (· ∈ B)]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
      · intro l hl
        obtain ⟨hl, hy⟩ := Finset.mem_filter.mp hl
        have sub : E l ⊆ c := fun _ he => (decide l hl _ he).mpr hy
        rw [inter_assoc, inter_eq_right.mpr sub]
      · intro l hl
        obtain ⟨hl, hn⟩ := Finset.mem_filter.mp hl
        have sub : E l ⊆ cᶜ := fun _ he hc => hn ((decide l hl _ he).mp hc)
        rw [sdiff_eq_compl_inter, inter_comm cᶜ, inter_assoc, inter_eq_right.mpr sub]
    · rcases s.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
      · simp only [Finset.sum_empty]; exact HeckeWeil.M.Game.gets_zero
      · have he : s = {l} := by
          ext x
          rw [Finset.mem_singleton]
          exact ⟨fun hx => by_contra fun ne => hs ⟨x, hx, l, hl, ne⟩, fun e => e ▸ hl⟩
        subst s
        simp only [Finset.sum_singleton]
        exact (get l).mono (fun _ hk => hk l hl)

/-- Gap bound for an adaptive family. The win may be read on a different plane per
leaf; it suffices to have some win below U a.s. certified, separately per leaf.
Loss can be read endogenously on another per-leaf plane. -/
lemma gap_bound {q : L → Set K} (V : ∀ l, Plane G (q l))
    (read : ∀ l, obs l ⊆ q l)
    {U N : J} {loss : L → Set (Sample K)}
    (loss_read : ∀ l, Reads G (q l) N (loss l))
    (wins : ∀ l, ∃ r, ∃ W : Plane G r, obs l ⊆ r ∧
      ∃ U' a, U' ≤ U ∧ Reads G r U' a ∧ (∀ᵐ ω ∂W.P, ω ∈ E l → ω ∈ a))
    (s : Finset L) :
    ∑ l ∈ s, (V l).P.real (E l \ loss l) ≤ gap U N := by
  let f l t := (V l).P.real (t \ loss l)
  have ch l : Charge (f l) := (Charge.measure (V l).P).restrict (loss l)ᶜ
  have get l : (hunt G U N).Gets (obs l) (fun t => f l (t ∩ E l)) := by
    obtain ⟨r, W, rd, _, _, le, win, sure⟩ := wins l
    exact hunt_event W (V l) le win (loss_read l) rd (read l) (h.meas l) sure
  simpa [History.event, f, hunt_nil] using h.paste ch get s [] (by simp [History.uses])

lemma total_bound {q : L → Set K} (V : ∀ l, Plane G (q l))
    (read : ∀ l, obs l ⊆ q l)
    (s : Finset L) :
    ∑ l ∈ s, (V l).P.real (E l) ≤ total J := by
  simpa [gap_eq] using h.gap_bound V read (fun _ => .bot)
    (fun l => ⟨_, V l, read l, _, _, le_rfl, .top, .of_forall (by simp)⟩) s

/-- Bound total probability on exceptional events across the adaptive leaves in a subfamily
(e.g. with one fixed target). Use per-leaf exponents inducing a common tilt of observations. -/
lemma tilt_bound {q : L → Set K} (V : ∀ l, Plane G (q l))
    (read : ∀ l, obs l ⊆ q l)
    (rank : total J = 1)
    (s : Finset L) (X : L → RV K) (d : Sample K)
    (tilt : ∀ l ∈ s, ∀ k ∈ obs l, (V l).c (coord k) (X l) = d k)
    {B : L → Set (Sample K)} (m : ∀ l ∈ s, MeasurableSet (B l))
    {u : ℝ}
    (bound : ∀ l ∈ s, ∀ ω ∈ E l ∩ B l, (V l).c (X l) (X l) / 2 - X l ω ≤ u) :
    ∑ l ∈ s, (V l).P.real (E l ∩ B l) ≤ Real.exp u := by
  let E' l := (· + d) ⁻¹' E l
  have mass : ∑ l ∈ s, (V l).P.real (E' l) ≤ 1 :=
    ((h.translate d).total_bound V read s).trans_eq rank
  refine le_trans ?_ (mul_le_of_le_one_right (Real.exp_pos u).le mass)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => (V l).upper (X l)
    ((fields_le_full _ (h.meas l)).inter (m l hl)) (bound l hl) ?_
  intro ω hω
  change ω + d ∈ E l
  have hω' := hω.1
  obtain ⟨c, _, e⟩ := h.meas l
  rw [← e] at hω' ⊢
  change (fun k : obs l => ω k + d k) ∈ c
  change (fun k : obs l => ω k + (V l).c (coord k) (X l)) ∈ c at hω'
  simpa only [fun (k : obs l) => tilt l hl k k.2] using hω'

end Adaptive

end OAI.NumberTheory.BSD.C04.G.Search
