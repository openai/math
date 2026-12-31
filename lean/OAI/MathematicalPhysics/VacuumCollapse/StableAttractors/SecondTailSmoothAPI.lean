module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Sound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI

-- internal

/-!
# Basic manipulations of WSmooth

In particular:
* strip estimates, both costed and (below tail order) uncosted;
* insensitive to extension across the faces and at the axis;
* partial derivatives (time derivatives preserve order);
* stability under products.

To differentiate the splitting, we note that the lower region where the two
fields agree — even cut down to just the rectangular cove, where the supplied
regular part is controlled — is thick.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

namespace Tail

open Wedge Set

variable {G : Gauge} {D : ℋ Drum} {I : ℋ (Set ℝ)}
variable {w : ℋ (ℝ → ℝ)} {b : ℝ}

-- begin internal

open scoped Accelerate
open Filter Topology

private theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev.wl {p q : ℋ Prop} (h : Ev (p ∧ q)) : Ev p := (Ev.and_iff.mp h).1
private theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev.wr {p q : ℋ Prop} (h : Ev (p ∧ q)) : Ev q := (Ev.and_iff.mp h).2

-- end internal

theorem Past.univ : Past Set.univ := /-impl-/
  ⟨isOpen_univ, fun _ _ _ _ => trivial⟩

theorem Past.Iio (a : ℝ) : Past (Set.Iio a) := /-impl-/
  ⟨isOpen_Iio, fun _ _ h h' => h.trans_lt h'⟩

theorem Envelope.one (G : Gauge) {r : ℝ} (hr : 0 ≤ r) (I : ℋ (Set ℝ)) :
    Envelope G r I 1 := /-impl-/ by
  refine ⟨Ev.all (fun _ _ => zero_le_one), fun {s t} h => .of_le ?_⟩
  evt [h] with h
  simpa only [Pi.one_apply, one_mul, Real.norm_of_nonneg zero_le_one,
    abs_of_pos (Real.exp_pos _)] using Real.one_le_exp (mul_nonneg hr (sub_nonneg.mpr h.1))

theorem Tidy.const (G : Gauge) {D : Drum} {δ : ℝ} (h : D.Sturdy δ) :
    Tidy G D := /-impl-/
  ⟨⟨_, Ev.all h⟩, .const _, .const _, .const _⟩

theorem Tidy.sound (h : Tidy G D) : Ev D.Sound := /-impl-/ by
  obtain ⟨_, h⟩ := h.sturdy
  exact h.mono fun h => h.toSound

/-! ## Linear operations -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : ℋ (X 4 → E)}

-- begin internal

private theorem WSmooth.prodMk (h : WSmooth G D I w b f)
    {g : ℋ (X 4 → F)} (h' : WSmooth G D I w b g) :
    WSmooth G D I w b (fun x => (f x, g x)) := by
  obtain ⟨a, ha⟩ := h.split
  obtain ⟨a', ha'⟩ := h'.split
  refine ⟨⟨(fun x => (a x, a' x)), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ hx => (ha.regular _ hx).prodMk (ha'.regular _ hx)
  · evt [ha.pure.below, ha'.pure.below] with H H'
    intro x hx hc hp hl
    exact Prod.ext (H x hx hc hp hl) (H' x hx hc hp hl)
  · exact fun _ hx => (ha.pure.local_uc _ hx).prod (ha'.pure.local_uc _ hx)
  · exact fun _ hx => (ha.pure.band _ hx).prodMk (ha'.pure.band _ hx)
  · exact fun _ hx => (h.outside _ hx).prodMk (h'.outside _ hx)

private theorem WSmooth.morphism (h : WSmooth G D I w b f)
    {L : ℋ (E →L[ℝ] F)} (hL : G.Dom L 1) :
    WSmooth G D I w b (L ∘ f) := by
  obtain ⟨a, ha⟩ := h.split
  have post {u : ℋ (X 4 → E)} {x : ℋ (X 4)} {c : ℋ (Fin 4 → ℝ)} {s : ℋ ℝ}
      (hu : G.Sym ⊤ u x c s) : G.Sym ⊤ (L ∘ u) x c s := by
    simpa only [one_mul, Function.comp_def] using hu.map hL
  refine ⟨⟨L ∘ a, ?_, ?_⟩, ?_⟩
  · exact fun _ hx => post (ha.regular _ hx)
  · have he : (L ∘ f - L ∘ a : ℋ (X 4 → F)) = (L ∘ (f-a) : ℋ (X 4 → F)) := by
      funext _ x
      exact (map_sub L (f x) (a x)).symm
    rw [he]
    refine ⟨?_, fun _ hx => (ha.pure.local_uc _ hx).clm L, ?_⟩
    · evt [ha.pure.below] with H
      intro x hx hc hp hl
      rw [Function.comp_apply, H x hx hc hp hl, map_zero]
    · exact fun _ hx => post (ha.pure.band _ hx)
  · exact fun _ hx => post (h.outside _ hx)

-- end internal

namespace WSmooth
open scoped Price

theorem of_regular
    (h : ∀ x : ℋ (X 4), Ev (x 0 ∈ I ∧ (x ∈ D.wedge ∨ x ∈ D.cove D.tail)) →
      G.Sym ⊤ f x 1 (w (x 0))) :
    WSmooth G D I w b f := /-impl-/ by
  refine ⟨⟨f, ?_, ?_⟩, ?_⟩
  · exact fun x hx => h x (hx.mono fun hx => ⟨hx.1, Or.inr hx.2⟩)
  · simp only [sub_self]
    exact ⟨Ev.all (fun _ _ _ _ _ => rfl), fun _ _ => .const 0, fun _ _ => .zero⟩
  · exact fun x hx => h x (hx.mono fun hx => ⟨hx.1, Or.inl hx.2.1⟩)

theorem map (h : WSmooth G D I w b f) (L : E →L[ℝ] F) :
    WSmooth G D I w b (L ∘ f) := /-impl-/
  h.morphism (.const L)

theorem zero : WSmooth G D I w b (0 : ℋ (X 4 → E)) := /-impl-/
  of_regular fun _ _ => .zero

theorem add (h : WSmooth G D I w b f) (h' : WSmooth G D I w b g) :
    WSmooth G D I w b (f + g) := /-impl-/
  (h.prodMk h').map (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

theorem sub (h : WSmooth G D I w b f) (h' : WSmooth G D I w b g) :
    WSmooth G D I w b (f - g) := /-impl-/
  (h.prodMk h').map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

theorem smul (h : WSmooth G D I w b f) {r : ℋ ℝ} (hr : G.Dom r 1) :
    WSmooth G D I w b (r • f) := /-impl-/ by
  exact h.morphism (hr.clm (ContinuousLinearMap.lsmul ℝ ℝ))

theorem sum {α : Type} (s : Finset α) (f : α → ℋ (X 4 → E))
    (h : ∀ i ∈ s, WSmooth G D I w b (f i)) :
    WSmooth G D I w b (∑ i ∈ s, f i) := /-impl-/
  seq_sum_induction _ add zero h

theorem mono (h : WSmooth G D I w b f) {J : ℋ (Set ℝ)} (hj : Ev (J ⊆ I)) :
    WSmooth G D J w b f := /-impl-/ by
  obtain ⟨a, ha⟩ := h.split
  have sub {t : ℋ ℝ} {p : ℋ Prop} (hx : Ev (t ∈ J ∧ p)) : Ev (t ∈ I ∧ p) := by
    evt [hj, hx] with j h
    exact ⟨j h.1, h.2⟩
  refine ⟨⟨a, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ hx => ha.regular _ (sub hx)
  · evt [ha.pure.below, hj] with e j
    exact fun x ht => e x (j ht)
  · exact fun _ hx => ha.pure.local_uc _ (sub hx)
  · exact fun _ hx => ha.pure.band _ (sub hx)
  · exact fun _ hx => h.outside _ (sub hx)

/-! ## Estimates on and off the strip -/

-- begin internal

section
variable {D : Drum} {x : X 4}

private theorem not_punct (hx : x ∉ D.punct) : D.axis (x 0) = x := by
  have e : X.tail x = D.o := not_not.mp hx
  rw [Drum.axis, ← e, X.cons_tail]

variable (hd : D.Sound)
include hd

private theorem wedge_cove (hx : x ∈ D.cove D.tail) :
    x ∈ D.wedge ↔ D.v x ≤ D.hi (D.θ x) :=
  hd.wedge_on_cove (hd.cove_mono (by linarith only [hd.tail_pos]) hx)

private theorem strip_cost (hs : x ∈ D.strip) (hp : x ∈ D.punct) (i : Fin 4) :
    D.cost x i ∈ Icc 1 (D.ρ x)⁻¹ :=
  hd.cost_mem (Ioo_subset_Ioc_self (hd.strip_ρ hs hp)) i

end

section
variable {x : ℋ (X 4)}

private theorem cases_strip (hx : Ev (x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∈ D.punct)) :
    Ev (x 0 ∈ I ∧ x ∈ D.strip ∧ x ∈ D.punct) ∨
    Ev (x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∉ D.strip) := by
  by_cases hs : Ev (x ∈ D.strip)
  · exact .inl (hx.wl.and (hs.and hx.wr.wr))
  · exact .inr (hx.wl.and (hx.wr.wl.and (Ev.not_iff.mpr hs)))

private theorem strip_cove (hd : Ev D.Sound) (hx : Ev (x 0 ∈ I ∧ x ∈ D.strip ∧ x ∈ D.punct)) :
    Ev (x 0 ∈ I ∧ x ∈ D.cove D.tail) := by
  evt [hd, hx] with d h
  exact ⟨h.1, d.strip_subset_cove h.2.1⟩

private theorem strip_wedge (hd : Ev D.Sound) (hx : Ev (x 0 ∈ I ∧ x ∈ D.strip ∧ x ∈ D.punct)) :
    Ev (x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∈ D.punct) := by
  evt [hd, hx] with d h
  exact ⟨h.1, d.strip_subset_wedge h.2.1, h.2.2⟩

private theorem cost_widen (hd : Ev D.Sound)
    (hx : Ev (x ∈ D.strip ∧ x ∈ D.punct)) (i : Fin 4) :
    G.Dom (1 : ℋ ℝ) (D.cost x i) := by
  apply Gauge.Dom.of_le
  evt [hd, hx] with d h
  rw [norm_one]
  exact le_trans (strip_cost d h.1 h.2 i).1 (le_abs_self _)

end

-- end internal

/-- Relax both weights: the time envelope and the tail order. -/
theorem lower (h : WSmooth G D I w b f) (hd : Ev D.Sound)
    {w' : ℋ (ℝ → ℝ)} (hw : ∀ t : ℋ ℝ, Ev (t ∈ I) → G.Dom (w t) (w' t))
    {b' : ℝ} (hb : b' ≤ b) : WSmooth G D I w' b' f := /-impl-/ by
  obtain ⟨a, ha⟩ := h.split
  refine ⟨⟨a, ?_, ha.pure.below, ha.pure.local_uc, ?_⟩, ?_⟩
  · exact fun _ hx => (ha.regular _ hx).mono (hw _ hx.wl)
  · intro x hx
    refine (ha.pure.band x hx).mono ((hw _ hx.wl).mul_real (.of_le ?_))
    evt [hd, hx] with d h
    price +logs only [d.strip_ρ h.2.1 h.2.2, hb]
  · exact fun _ hx => (h.outside _ hx).mono (hw _ hx.wl)

theorem ucAt (h : WSmooth G D I w b f) (hd : Ev D.Sound) {x : ℋ (X 4)}
    (hx : Ev (x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∈ D.punct)) :
    UCAt ⊤ f x := /-impl-/ by
  rcases cases_strip hx with hs|ho
  · obtain ⟨a, ha⟩ := h.split
    simpa only [Pi.sub_apply, sub_add_cancel] using
      (ha.pure.band x hs).uc.add (ha.regular x (strip_cove hd hs)).uc
  · exact (h.outside x ho).uc

/-- Full derivative bounds on the strip, charging costs even on the regular part. -/
theorem strip (h : WSmooth G D I w b f) (hd : Ev D.Sound)
    (hb : 0 ≤ b) {x : ℋ (X 4)}
    (hx : Ev (x 0 ∈ I ∧ x ∈ D.strip ∧ x ∈ D.punct)) :
    G.Sym ⊤ f x (D.cost x) (w (x 0)) := /-impl-/ by
  obtain ⟨a, ha⟩ := (h.lower hd (fun _ _ => .refl) hb).split
  have r := ha.pure.band x hx
  simp only [Real.rpow_zero, mul_one] at r
  have v := (ha.regular x (strip_cove hd hx)).cost (cost_widen hd hx.wr)
  simpa only [Pi.sub_apply, sub_add_cancel] using r.add v

/-- Below tail order, uncosted bounds everywhere in the wedge off-axis. -/
theorem raw (h : WSmooth G D I w b f) (hd : Ev D.Sound)
    {k : ℕ} (hk : k ≤ b) {x : ℋ (X 4)}
    (hx : Ev (x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∈ D.punct)) :
    G.Sym k f x 1 (w (x 0)) := /-impl-/ by
  rcases cases_strip hx with hs|ho
  · obtain ⟨a, ha⟩ := h.split
    suffices t : G.Sym k (f - a) x 1 (w (x 0)) by
      simpa only [Pi.sub_apply, sub_add_cancel] using
        t.add ((ha.regular x (strip_cove hd hs)).lower le_top)
    -- Inverse-radius costs dominate the strip costs, but can be fully
    -- paid for from the extra ρ^b.
    have r := (ha.pure.band x hs).cost (c' := fun _ => (D.ρ x)⁻¹) fun i => .of_le (by
      evt [hd, hs] with d h
      price only [strip_cost d h.2.1 h.2.2 i])
    refine .of_one_cost (r.uc.lower le_top) fun l hl _ => (r.bound_iso l le_top).mono ?_
    have hl' : (l.length : ℝ) ≤ k := by exact_mod_cast hl
    evt [hd, hs] with d h
    rw [mul_assoc, abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    price +logs only [d.strip_ρ h.2.1 h.2.2, hl'.trans hk]
  · exact (h.outside x ho).lower le_top

/-! ## Agreement through the boundary -/

-- begin internal

private def Matches (D : Drum) (I : Set ℝ) {E : Type} (f a : X 4 → E) :=
  ∀ x : X 4, x 0 ∈ I → x ∈ D.cove D.tail → x ∈ D.core → x ∈ D.punct → f x = a x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem Matches.thick {D : Drum} {I : Set ℝ} {f a : X 4 → E}
    (h : Matches D I f a) (hd : D.Sound) (hi : Past I)
    {x : X 4} (ht : x 0 ∈ I) (hc : x ∈ D.cove D.tail) (hl : x ∈ D.core) :
    x ∈ closure (interior {y | f y = a y}) := by
  apply thick_nhds (hd.core_thick_punct ⟨hc, hl⟩)
  filter_upwards [(hi.open_set.preimage (continuous_apply (0 : Fin 4))).mem_nhds ht]
    with y ht hy using h y ht hy.1.1 hy.1.2 hy.2

private theorem matches_core {a : ℋ (X 4 → E)} (ha : CoveSplit G D I w b f a)
    (hd : Ev D.Sound) : Ev (Matches D I f a) := by
  evt [hd, ha.pure.below] with d e
  exact fun _ i c l p => sub_eq_zero.mp (e _ i c p ((d.core_cove c).mp l))

private theorem ucSub {x : ℋ (X 4)} (hf : UCAt ⊤ f x) (hg : UCAt ⊤ g x) :
    UCAt ⊤ (f - g) x := by simp only [sub_eq_add_neg]; exact hf.add hg.neg

/-- To build a split we check agreement below, strip bounds and global
off-axis smoothness. -/
private theorem split_of (a : ℋ (X 4 → E)) (hd : Ev D.Sound)
    (ha : Regular G D I w a)
    (hf : ∀ x : ℋ (X 4), Ev (x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∈ D.punct) → UCAt ⊤ f x)
    (he : Ev (Matches D I f a))
    (ht : ∀ x : ℋ (X 4), Ev (x 0 ∈ I ∧ x ∈ D.strip ∧ x ∈ D.punct) →
      G.Sym ⊤ (f - a) x (D.cost x) (w (x 0) * (D.ρ x) ^ b)) :
    CoveSplit G D I w b f a := by
  refine ⟨ha, ?_, ?_, ht⟩
  · evt [hd, he] with d e
    exact fun _ i c p l => sub_eq_zero.mpr (e _ i c ((d.core_cove c).mpr l) p)
  · intro x hx
    exact ucSub (hf x (by
      evt [hd, hx] with d h
      exact ⟨h.1, (wedge_cove d h.2.1).mpr h.2.2.2, h.2.2.1⟩)) (ha x (hx.wl.and hx.wr.wl)).uc

-- end internal

/-- Replacement with any off-axis smooth representative. -/
theorem congr (h : WSmooth G D I w b f)
    (hd : Tidy G D) (hi : Ev (Past I))
    (he : Ev (∀ x : X 4, x 0 ∈ I → x ∈ D.wedge → x ∈ D.punct → f x = g x))
    (hg : ∀ x : ℋ (X 4), Ev (x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∈ D.punct) → UCAt ⊤ g x) :
    WSmooth G D I w b g := /-impl-/ by
  -- Wedge thickness (interior cone property).
  have thick (x : ℋ (X 4)) (hx : Ev (x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∈ D.punct)) :
      Ev (x ∈ closure (interior {y | f y = g y})) := by
    obtain ⟨_, s⟩ := hd.sturdy
    evt [s, hi, he, hx] with d i e h
    have w : x ∈ closure (interior D.wedge) := by
      rw [((d.hCones .wedge).lip d.pos).closure_interior]
      exact subset_closure h.2.1
    apply thick_nhds w
    filter_upwards [(i.open_set.preimage (continuous_apply (0 : Fin 4))).mem_nhds h.1,
      D.isOpen_punct.mem_nhds h.2.2] with y ht hp hy using e _ ht hy hp
  obtain ⟨a, ha⟩ := h.split
  have s := hd.sound
  refine ⟨⟨a, split_of a s ha.regular hg ?_ ?_⟩, ?_⟩
  · evt [s, matches_core ha s, he] with d ea e
    intro x t c l p
    exact (e x t (d.core_subset_wedge l) p).symm.trans (ea x t c l p)
  · intro x hx
    have u := ucSub (hg x (strip_wedge s hx)) (ha.regular x (strip_cove s hx)).uc
    exact (ha.pure.band x hx).via_thick u (thick x (strip_wedge s hx))
      (Ev.all (Eventually.of_forall fun y e => congrArg (· - a y) e))
  · intro x hx
    have hx' : Ev (x 0 ∈ I ∧ x ∈ D.wedge ∧ x ∈ D.punct) := by
      evt [s, hx] with d h
      refine ⟨h.1, h.2.1, ?_⟩
      by_contra hn
      exact h.2.2 (not_punct hn ▸ d.axis_mem_strip _)
    exact (h.outside x hx).via_dense (hg x hx') (thick x hx')

/-! ## Derivatives and products -/

-- begin internal

private theorem pd_sym {x : ℋ (X 4)} {s : ℋ ℝ} (hf : G.Sym ⊤ f x 1 s) (i : Fin 4) :
    G.Sym ⊤ (pd i f) x 1 s := by
  simpa only [Pi.one_apply, mul_one] using hf.pd (l := ⊤) i le_top

private theorem pd_general {d : ℝ}
    (h : WSmooth G D I w b f) (hd : Ev D.Sound) (hi : Ev (Past I)) (i : Fin 4)
    (hc : ∀ x : ℋ (X 4), Ev (x ∈ D.strip ∧ x ∈ D.punct) →
      G.Dom ((D.ρ x)^b * D.cost x i) ((D.ρ x)^d)) :
    WSmooth G D I w d (pd i f) := by
  obtain ⟨a, ha⟩ := h.split
  refine ⟨⟨pd i a, split_of _ hd (fun _ hx => pd_sym (ha.regular _ hx) i)
    (fun _ hx => (h.ucAt hd hx).pd i le_top) ?_ ?_⟩, fun _ hx => pd_sym (h.outside _ hx) i⟩
  · -- Differentiate the agreement on the core, using thickness.
    simp only [Matches, Ev.forall_iff, Ev.imp_iff]
    intro x t c l p
    have w : Ev (x ∈ D.wedge) := by
      evt [hd, l] with d l
      exact d.core_subset_wedge l
    have u := h.ucAt hd (t.and (w.and p))
    have v := (ha.regular x (t.and c)).uc
    evt [hd, hi, u 1 le_top, v 1 le_top, matches_core ha hd, t, c, l] with d j u v e t c l
    exact pds_eq_boundary (e.thick d j t c l) self_mem_nhdsWithin [i] u v
  · -- Differentiate the tail bound on the strip.
    intro x hx
    have t := (ha.pure.band x hx).pd (l := ⊤) i le_top
    simp only [mul_assoc] at t
    apply (t.mono ((hc x hx.wr).mul_left _)).congr
    have u := h.ucAt hd (strip_wedge hd hx)
    have v := (ha.regular x (strip_cove hd hx)).uc
    evt [u.ev_one le_top, v.ev_one le_top] with u v
    filter_upwards [u.eventually (by simp), v.eventually (by simp)] with y u v
    exact (pds_sub [i] u v).symm

-- end internal

/-- Partial derivative. Generic order (also applies to time).
Use `pd_time` for no loss on time derivative. -/
theorem partial_deriv (h : WSmooth G D I w b f)
    (hd : Tidy G D) (hi : Ev (Past I)) (i : Fin 4) :
    WSmooth G D I w (b - 1) (pd i f) := /-impl-/ by
  apply h.pd_general hd.sound hi
  intro x hx
  apply Gauge.Dom.of_le
  evt [hd.sound, hx] with d s
  price +logs only [d.strip_ρ s.1 s.2, strip_cost d s.1 s.2 i]

theorem pd_time (h : WSmooth G D I w b f)
    (hd : Tidy G D) (hi : Ev (Past I)) :
    WSmooth G D I w b (pd 0 f) := /-impl-/ by
  apply h.pd_general hd.sound hi
  intro x _
  simp only [Drum.cost, X.cons_zero, mul_one]
  exact .refl

/-- Product multiplies time weights but keeps tail order. -/
theorem bilin {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : WSmooth G D I w b f) {z : ℋ (ℝ → ℝ)} {g : ℋ (X 4 → F)}
    (hg : WSmooth G D I z b g)
    (hd : Ev D.Sound) (hb : 0 ≤ b) (L : E →L[ℝ] F →L[ℝ] H) :
    WSmooth G D I (w*z) b (fun x => L (f x) (g x)) := /-impl-/ by
  obtain ⟨a, ha⟩ := h.split
  obtain ⟨c, hc⟩ := hg.split
  refine ⟨⟨(fun x => L (a x) (c x)), split_of _ hd ?_ ?_ ?_ ?_⟩, ?_⟩
  · exact fun _ hx => (ha.regular _ hx).bilinear (hc.regular _ hx) L
  · exact fun _ hx => (h.ucAt hd hx).bilinear (hg.ucAt hd hx) L
  · evt [matches_core ha hd, matches_core hc hd] with ea ec
    intro x t j l p
    simp only [ea x t j l p, ec x t j l p]
  · intro x hx
    -- L(f,g) - L(a,c) = L(f-a,g) + L(a,g-c)
    have u := (ha.pure.band x hx).bilinear (hg.strip hd hb hx) L
    have v := (ha.regular x (strip_cove hd hx)).cost (cost_widen hd hx.wr)
    have r := v.bilinear (hc.pure.band x hx) L
    simp only [mul_right_comm _ (_ ^ b)] at u
    simp only [← mul_assoc] at r
    simpa only [Pi.mul_apply, Pi.sub_apply, map_sub, sub_apply, sub_add_sub_cancel]
      using! u.add r
  · exact fun _ hx => (h.outside _ hx).bilinear (hg.outside _ hx) L

end WSmooth

theorem ClassicalWSmooth.con {hD : Drum} {I : Set ℝ} {w : ℝ → ℝ}
    {b : ℝ} {f : X 4 → E} (hc : ClassicalWSmooth hD I w b f) (hd : hD.Sound) :
    COn ⊤ f {x | x 0 ∈ I ∧ x ∈ hD.wedge ∧ x ∈ hD.punct} := /-impl-/ by
  intro x hx
  exact contDiffAt_infty.mpr fun n => Ev.const_iff.mp
    (hc.smooth.ucAt (Ev.all hd) (x := x) (Ev.all hx) n le_top)

end Tail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
