module

public import OAI.NumberTheory.Langlands.BlochKato.AssaySplit
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
import OAI.NumberTheory.Langlands.Surplus

/-! # Assay movement across passive charts -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open EN Lab Filter DegreePair
open scoped Topology

variable {I V : Type} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : UFrame I} {E : ∀ i, Engine (B i)}
  {P : ∀ i, Plan (E i).remote (A i)} {c : ∀ i, Chart (E i).X (A i) V}
  {F : Fan} {T : ∀ i, Tilts (G i) F (P i).both (A i)}
  {lam rate : ℝ} {g : Bool → V} {net : ℝ}

lemma zoom_snd (U : UFrame I) : Tendsto Prod.snd (zoom U).f U.f :=
  (small.prodSnd U).tendsto

lemma zoom_pos (U : UFrame I) : ∀ᶠ p in (zoom U).f, 0 < p.1 :=
  (small.prodFst U).tendsto.eventually (small_le self_mem_nhdsWithin)

/-- Chart increments agreeing at every fixed scale in the limit
then agree for zoom derivatives. -/
lemma Deriv.transfer {f g : I → V → ℝ} {w : V} (h : Deriv U f w)
    (e : ∀ x, Tendsto (fun i => (g i x - g i 0) - (f i x - f i 0)) U.f (𝓝 0)) :
    Deriv U g w := by
  intro x
  have hi : Tendsto (fun p : ℝ × I =>
      ((g p.2 (p.1 • x) - g p.2 0) - (f p.2 (p.1 • x) - f p.2 0)) / p.1)
      (zoom U).f (𝓝 0) := by
    intro s hs
    refine (small.eventually_prod).mpr (Eventually.of_forall fun t => ?_)
    exact ((zero_div t) ▸ (e (t • x)).div_const t :
      Tendsto (fun i => _ / t) U.f (𝓝 0)) hs
  simpa only [sub_div, sub_add_cancel, zero_add] using hi.add (h x)

namespace Loaded

private lemma center (h : Loaded U E P c lam rate) (a : Aim U E P c T g net) (j) :
    ∃ S, ∀ᶠ i in U.f, (((E i).obj (P i)).side j).SlopeLe ((c i).pt 0) S := by
  let R := Real.sqrt ((rate+1)^2 - 2*(lam*1*(net-1)))
  refine ⟨R / (if j then 1 else lam), ?_⟩
  obtain ⟨b, hb, hs⟩ := h.slope
  filter_upwards [hs, hb.eventually (ge_mem_nhds (lt_add_one _)), h.sound, h.valid,
    a.allows, a.lower _ (sub_one_lt _)] with i hs hb hi hp ht hn
  obtain ⟨_,_,_,_,tr,-⟩ := hi.energy.field _ hp _ ht

  have both := slopeLe_of_mix h.pos zero_lt_one
    ((tr.reserve.mono hn).ray h.pos zero_lt_one) (hs.mono hb)
  cases j
  · exact both.1
  · exact both.2

private lemma quiet (h : Loaded U E P c lam rate) (j) (x) :
    (∀ᶠ i in U.f, (((E i).free _).side j).SlopeLe ((c i).z x) 1) ∧
    Tendsto (fun i => ((E i).free _).side j ((c i).z x)) U.f (𝓝 0) := by
  obtain ⟨b, hs, hb, hd⟩ := h.flat.quiet x
  have side : ∀ᶠ i in U.f, (((E i).free _).side j).SlopeLe ((c i).z x) (b i) := by
    filter_upwards [h.sound, hs] with i hi hs
    have both := slopeLe_of_mix zero_lt_one zero_lt_one
      ((hi.free.reserve _).ray zero_lt_one zero_lt_one) hs
    simp only [mul_zero, sub_zero, Real.sqrt_sq hs.nonneg, div_one] at both
    cases j
    · exact both.1
    · exact both.2
  constructor
  · filter_upwards [side, hb.eventually (ge_mem_nhds zero_lt_one)] with i hs hb
    exact hs.mono hb
  · refine squeeze_zero_norm' ?_ hd
    filter_upwards [side, h.sound] with i hs hi
    have hl := (hi.remote_only j).law
    rw [← Grades.side_obj, Real.norm_of_nonpos (hl.nonpos hs.mem), ← zero_sub, ← hl.zero (c i).Z]
    exact hs.le (hl.zero_mem _)

private lemma walk (h : Loaded U E P c lam rate) (a : Aim U E P c T g net) (j) :
    (∀ᶠ i in U.f, (((E i).free _).side j).Regular (c i).y) ∧
    (∃ S, ∀ x, ∀ᶠ i in U.f, (((E i).obj (P i)).side j).SlopeLe ((c i).pt x) S) ∧
    Deriv U (fun i x => ((E i).obj (P i)).side j ((c i).pt x)) (g j) := by
  obtain ⟨C, hC⟩ := a.lip
  obtain ⟨S, hS⟩ := h.center a j
  let D (i) := ((E i).obj (P i)).side j
  let f (i) := ((E i).free (c i).Z).side j
  let O (i) := (E i).ordinary (P i) j
  have prop x : ∀ᶠ i in U.f, (((E i).free _).side j).Regular (c i).y ∧
      (D i).SlopeLe ((c i).pt x) (S+|C|+1+|C|) ∧
      D i ((c i).pt x) - D i ((c i).pt 0) =
        f i ((c i).z x) - f i ((c i).z 0) + (O i ((c i).pt x) - O i ((c i).pt 0)) := by
    filter_upwards [h.sound, h.valid, h.passive, hC, hS, (h.quiet j x).1] with i hi hp hr hl hs hs'
    exact hi.passive_chart hp _ hr j (abs_nonneg C)
      (fun x y => (hl j x y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) dist_nonneg))
      hs hs'
  refine ⟨(prop 0).mono fun _ h => h.1, ⟨_, fun x => (prop x).mono fun _ h => h.2.1⟩,
    (a.grad j).transfer fun x => ?_⟩
  have lim := (h.quiet j x).2.sub (h.quiet j 0).2
  rw [sub_self] at lim
  exact lim.congr' ((prop x).mono fun _ hi => (sub_eq_iff_eq_add.mpr hi.2.2).symm)

lemma regular (h : Loaded U E P c lam rate) (a : Aim U E P c T g net) :
    ∀ᶠ i in U.f, (((E i).free _).mix 1 1).Regular (c i).y := by
  filter_upwards [(h.walk a false).1, (h.walk a true).1] with i hh hv
  exact ⟨_, mix_slopeLe zero_lt_one zero_lt_one hh.choose_spec hv.choose_spec⟩

lemma uniform (h : Loaded U E P c lam rate) (a : Aim U E P c T g net) :
    ∃ S, ∀ x, ∀ᶠ i in U.f, (((E i).obj (P i)).mix lam 1).SlopeLe ((c i).pt x) S := by
  obtain ⟨s,hs⟩ := (h.walk a false).2.1
  obtain ⟨t,ht⟩ := (h.walk a true).2.1
  exact ⟨_, fun x => ((hs x).and (ht x)).mono fun _ hi =>
    mix_slopeLe h.pos zero_lt_one hi.1 hi.2⟩

lemma hor (h : Loaded U E P c lam rate) (a : Aim U E P c T g net) :
    Deriv U (fun i x => ((E i).obj (P i)).h ((c i).pt x)) (g false) :=
  (h.walk a false).2.2

lemma mixed (h : Loaded U E P c lam rate) (a : Aim U E P c T g net) :
    Deriv U (fun i x => ((E i).obj (P i)).mix lam 1 ((c i).pt x))
      (lam • g false + g true) := by
  intro x
  rw [inner_add_left, real_inner_smul_left]
  refine (((h.hor a x).const_mul _).add ((h.walk a true).2.2 x)).congr fun p => ?_
  simp only [mix_apply _ h.pos zero_lt_one, side_true]; ring

end Loaded
end OAI.NumberTheory.Langlands.BlochKato.Assay
