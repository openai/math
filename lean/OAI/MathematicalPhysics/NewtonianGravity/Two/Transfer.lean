module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Pass
public import OAI.MathematicalPhysics.NewtonianGravity.Chart
public import OAI.MathematicalPhysics.NewtonianGravity.Convergence

/-!
# Stability and rescaling

Strict tests (Hits, Matches on compacts) persist under perturbation, and thus also under
approximation by rescaled iterates of another system.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Symp Filter Metric Set
open scoped ContDiff Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} {l : Filter ι}
  {ε δ : ℝ} {k : ℕ}

/-! ## Helpers -/

section

variable {K : Set E} {f : ι → E → F} {g : E → F}

theorem Small.eventually (hg : Small k K ε g) (hK : IsCompact K)
    (h : CConvOn k l K f g) : ∀ᶠ i in l, Small k K ε (f i) := by
  obtain ⟨a, ha, hb⟩ := hg.exists_bound
  obtain ⟨b, hab, hb'⟩ := exists_between ha
  obtain ⟨U, _, hu, _, _, h⟩ := h.uniform hK
  refine (h k le_rfl (b - a) (sub_pos.mpr hab)).mono fun i hi => small_of_bound hb' fun x hx => ?_
  have h' : CBound k ((f i - g) + g) x (b - a + a) :=
    (hi x (hu hx)).add (hb x hx)
  simpa only [sub_add_cancel] using h'

theorem eventually_small (h : CConvOn k l K f 0) (hK : IsCompact K) (hε : 0 < ε) :
    ∀ᶠ i in l, Small k K ε (f i) :=
  (Small.zero hε).eventually hK h

theorem eventually_small_sub (h : CConvOn k l K f g) (hK : IsCompact K) (hε : 0 < ε) :
    ∀ᶠ i in l, Small k K ε (f i - g) := by
  obtain ⟨a, ha, ha'⟩ := exists_between hε
  obtain ⟨U, _, hu, _, _, h⟩ := h.uniform hK
  exact (h k le_rfl a ha).mono fun i hi => small_of_bound ha' fun x hx => hi x (hu hx)

end

theorem chainConv [FiniteDimensional ℝ E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {j : ℕ∞ω} {x : E}
    {f : ι → E → F} {p : E → F} {g : ι → F → G} {q : F → G}
    (hf : CConv j l x f p) (hg : CConv j l (p x) g q) :
    CConv j l x (fun i y => g i (f i y)) (fun y => q (p y)) := hg.comp hf

theorem fixed_cConv {j : ℕ∞ω} {g : E → F} (h : ContDiff ℝ j g) (x : E) :
    CConv j l x (fun _ => g) g :=
  cConv_fixed (.of_forall fun _ => h.contDiffAt)

theorem cConv_iterate [FiniteDimensional ℝ E]
    {j : ℕ∞ω} {T : ι → E → E} {S : E → E} (h : ∀ x, CConv j l x T S)
    (n : ℕ) (x : E) :
    CConv j l x (fun i => (T i)^[n]) S^[n] := by
  induction n with
  | zero => exact cConv_id
  | succ n ih =>
    simp only [Function.iterate_succ']
    exact (h _).comp ih

/-! ## Access tests -/

namespace U

theorem Hits.eventually {D : Set (Rn 2)} {G : PC 2 → P4} {f : ι → PC 2 → P4}
    (h : Hits D ε δ G) (hD : IsCompact D)
    (hc : CConvOn 1 l (D ×ˢ closedBall 0 ε) f G) :
    ∀ᶠ i in l, Hits D ε δ (f i) := by
  obtain ⟨a, ha, he⟩ := h
  have h' : CConvOn 1 l (D ×ˢ target)
      (fun i z => f i (z.1, a z) - (z.2, 0)) (fun z => G (z.1, a z) - (z.2, 0)) := by
    intro z hz
    have ca : CConv 1 l z (fun _ => a) a :=
      cConv_fixed ((ha.bound hz).contDiffAt.eventually (by simp))
    have cf := hc (z.1, a z) ⟨hz.1, mem_closedBall_zero_iff.mpr (ha.norm_lt hz).le⟩
    exact (chainConv (cConv_id.fst.prodMk ca) cf).sub (cConv_id.snd.prodMk cConv_zero)
  exact (he.eventually (hD.prod compact_target) h').mono fun i hi => ⟨a, ha, hi⟩

/-- Checking incoming hypotheses strictly at the limit suffices. -/
theorem eventually_incoming
    {p : ι → P4 → Q} {p₀ : P4 → Q}
    (A : Q →L[ℝ] Q) (hi : Function.Injective A) (hA : ‖A‖ ≤ 4)
    (h : CConvOn 1 l window p p₀)
    (h0 : ‖A (p₀ 0)‖ < 1 / 10000)
    (hd : ∀ x ∈ window, ‖fderiv ℝ (fun z => A (p₀ z) - z.1) x‖ < 86 / 100) :
    ∀ᶠ i in l, Incoming (p i) := by
  let r (i) (z) := A (p i z) - z.1
  have h' : ∀ᶠ z in l ×ˢ 𝓝ˢ window,
      ContDiffAt ℝ 1 (r z.1) z.2 ∧ ‖fderiv ℝ (r z.1) z.2‖ ≤ 86 / 100 := by
    refine compact_window.mem_prod_nhdsSet_of_forall fun x hx => ?_
    have cr := ((h x hx).clm A).sub cConv_id.fst
    have ev := (cr.fderiv (k' := 0) (by simp)).tendsto.norm.eventually_lt_const (hd x hx)
    exact cr.eventually_contDiffAt.and (ev.mono fun _ he => he.le)
  have h₀ := ((h _ zero_mem_window).clm A).tendsto_apply tendsto_const_nhds
  exact ((h₀.norm.eventually_lt_const h0).and h'.curry).mono
    fun i he => ⟨A, hi, hA, he.1.le, he.2⟩

end U

/-! ## Gate returns -/

namespace GateTest
variable {d : ℕ} {G : GateTest d}

theorem box_patch (G : GateTest d) (rev : Bool) :
    PatchEmb (std d) (G.D ×ˢ G.A) (G.box rev) := by
  cases rev with
  | false => exact G.exit_patch
  | true => exact G.entry_patch

private theorem cConv_patch {K : Set (PC d)} {g : PC d → PC d}
    (hp : PatchEmb (std d) K g) :
    CConvOn ∞ l K (fun _ => g) g :=
  fun _ hx => cConv_fixed (hp.smooth.filter_mono (nhds_le_nhdsSet hx))

theorem cConv_box (G : GateTest d) (rev : Bool) :
    CConvOn ∞ l (G.D ×ˢ G.A) (fun _ => G.box rev) (G.box rev) :=
  cConv_patch (G.box_patch rev)

theorem Matches.eventually {T : PC d → PC d} {f : ι → PC d → PC d}
    (h : G.Matches k ε T)
    (hc : ∀ i, CConvOn k l (G.g i '' G.K i) f T) :
    ∀ᶠ j in l, G.Matches k ε (f j) := by
  refine eventually_all.mpr fun i => ?_
  refine (h i).eventually (G.inputs.patch i).compact (fun x hx => ?_)
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞)))
  have hcg := (cConv_patch (l := l) (G.inputs.patch i) x hx).of_le hk
  have hch := (cConv_patch (l := l) (G.outputs.patch i) x hx).of_le hk
  exact (chainConv hcg (hc i _ (mem_image_of_mem _ hx))).sub hch

theorem eventually_matches {f : ι → PC d → PC d} (hε : 0 < ε)
    (h : ∀ i, CConvOn k l (G.K i) (fun j => f j ∘ G.g i) (G.h i)) :
    ∀ᶠ j in l, G.Matches k ε (f j) :=
  eventually_all.mpr fun i => eventually_small_sub (h i) (G.inputs.patch i).compact hε

variable {Ω : Bil E} {σ : Bil F} {C : PC d ≃ E} {T : E → E}

theorem Return.mono (h : G.Return k ε Ω T C) (hle : ε ≤ δ) :
    G.Return k δ Ω T C :=
  let ⟨hc, n, hn, h⟩ := h
  ⟨hc, n, hn, fun i => (h i).mono hle⟩

theorem Return.conj {c : E ≃ F} {S : F → F} {n : ℕ} {a : ℝ}
    (h : G.Return k ε Ω T C)
    (ha : 0 < a) (hc : IsChart Ω σ c a)
    (hn : 0 < n) (he : Function.Semiconj c T S^[n]) :
    G.Return k ε σ S (C.trans c) := by
  obtain ⟨⟨b, hb, hC⟩, m, hm, h⟩ := h
  refine ⟨⟨_, mul_pos hb ha, hC.trans hc⟩, n * m, Nat.mul_pos hn hm, ?_⟩
  have eq : (C.trans c).symm ∘ S^[n * m] ∘ (C.trans c) = C.symm ∘ T^[m] ∘ C := by
    rw [Function.iterate_mul]
    exact funext fun x => congrArg C.symm (c.symm_apply_eq.mpr (he.iterate_right m _).symm)
  rwa [eq]

variable [FiniteDimensional ℝ E]

theorem Return.eventually {f : ι → E → E} (h : G.Return k ε Ω T C)
    (hc : CConvOn k l univ f T) :
    ∀ᶠ i in l, G.Return k ε Ω (f i) C := by
  obtain ⟨⟨a, ha, hC⟩, n, hn, h⟩ := h
  have c (x) : CConv k l x (fun i => C.symm ∘ (f i)^[n] ∘ C) (C.symm ∘ T^[n] ∘ C) :=
    (chainConv
      (chainConv (fixed_cConv hC.contDiff x)
        (cConv_iterate (fun y => hc y trivial) n _))
      (fixed_cConv (hC.symm (isSymp_std d)).contDiff _) : _)
  exact (h.eventually (fun _ x _ => c x)).mono fun i hi => ⟨⟨a, ha, hC⟩, n, hn, hi⟩

theorem Return.transfer {S : ι → F → F} {c : ι → E ≃ F} {n : ι → ℕ}
    (h : G.Return k ε Ω T C)
    (hc : ∀ᶠ i in l, ∃ a > 0, IsChart Ω σ (c i) a)
    (hn : ∀ᶠ i in l, 0 < n i)
    (hr : CConvOn k l univ (fun i => (c i).symm ∘ (S i)^[n i] ∘ (c i)) T) :
    ∀ᶠ i in l, G.Return k ε σ (S i) (C.trans (c i)) :=
  ((h.eventually hr).and (hc.and hn)).mono fun i ⟨hi, ⟨_, ha, hc⟩, hn⟩ =>
    hi.conj ha hc hn fun _ => (c i).right_inv _

end OAI.MathematicalPhysics.NewtonianGravity.Two.GateTest
