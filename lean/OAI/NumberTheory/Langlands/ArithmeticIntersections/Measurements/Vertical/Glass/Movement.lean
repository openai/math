module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Grid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
Move gate slots and tag in tandem, convexity at fixed caps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

variable (W : Weights)

private theorem smul_const (z : Plane) : (∑ᶠ b, W.w b • z) = z := by
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype,W.sum,one_smul]

private theorem locate [Nontrivial N] (y : Book N) :
    ∃ a : Apt N, ∃ z : Plane, a.site z = y := by
  obtain ⟨a,h,_⟩ := Book.exists_apt y y
  exact ⟨a,h⟩

open Tensor (Format)

theorem current [Nontrivial N] (T : Tag N) :
    TagPose.Centered W.w (fun _ ↦ TagPose.current T) := by
  refine ⟨fun t ↦ (W.mean_const (T.score t)).symm, ?_⟩
  choose a z hz using (locate (N := N))
  have e : T.fmt = T.fmt.map (fun i ↦ (a i).site (z i)) := by
    ext i x y
    simp [Format.map_eqAt,hz]
  refine ⟨_,T.fmt,a,fun _ ↦ z,fun _ ↦ T.ok,fun _ ↦ e, ?_⟩
  simpa only [smul_const] using e

-- As in Vertical.SupplyConvex, with factors reversed
private theorem swing {I : Type} (T : Tag N) (x : Book N) (y : Option (Book N) → Book N)
    (h₀ : y none = x) (h : ∀ u, y (some u) = u) :
    T.fmt.prod (Format.single x (α := I)) =
      ((T.fmt.map some).prod (Format.single none)).map y := by
  ext z i j
  simp only [Format.prod_eqAt,Format.single_eqAt,Format.map_eqAt]
  constructor
  · rintro ⟨h₁,h₂⟩ t ht
    constructor
    · rintro u rfl
      rw [h] at ht
      exact ht.symm ▸ h₁
    · rintro rfl
      exact h₂ (ht.symm.trans h₀)
  · exact fun e ↦ ⟨(e _ (h z)).1 z rfl,fun hz ↦ (e _ (h₀.trans hz.symm)).2 rfl⟩

abbrev move (G : Gate s p L) (y : ℝ) : Gate s p L :=
  { G with time := y
           src := { G.src with time := fun _ ↦ y }
           dst := { G.dst with time := fun _ ↦ y } }

private abbrev pose (T : Tag N) (G : Gate s p L) (y : ℝ) :
    TagPose (T ⊗ₜₛ G.tag) :=
  let U := T ⊗ₜₛ (move G y).tag
  ⟨U.fmt,U.score,U.ok⟩

private theorem center [Nontrivial N] (T : Tag N) (G : Gate s p L) (y : Bool → ℝ)
    (hy : W.mean y = G.time) : TagPose.Centered W.w (fun b ↦ pose T G (y b)) := by
  refine ⟨fun t ↦ (W.mean_const ((T ⊗ₜₛ G.tag).score t)).symm,?_⟩
  choose a z hz using (locate (N := N))
  obtain ⟨e⟩ := (inferInstance : Nonempty (Apt N))
  let r (o : Option (Book N)) := o.elim e a
  let x (b) (o : Option (Book N)) : Plane := o.elim (y b • Complex.I) z
  have axis (t : ℝ) : e.site (t • Complex.I) = (0,t) := by simp [Apt.site]
  refine ⟨_,(T.fmt.map some).prod (Format.single none),r,x,
    fun _ ↦ (T.ok.map _).prod (.single _ G.score), ?_, ?_⟩
  · exact fun b ↦ swing T _ (fun o ↦ (r o).site (x b o)) (axis (y b)) hz
  · refine swing T (0,G.time) _ ?_ ?_
    · change e.site (∑ᶠ b, W.w b • y b • Complex.I) = _
      simp only [smul_smul]
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype,
        axis, ← hy]
      rfl
    · intro u
      change (a u).site (∑ᶠ b, W.w b • z u) = _
      rw [smul_const,hz]

private abbrev slide (A B : Bundle s) (y : ℝ) : Pose (A ⊗ᵦ B) :=
  ⟨Sum.elim A.time (fun _ ↦ y), (A ⊗ᵦ B).scores⟩

private theorem slide_center (A : Bundle s) {B : Bundle s} {x} (h : B.At x)
    {y : Bool → ℝ} (hy : W.mean y = x) :
    Pose.Centered W.w (fun b ↦ slide A B (y b)) := by
  constructor
  · rintro (i|i)
    · exact (W.mean_const (A.time i)).symm
    · exact (h i).trans hy.symm
  · exact fun i ↦ Eventually.of_forall fun n a ↦
      (W.mean_const (((A ⊗ᵦ B).scores i).val n a)).symm

def ValidAt (c : LocalScene p N) (M : Osc p L) (d : Penalty) (q : Caps)
    (T : Stamp c.s p N L) (G : Gate c.s p L) : Prop :=
  Valid c.budget (c.frame.src M d q T ⊗ᵦ G.src) (c.frame.dst M d q T ⊗ᵦ G.dst)
    (T.tag ⊗ₜₛ G.tag) (c.frame.entriesGate M q T G)

variable [Finite L] [Nontrivial N] [Process] {c : LocalScene p N} {M : Osc p L}
  {T : Stamp c.s p N L} {G : Gate c.s p L}

theorem movement (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M)
    {y : Bool → ℝ} (hy : W.mean y = G.time) {d : Penalty} {q : Caps}
    (hv : ∀ b, ValidAt c M d q T (move G (y b))) (bg) :
    (c.frame.capGate c.reader M d q T G).eval bg ≤
      W.mix (fun b ↦ (c.frame.capGate c.reader M d q T (move G (y b))).eval bg) :=
  c.readerLaw.convex W.w _ _ _ (fun b ↦ (W.pos b).le) W.sum
    (slide_center W _ hg.src hy) (slide_center W _ hg.dst hy) (center W T.tag G y hy)
    (Process.validGate c.frame d q hm ht hg) hv bg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
