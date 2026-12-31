module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Fit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Scalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Legal

/-!
At the extremes of the grid, a released gate contributes independently.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- Reading independent of labels. -/
theorem plain (c : LocalScene p N) [Finite L]
    {A B : Bundle c.s} {T : Tag N} {f : T.Val → Block (QpBar p) A B}
    (hf : Valid c.budget A B T (fun _ : Unit ↦ f)) :
    c.reader.read A B T (fun _ : L ↦ f) = Probe.scalar (c.reader.price A B T f) := by
  have h := c.readerLaw.pull (fun _ : L ↦ ()) hf
  rw [← Probe.scalar_unit_price (c.reader.read _ _ _ (fun _ : Unit ↦ f)), Probe.pull_scalar] at h
  exact h

variable [Finite L] [Process] {c : LocalScene p N} {M : Osc p L}
  {G : Gate c.s p L} {T : Stamp c.s p N L} {cost : ℝ}

theorem edge (d : Penalty) (hm : M.Valid) (ht : T.Legal M)
    (hg : Fit M G c.frame (fun _ _ ↦ True) cost) (hem : M.active G.time = ∅) :
    c.frame.dampGate c.reader M d T G ≤ (c.frame.damp c.reader M d T).shift cost := by
  cases isEmpty_or_nonempty L
  · exact (Subsingleton.elim _ _).le
  obtain ⟨k⟩ := ‹Nonempty L›
  let f (t : G.I) (i) y x := (chartVal M G k t i y x).coeff 0
  have allow t : Allowed c.budget G.src G.dst (f t) := by
    refine ⟨hg.1.grade, ?_⟩
    apply ((tame_chartRange_iff hm).mpr hg.1.tame).coeffs.mono
    exact Eventually.of_forall (by
      rintro i _ ⟨y,x,rfl⟩
      exact ⟨_,⟨k,t,y,x,rfl⟩,0,rfl⟩)
  have valid (L' : Type) : Valid c.budget G.src G.dst (G.tag (N := N)) (fun _ : L' ↦ f) :=
    ⟨hg.1.grade,fun _ t ↦ .forward (allow t) (fun x y ↦ by rw [hg.1.src x,hg.1.dst y])⟩
  have le : c.reader.price G.src G.dst G.tag f ≤ cost := by
    refine c.readerLaw.instant _ _ _
      (fun i ↦ by rw [hg.1.src i]) (fun i ↦ by rw [hg.1.dst i]) hg.1.grade allow _ ?_
    intro a ha t
    filter_upwards [(fitsChart_iff hm ..).mpr hg.2.1 a ha] with i hi y x
    change Grade (f t i y x) (-(a - G.total t i y x) * c.frame.k i)
    simpa [f] using (hi k t y x).coeff 0
  have eq : ∀ᶠ i in c.s.U, ∀ l t y x, G.val l t i y x = MvPolynomial.C (f t i y x) := by
    filter_upwards [hg.1.here,hg.2.2] with i hi he l t y x
    have u : Uses (chartVal M G k t i y x) ∅ := hem ▸ hi k t y x
    calc
      _ = M.fromChart G.time l (chartVal M G l t i y x) := (hm.lower.from_chart _).symm
      _ = _ := by
        rw [he l k trivial, uses_empty.mp u]
        exact (M.fromChart _ _).commutes _
  simp only [Frame.dampGate,Frame.damp,Probe.iSup_shift]
  refine iSup_mono fun q ↦ ?_
  calc
    _ = c.frame.cap c.reader M d q T * c.reader.read G.src G.dst G.tag (fun _ ↦ f) := by
      rw [Frame.cap, ← c.readerLaw.tensor (Process.valid _ _ _ hm ht) (valid L)]
      refine c.readerLaw.congr (Process.validGate _ _ _ hm ht hg.1) ?_
      intro l t
      filter_upwards [eq] with i hi y x
      rw [Frame.entriesGate,hi,mul_comm _ (MvPolynomial.C _), ← MvPolynomial.smul_eq_C_mul,
        map_smul, smul_eq_mul, mul_comm]
      rfl
    _ ≤ _ := by
      rw [plain c (valid Unit), ← Probe.shift_eq]
      exact Probe.shift_mono le_rfl le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
