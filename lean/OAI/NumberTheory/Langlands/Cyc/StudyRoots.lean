module

public import OAI.NumberTheory.Langlands.Cyc.Polynomial
public import OAI.NumberTheory.Langlands.Study.StudyWittOps

public section

namespace OAI.NumberTheory.Langlands.Cyc
open Filter BLine

variable {p : ℕ} [Fact p.Prime]

private lemma pow_back (z : K p) (n : ℕ) : step (-(n:ℤ)) z ^ (p ^ n) = z := by
  induction n with
  | zero => simp [step_zero]
  | succ n h =>
    rw [pow_succ', pow_mul, ← step_one, ← step_add]
    simpa only [show (1:ℤ)+ -(↑(n+1)) = -(n:ℤ) by omega]

lemma roots_wRegOn {s : Study (K p)} {V : Set (BLine (K p))}
    (hr : V ⊆ s.region) (ho : IsOpen V) (hv : V ⊆ punct p) (hi : s.RegOn V id)
    {x : K p → K p} (hx : ∀ z, pt z ∈ V → x z = z) (n : ℕ) :
    s.WRegOn V (roots x n) := by
  apply Study.RegOn.teichmuller
  change s.RegOn V (fun z => 1 + (clip (step (-(n:ℤ)) (x z))).val)
  refine Study.RegOn.add (f := fun _ => 1) (g := fun z => (clip (step (-(n:ℤ)) (x z))).val)
    (Study.regOn_const (S := s) (V := V) 1) ?_
  apply Study.regOn_of_pow_iter hr (i := n)
  apply hi.congr hr
  intro y hy
  filter_upwards [tendsto_pt_cn y (ho.mem_nhds hy)] with z hz
  have h := (pt_mem_punct.mp (hv hz)).disk
  rw [Pi.pow_apply,hx z hz, (h.step _).clip_val,pow_back]
  rfl

end OAI.NumberTheory.Langlands.Cyc
