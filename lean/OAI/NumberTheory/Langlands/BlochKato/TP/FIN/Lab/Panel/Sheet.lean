module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Display
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Table

/-!
# Stepped wing tables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Kit p ι}

namespace Panel

variable (d : Panel p) (W : K.Wing)

/-- Fast depth parameter. -/
abbrev fast : Torch p := d.u.map fun u => Zq p ^ tempo p u
abbrev depth (p : ℕ) [Fact p.Prime] : Torch p := Steps.constant (Zq p)
abbrev low := jumpFn d.l d.u

def sheet (n : ℕ) : Matrix K.Wide K.Pos (Torch p) :=
  distribute (d.u.map (fun u => tab W u n))

lemma fast_lo : depth p ∣ d.fast :=
  Steps.dvd_iff.mpr fun _ => dvd_pow_self _ (pow_pos (Fact.out : p.Prime).pos _).ne'

lemma fast_hi : ∃ n : ℕ, d.fast ∣ (depth p)^n := by
  obtain ⟨n,h⟩ := (d.u.map (tempo p)).step.finite_range.bddAbove
  exact ⟨n,Steps.dvd_iff.mpr fun x => pow_dvd_pow _ (show tempo p (d.u x) ≤ n from h ⟨x,rfl⟩)⟩

lemma low_fast : IsCoprime d.low d.fast :=
  cop_st fun i => (Jq_z p (d.lu i)).pow_right

abbrev goal := W.mark.map (Steps.constant (X := Ray p))

variable {W}

lemma sheet_read (h : W.Formal) (n) :
    CongMat (d.low ^ W.over.w) ((d.display W.over).low.D * d.sheet W n) (goal W) :=
  CongMat.of_entry fun i j => by
    rw [← Matrix.sub_apply]
    apply mat_dvd_st
    intro x
    rw [mmap_sub,Matrix.map_mul]
    exact (tab_read h (d.lo x) (d.lu x) n).entry i j

lemma sheet_proj (h : W.Formal) (n) :
    (d.sheet W n).submatrix Sum.inr id = 1 :=
  mat_st_ext fun i => by rw [mmap_one]; exact h.proj _ (d.upos i)

lemma sheet_thick (h : W.Formal) {m n} (mn : m ≤ n) :
    CongMat (d.fast^m) (d.sheet W n) (d.sheet W m) :=
  CongMat.of_entry fun i j => Steps.dvd_iff.mpr fun x => (tab_thick h (d.upos x) mn).entry i j

lemma lift_light {x : Torch p} (h : ∀ i, ∃ a, incQ p a = x i) :
    ∃ y, ignite p y = x := by
  choose! f e using (show ∀ z ∈ Set.range x, ∃ a, incQ p a = z by rintro _ ⟨i,rfl⟩; exact h i)
  exact ⟨x.map f,Steps.ext fun i => e _ ⟨i,rfl⟩⟩

lemma sheet_growth (h : W.Formal) :
    ∃ c, ∀ n e : ℕ, c + 3*n/4 ≤ e → ∀ i j, ∃ a,
      ignite p a = (p : Torch p) ^ e * d.sheet W n i j := by
  choose! C g using (fun u hu => tab_growth (u := u) h hu)
  obtain ⟨c,r⟩ := (d.u.map C).step.finite_range.bddAbove
  refine ⟨c,fun n e he i j => lift_light fun x => ?_⟩
  exact g _ (d.pos x) n e ((Nat.add_le_add_right (r ⟨x,rfl⟩) _).trans he) i j

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
