module

public import OAI.NumberTheory.Langlands.BL.BLInterval

/-!
# Reading bounded lattices as window subobject specifications

Strip of width d ending at t. These specifications survive resizing
by inclusion (adding at right) and preimage (adding at left).
Thus exactly the identification by working on larger strips.
P1 `calculus:lattice`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BL

variable {C : Ac} [Abel C] [Tau C] {A : FB C}
variable {d e : ℝ} (hd : 0 ≤ d) (t : ℝ)

def specify (t : ℝ) (S : Sb (win d A)) : BL A := (ofSb S).move t

theorem specify_le (t) (S T : Sb (win d A)) :
    specify t S ≤ specify t T ↔ S ≤ T := by
  unfold specify
  rw [move_le_move, ofSb_le_ofSb]

theorem specify_pull (h : d ≤ e) (S : Sb (win d A)) :
    specify t ((down A h).pull S) = specify t S := by
  unfold specify
  congr 1
  ext x
  rw [mem_ofSb, mem_ofSb]
  exact and_congr_right fun hx => by rw [Mor.mem_pull, down_residue h hx]

include hd

private theorem mem_eval (S : Sb (win d A)) (x) :
    x ∈ ofSb S ↔ ∃ y ∈ S, Pole.incl A d y = Tube.eval d x := by
  constructor
  · rw [mem_ofSb]
    exact fun h => ⟨_,h.2,incl_residue d h.1⟩
  rintro ⟨y, hy, e⟩
  obtain ⟨z,hz,rfl⟩ := exists_residue y
  rw [incl_residue d hz] at e
  have hm : x - z ∈ (base A).move (-d) := by simp [mem_move_base,e]
  simpa using (ofSb S).add_mem (le_ofSb hd S hm) (show z ∈ _ from ⟨hz,hy⟩)

theorem specify_push (h : d ≤ e) (S : Sb (win d A)) :
    specify (t + (e-d)) ((up A h).push S) = specify t S := by
  ext x
  rw [specify, specify, mem_move, mem_move, mem_eval (hd.trans h), mem_eval hd,
    Tube.eval_move, Tube.eval_move, show e + -(t + (e - d)) = d + -t by ring]
  constructor
  · rintro ⟨y,hy,eq⟩
    rw [Mor.mem_push] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [Pole.incl_up] at eq
    exact ⟨z,hz,eq⟩
  · rintro ⟨z,hz,eq⟩
    exact ⟨_, Mor.mem_push.mpr ⟨z,hz,rfl⟩, by rw [Pole.incl_up, eq]⟩

theorem range_specify (L : BL A) :
    (∃ S : Sb (win d A), specify t S = L) ↔
      (base A).move (t-d) ≤ L ∧ L ≤ (base A).move t := by
  constructor
  · rintro ⟨S,rfl⟩
    refine ⟨?_, move_le_move.mpr (ofSb_le S)⟩
    rw [show t-d = -d + t by ring, ← move_move]
    exact move_le_move.mpr (le_ofSb hd S)
  · rintro ⟨l,u⟩
    have l' := move_mono l (le_refl (-t))
    have u' := move_mono u (le_refl (-t))
    rw [move_move, show t-d + -t = -d by ring] at l'
    rw [move_move, add_neg_cancel, move_zero] at u'
    obtain ⟨S,hS⟩ := (ofSbIso hd).surjective ⟨_,l',u'⟩
    have : ofSb S = L.move (-t) := congrArg Subtype.val hS
    exact ⟨S, by simp [specify,this]⟩

theorem rk_specify [Measured C] (S : Sb (win d A)) :
    rk (specify t S) = rk S + len C (win 1 A) * (t-d) := by
  rw [specify, ← shift_eq_move, rk_shift, mass_eq, rk_ofSb hd]
  ring

omit hd in
theorem exists_specify (L : BL A) :
    ∃ t ≥ 0, ∃ S : Sb (win (2*t) A), specify t S = L := by
  obtain ⟨s,l⟩ := L.exists_lower
  obtain ⟨u,h⟩ := L.exists_upper
  let t := max (-s) (max u 0)
  have p : 0 ≤ t := le_max_of_le_right (le_max_right ..)
  have k : -s ≤ t := le_max_left ..
  refine ⟨t,p,(range_specify (by positivity : 0 ≤ 2*t) t L).mpr ⟨?_,?_⟩⟩
  · exact (move_mono le_rfl (by linarith : t - 2*t ≤ s)).trans l
  · exact h.trans (move_mono le_rfl (le_max_of_le_right (le_max_left ..)))

end OAI.NumberTheory.Langlands.BL
