module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam.Separate

/-!
# Light: critical kernel bound by energy

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Beam

variable {P D C L : Type} [AddCommGroup P] [Lattice P] [AddCommGroup C]
  [CompleteLattice L]
variable {l : Beam P D C L} {A B : P} {d : C} {F : D}

namespace Valid
variable (hl : l.Valid)
include hl

theorem zero_x (t : l.u d = 0) : l.w d = ⊥ := by
  apply (hl.eq hl.small_bot (hl.small_w d) bot_le _).symm
  simp [hl.len_w d,t,hl.len_bot]

variable [IsModularLattice L]

/-- At y-width `ν`, let `B` be the increase to high corner `d`.
Then the `A`-kernel inside the seam slot meets the image of `d-B`
mostly in the forced `A`-decrement, with error ≤ Energy.
Trick: measure `B`-slot after yet more widening, where the `A`-kernel
still surjects onto the entire `B`-slot by guarded + unary CRT. -/
theorem energy_bound (g : l.Good F) (ha : 0 ≤ A) (h : l.Apart F A B)
    (t : l.High F (d-l.x A)) (hν : 0 ≤ l.ν F)
    (v : l.v (d-l.y B) = l.ν F)
    (hz : l.z F (d-l.y B) = ⊥) :
    l.len (l.w (d-l.y B) ⊓ l.marked F A d) ≤
      l.len (l.w (d-l.y B-l.x A)) + l.energy F * l.f d := by
  have hb := posR h.choose_spec.2
  obtain ⟨r,rF,ru,_⟩ := id t
  -- More y widening, disjoint from B.
  obtain ⟨K,e,hk,eq,k⟩ := hl.swap.fresh_raise d hb (max 0 r + l.mass B)
  change d = e - l.y K at eq
  change _ < l.v e at k

  have te : l.High F (e-l.x A-l.y B) := by
    rw [eq, sub_right_comm _ _ (l.x A), hl.u_y] at ru
    exact ⟨r,rF, by rwa [hl.u_y], by rw [hl.v_y, hl.v_x]; linarith only [k]⟩
  have xa := t.nonneg.1
  have c : 0 ≤ l.v (d-l.x A-l.y B) := by rwa [sub_right_comm,hl.v_x,v]
  let M := l.marked F A d
  let Y := l.swap.marked F B e
  have dwe : l.w d ≤ l.w e := by rw [eq]; exact hl.swap.shrink (posR hk) e
  have fill : M ⊔ Y = l.w e := by
    refine le_antisymm
      (sup_le ((hl.marked_le g ha d).trans dwe) (hl.swap.marked_le g hb e))
      ((hl.split g ha h te).trans (sup_le ?_ (le_sup_of_le_right le_sup_right)))
    refine sup_le (le_sup_of_le_right le_sup_left) ?_
    have ky : d - l.x A = e-l.x A-l.y K := by rw [eq,sub_right_comm]
    rw [ky] at c
    refine (hl.swap.w_sup (d:=e-l.x A) (inf_comm .. |>.trans hk) c).ge.trans
      (sup_le ?_ (le_sup_of_le_right (le_sup_of_le_right ?_)))
    · rw [x_swap,w_swap,←ky]; exact le_sup_of_le_left le_sup_right
    · rw [x_swap,w_swap,sub_right_comm]; exact hl.shrink ha _

  have fits : l.z F d ⊔ (l.w (d-l.y B) ⊓ M) ≤ M ⊓ Y := by
    refine sup_le (le_inf le_sup_left (le_sup_of_le_left ?_))
      (le_inf inf_le_right (inf_le_left.trans (le_sup_of_le_right ?_)))
    · rw [eq]; exact hl.swap.z_down g (posR hk) e
    · rw [eq,sub_right_comm]; exact hl.swap.shrink (posR hk) _
  have disj : l.z F d ⊓ (l.w (d-l.y B) ⊓ M) = ⊥ := by
    rw [← inf_assoc, inf_comm (l.z F d)]
    have p : l.w (d-l.y B) ⊓ l.z F d = _ := hl.swap.pull g hb d
    rw [p, x_swap,z_swap,hz,bot_inf_eq]
  have ss := hl.small_z g d
  have ms := hl.small_marked g A d
  have ys : l.Small Y := hl.swap.small_marked g B e
  have ns := hl.small_inf (hl.small_w (d-l.y B)) ms
  have m := hl.len_mono (hl.small_sup ss ns) (hl.small_inf ms ys) fits
  have i := hl.valuation ss ns
  have j := hl.valuation ms ys
  rw [fill] at j
  rw [disj,hl.len_bot] at i
  rw [sub_right_comm] at te
  have y : l.len (l.w e) - l.len Y = l.mass B * l.μ F * l.f d := by
    rw [eq,hl.f_y]
    exact hl.swap.marked_len g hb (hl.high_x ha te).swap
  have a := hl.marked_len g ha t
  have td := hl.high_x ha t
  have wd := hl.len_w' td.nonneg.1 td.nonneg.2
  have zd := hl.len_z g td
  rw [sub_right_comm _ _ (l.x A),hl.len_w' (by rwa [hl.u_y]) c,
    hl.v_y,hl.v_x,hl.u_y,hl.u_x,hl.f_y,hl.f_x]
  rw [hl.v_y] at v
  rw [v]
  rw [show l.v d = l.ν F + l.mass B from (sub_eq_iff_eq_add.mp v)] at wd zd
  linarith only [wd,zd,i,j,y,a,m]

theorem critical_bound (g : l.Good F) (h : l.Apart F A B) {H}
    (hh : A ⊓ H = 0) (t : l.High F (d-l.x A)) (hν : 0 ≤ l.ν F)
    (v : l.v (d-l.y B) = l.ν F)
    (u : l.u (d-l.y B-l.x H) = l.mass A) (hz : l.z F (d-l.y B) = ⊥) :
    l.len (l.w (d-l.y B-l.x H) ⊓ l.marked F A d) ≤ l.energy F * l.f d := by
  have ha := posL hh
  have hb := posR h.choose_spec.2
  have main := hl.energy_bound g ha h t hν v hz
  let S := l.w (d-l.y B-l.x A)
  let T := l.w (d-l.y B-l.x H)
  let Y := l.marked F A d
  have m : S ⊔ T ⊓ Y ≤ l.w (d-l.y B) ⊓ Y := by
    refine sup_le (le_inf (hl.shrink ha _) (le_sup_of_le_right ?_))
      (inf_le_inf (hl.shrink (posR hh) _) le_rfl)
    unfold S
    rw [sub_right_comm]
    exact hl.swap.shrink hb _
  have d₀ : S ⊓ (T ⊓ Y) = ⊥ := by
    unfold S T
    rw [← inf_assoc,hl.meet hh,hl.zero_x,bot_inf_eq]
    rw [sub_right_comm,hl.u_x,u,sub_self]
  have ms : l.Small Y := hl.small_marked g A d
  have ts : l.Small (T ⊓ Y) := hl.small_inf (hl.small_w _) ms
  have ss : l.Small S := hl.small_w _
  have r := hl.valuation ss ts
  rw [d₀,hl.len_bot] at r
  linarith only [r,main,hl.len_mono (hl.small_sup ss ts) (hl.small_inf (hl.small_w _) ms) m]


end Valid
end Beam
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
