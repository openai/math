module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam.Valid.Kernel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam.Valid.Raise


/-!
# Light: critical evaluation is exact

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

variable {F' : D} {G H : P} [IsModularLattice L]

omit [IsModularLattice L] in
private theorem loss_compare (g : l.Good F) (g' : l.Good F')
    (ha : 0 ≤ A)
    (t : l.High F (d-l.x A)) (t' : l.High F' (d-l.x A))
    (h : l.z F' d ≤ l.z F d) {p q : L} (sp : l.Small p) (sq : l.Small q)
    (hp : p ≤ l.marked F A d) (hpq : p ≤ q) :
    l.len p ≤ l.len (q ⊓ l.marked F' A d) + l.mass A * (l.ν F'-l.ν F) * l.f d := by
  have h' : l.marked F' A d ≤ l.marked F A d := sup_le_sup h le_rfl
  have s := hl.small_marked g A d
  have s' := hl.small_marked g' A d
  have k := hl.len_mono (hl.small_sup sp s') s (sup_le hp h')
  have j := hl.len_mono (hl.small_inf sp s') (hl.small_inf sq s') (inf_le_inf hpq le_rfl)
  linarith only [j,k,hl.valuation sp s',hl.marked_len g ha t,hl.marked_len g' ha t']

/-- At (mass A, ν) the fully-lifted marked kernel has length controlled
by an auxiliary near-null seam F'. -/
private theorem loss (g : l.Good F) (hh : A ⊓ H = 0) (h : l.Apart F A B)
    (u : l.u d = l.mass A) (v : l.v d = l.ν F) (hν : 0 ≤ l.ν F)
    (g' : l.Good F') (hn : l.ν F ≤ l.ν F') (k : ∀ d, l.z F' d ≤ l.z F d)
    (hg : 0 ≤ G) (cov : l.Covers F' A G)
    (zero : ∀ i, l.v i = l.ν F' → l.z F' i = ⊥) :
    l.len (l.w d ⊓ l.marked F A (d + l.x H + l.y B))
      ≤ l.energy F' * l.f d + l.mass A * (l.ν F'-l.ν F) * l.f d := by
  have ha := posL hh
  -- Raise y to new critical, then separately each axis, into common high.
  obtain ⟨T,t,m⟩ := hl.fresh hg _ (sub_nonneg.mpr hn)
  let d₁ := d+l.y T
  have u₁ : l.u d₁ = l.mass A := (hl.u_add_y ..).trans u
  have v₁ : l.v d₁ = l.ν F' := by rw [hl.v_add_y,v,m,add_sub_cancel]
  obtain ⟨r,rf⟩ := hl.above_high g
  obtain ⟨r',rf'⟩ := hl.above_high g'
  obtain ⟨X,i,hx,ix,hu⟩ := hl.fresh_raise d₁ ha (max r r' + l.mass A)
  obtain ⟨Y,e,hy,iy,hv⟩ := hl.swap.fresh_raise i hg (max r r')
  change i = e - l.y Y at iy

  subst i
  rw [hl.u_y] at hu
  have hu₂ : max r r' < l.u (e-l.x A) := by rwa [hl.u_x,lt_sub_iff_add_lt]
  have hv₂ : max r r' < l.v (e-l.x A) := by rw [hl.v_x]; exact hv
  have t₂ := rf _ ((le_max_left ..).trans_lt hu₂) ((le_max_left ..).trans_lt hv₂)
  have t₂' := rf' _ ((le_max_right ..).trans_lt hu₂) ((le_max_right ..).trans_lt hv₂)
  have pd : l.w d ≤ l.w d₁ := hl.grow_y (posR t) d
  have eq : e = d+l.y T+l.x X+l.y Y := by
    rw [show d+l.y T = _ from ix, sub_add_cancel,sub_add_cancel]
  have cmp : l.w d ⊓ l.marked F A (d+l.x H+l.y B) ≤ l.marked F A e := by
    apply hl.transport g hh h t₂
    · rw [eq]
      exact (pd.trans (hl.grow (posR hx) _)).trans (hl.grow_y (posR hy) _)
    · intro c
      rw [eq, add_right_comm _ _ c, add_right_comm _ _ c, add_right_comm _ _ c]
      exact ((hl.marked_grow_y g (posR t) _).trans (hl.marked_grow g (posR hx) _)).trans
        (hl.marked_grow_y g (posR hy) _)
  have ef : l.f d = l.f e := by rw [eq,hl.f_add_y,hl.f_add,hl.f_add_y]
  rw [ix] at pd u₁ v₁
  rw [hl.v_x] at v₁
  rw [ef]
  exact (hl.loss_compare g g' ha t₂ t₂' (k _) (hl.small_inf (hl.small_w _)
    (hl.small_marked g _ _)) (hl.small_w _) cmp (inf_le_left.trans pd)).trans
    (add_le_add (hl.critical_bound g' ⟨_,cov,hy⟩ hx t₂' (hν.trans hn) v₁ u₁
      (zero _ v₁)) le_rfl)

/-- **Critical evaluation** (Y staircase lemma). W at critical widths
complements the kernel after any away raising that's high.
`near` will be obtained via small-energy pads and rectangle jaws. -/
theorem critical (g : l.Good F) (hh : A ⊓ H = 0) (h : l.Apart F A B)
    (u : l.u d = l.mass A) (v : l.v d = l.ν F) (hν : 0 ≤ l.ν F)
    (t : l.High F (d+l.x H+l.y B-l.x A))
    (near : ∀ ε : ℝ, 0 < ε → ∃ F',
      l.Good F' ∧ l.ν F ≤ l.ν F' ∧ l.ν F' ≤ l.ν F + ε ∧ l.energy F' ≤ ε ∧
      (∀ c, l.z F' c ≤ l.z F c) ∧ (∃ G, 0 ≤ G ∧ l.Covers F' A G) ∧
      (∀ i, l.v i = l.ν F' → l.z F' i = ⊥)) :
    l.w d ⊓ l.marked F A (d+l.x H+l.y B) = ⊥ ∧
    l.w d ⊔ l.marked F A (d+l.x H+l.y B) = l.w (d+l.x H+l.y B) := by
  let e := d+l.x H+l.y B
  have s := hl.small_w d
  have s' := hl.small_marked g A e
  have ha := posL hh
  have hm := hl.mass_nonneg ha
  have z : l.w d ⊓ l.marked F A e = ⊥ := by
    apply (hl.eq hl.small_bot (hl.small_inf s s') bot_le _).symm
    rw [hl.len_bot]
    set w := l.len (l.w d ⊓ l.marked F A e)
    by_contra! hp
    have hf := hl.f_nonneg d

    have pos : 0 < (l.f d + l.mass A*l.f d)+1 :=
      add_pos_of_nonneg_of_pos (add_nonneg hf (mul_nonneg hm hf)) one_pos
    obtain ⟨ε,p,r⟩ := exists_between (div_pos hp pos)
    obtain ⟨F',g',n,n',j,k,⟨G,hg,c⟩,q⟩ := near ε p
    have i : l.ν F'-l.ν F ≤ ε := by linarith only [n']
    have t' : w ≤ ε*l.f d + l.mass A*ε*l.f d :=
      (hl.loss g hh h u v hν g' n k hg c q).trans
        (add_le_add (mul_le_mul_of_nonneg_right j hf)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i hm) hf))
    linarith only [t',p,(lt_div_iff₀ pos).mp r]
  refine ⟨z,hl.eq (hl.small_sup s s') (hl.small_w _) (sup_le ?_ (hl.marked_le g ha _)) ?_⟩
  · exact (hl.grow (posR hh) _).trans (hl.grow_y (posR h.choose_spec.2) _)
  · have a := hl.marked_len g ha t
    rw [hl.f_add_y, hl.f_add] at a
    have r := hl.valuation s s'
    rw [z,hl.len_bot,hl.len_w' (by rwa [u]) (by rwa [v]),u,v] at r
    linarith only [a,r]

end Valid
end Beam
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
