module

public import OAI.NumberTheory.Langlands.ED.ProductDomain
public import OAI.NumberTheory.Langlands.ED.Row
public import OAI.NumberTheory.Langlands.ED.Width.WidthBlock
import OAI.NumberTheory.Langlands.ED.Width.WidthBlockBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthPSD

/-!
# Walking by small squares in an upper domain

And more geometry for joint domains, in particular the rule with one
unconstrained factor.
-/

public section

namespace OAI.NumberTheory.Langlands.ED

open Filter Topology

variable {d e : Type} [Fintype d] [Fintype e]

namespace Upper

variable {D : Set (Width d)} {W V : Width d}

theorem eventually_sub_smul (h : Upper D) (hW : W ∈ D) (X : Width d) :
    ∀ᶠ q : ℚ in 𝓝 0, W - q • X ∈ D := by
  obtain ⟨U,hU,h'⟩ := h.down hW
  filter_upwards [h'.eventually_sub_smul X] with q hp
  exact h.up hU (by rw [sub_right_comm]; exact hp.nonneg)

/-- A path of small twice-square increments, with each step usable
starting already at `W`. -/
theorem sqPath (h : Upper D) (hW : W ∈ D) (hVW : Width.Nonneg (V-W)) :
    ∃ l : List (d → GaussRat), (∀ x ∈ l, W - twice x ∈ D) ∧
      (l.map twice).sum = V-W := by
  let S : AddSubmonoid (Width d) :=
    { carrier := {X | ∃ l : List (d → GaussRat), (∀ x ∈ l, W - twice x ∈ D) ∧
                    (l.map twice).sum = X}
      zero_mem' := ⟨[], by simp⟩
      add_mem' := by
        rintro _ _ ⟨l,hl,rfl⟩ ⟨k,hk,rfl⟩
        exact ⟨l ++ k, fun x h => (List.mem_append.mp h).elim (hl x) (hk x), by simp⟩ }
  refine hVW.mem_of_sq_mem S fun x => ?_
  have ht : Tendsto (fun n : ℕ => 2 * ((n:ℚ)⁻¹/2)^2) atTop (𝓝 0) := by
    simpa using (((tendsto_natCast_atTop_atTop (R := ℚ)).inv_tendsto_atTop.div_const
      2).pow 2).const_mul 2
  obtain ⟨n, hn, hp⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (h.eventually_sub_smul hW (Width.sq x)))).exists
  have hn' : (n:ℚ) ≠ 0 := by positivity
  have step : twice (((n:ℚ)⁻¹/2) • x) ∈ S := by
    refine ⟨[((n:ℚ)⁻¹/2) • x], ?_, by simp⟩
    simpa [twice, Width.sq_smul, smul_smul] using hp
  convert S.nsmul_mem step (2*n^2) using 1
  rw [twice, Width.sq_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul]
  convert (one_smul ℚ (Width.sq x)).symm using 2
  push_cast
  field_simp

/-- Induction up to any larger width. -/
theorem path_induction (h : Upper D) (hW : W ∈ D) (hVW : Width.Nonneg (V-W))
    (P : Width d → Prop)
    (step : ∀ U ∈ D, ∀ x, U - twice x ∈ D → U + twice x ∈ D → P U → P (U + twice x)) :
    P W → P V := by
  obtain ⟨l,hl,he⟩ := h.sqPath hW hVW
  clear hVW
  induction l generalizing W with
  | nil =>
    have : V = W := sub_eq_zero.mp (by symm; exact he)
    rw [this]
    exact id
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    have hp : Width.Nonneg (twice x) := (Width.nonneg_sq x).smul (by norm_num)
    refine fun hpw => ih (h.add hW hp) (fun y hy => ?_) ?_
      (step W hW x hx (h.add hW hp) hpw)
    · rw [add_sub_right_comm]
      exact h.add (hl y (.tail x hy)) hp
    · rw [← sub_sub, ← he]
      simp

theorem path_down (h : Upper D) (hW : W ∈ D) (hVW : Width.Nonneg (V-W))
    (P : Width d → Prop)
    (step : ∀ U ∈ D, ∀ x, U - twice x ∈ D → U + twice x ∈ D → P (U + twice x) → P U) :
    P V → P W := by
  contrapose
  exact h.path_induction hW hVW _ fun U hU x hx h' => mt (step U hU x hx h')

theorem exists_larger (h : Upper D) (W : Width d) : ∃ V ∈ D, Width.Nonneg (V-W) := by
  classical
  obtain ⟨X,hX⟩ := h.nonempty
  obtain ⟨q,hq,h'⟩ := ((eventually_ge_atTop 0).and
    (Width.positive_one.eventually_smul_sub (W-X))).exists
  refine ⟨_, h.add hX ((Width.positive_one.nonneg).smul hq), ?_⟩
  convert h'.nonneg using 1
  abel

variable {E : Set (Width e)}

theorem exists_split_larger (h : Upper D) (k : Upper E) (X : Width (d ⊕ e)) :
    ∃ W ∈ D, ∃ V ∈ E, Width.Nonneg (W.sum V - X) := by
  classical
  obtain ⟨q,hq⟩ := (Width.positive_one.eventually_smul_sub X).exists
  obtain ⟨W,hW,hWp⟩ := h.exists_larger (q • 1)
  obtain ⟨V,hV,hVp⟩ := k.exists_larger (q • 1)
  have := hWp.sum hVp
  rw [Width.sum_sub, Width.sum_smul, Width.sum_one] at this
  exact ⟨W,hW,V,hV, by simpa using this.add hq.nonneg⟩

variable {X : Width (d ⊕ e)}

theorem corner_joint (h : Upper D) (k : Upper E) (hx : X ∈ ED.joint D E) :
    X.corner Sum.inl ∈ D ∧ X.corner Sum.inr ∈ E := by
  obtain ⟨W,hW,V,hV,hp⟩ := (h.mem_joint k _).mp hx
  exact ⟨h.up hW (hp.corner Sum.inl), k.up hV (hp.corner Sum.inr)⟩

theorem larger_left (k : Upper E) (hp : Width.Positive (W - X.corner Sum.inl)) :
    ∃ V ∈ E, Width.Nonneg (W.sum V - X) := by
  have : Width.Positive ((W.sum 0 - X).corner Sum.inl) := hp
  obtain ⟨V,h⟩ := Width.fill_right this
  obtain ⟨V',hV',h'⟩ := k.exists_larger V
  refine ⟨_,hV',?_⟩
  have := h.add (Width.nonneg_zero.sum h')
  rw [add_assoc, ← Width.sum_add, zero_add, add_sub_cancel,
      sub_add_eq_add_sub, ← Width.sum_add, add_zero, zero_add] at this
  exact this

theorem larger_right (h : Upper D) {V : Width e}
    (hp : Width.Positive (V - X.corner Sum.inr)) :
    ∃ W ∈ D, Width.Nonneg (W.sum V - X) := by
  have : Width.Positive ((Width.sum 0 V - X).corner Sum.inr) := hp
  obtain ⟨W,hw⟩ := Width.fill_left this
  obtain ⟨W',hW',h'⟩ := h.exists_larger W
  refine ⟨_,hW',?_⟩
  have := hw.add (h'.sum Width.nonneg_zero)
  rw [add_assoc, ← Width.sum_add, zero_add, add_sub_cancel,
      sub_add_eq_add_sub, ← Width.sum_add, add_zero, zero_add] at this
  exact this

/-- With the second domain unconstrained, the first corner controls the joint domain. -/
theorem joint_right_univ (h : Upper D) :
    X ∈ ED.joint D Set.univ ↔ X.corner Sum.inl ∈ D := by
  refine ⟨fun hx => (h.corner_joint univ hx).1, fun hx => ?_⟩
  obtain ⟨W,hW,hp⟩ := h.down hx
  have : Width.Positive ((X - W.sum 0).corner Sum.inl) := hp
  obtain ⟨V,h'⟩ := Width.fill_right this
  refine (h.mem_joint univ X).mpr ⟨W,hW,-V, Set.mem_univ _,?_⟩
  rw [show ∀ a b c : Width (d ⊕ e), a - b + c = a - (b-c) from fun _ _ _ => by abel,
    ← Width.sum_sub, sub_zero, zero_sub] at h'
  exact h'

theorem joint_left_univ (k : Upper E) :
    X ∈ ED.joint Set.univ E ↔ X.corner Sum.inr ∈ E := by
  refine ⟨fun hx => (univ.corner_joint k hx).2, fun hx => ?_⟩
  obtain ⟨V,hV,hp⟩ := k.down hx
  have : Width.Positive ((X - Width.sum 0 V).corner Sum.inr) := hp
  obtain ⟨W,h'⟩ := Width.fill_left this
  refine (univ.mem_joint k X).mpr ⟨-W,Set.mem_univ _,V,hV,?_⟩
  rw [show ∀ a b c : Width (d ⊕ e), a - b + c = a - (b-c) from fun _ _ _ => by abel,
    ← Width.sum_sub, sub_zero, zero_sub] at h'
  exact h'

end Upper
end OAI.NumberTheory.Langlands.ED
