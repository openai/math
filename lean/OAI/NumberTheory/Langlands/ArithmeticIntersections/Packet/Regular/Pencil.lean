module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.PaletteOps

/-!
# Pencils

If for each of finitely many tests `Xᵢ` we have a map with range not
contained in `Xᵢ`, we can choose a map working simultaneously, by
forming additive pencils.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

variable {S : Space} {P : Palette S} {a b c : Shape} {I J : Ivl S} {X Y R : Cut S}

open _root_.Filter
variable {f g : Cut S}

def pencil (f g : Cut S) : ℕ → Cut S
 | 0 => f
 | n+1 => pencil f g n + g

theorem pencil_gen (hf : Gen P (a ⋈ b) f) (hg : Gen P (a ⋈ b) g) (n : ℕ) :
    Gen P (a ⋈ b) (pencil f g n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.add hg

theorem pencil_hom (hf : f.Hom I J) (hg : g.Hom I J) (n : ℕ) :
    (pencil f g n).Hom I J := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.add hg

theorem mem_pencil {x u v} (hu : pair x u ∈ f) (hv : pair x v ∈ g) (n : ℕ) :
    pair x (u + n • v) ∈ pencil f g n := by
  induction n with
  | zero => simpa [pencil]
  | succ n ih => exact pair_mem_add.mpr ⟨_, _, ih, hv, by rw [add_assoc, succ_nsmul]⟩


theorem of_nsmul_mem {n : ℕ} (hn : n ≠ 0) {v : Pt S} (hv : n • v ∈ X) : v ∈ X := by
  have inj : Function.Injective (fun x : Pt S => n • x) := by
    let : Module ℚ (Pt S) := inferInstanceAs (Module ℚ (Key → S.model.El Mat.one))
    intro x y e
    have e' : (n : ℚ) • x = (n : ℚ) • y := by simpa only [Nat.cast_smul_eq_nsmul]
    simpa only [smul_smul, inv_mul_cancel₀ (show (n : ℚ) ≠ 0 by exact_mod_cast hn),
      one_smul] using congrArg ((n : ℚ)⁻¹ • ·) e'
  let I := X.ivl
  let d := pencil (I.zero I) I.ident n
  have h : d.Hom I I := pencil_hom (I.hom_zero I) I.hom_ident n
  have eq {x y} (hxy : pair x y ∈ d) : n • x = y := by
    have hx := h.rel.dom_le (mem_dom_of hxy)
    have hx₀ : pair x 0 ∈ I.zero I := ⟨hx,Cut.zero_mem _⟩
    have hx₁ : pair x x ∈ I.ident := ⟨hx,by simp⟩
    exact sub_eq_zero.mp (h.sub_mem (by simpa using mem_pencil hx₀ hx₁ n) hxy)
  have ker : d.ker = I.lo :=
    le_antisymm (fun _ hx => inj ((eq (mem_ker.mp hx)).trans (smul_zero _).symm))
      h.rel.lo_le_ker
  have ran : d.ran = X := h.rel.has_ran.size_eq_rk.mp (by
    simpa only [ker,Ivl.size_lo,zero_add] using h.rank_nullity)
  rw [← ran] at hv
  obtain ⟨x,hx⟩ := hv
  rw [← inj (eq hx)]
  exact h.rel.dom_le (mem_dom_of hx)

/-- At most one bad pencil parameter. -/
theorem pencil_eventually (hf : f.Hom I J) (hg : g.Hom I J)
    (h : ¬ f.ran ≤ X ∨ ¬ g.ran ≤ X) :
    ∀ᶠ n in atTop, ¬ (pencil f g n).ran ≤ X := by
  by_cases hall : ∀ n, ¬ (pencil f g n).ran ≤ X
  · exact .of_forall hall
  push Not at hall
  obtain ⟨n,hn⟩ := hall
  filter_upwards [eventually_gt_atTop n] with m hm
  intro hem
  have le : g.ran ≤ X := by
    rintro v ⟨x,hv⟩
    obtain ⟨u,hu⟩ := hf.exists_output (hg.rel.dom_le (mem_dom_of hv))
    apply of_nsmul_mem (Nat.sub_pos_of_lt hm).ne'
    simpa only [sub_nsmul v hm.le, ← sub_eq_add_neg, add_sub_add_left_eq_sub] using
      X.sub_mem (hem (mem_ran_of (mem_pencil hu hv m))) (hn (mem_ran_of (mem_pencil hu hv n)))
  apply h.resolve_right (not_not_intro le)
  rintro u ⟨x,hu⟩
  obtain ⟨v,hv⟩ := hg.exists_output (hf.rel.dom_le (mem_dom_of hu))
  exact (add_mem_cancel_right (nsmul_mem (le (mem_ran_of hv)) n)).mp
    (hn (mem_ran_of (mem_pencil hu hv n)))

theorem simultaneous_escape (i : Obj P a I) (j : Obj P b J)
    {ι : Type} [Finite ι] (x : ι → Cut S)
    (h : ∀ k, ∃ f, Gen P (a ⋈ b) f ∧ f.Hom I J ∧ ¬ f.ran ≤ x k) :
    ∃ f, Gen P (a ⋈ b) f ∧ f.Hom I J ∧ ∀ k, ¬ f.ran ≤ x k := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι,
      ∃ f, Gen P (a ⋈ b) f ∧ f.Hom I J ∧ ∀ k ∈ s, ¬ f.ran ≤ x k by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,i.zero j,I.hom_zero J, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨f,gf,hf,ef⟩ := h k
    obtain ⟨g,gg,hg,eg⟩ := ih
    have ev : ∀ᶠ n in atTop, ∀ l ∈ insert k s, ¬ (pencil f g n).ran ≤ x l := by
      rw [eventually_all_finset]
      intro l hl
      apply pencil_eventually hf hg
      rcases Finset.mem_insert.mp hl with rfl|hl
      · exact .inl ef
      · exact .inr (eg l hl)
    obtain ⟨n,hn⟩ := ev.exists
    exact ⟨_,pencil_gen gf gg n,pencil_hom hf hg n,hn⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
