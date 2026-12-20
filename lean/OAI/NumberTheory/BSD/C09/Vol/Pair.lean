module

public import OAI.NumberTheory.BSD.C09.Vol.SectionOps
public import OAI.NumberTheory.BSD.C09.Vol.Sound
public import OAI.NumberTheory.BSD.C08.Diag.Def
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Block rules for sections

A section on a pair of arenas is the tensor product of the two
sections, cut down by the cross-edge diagonals. Also basic slot
operations, handling zero profiles, singleton arenas, etc.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09.Arena
open ShaFiniteness Stage Obj Sum

variable {A : AC} [A.Tensor] {G : PhaseGroup}
  {T : Kernel A G} {ι κ : Type} [Finite ι] [Finite κ]
  (a : Arena T ι) (b : Arena T κ)

section zero

private theorem rect_zero {F H : Profile G} (h : (0 : Profile G).Rect F H) :
    F = 0 ∨ H = 0 := by
  by_cases hh : ∃ x, 0 < F x
  · obtain ⟨x,hx⟩ := hh
    right; ext y
    apply le_antisymm _ (H.nonneg y)
    by_contra! hy
    change 0 < H y at hy
    exact (add_pos (mul_pos x.freq_pos hx) (mul_pos y.freq_pos hy)).not_ge
      (by simpa using h x y hx hy)
  · left; ext x
    exact le_antisymm (not_lt.mp (fun hx => hh ⟨x,hx⟩)) (F.nonneg x)

variable [ArenaAPI] [T.Sound]

theorem K_zero (i) : a.K i 0 = ⊤ := by rw [K, T.K_zero, a.cyl_top]

theorem diag_zero (i j) : a.diag i j 0 = ⊤ := by
  apply top_unique
  rw [le_diag_iff]
  intro F H h
  rcases rect_zero h with rfl|rfl <;> simp [K_zero]

theorem slots_zero : a.slots 0 = ⊤ := by simp [slots, K_zero]

theorem sec_zero : a.sec 0 = ⊤ := by simp [sec, diag_zero]

theorem opp_zero (P) : a.opp P 0 = a.sec P := by rw [opp, slots_zero, inf_top_eq]

theorem K_sup (i p q) : a.K i (p ⊔ q) = a.K i p ⊓ a.K i q := by
  simp only [K, T.K_sup, a.cyl_inf]

theorem K_anti (i) : Antitone (a.K i) := (a.cyl_mono i).comp_antitone (T.K_anti _)

theorem slots_anti : Antitone a.slots := fun _ _ h => iInf_mono fun i => a.K_anti i (h i)

theorem slots_sup (p q) : a.slots (p ⊔ q) = a.slots p ⊓ a.slots q := by
  simp only [slots, Pi.sup_apply, K_sup, iInf_inf_eq]

theorem opp_anti {P Q : PGraph G ι} {p q}
    (h : ∀ i j, P i j ≤ Q i j) (k : p ≤ q) : a.opp Q q ≤ a.opp P p :=
  inf_le_inf (a.sec_anti h) (a.slots_anti k)

theorem slots_single [DecidableEq ι] (i : ι) (p) :
    a.slots (Pi.single i p) = a.K i p := by
  refine le_antisymm (by simpa using a.slots_le (Pi.single i p) i) (le_iInf fun j => ?_)
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, K_zero]
    exact le_top

theorem sec_single {i j : ι} (h : i ≠ j) (p) :
    a.sec (Edges.single i j p) = a.diag i j p := by
  apply le_antisymm
  · simpa only [Edges.single_fwd h] using a.sec_le (Edges.single i j p) i j
  · rw [le_sec_iff]
    intro k l
    by_cases h₁ : k = i ∧ l = j
    · obtain ⟨rfl,rfl⟩ := h₁; rw [Edges.single_fwd h]
    by_cases h₂ : l = i ∧ k = j
    · obtain ⟨rfl,rfl⟩ := h₂; rw [Edges.single_bwd h, diag_star]
    rw [Edges.single_other _ h₁ h₂, diag_zero]
    exact le_top

end zero

section bin

theorem single_slots (x) (p) : (single T x).slots p = T.K x (p ()) :=
  show (⨅ _ : Unit, T.K x (p ())) = _ from iInf_const

theorem diag_bin (x y) (p) :
    ((single T x).snoc y).diag (inl ()) (inr ()) p = T.diag x T y p := rfl

end bin

section pair

theorem pair_K_l (i : ι) (p) :
    (a.pair b).K (inl i) p = a.K i p ⊗ₛ (⊤ : b.X.Cut) := rfl

theorem pair_K_r (i : κ) (p) :
    (a.pair b).K (inr i) p = (⊤ : a.X.Cut) ⊗ₛ b.K i p := rfl

theorem pair_diag_l (i j : ι) (p) :
    (a.pair b).diag (inl i) (inl j) p = a.diag i j p ⊗ₛ (⊤ : b.X.Cut) :=
  (a.map_diag (a.pair b)
    (show CompleteLatticeHom a.X.Cut (a.pair b).X.Cut from (a.X.fiber.rect b.X.fiber).leftCL)
    i j (inl i) (inl j)
    (fun _ => rfl) (fun _ => rfl) p).symm

theorem pair_diag_r (i j : κ) (p) :
    (a.pair b).diag (inr i) (inr j) p = (⊤ : a.X.Cut) ⊗ₛ b.diag i j p :=
  (b.map_diag (a.pair b)
    (show CompleteLatticeHom b.X.Cut (a.pair b).X.Cut from (a.X.fiber.rect b.X.fiber).rightCL)
    i j (inr i) (inr j)
    (fun _ => rfl) (fun _ => rfl) p).symm

theorem slots_elim (p : ι → Profile G) (q : κ → Profile G) :
    (a.pair b).slots (Sum.elim p q) = a.slots p ⊗ₛ b.slots q := by
  rw [slots, iInf_sum, Cut.tens_eq_inf, slots, slots]
  exact congrArg₂ (· ⊓ ·)
    ((a.X.fiber.rect b.X.fiber).left_iInf _).symm
    ((a.X.fiber.rect b.X.fiber).right_iInf _).symm

private theorem sec_l (P : PGraph G ι) :
    (⨅ i, ⨅ j, (a.pair b).diag (inl i) (inl j) (P i j)) =
    a.sec P ⊗ₛ (⊤ : b.X.Cut) := by
  change _ = (a.X.fiber.rect b.X.fiber).left (a.sec P)
  simp only [pair_diag_l, sec, Rect.left_iInf, rect_left]

private theorem sec_r (Q : PGraph G κ) :
    (⨅ i, ⨅ j, (a.pair b).diag (inr i) (inr j) (Q i j)) =
    (⊤ : a.X.Cut) ⊗ₛ b.sec Q := by
  change _ = (a.X.fiber.rect b.X.fiber).right (b.sec Q)
  simp only [pair_diag_r, sec, Rect.right_iInf, rect_right]

omit [Finite ι] [Finite κ] in
private theorem combine {L : Type*} [CompleteLattice L] (x y : L) (d : ι → κ → L) :
    x ⊓ (⨅ j, ⨅ i, d i j) ⊓ ((⨅ i, ⨅ j, d i j) ⊓ y) =
    x ⊓ y ⊓ ⨅ i, ⨅ j, d i j := by
  rw [iInf_comm]
  rw [inf_comm _ y, inf_inf_inf_comm, inf_idem]

theorem sec_block (P : PGraph G ι) (Q : PGraph G κ) (p : ι → κ → Profile G) :
    (a.pair b).sec (P.block Q p) =
    (a.sec P ⊗ₛ b.sec Q) ⊓ ⨅ i, ⨅ j, (a.pair b).diag (inl i) (inr j) (p i j) := by
  rw [Cut.tens_eq_inf, ← a.sec_l b P, ← a.sec_r b Q, sec]
  simp only [iInf_sum, Edges.block_ll, Edges.block_lr, Edges.block_rl, Edges.block_rr,
    diag_star, iInf_inf_eq]
  exact combine _ _ (fun i j => (a.pair b).diag (inl i) (inr j) (p i j))

theorem sec_block_le (P : PGraph G ι) (Q : PGraph G κ) (p) :
    (a.pair b).sec (P.block Q p) ≤ a.sec P ⊗ₛ b.sec Q := by
  rw [sec_block]; exact inf_le_left

theorem pair_sec_le (P : PGraph G (ι ⊕ κ)) :
    (a.pair b).sec P ≤ a.sec (P.sub inl) ⊗ₛ b.sec (P.sub inr) := by
  exact Edges.block_self P ▸ a.sec_block_le b _ _ (fun i j => P (inl i) (inr j))

theorem opp_block (P : PGraph G ι) (Q : PGraph G κ) (p f g) :
    (a.pair b).opp (P.block Q p) (Sum.elim f g) =
    (a.opp P f ⊗ₛ b.opp Q g) ⊓ ⨅ i, ⨅ j, (a.pair b).diag (inl i) (inr j) (p i j) := by
  rw [opp, sec_block, slots_elim, inf_right_comm, ← Cut.tens_inf_inf]
  rfl

variable [ArenaAPI] [T.Sound]

theorem sec_join (P : PGraph G ι) (Q : PGraph G κ) :
    (a.pair b).sec (P.join Q) = a.sec P ⊗ₛ b.sec Q := by
  simp [Edges.join, sec_block, diag_zero]

theorem opp_join (P : PGraph G ι) (Q : PGraph G κ) (f g) :
    (a.pair b).opp (P.join Q) (Sum.elim f g) = a.opp P f ⊗ₛ b.opp Q g := by
  rw [opp, sec_join, slots_elim, ← Cut.tens_inf_inf]
  rfl

theorem sec_aug (x) (P : PGraph G ι) (p) :
    (a.snoc x).sec (P.aug p) =
    (a.sec P ⊗ₛ ⊤) ⊓ ⨅ i, (a.snoc x).diag (inl i) (inr ()) (p i) := by
  unfold snoc
  rw [Edges.aug, sec_block, sec_zero]
  simp

end pair

end OAI.NumberTheory.BSD.C09.Arena

namespace OAI.NumberTheory.BSD.Kernel
open C09 HeckeWeil.AR

variable [ArenaAPI] {A : AC} [A.Tensor] {G : PhaseGroup} (T : Kernel A G) [T.Sound]
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem volume_zero (k : ι → ℝ) : T.volume 0 k = ∏ i, max 0 (k i) := by
  rw [← (Arena.std T k).len_sec_of_width 0 _ (by simp [Edges.width]), Arena.sec_zero]
  rw [ShaFiniteness.Stage.Obj.len_top]
  change (Arena.std T k).X.rank = _
  simp only [Arena.rank_eq, Arena.std_w, T.rank]
  exact Finset.prod_congr rfl (fun _ _ => max_comm _ _)

theorem volume_join (P : PGraph G ι) (Q : PGraph G κ) (k : ι → ℝ) (k' : κ → ℝ) :
    T.volume (P.join Q) (Sum.elim k k') = T.volume P k * T.volume Q k' := by
  let a := Arena.std T (P.width k)
  let b := Arena.std T (Q.width k')
  have hw : (a.pair b).w = (P.join Q).width (Sum.elim k k') := by
    funext i
    cases i <;> simp [Edges.width_apply, a, b]
  rw [← (a.pair b).len_sec_of_width _ _ hw, Arena.sec_join, ShaFiniteness.Stage.Obj.Cut.len_tens]
  rfl

end OAI.NumberTheory.BSD.Kernel

namespace OAI.NumberTheory.BSD.C09.Arena
open ShaFiniteness Stage Obj Sum

variable [ArenaAPI] {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
  {ι : Type} [Finite ι] (a : Arena T ι)

/-- Split off two vertices. This reduces diagonal calculations and
inequalities to kernel theory. Does not require goodness of the kernel
or of any profiles. -/
theorem exists_split₂ {i j : ι} (h : i ≠ j) :
    ∃ (b : Arena T {k // k ≠ i ∧ k ≠ j})
        (e : (T.tape (a.w i) ⊗ᵦ T.tape (a.w j)) ⊗ᵦ b.X ≅ᵦ a.X),
      b.w = a.w ∘ Subtype.val ∧
      (∀ U, e.fiber.cut ((U ⊗ₛ ⊤) ⊗ₛ ⊤) = a.cyl i U) ∧
      (∀ V, e.fiber.cut ((⊤ ⊗ₛ V) ⊗ₛ ⊤) = a.cyl j V) ∧
      (∀ p, e.fiber.cut (T.diag (a.w i) T (a.w j) p ⊗ₛ ⊤) = a.diag i j p) := by
  let κ := {k // k ≠ i ∧ k ≠ j}
  let f : (Unit ⊕ Unit) ⊕ κ → ι :=
    Sum.elim (Sum.elim (fun _ => i) (fun _ => j)) Subtype.val
  have hin : Function.Injective f := by
    rintro ((_|_)|⟨k,hk⟩) ((_|_)|⟨l,hl⟩)
    all_goals simp [f, h, Ne.symm h]
    all_goals
      first
      | exact hk.1
      | exact hk.2
      | exact Ne.symm hl.1
      | exact Ne.symm hl.2
      | exact fun h => Subtype.ext h
  have hsur : Function.Surjective f := by
    intro k
    by_cases h₁ : k = i
    · exact ⟨inl (inl ()), h₁.symm⟩
    by_cases h₂ : k = j
    · exact ⟨inl (inr ()), h₂.symm⟩
    exact ⟨inr ⟨k,h₁,h₂⟩, rfl⟩
  let σ := Equiv.ofBijective f ⟨hin,hsur⟩
  let c := (single T (a.w i)).snoc (a.w j)
  let b := std T (a.w ∘ (Subtype.val : κ → ι))
  obtain ⟨g⟩ := (c.pair b).exists_iso (a.pull σ)
    (funext (by rintro ((_|_)|_) <;> rfl))
  refine ⟨b, g.e, rfl, fun U => g.map_cyl_cast (inl (inl ())) rfl U,
    fun V => g.map_cyl_cast (inl (inr ())) rfl V, fun p => ?_⟩
  have d := g.map_diag (inl (inl ())) (inl (inr ())) p
  rw [pair_diag_l] at d
  exact d

end OAI.NumberTheory.BSD.C09.Arena
