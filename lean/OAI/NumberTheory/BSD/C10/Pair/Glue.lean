module
public import OAI.NumberTheory.BSD.C10.Pair.Support
public import OAI.NumberTheory.BSD.C09.Vol.Full
import OAI.NumberTheory.BSD.C09.Vol.Pair

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open C09 ShaFiniteness Stage Set HeckeWeil.AR

variable {G : PhaseGroup}

section
variable {A : AC} [A.Tensor] {T : Kernel A G} {ι : Type} [Finite ι]
variable (a : Arena T ι) (B : WGraph ι)

/-- Section conditions on a subset of vertices. -/
def onSet (s : Set ι) : a.X.Cut :=
  ⨅ i ∈ s, ⨅ j ∈ s, a.diag i j ((B i j).profile G)

theorem local_onSet (s : Set ι) : Local a s (onSet a B s) :=
  .iInf fun _ => .iInf fun hi => .iInf fun _ => .iInf fun hj => .diag hi hj

theorem sec_le_onSet (s : Set ι) : a.sec (B.profile G) ≤ onSet a B s :=
  le_iInf₂ fun i _ => le_iInf₂ fun j _ => a.sec_le _ i j

theorem onSet_le {s : Set ι} {i j} (hi : i ∈ s) (hj : j ∈ s) :
    onSet a B s ≤ a.diag i j ((B i j).profile G) :=
  iInf₂_le_of_le i hi (iInf₂_le j hj)

theorem onSet_anti : Antitone (onSet a B) :=
  fun _ _ h => le_iInf₂ fun _ hi => le_iInf₂ fun _ hj => onSet_le a B (h hi) (h hj)

theorem onSet_univ : onSet a B univ = a.sec (B.profile G) :=
  le_antisymm (le_iInf fun _ => le_iInf fun _ => onSet_le _ _ trivial trivial)
    (sec_le_onSet ..)

theorem on_image {κ : Type} [Finite κ] (b : Arena T κ) (C : WGraph κ) (f : κ → ι)
    {F : Type*} [FunLike F b.X.Cut a.X.Cut] [CompleteLatticeHomClass F b.X.Cut a.X.Cut]
    (l : F) (s : Set κ)
    (he : ∀ i ∈ s, ∀ j ∈ s, B (f i) (f j) = C i j)
    (hk : ∀ i ∈ s, ∀ p, l (b.K i p) = a.K (f i) p) :
    onSet a B (f '' s) = l (onSet b C s) := by
  simp only [onSet, iInf_image, map_iInf]
  exact iInf_congr fun i => iInf_congr fun hi => iInf_congr fun j => iInf_congr fun hj => by
    rw [he i hi j hj, b.map_diag a l i j _ _ (hk i hi) (hk j hj)]

theorem on_range {κ : Type} [Finite κ] (b : Arena T κ) (C : WGraph κ) (f : κ → ι)
    {F : Type*} [FunLike F b.X.Cut a.X.Cut] [CompleteLatticeHomClass F b.X.Cut a.X.Cut]
    (l : F) (he : ∀ i j, B (f i) (f j) = C i j)
    (hk : ∀ i p, l (b.K i p) = a.K (f i) p) :
    onSet a B (range f) = l (b.sec (C.profile G)) := by
  rw [← image_univ, on_image a B b C f l _ (fun i _ j _ => he i j)
    (fun i _ => hk i), onSet_univ]

variable [ArenaAPI] [T.Sound]

theorem on_cover {J : Sort*} (s : J → Set ι)
    (h : ∀ i j, B i j ≠ 0 → ∃ k, i ∈ s k ∧ j ∈ s k) :
    (⨅ k, onSet a B (s k)) = a.sec (B.profile G) := by
  refine le_antisymm (le_iInf fun i => le_iInf fun j => ?_)
    (le_iInf fun _ => sec_le_onSet ..)
  change _ ≤ a.diag i j ((B i j).profile G)
  by_cases h0 : B i j = 0
  · rw [h0, WaveSum.profile_zero, a.diag_zero]; exact le_top
  obtain ⟨k,hi,hj⟩ := h i j h0
  exact iInf_le_of_le k (onSet_le a B hi hj)

end

section
variable {D : Deck G} (p : Player D) {ι : Type} [Fintype ι]
variable (a : Arena p.T ι) (B : WGraph ι)

abbrev shade (i : ι) (m : Portion) : a.X.Cut :=
  a.cyl i (p.M.mask _ m)

variable [p.Full] [ArenaAPI]

omit [p.Full] in
theorem shade_zero (i : ι) (m : Portion) (h : a.w i ≤ (m.len : ℝ)) :
    shade p a i m = ⊥ := by
  rw [shade, ← a.cyl_bot]
  congr 1
  rw [← len_eq_zero, p.M.length]
  simp [sub_nonpos.mpr h]

theorem shade_on {κ : Type} [Fintype κ] {i : ι} {m : Portion}
    (f : κ ↪ ι) (s : Set ι) (hi : i ∈ s)
    (hf : ∀ j, B (f j) i ≠ 0 → f j ∈ s)
    (h : a.w i ≤ (m.len : ℝ) + ∑ j, (B (f j) i).mass) :
    onSet a B s ⊓ shade p a i m = ⊥ := by
  classical
  let C : WGraph ι := {
    edge := fun x y => if x ∈ s ∧ y ∈ s then B x y else 0
    diag := by simp
    rev := fun x y => by simp [and_comm (a := x ∈ s), apply_ite star]
  }
  have hc : onSet a B s ≤ a.sec (C.profile G) := by
    refine le_iInf fun x => le_iInf fun y => ?_
    change _ ≤ a.diag x y ((if x ∈ s ∧ y ∈ s then B x y else 0).profile G)
    split
    · rename_i hxy
      exact onSet_le _ _ hxy.1 hxy.2
    · rw [WaveSum.profile_zero, a.diag_zero]; exact le_top
  apply le_bot_iff.mp
  refine (inf_le_inf hc le_rfl).trans_eq ?_
  rw [← len_eq_zero, shade, p.len_sec_mask a C]
  refine p.N.vol_eq_zero _ (i := i) ?_
  rw [Pi.sub_apply, Edges.eff_apply, Pi.single_eq_same, sub_nonpos, sub_le_iff_le_add]
  refine h.trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map f)) (fun _ _ _ => WaveSum.mass_nonneg _))
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun j _ => ?_
  change _ ≤ (if f j ∈ s ∧ i ∈ s then B (f j) i else 0).mass
  split
  · exact le_rfl
  · rename_i hj
    rw [show B (f j) i = 0 from by_contra fun h => hj ⟨hf j h,hi⟩]

end

/-- An arrangement of ports, sides and passives. The old vertices
(which correspond to all nodes in the base section) are α, detached κ. -/
structure Layout (α κ : Type) where
  side : κ → Bool
  port : Bool → Set α
  passive : Set κ

namespace Layout
open Sum

variable {α κ : Type} (l : Layout α κ)

def wide (b : Bool) : Set (α ⊕ κ) :=
  Sum.elim (fun _ => True) (fun k => l.side k = b)

def narrow (b : Bool) : Set (α ⊕ κ) :=
  Sum.elim (fun i => ∀ c, i ∈ l.port c → c = b) (fun k => l.side k = b)

def pane : Option Bool → Set (α ⊕ κ)
  | some b => l.narrow b
  | none => inr '' l.passive

def privateSet (k : κ) : Set (α ⊕ κ) :=
  Sum.elim (l.port (l.side k)) (fun j => j = k)

variable [Fintype α]

structure Coherent (B : WGraph (α ⊕ κ)) (w : α ⊕ κ → ℝ) (q : κ → Portion) : Prop where
  unique (i : α) (b c) : i ∈ l.port b → i ∈ l.port c → b = c
  isolate (i j : α) (b c) : i ∈ l.port b → j ∈ l.port c → B (inl i) (inl j) ≠ 0 → b = c
  query (i k) : B (inl i) (inr k) ≠ 0 → i ∈ l.port (l.side k) ∧ k ∉ l.passive
  cross (k k') : l.side k ≠ l.side k' → B (inr k) (inr k') ≠ 0 →
    k ∈ l.passive ∧ k' ∈ l.passive
  length (k) : w (inr k) = ((q k).len : ℝ) + ∑ i, (B (inl i) (inr k)).mass

variable {l} {B : WGraph (α ⊕ κ)} {w : α ⊕ κ → ℝ} {q : κ → Portion}
namespace Coherent

variable (h : l.Coherent B w q)
include h

theorem pass {k} (hk : k ∈ l.passive) : w (inr k) = ((q k).len : ℝ) := by
  rw [h.length, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [show B (inl i) (inr k) = 0 from by_contra fun he => (h.query _ _ he).2 hk]
  simp

theorem narrow_port {b i} (hi : i ∈ l.port b) : inl i ∈ l.narrow b :=
  fun c hc => h.unique i c b hc hi

theorem cover (v v') (he : B v v' ≠ 0) : ∃ j, v ∈ l.pane j ∧ v' ∈ l.pane j := by
  match v, v' with
  | inl i, inl j =>
    by_cases hi : ∃ b, i ∈ l.port b
    · obtain ⟨b,hb⟩ := hi
      exact ⟨some b, h.narrow_port hb, fun c hc => (h.isolate i j b c hb hc he).symm⟩
    by_cases hj : ∃ b, j ∈ l.port b
    · obtain ⟨b,hb⟩ := hj
      exact ⟨some b, fun c hc => (hi ⟨c,hc⟩).elim, h.narrow_port hb⟩
    exact ⟨some false, fun c hc => (hi ⟨c,hc⟩).elim, fun c hc => (hj ⟨c,hc⟩).elim⟩
  | inl i, inr k => exact ⟨some (l.side k), h.narrow_port (h.query _ _ he).1, rfl⟩
  | inr k, inl i =>
    rw [← Edges.rev] at he
    exact ⟨some _, rfl, h.narrow_port (h.query _ _ (fun h => he (by rw [h, star_zero]))).1⟩
  | inr k, inr k' =>
    by_cases hkk : l.side k = l.side k'
    · exact ⟨some _, hkk, rfl⟩
    · have h' := h.cross _ _ hkk he
      exact ⟨none, mem_image_of_mem _ h'.1, mem_image_of_mem _ h'.2⟩

theorem private_sub (k : κ) : l.privateSet k ⊆ l.pane (some (l.side k)) := by
  rintro (i|j) hi
  · exact h.narrow_port hi
  · exact congrArg l.side hi

end Coherent

omit [Fintype α] in
theorem private_compl {k : κ} (hk : k ∉ l.passive) {j}
    (hj : j ≠ some (l.side k)) :
    l.pane j ⊆ (l.privateSet k)ᶜ := by
  cases j with
  | none =>
    rintro _ ⟨i,hi,rfl⟩
    exact fun (h : i = k) => hk (h ▸ hi)
  | some b =>
    rintro (i|i) hi hm
    · exact hj (congr_arg some (hi _ hm).symm)
    · exact hj (congr_arg some ((congrArg l.side hm).symm.trans hi).symm)

variable [Fintype κ] {D : Deck G} (p : Player D) (a : Arena p.T (α ⊕ κ))

def veil (q : κ → Portion) := ⨆ k, shade p a (inr k) (q k)

variable [p.Full] [ArenaAPI]

namespace Coherent

theorem witness (h : l.Coherent B a.w q) (k : κ) :
    Witness (fun j => onSet a B (l.pane j)) (fun k => shade p a (inr k) (q k)) k := by
  by_cases hk : k ∈ l.passive
  · exact .inl (shade_zero p a _ _ (h.pass hk).le)
  refine .inr ⟨_, l.privateSet k, onSet a B (l.privateSet k),
    onSet_anti a B (h.private_sub k), local_onSet _ _ _, Local.cyl (by exact rfl),
    shade_on p a B .inl _ (by exact rfl) (fun i hi => (h.query i k hi).1) (h.length k).le,
    fun i hi => Local.mono (private_compl hk hi) (local_onSet _ _ _), fun i hi => Local.cyl hi⟩

theorem narrow_mask (h : l.Coherent B a.w q) :
    (⨅ i, veil p a q ⊔ onSet a B (l.pane i)) = veil p a q ⊔ a.sec (B.profile G) := by
  rw [veil, glue _ _ (h.witness p a), on_cover _ _ _ h.cover]

theorem wide_mask (h : l.Coherent B a.w q) :
    (veil p a q ⊔ onSet a B (l.wide false)) ⊓ (veil p a q ⊔ onSet a B (l.wide true)) ⊓
      (veil p a q ⊔ onSet a B (inr '' l.passive)) =
      veil p a q ⊔ a.sec (B.profile G) := by
  apply le_antisymm
  · rw [← h.narrow_mask]
    refine le_iInf fun i => ?_
    have e (b : Bool) : l.pane (some b) ⊆ l.wide b := by
      rintro (_|_) hm
      · exact True.intro
      · exact hm
    cases i with
    | none => exact inf_le_right
    | some b =>
      refine inf_le_left.trans (le_trans ?_ (sup_le_sup le_rfl (onSet_anti a B (e b))))
      cases b
      · exact inf_le_left
      · exact inf_le_right
  · refine le_inf (le_inf ?_ ?_) ?_ <;> exact sup_le_sup le_rfl (sec_le_onSet ..)

end Coherent
end Layout
end OAI.NumberTheory.BSD.C10.Pair
