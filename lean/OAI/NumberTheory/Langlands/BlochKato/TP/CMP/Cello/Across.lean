module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Loom

/-!
# Thickness triangles including same-root transport
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {I J : Finset ℕ} {r s i : ℕ} {hr : r ∈ I} {hs : s ∈ J}
  {w v u : Windows} {b : CMP.Box}
open Real

/-- Active receiver edge (root itself is active by convention). -/
def Lit (s : ℕ) (u : Windows) (t : Times) (i : ℕ) :=
  i ≠ s → 0 < thick u s t i

lemma thick_root (u : Windows) (s : ℕ) (t : Times) : thick u s t s = 0 := ite_eq_left rfl

lemma thick_leaf {t : Times} (h : i ≠ s) :
    thick u s t i = exp (t i) * u i (t i - t s) :=
  ite_eq_right h

lemma thick_mask :
    b ∈ (fan hs u).mask ↔ ∀ i ∈ J.erase s,
      exp (b.t i) * b.a i + exp (b.t s) * b.a s < thick u s b.t i := by
  refine forall₂_congr (fun i hi => ?_)
  change i ∈ J.erase s at hi
  rw [thick_leaf (Finset.mem_erase.mp hi).1]
  have e : exp (b.t s) = exp (b.t i) * exp (-b.lag i s) := by
    rw [← exp_add,CMP.Box.lag]
    congr 1; ring
  rw [e,mul_assoc,← mul_add, mul_lt_mul_iff_right₀ (exp_pos _)]
  rfl

lemma lit_mask (h : b ∈ (fan hs u).mask) (hi : i ∈ J) :
    Lit s u b.t i := by
  intro ne
  rw [thick_leaf ne]
  exact mul_pos (exp_pos _) (Fan.pos h (Finset.mem_erase.mpr ⟨ne,hi⟩))

def Portion (r : ℕ) (w : Windows) (s : ℕ) (u : Windows) (i : ℕ) (p : ℝ) :=
  ∀ t, Lit s u t r → Lit s u t i →
    thick u s t i + p * thick u s t r ≤ thick w r t i

def Across (I : Finset ℕ) (r : ℕ) (w : Windows) (s : ℕ) (u : Windows) :=
  ∀ i ∈ I.erase r, Portion r w s u i 1

def Share (I : Finset ℕ) (r : ℕ) (w : Windows) (s : ℕ) (u : Windows) :=
  ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i ∈ I.erase r, p i) = 1 ∧
    ∀ i ∈ I.erase r, 0 < p i → Portion r w s u i (p i)

lemma Across.path (h : Across I r w s u) (ij : I ⊆ J) :
    fan hs u ≤ fan hr w := by
  refine ⟨ij,fun b hb => thick_mask.mpr fun i hi => ?_⟩
  obtain ⟨ne,hi'⟩ := Finset.mem_erase.mp hi
  refine lt_of_lt_of_le ?_ (h i hi _ (lit_mask hb (ij hr)) (lit_mask hb (ij hi')))
  rw [one_mul]
  have g := thick_mask.mp hb
  obtain rfl|nr := eq_or_ne r s
  · rw [thick_root,add_zero]
    exact g _ (Finset.mem_erase.mpr ⟨ne,ij hi'⟩)
  have gr := g _ (Finset.mem_erase.mpr ⟨nr,ij hr⟩)
  obtain rfl|ni := eq_or_ne i s
  · rw [thick_root]
    linarith
  linarith [g i (Finset.mem_erase.mpr ⟨ni,ij hi'⟩),mul_pos (exp_pos (b.t s)) (b.pos s)]

lemma Share.toSplit (h : Share I r w s u) : SplitPath I r w s u := by
  obtain ⟨p,n,e,g⟩ := h
  exact ⟨p,n,e,fun i hi pi t ht => g i hi pi t (fun _ => ht)⟩

lemma Share.same (h : Share I r v r u) (top : Across I r w r u) :
    ∃ i ∈ I.erase r, Across I r (taper w v i) r u := by
  obtain ⟨p,n,e,g⟩ := h
  obtain ⟨i,hi,pi⟩ : ∃ i ∈ I.erase r, 0 < p i := by
    by_contra! k
    linarith [Finset.sum_nonpos k]
  refine ⟨i,hi,fun j hj t hr ht => ?_⟩
  have ne := (Finset.mem_erase.mp hj).1
  obtain rfl|nj := eq_or_ne j i
  · simpa only [thick_root,mul_zero,thick_leaf ne,taper_self] using g j hi pi t hr ht
  · simpa only [thick_leaf ne,taper_ne nj] using top j hj t hr ht

variable {E : Point} {X : Sys E.R Area} {D : Deck} {c : Run X D}
  {x : ambient X I} {d e : WithTop ℝ}

lemma zero_path (ij : I ⊆ J) (le : fan hs u ≤ fan hr w)
    (hx : x ∈ c.ky hr w ⊤) : rp X ij x ∈ c.ky hs u ⊤ := by
  rw [Scope.ky_top_zero] at hx ⊢
  exact zeroOn_down (Fan.area_mono le) (zeroOn_rp ij hx)

lemma Share.kill (h : Share I r v s u) (ij : I ⊆ J) (fj : J ⊆ D.base)
    (tw : Tight c.a.h I r w) (le : Thinner I r v w)
    (tu : Tight c.a.h J s u) (top : Across I r w s u)
    (hx : x ∈ c.dark hr w v ⊤) :
    rp X ij x ∈ c.ky hs u ⊤ := by
  obtain rfl|ne := eq_or_ne r s
  · obtain ⟨i,hi,g⟩ := h.same top
    exact zero_path ij (g.path ij) (Scope.mem_dark.mp hx i hi)
  · exact c.death_top ij fj ne tw le tu (top.path ij) x (.inr ⟨hx,h.toSplit⟩)

/-- Depth lock for transporting to one tiny receiver.
Vacuous at full depth. -/
def Lock (c : Run X D) (r : ℕ) (J : Finset ℕ) (s : ℕ) (u : Windows)
    (d e : WithTop ℝ) : Prop :=
  ∀ d₀ : ℝ, d = ↑d₀ → c.a.Good J s u ∧
    ∃ e₀ : ℝ, e = ↑e₀ ∧ c.toll ≤ e₀ ∧
      (r = s → e₀ ≤ d₀) ∧
      (r ≠ s → ∃ lag, c.a.Guard r u lag d₀ e₀ c.toll)

lemma Lock.top : Lock c r J s u ⊤ e :=
  fun _ h => (WithTop.coe_ne_top h.symm).elim

namespace Loom.Ready

variable {W : Loom} (g : W.Ready c I r d)
include g

lemma through (ij : I ⊆ J) (lock : Lock c r J s u d e)
    (le : fan hs u ≤ fan hr W.last) (hx : x ∈ c.ky hr W.last d) :
    rp X ij x ∈ c.ky hs u e := by
  cases d with
  | top => exact Scope.of_top (zero_path ij le hx)
  | coe d =>
    obtain ⟨tu,e',rfl,he,same,diff⟩ := lock d rfl
    obtain rfl|ne := eq_or_ne r s
    · apply c.clear.anti_ky tu.tight (WithTop.coe_le_coe.mpr (same rfl))
      have eq : sample X (fan hs u) (rp X ij x) =
          X.res (Fan.area_mono le) (sample X (fan hr W.last) x) :=
        (X.res_res ..).trans (X.res_res ..).symm
      rw [Scope.mem_ky,eq]
      exact c.clear.fixed le rfl g.tight tu.tight d (Scope.mem_ky.mp hx)
    · obtain ⟨_,guard⟩ := diff ne
      have w := g.last (by simp)
      exact c.crackle.death ij hr hs ne ⟨w,w,.refl⟩ tu le
        (WithTop.coe_le_coe.mp g.deep) he guard x (.inl hx)

/-- Algebraic core of strict transport. -/
lemma strict (ij : I ⊆ J) (fj : J ⊆ D.base)
    (lock : Lock c r J s u d e) (tu : Tight c.a.h J s u)
    {low : Set (Key I r)} (part : Segments.Part (W.panel I r) low)
    (top : Across I r W.last s u)
    (split : ∀ k ∈ W.panel I r, k ∉ low → Share I r (W.prev k) s u)
    (hx : ∀ k ∈ low, x ∈ c.ky hr (W.row k) d) :
    rp X ij x ∈ c.ky hs u e := by
  let G := (c.ky hs u e).comap (rp X ij)
  have fin : c.ky hr W.last d ≤ G := by
    intro y hy
    change rp X ij y ∈ c.ky hs u e
    exact g.through ij lock (top.path ij) hy
  change x ∈ G
  refine g.peel part fin ?_ hx
  intro k hk hi y hy
  change rp X ij y ∈ c.ky hs u e
  exact Scope.of_top ((split k hk hi).kill ij fj g.tight (W.lower hk) tu top hy)

end Loom.Ready

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
