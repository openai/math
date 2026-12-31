module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Oil
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Peel

/-!
# Peeling a product of chains by full-depth corrections
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


/-- One chain of windows per leaf. -/
structure Loom where
  w : ℕ → ℕ → Win
  mono : ∀ i, Monotone (w i)
  cap : ℕ

namespace Loom

abbrev Key (I : Finset ℕ) (r : ℕ) := Vec (I.erase r) ℕ

variable {I : Finset ℕ} {r i : ℕ} {k l : Key I r}

variable (W : Loom)

def last : Windows := fun i => W.w i W.cap

def row (k : Key I r) : Windows := fun i => W.w i (k i)

def prev (k : Key I r) : Windows := fun i => if k i = 0 then 0 else W.w i (k i-1)

def panel (I : Finset ℕ) (r : ℕ) : Set (Key I r) :=
  {k | ∀ i ∈ I.erase r, k i ≤ W.cap}

lemma panel_low : IsLowerSet (W.panel I r) :=
  fun _ _ le h i hi => (Vec.val_le le i).trans (h i hi)

lemma panel_finite : (W.panel I r).Finite :=
  (Vec.box _ (fun _ => Finset.range (W.cap+1))).finite_toSet.subset
    (fun _ h => Vec.mem_box.mpr fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (h i hi)))

lemma below : Thinner I r (W.prev k) (W.row k) := by
  intro i _
  unfold prev row
  split
  · exact Win.zero_le _
  · exact W.mono i (Nat.sub_le ..)

lemma thin (h : k ∈ W.panel I r) : Thinner I r (W.row k) W.last :=
  fun i hi => W.mono i (h i hi)

lemma lower (h : k ∈ W.panel I r) : Thinner I r (W.prev k) W.last :=
  W.below.trans (W.thin h)

lemma final_row :
    ∃ k ∈ W.panel I r, Thinner I r W.last (W.row k) := by
  refine ⟨Vec.of _ (fun _ => W.cap), fun _ hi => ?_, fun _ hi => ?_⟩
  · rw [Vec.of_apply hi]
  · rw [row, Vec.of_apply hi]; exact le_rfl

lemma row_taper (hi : i ∈ I.erase r) (ne : k i ≠ 0) :
    taper (W.row k) (W.prev k) i = W.row (k.set i (k i - 1)) := by
  funext j
  by_cases e : j = i
  · subst j; rw [taper_self,row,prev,ite_eq_right ne,k.set_self hi]
  · rw [taper_ne e,row,row,k.set_ne e]

lemma side (hl : l ∈ W.panel I r) (h : ¬ k ≤ l) :
    ∃ i ∈ I.erase r,
      Thinner I r (W.row l) (taper W.last (W.prev k) i) := by
  rw [Vec.le_iff] at h
  push Not at h
  obtain ⟨i,hi,d⟩ := h
  refine ⟨i,hi,fun j hj => ?_⟩
  by_cases e : j = i
  · subst j; rw [taper_self,prev,ite_eq_right (by omega)]
    exact W.mono i (show l i ≤ k i - 1 by omega)
  · rw [taper_ne e]; exact W.thin hl j hj

variable {E : Point} {X : Sys E.R Area} {D : Deck} {c : Run X D}
  {hr : r ∈ I} {d : WithTop ℝ} {s : Set (Key I r)}

structure Ready (c : Run X D) (I : Finset ℕ) (r : ℕ) (d : WithTop ℝ) : Prop where
  face : I ⊆ D.base
  tight : Tight c.a.h I r W.last
  good : d ≠ ⊤ → ∀ i ∈ I.erase r, ∀ n ≤ W.cap, c.a.Small (W.w i n)
  deep : ↑c.toll ≤ d

namespace Ready

variable {W} (g : W.Ready c I r d)
include g

lemma row_tight (hk : k ∈ W.panel I r) : Tight c.a.h I r (W.row k) :=
  g.tight.of (W.thin hk)

lemma last (h : d ≠ ⊤) : c.a.Good I r W.last :=
  ⟨c.face g.face,fun _ hi => g.good h _ hi _ le_rfl⟩

lemma quant (hk : k ∈ W.panel I r) (h : d ≠ ⊤) :
    c.a.Good I r W.last ∧ c.a.Good I r (W.row k) ∧ c.a.Good I r (W.prev k) := by
  refine ⟨g.last h, ⟨c.face g.face,fun i hi => g.good h i hi _ (hk i hi)⟩,
    c.face g.face,fun i hi => ?_⟩
  unfold prev; split
  · exact c.small_zero
  · exact g.good h i hi _ ((Nat.sub_le ..).trans (hk i hi))

lemma near (h : Segments.Next (W.panel I r) s k)
    {x : ambient X I}
    (hx : ∀ l ∈ s, x ∈ c.ky hr (W.row l) d) :
    x ∈ c.dark hr (W.row k) (W.prev k) d := by
  refine Scope.mem_dark.mpr (fun i hi => ?_)
  by_cases e : k i = 0
  · exact c.clear.ky_zero ((g.row_tight h.mem).of W.below.taper_le) hi
      (by rw [taper_self,prev,ite_eq_left e])
  rw [W.row_taper hi e]
  have lt := k.set_lt hi (show k i - 1 < k i by omega)
  exact hx _ (h.pred (W.panel_low lt.le h.mem) lt)

/-- To show that readings on a lower part detect G,
it is enough that the last uniform reading detects G and
omitted-corner corrections are killed. Corrections
live at full depth, independent of d. -/
lemma peel (hs : Segments.Part (W.panel I r) s)
    {G : Submodule E.R (ambient X I)}
    (fin : c.ky hr W.last d ≤ G)
    (skip : ∀ k ∈ W.panel I r, k ∉ s → c.dark hr W.last (W.prev k) ⊤ ≤ G) :
    vanishOn (fun k => c.ky hr (W.row k) d) s ≤ G := by
  refine hs.peel_le W.panel_finite _ ?_ ?_
  · obtain ⟨k,hk,e⟩ := W.final_row (I:=I) (r:=r)
    exact fun _ hx => fin (c.clear.thin (g.row_tight hk) e (hx k hk))
  intro t sub k h x hx
  obtain ⟨y,hy,e⟩ := c.raise g.face g.tight W.below (W.thin h.mem) (g.quant h.mem)
    g.deep x (g.near h hx)
  refine ⟨y,skip _ h.mem (fun i => h.fresh (sub i)) hy,fun l hl => ?_,
    by simpa using (c.ky ..).neg_mem e⟩
  obtain ⟨i,hi,w⟩ := W.side (h.old.sub hl) (h.unless hl)
  exact c.clear.thin (g.tight.of (W.lower h.mem).taper_le) w
    (Scope.of_top (Scope.mem_dark.mp hy i hi))

end Ready
end Loom

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
