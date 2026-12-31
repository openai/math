module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Foot

/-! # Total-degree tests -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable (D : Desk) {G : Coef}

/-- Total degree at most r. -/
def down (x y : Q) (r : ℝ) : AddSubgroup (D.Folio G) :=
  ⨅ s, D.initial x s ⊔ D.initial y (r-s)

/-- Weighted total degree at least r (weight n>0 on y). -/
def up (x y : Q) (n r : ℝ) : AddSubgroup (D.Folio G) :=
  ⨅ s, D.finalFreq x s ⊔ D.finalFreq y ((r-s)/n)

theorem down_mono (x y) : Monotone (D.down (G := G) x y) := fun _ _ h =>
  iInf_mono fun _ => sup_le_sup le_rfl (D.initial_mono _ (sub_le_sub h le_rfl))

theorem up_anti (x y) {n} (hn : 0 < n) : Antitone (D.up (G := G) x y n) := fun _ _ h =>
  iInf_mono fun _ => sup_le_sup le_rfl (D.final_anti _
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hn.le))

variable {D} {x y : Q} {r s t n : ℝ} {v : D.Folio G}

theorem down_rect (hx : v ∈ D.initial x s) (hy : v ∈ D.initial y t) :
    v ∈ D.down x y (s+t) := by
  refine AddSubgroup.mem_iInf.mpr fun u => ?_
  rcases le_total s u with h|h
  · exact AddSubgroup.mem_sup_left (D.initial_mono _ h hx)
  · exact AddSubgroup.mem_sup_right (D.initial_mono _ (by linarith) hy)

theorem up_rect (hn : 0 < n) (hx : v ∈ D.finalFreq x s) (hy : v ∈ D.finalFreq y t) :
    v ∈ D.up x y n (s+n*t) := by
  refine AddSubgroup.mem_iInf.mpr fun u => ?_
  rcases le_total u s with h|h
  · exact AddSubgroup.mem_sup_left (D.final_anti _ h hx)
  · exact AddSubgroup.mem_sup_right (D.final_anti _
      ((div_le_iff₀ hn).mpr (by linarith)) hy)

variable [D.Cursor] [D.Mobile]

theorem cut_high (z : Q) (t) (h : v ∈ D.initial x s) :
    D.cut z t G v ∈ D.initial x s := by
  by_cases e : x = z
  · subst z; exact cut_start h
  exact seek_high (D.out_stamp e 0) h

theorem cut_low (z : Q) (t) (h : v ∈ D.finalFreq x s) :
    D.cut z t G v ∈ D.finalFreq x s := by
  by_cases e : z = x
  · subst z; exact cut_end h
  exact seek_low (p := stamp z 0) (D.out_stamp e 0) h

theorem down_cut (z t) (h : v ∈ D.down x y r) :
    D.cut z t G v ∈ D.down x y r := by
  refine AddSubgroup.mem_iInf.mpr fun s => ?_
  obtain ⟨_,ha,_,hb,rfl⟩ := AddSubgroup.mem_sup.mp (AddSubgroup.mem_iInf.mp h s)
  rw [map_add]
  exact AddSubgroup.add_mem_sup (cut_high _ _ ha) (cut_high _ _ hb)

theorem up_cut (z t) (h : v ∈ D.up x y n r) :
    D.cut z t G v ∈ D.up x y n r := by
  refine AddSubgroup.mem_iInf.mpr fun s => ?_
  obtain ⟨_,ha,_,hb,rfl⟩ := AddSubgroup.mem_sup.mp (AddSubgroup.mem_iInf.mp h s)
  rw [map_add]
  exact AddSubgroup.add_mem_sup (cut_low _ _ ha) (cut_low _ _ hb)

theorem down_slice (h : v ∈ D.down x y r) (s) :
    v - D.cut x s G v ∈ D.initial y (r-s) := by
  obtain ⟨_,ha,_,hb,rfl⟩ := AddSubgroup.mem_sup.mp (AddSubgroup.mem_iInf.mp h s)
  rw [map_add,cut_fix.mpr ha,add_sub_add_left_eq_sub]
  exact AddSubgroup.sub_mem _ hb (cut_high _ _ hb)

theorem up_slice (h : v ∈ D.up x y n r) (s) :
    D.cut x s G v ∈ D.finalFreq y ((r-s)/n) := by
  obtain ⟨_,ha,_,hb,rfl⟩ := AddSubgroup.mem_sup.mp (AddSubgroup.mem_iInf.mp h s)
  rw [map_add,cut_ker.mpr ha,zero_add]
  exact cut_low _ _ hb

theorem down_limit (h : ∀ ε : ℝ, 0 < ε → v ∈ D.down x y (r+ε)) :
    v ∈ D.down x y r := by
  refine AddSubgroup.mem_iInf.mpr fun s => AddSubgroup.mem_sup.mpr
    ⟨_,D.cut_initial x s v,_,initial_limit (fun ε hε => ?_),add_sub_cancel ..⟩
  rw [sub_add_eq_add_sub]; exact down_slice (h ε hε) s


/-- Low-degree bound on rectangles extends to the total-degree filtration.
Staircase argument without needing compactness of the whole ambient space. -/
theorem down_map {A : AddMonoid.End (D.Folio G)}
    (ha : ∀ s t w, w ∈ D.initial x s → w ∈ D.initial y t → A w ∈ D.down x y (s+t))
    (hv : v ∈ D.down x y r) :
    A v ∈ D.down x y r := by
  refine down_limit fun ε hε => ?_
  have step (n : ℕ) {w : D.Folio G} (h : w ∈ D.down x y r)
      (g : w ∈ D.initial x (n*ε)) : A w ∈ D.down x y (r+ε) := by
    induction n generalizing w with
    | zero =>
      rw [initial_zero g (by simp),map_zero]
      exact AddSubgroup.zero_mem _
    | succ n ih =>
      have hlo := ih (down_cut x (n*ε) h) (D.cut_initial ..)
      have hhi := ha _ _ _ ((D.initial x _).sub_mem g (cut_start g)) (down_slice h (n*ε))
      rw [show ((n+1:ℕ):ℝ)*ε + (r-n*ε) = r+ε by push_cast; ring,map_sub] at hhi
      simpa using AddSubgroup.add_mem _ hlo hhi
  obtain ⟨s,_,hs⟩ := get_initial v x 0
  obtain ⟨n,hn⟩ := exists_nat_gt (s/ε)
  exact step n hv (D.initial_mono _ ((div_le_iff₀ hε).mp hn.le) hs)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
