module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Read

/-!
Readings interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical

/-!
Convenience interface for reading through an Arena, as used in Geometry.
-/
section

open _root_.CategoryTheory CategoryTheory
universe v u

namespace Arena

variable {N : Type u} [Category.{v} N] [Abelian N] [SharedCat.PartialLength N]
  {base : Fielding} (a : Arena N base)
  {s : Finset ℝ} {r : ℝ} {w w' o : ℝ → Window} {d d' : WithTop ℝ}

/-- Lift simultaneous kernel to larger windows, at the same depth.
First lift to full depth, then lift windows, then restrict in depth. -/
theorem rise_low
    (h : base.Layer ⟨s,r,w⟩ o d) (h' : base.Layer ⟨s,r,w'⟩ o d)
    (short : (Shape.mk s r w').Short base.L)
    (le : ∀ i ∈ s.erase r, w i ≤ w' i)
    (x : a.E s) (low : a.Clear ⟨s,r,w⟩ o d x) :
    ∃ y : a.E s, a.read ⟨s,r,w⟩ d y = a.read ⟨s,r,w⟩ d x ∧ a.Clear ⟨s,r,w'⟩ o d y := by
  obtain ⟨z,hz,lz⟩ := a.lift_full h x low
  obtain ⟨y,hy,ly⟩ := a.fill h'.toLive short le h.over z lz
  refine ⟨y, Eq.trans ?_ hz, ?_⟩
  · simpa only [Vox.via_refl] using (a.cut h.toOk le_top).congr hy
  · simpa only [Vox.via_refl] using (a.depth h' le_top).clear ly

theorem read_shrink
    (h : base.Ok ⟨s,r,w⟩ d) (h' : base.Ok ⟨s,r,w'⟩ d')
    (dep : d' ≤ d) (le : ∀ i ∈ s.erase r, w' i ≤ w i)
    {x : a.E s} (nul : a.read ⟨s,r,w⟩ d x = 0) :
    a.read ⟨s,r,w'⟩ d' x = 0 := by
  simpa only [Vox.via_refl] using (a.narrow h h' (by rfl) rfl le dep).zero nul

/-- Separated wings around common middle. -/
def Split (l : Finset ℝ) (w left right mid : ℝ → Window) :=
  ∃ i ∈ l,
    (∀ j ∈ l.erase i, left j = w j ∧ right j = w j ∧ mid j = w j) ∧
    ∃ p q : Window, Disjoint (tsupport p) (tsupport q) ∧
      w i = mid i + p + q ∧ left i = mid i + p ∧ right i = mid i + q

theorem split_depth {left right mid : ℝ → Window}
    (h : base.Ok ⟨s,r,w⟩ d)
    (hl : base.Ok ⟨s,r,left⟩ d')
    (hr : base.Ok ⟨s,r,right⟩ d')
    (hm : base.Ok ⟨s,r,mid⟩ d')
    (dep : d' = d + ↑base.fee)
    (split : Split (s.erase r) w left right mid)
    (x : a.E s)
    (nl : a.read ⟨s,r,left⟩ d' x = 0) (nr : a.read ⟨s,r,right⟩ d' x = 0) :
    a.read ⟨s,r,w⟩ d x = 0 := by
  obtain ⟨i,hi,fixed,p,q,sep,wi,l,r'⟩ := split
  have stage (v : ℝ → Window) (hv : base.Ok ⟨s,r,v⟩ d')
      (zero : a.read ⟨s,r,v⟩ d' x = 0)
      (fix : ∀ j ∈ (s.erase r).erase i, v j = w j) :
      a.read ((Shape.mk s r w).set i (v i)) (d + ↑base.fee) x = 0 := by
    have eq (j) (hj : j ∈ s.erase r) : Function.update w i (v i) j = v j := by
      obtain rfl|ne := eq_or_ne j i
      · exact Function.update_self ..
      rw [Function.update_of_ne ne, fix j (mem_erase.mpr ⟨ne,hj⟩)]
    rw [← dep]
    have le := fun j hj => (eq j hj).le
    refine a.read_shrink hv (hv.shrink le ?_) le_rfl le zero
    intro fin j hj
    rw [eq j hj]
    exact hv.fits fin j hj
  refine a.split h hi _ _ _ sep wi ?_ x ?_ ?_
  · intro fin
    have nd : d' ≠ ⊤ := by simp [dep, fin]
    rw [← l, ← r']
    exact ⟨hl.fits nd _ hi, hr.fits nd _ hi, hm.fits nd _ hi⟩
  · rw [← l]
    exact stage _ hl nl (fun j hj => (fixed j hj).1)
  · rw [← r']
    exact stage _ hr nr (fun j hj => (fixed j hj).2.1)

end Arena

end

/-!
A short shape ready for use at some depth (hence any greater depth).
-/
section

namespace Fielding

structure Ready (y : Fielding) (T : Shape) (d : WithTop ℝ) : Prop where
  sub : T.face ⊆ y.V
  root : T.root ∈ T.face
  fee : (y.fee : WithTop ℝ) ≤ d
  short : T.Short y.L
  pool : d ≠ ⊤ → ∀ i ∈ T.leaves, T.w i ∈ y.pool

namespace Ready

variable {y : Fielding} {T : Shape} {d d' : WithTop ℝ}

theorem ok (h : y.Ready T d) : y.Ok T d :=
  ⟨⟨h.sub,h.root⟩,h.fee,fun _ => h.short,h.pool⟩

theorem layer (h : y.Ready T d) {o : ℝ → Window} (le : T.Over o)
    (pool : d ≠ ⊤ → ∀ i ∈ T.leaves, o i ∈ y.pool) :
    y.Layer T o d := ⟨h.ok,le,pool⟩

theorem rise (h : y.Ready T d) (le : d ≤ d') : y.Ready T d' :=
  { h with
    fee := h.fee.trans le
    pool := fun fin => h.pool (le.trans_lt (lt_top_iff_ne_top.mpr fin)).ne }

theorem shrink (h : y.Ready T d) {w : ℝ → Window} (le : T.Over w)
    (pool : d ≠ ⊤ → ∀ i ∈ T.leaves, w i ∈ y.pool) :
    y.Ready ⟨T.face,T.root,w⟩ d :=
  ⟨h.sub,h.root,h.fee,h.short.shrink le,pool⟩

theorem set (h : y.Ready T d) {i : ℝ} {w : Window} (le : w ≤ T.w i)
    (pool : d ≠ ⊤ → w ∈ y.pool) :
    y.Ready (T.set i w) d :=
  h.shrink (Shape.over_set le) (h.ok.set le pool).fits

end Ready
end Fielding

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
