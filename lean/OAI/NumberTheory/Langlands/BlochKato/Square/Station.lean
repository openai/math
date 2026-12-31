module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Orchard

/-!
# Installing an orchard in a fractional family lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

variable {C : Canopy} {D : DivSys} {O : Orchard C D}

structure Station (G : Grove O) (F : Fam D) where
  I : IntFam D
  harvest : Harvest G I
  hull : Hull I F

namespace Station

variable {G : Grove O} {F : Fam D} (S : Station G F)

/-- Observable sections (integral part). -/
def view (x : F) := S.harvest.emb (S.hull.clip x)

@[simp] theorem mem (x) : S.view x ∈ G.sub := S.harvest.mem _

theorem nat (x) : O.R.Natural (S.view x) := S.harvest.nat _

@[simp] theorem view_inc (x) : S.view (S.hull.inc x) = S.harvest.emb x := by
  simp [view]

@[simp] theorem view_bot : S.view ⊥ = ⊥ := by
  rw [← S.hull.inc_bot, S.view_inc, map_bot]

@[simp] theorem view_inf (x y) : S.view (x ⊓ y) = S.view x ⊓ S.view y := by
  rw [view, S.hull.gc.u_inf, map_inf]
  rfl

theorem view_iInf {ι : Sort*} (x : ι → F) :
    S.view (⨅ i, x i) = ⨅ i, S.view (x i) := by
  rw [view, S.hull.gc.u_iInf, map_iInf]
  rfl

theorem view_scalar {d} (hd : 0 ≤ d) :
    S.view (F.scalar d) = O.scalar d := by
  rw [← S.hull.scalar hd, S.view_inc, S.harvest.scalar]

variable {x y : F}

theorem le_iff (hx : x ≤ F.scalar 0) : S.view x ≤ S.view y ↔ x ≤ y := by
  rw [view, view, S.harvest.le_iff, ← S.hull.gc, S.hull.inc_clip, inf_of_le_left hx]

theorem eq_of_view (hx : x ≤ F.scalar 0) (hy : y ≤ F.scalar 0)
    (h : S.view x = S.view y) : x = y :=
  le_antisymm ((S.le_iff hx).mp h.le) ((S.le_iff hy).mp h.ge)

theorem view_sup (hx : x ≤ F.scalar 0) (hy : y ≤ F.scalar 0) :
    S.view (x ⊔ y) = S.view x ⊔ S.view y := by
  obtain ⟨x,rfl⟩ := S.hull.range hx
  obtain ⟨y,rfl⟩ := S.hull.range hy
  rw [← S.hull.inc_sup, view_inc, view_inc, view_inc, map_sup]

theorem view_iSup {ι : Sort*} {z : ι → F} (h : ∀ i, z i ≤ F.scalar 0) :
    S.view (⨆ i, z i) = ⨆ i, S.view (z i) := by
  choose t ht using fun i => S.hull.range (h i)
  simp_rw [← ht, ← S.hull.inc_iSup, S.view_inc]
  exact map_iSup ..

theorem view_cut {p} (hp : 0 ≤ p) (hx : x ≤ F.scalar 0) :
    S.view (F.cut p x) = C.shift (O.A.ink p) (S.view x) := by
  obtain ⟨x,rfl⟩ := S.hull.range hx
  simp [← S.hull.cut hp]

theorem ell (w) (hx : x ≤ F.scalar 0) (hy : y ≤ F.scalar 0) :
    F.ell w x y = ENNReal.ofReal (gap (S.view x w) (S.view y w)) := by
  obtain ⟨x,rfl⟩ := S.hull.range hx
  obtain ⟨y,rfl⟩ := S.hull.range hy
  simp [S.harvest.ell]

theorem length (w) (hx : x ≤ F.scalar 0) :
    F.ell w x ⊥ = ENNReal.ofReal (rk (S.view x w)) := by
  rw [S.ell _ hx bot_le]
  simp [gap]

theorem ell_zero (w) (hx : x ≤ F.scalar 0) (hy : y ≤ F.scalar 0) :
    F.ell w x y = 0 ↔ S.view x w ≤ S.view y w := by
  rw [S.ell _ hx hy, ENNReal.ofReal_eq_zero, gap_nonpos]

/-- Integral family from a crown in the grove. -/
def make (t : C.Crown) (ht : t ∈ G.sub) : F :=
  S.hull.inc (S.harvest.get _ ht)

theorem make_le (t ht) : S.make t ht ≤ F.scalar 0 :=
  S.hull.inc_le _

@[simp] theorem view_make (t ht) : S.view (S.make t ht) = t := by
  simp [make]

end Station

end OAI.NumberTheory.Langlands.BlochKato.Square
