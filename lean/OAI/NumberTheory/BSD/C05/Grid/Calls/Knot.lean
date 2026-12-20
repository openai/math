module

public import OAI.NumberTheory.BSD.C05.Grid.Calls.Defect

/-!
# A presentation at a spectator axis

Consider two rows, left exact also on cuts:

```
Lx → Ly → Lz
↓    ↓    ↓
Kx → Ky → Kz
```

Inside Ky × Lz let V be the pullback (agreement in the
ambient object of Kz; we only require preservation of cuts on the middle
column, so Lz need not actually map to Kz).
There is a canonical embedding of coker(Lx → Kx) into V / image(Ly).
Moreover its cokernel embeds into coker(Ly → Lz), giving a length bound.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C05.Calls

variable {C : Stage}

/-- Left exact row with compatible cuts. -/
structure Marked (R : Row C) (x : R.X.Cut) (y : R.Y.Cut) (z : R.Z.Cut) : Prop where
  lex : R.f.LExact R.g
  left : R.f.comap y = x
  right : R.g.map y ≤ z

namespace Marked

variable {R : Row C} {x : R.X.Cut} {y : R.Y.Cut} {z : R.Z.Cut}

theorem f_image (h : Marked R x y z) : R.f.map x = y ⊓ R.g.ker := by
  rw [← h.left, Hom.map_comap, h.lex.2, inf_comm]

theorem len_image (h : Marked R x y z) : len (R.g.map y) = len y - len x := by
  rw [Hom.len_map, gap, ← h.f_image, Hom.len_map_of_injective h.lex.1]

theorem ker {T : Row C} (p : R.Vert T)
    (r : R.f.LExact R.g) (t : T.f.LExact T.g)
    (hx : x = p.x.ker) (hy : y = p.y.ker) (hz : z = p.z.ker) :
    Marked R x y z := by
  subst x y z
  refine ⟨r, ?_, ?_⟩
  · change R.f.comap (p.y.comap ⊥) = _
    rw [← Hom.comp_comap, p.left, Hom.comp_comap, Hom.comap_bot, Hom.ker_eq_bot.mpr t.1]
    rfl
  · rw [R.g.gc]
    change _ ≤ R.g.comap (p.z.comap ⊥)
    rw [← Hom.comp_comap, p.right, Hom.comp_comap]
    exact p.y.comap_mono bot_le

end Marked

structure Knot (C : Stage) where
  K : Row C
  L : Row C
  kx : K.X.Cut
  ky : K.Y.Cut
  kz : K.Z.Cut
  lx : L.X.Cut
  ly : L.Y.Cut
  lz : L.Z.Cut
  φ : L.Vert K

namespace Knot
variable (D : Knot C)

structure Good : Prop where
  k : Marked D.K D.kx D.ky D.kz
  l : Marked D.L D.lx D.ly D.lz
  y : D.φ.y.map D.ly ≤ D.ky

abbrev Space := D.K.Y ×ₒ D.L.Z

def V : D.Space.Cut := D.ky.prod D.lz ⊓
  (D.K.g ∘ₒ fst .. - D.φ.z ∘ₒ snd ..).ker

def i : D.K.X ⟶ₒ D.Space := D.K.f.prod 0

def j : D.L.Y ⟶ₒ D.Space := D.φ.y.prod D.L.g

def J : D.Space.Cut := D.j.map D.ly

def W : D.Space.Cut := D.i.map D.kx ⊔ D.J

theorem mem_V (v : D.Space) :
    v ∈ D.V ↔ (v.1 ∈ D.ky ∧ v.2 ∈ D.lz) ∧ D.K.g v.1 = D.φ.z v.2 := by
  rw [V, Cut.mem_inf, Cut.mem_prod, Hom.mem_ker, Hom.sub_apply, sub_eq_zero]; rfl

namespace Good
variable {D}

theorem i_le (h : D.Good) : D.i.map D.kx ≤ D.V := by
  rw [Hom.map_le]
  intro x hx
  rw [D.mem_V]
  have g := D.K.f.map_mem hx
  rw [h.k.f_image] at g
  exact ⟨⟨g.1, D.lz.zero_mem⟩, (Hom.mem_ker.mp g.2).trans (map_zero D.φ.z).symm⟩

theorem J_le (h : D.Good) : D.J ≤ D.V := by
  rw [J, Hom.map_le]
  intro y hy
  rw [D.mem_V]
  exact ⟨⟨h.y (D.φ.y.map_mem hy), h.l.right (D.L.g.map_mem hy)⟩,
    DFunLike.congr_fun D.φ.right.symm y⟩

theorem denom (h : D.Good) : D.i.comap D.J = D.φ.x.map D.lx := by
  ext x
  rw [Hom.mem_comap, J, Hom.mem_map, Hom.mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    have a : y ∈ D.L.f.map D.lx := by
      rw [h.l.f_image]
      exact ⟨hy, Hom.mem_ker.mpr (congrArg Prod.snd e)⟩
    obtain ⟨z, hz, rfl⟩ := Hom.mem_map.mp a
    exact ⟨z, hz, h.k.lex.1 <| (DFunLike.congr_fun D.φ.left.symm z).trans (congrArg Prod.fst e)⟩
  · rintro ⟨z, hz, rfl⟩
    have a := D.L.f.map_mem hz
    rw [h.l.f_image] at a
    exact ⟨_, a.1, Prod.ext (DFunLike.congr_fun D.φ.left z) (Hom.mem_ker.mp a.2)⟩

private theorem ker_le (h : D.Good) :
    D.V ⊓ (snd ..).ker ≤ D.i.map D.kx := by
  rintro ⟨y, z⟩ ⟨hv, hz⟩
  obtain rfl : z = 0 := Hom.mem_ker.mp hz
  replace hv := (D.mem_V _).mp hv
  have e : y ∈ D.K.f.map D.kx := by
    rw [h.k.f_image]
    exact ⟨hv.1.1, Hom.mem_ker.mpr (hv.2.trans (map_zero D.φ.z))⟩
  obtain ⟨x, hx, rfl⟩ := Hom.mem_map.mp e
  exact Hom.mem_map.mpr ⟨x, hx, rfl⟩

theorem gap_le (h : D.Good) :
    gap D.V D.W ≤ len D.lz - (len D.ly - len D.lx) := by
  let p := snd D.K.Y D.L.Z
  have a : D.W ≤ D.V := sup_le h.i_le h.J_le
  have k : D.V ⊓ p.ker = D.W ⊓ p.ker := le_antisymm
    (le_inf (h.ker_le.trans le_sup_left) inf_le_right) (inf_le_inf a le_rfl)
  rw [gap_of_ge a, ← p.rank D.V, ← p.rank D.W, k, add_sub_add_right_eq_sub,
    ← h.l.len_image]
  apply sub_le_sub
  · exact len_mono (Hom.map_le.mpr fun _ hv => ((D.mem_V _).mp hv).1.2)
  · apply len_mono
    change (p ∘ₒ D.j).map D.ly ≤ _
    rw [Hom.comp_map]
    exact p.map_mono le_sup_right

end Good
end Knot
end OAI.NumberTheory.BSD.C05.Calls
