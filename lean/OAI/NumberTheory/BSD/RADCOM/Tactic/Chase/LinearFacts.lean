module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Basic

/-! Proof constructors for the chase engine: linear combinations of facts. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chase.Cert

variable (C : Sheet)

@[expose] def zz : C.El := 0

/-- Certificate for the right-hand side `x + k • y` (also used for cons cells). -/
structure Mix (x : C.El) (k : ℤ) (y z : C.El) : Prop where
  eq : x + k • y = z

def cell (t : C.El) (k : ℤ) (x : C.El) : C.El := t + k • x

theorem cell_ok (t : C.El) (k : ℤ) (x : C.El) : Mix C t k x (cell C t k x) :=
  ⟨rfl⟩

theorem cell0 (t x : C.El) : Mix C t 0 x t :=
  ⟨by rw [zero_zsmul, add_zero]⟩

theorem cell1 (x : C.El) : Mix C (zz C) 1 x x :=
  ⟨by rw [one_zsmul, zz, zero_add]⟩

theorem mix_zero (x : C.El) (k : ℤ) : Mix C x k (zz C) x :=
  ⟨by rw [zz, zsmul_zero, add_zero]⟩

theorem mix_cancel (x : C.El) : Mix C x (-1) x (zz C) :=
  ⟨by rw [neg_one_zsmul, add_neg_cancel, zz]⟩

theorem mix_left (x : C.El) (k : ℤ) (y z t : C.El) (a : ℤ) (h s : C.El)
    (hx : Mix C t a h x) (hs : Mix C t k y s) (hz : Mix C s a h z) :
    Mix C x k y z :=
  ⟨by rw [← hx.eq, ← hz.eq, ← hs.eq, add_right_comm]⟩

theorem mix_right (x : C.El) (k : ℤ) (y z t : C.El) (b : ℤ) (h s : C.El)
    (hy : Mix C t b h y) (hs : Mix C x k t s) (hz : Mix C s (k*b) h z) :
    Mix C x k y z :=
  ⟨by rw [← hy.eq, ← hz.eq, ← hs.eq, zsmul_add, mul_zsmul, add_assoc]⟩

theorem mix_pop (t : C.El) (k : ℤ) (x y : C.El)
    (hx : Mix C t (-k) y x) :
    Mix C x k y t :=
  ⟨by rw [← hx.eq, neg_zsmul, add_assoc, neg_add_cancel, add_zero]⟩

theorem mix_atom (x y : C.El) :
    Mix C x 1 y (cell C y 1 x) :=
  ⟨by rw [cell, one_zsmul, one_zsmul, add_comm]⟩

theorem mix_pair (x : C.El) (k : ℤ) (y z t u : C.El) (a b : ℤ) (h s : C.El)
    (hx : Mix C t a h x) (hy : Mix C u b h y)
    (hs : Mix C t k u s) (hz : Mix C s (a + k*b) h z) :
    Mix C x k y z :=
  ⟨by rw [← hx.eq, ← hy.eq, ← hz.eq, ← hs.eq, zsmul_add, add_zsmul, mul_zsmul, add_add_add_comm]⟩

structure M (U : AddSubgroup C.El) (x : C.El) : Prop where
  mem : x ∈ U

structure G (f : C.Arr) (x y : C.El) : Prop where
  eq : f x = y

structure E (x : C.El) : Prop where
  eq : x = 0

theorem m0 (U : AddSubgroup C.El) : M C U (zz C) :=
  ⟨U.zero_mem⟩

theorem g0 (f : C.Arr) : G C f (zz C) (zz C) :=
  ⟨map_zero f.run⟩

theorem e0 : E C (zz C) :=
  ⟨rfl⟩

theorem m_mix (U : AddSubgroup C.El) (x : C.El) (k : ℤ) (y z : C.El)
    (h : Mix C x k y z) (hx : M C U x) (hy : M C U y) :
    M C U z :=
  ⟨h.eq ▸ U.add_mem hx.mem (U.zsmul_mem hy.mem k)⟩

theorem e_mix (x : C.El) (k : ℤ) (y z : C.El)
    (h : Mix C x k y z) (hx : E C x) (hy : E C y) : E C z :=
  ⟨by rw [← h.eq, hx.eq, hy.eq, zsmul_zero, add_zero]⟩

theorem g_mix (f : C.Arr) (x : C.El) (k : ℤ) (y z x' y' z' : C.El)
    (h : Mix C x k y z) (h' : Mix C x' k y' z')
    (hx : G C f x x') (hy : G C f y y') : G C f z z' :=
  ⟨by rw [← h.eq, map_add, map_zsmul, hx.eq, hy.eq, h'.eq]⟩

theorem m_eq (U : AddSubgroup C.El) (x : C.El) (e : E C x) : M C U x :=
  e.eq.symm ▸ m0 C U

theorem g_eq (f : C.Arr) (x : C.El) (e : E C x) : G C f x (zz C) :=
  show G C f x (zz C) from e.eq.symm ▸ g0 C f

theorem g_kernel (f : C.Arr) (y : C.El) (h : G C f (zz C) y) : E C y :=
  ⟨h.eq.symm.trans (map_zero f.run)⟩

end OAI.NumberTheory.BSD.RADCOM.Chase.Cert
