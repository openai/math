module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Volumes
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Grid pencil exactness by paired errors and lengths
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

private theorem final_epi {E : Point} {X Y Z : Type}
    [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    [AddCommGroup Z] [Module E.R Z]
    (f : X →ₗ[E.R] Y) (g : Y →ₗ[E.R] Z)
    (hy : E.Stone Y) (hz : E.Stone Z)
    (size : E.length X + E.length Z = E.length Y)
    (fin : E.length Y ≠ ⊤)
    (exact : g.ker ≤ f.range) : Function.Surjective g := by
  have k : E.length g.ker ≤ E.length X :=
    (E.length_mono exact).trans (le_add_self.trans_eq
      (by rw [add_comm]; exact E.length_range_add_length_ker f))
  apply LinearMap.range_eq_top.mp
  rw [← size, ENNReal.add_ne_top] at fin
  apply hz.eq_of_length_le (hy.linear_range g)
    (ne_top_of_le_ne_top fin.2 (E.length_submodule_le g.range)) le_top
  rw [E.length_top]
  apply (ENNReal.add_le_add_iff_left fin.1).mp
  rw [size, ← E.length_range_add_length_ker g, add_comm]
  exact add_le_add_left k _

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [Division] [TorsionData]
variable {b : Box E R Γ} {S : Slot E R Γ} {C : I → Γ}

def ink (b : Box E R Γ) (i : I) (j : Bool) : R := (b.mark i).eval 2 (col j)

variable {M : (I → Γ) → Submodule E.R R} {i : I} {x y z : R}
variable {A B : I → Γ}

namespace Supports
variable (s : b.Supports M)
include s

theorem ink_inj (e : b.ink i false * x = b.ink i false * y)
    (e' : b.ink i true * x = b.ink i true * y) : x = y := by
  obtain ⟨_,_,p⟩ := s.pair i
  obtain ⟨u,v,h,-⟩ := p false
  unfold Box.ink at *
  linear_combination u * e + v * e' - (x-y) * h

theorem lift [IsOrderedAddMonoid Γ] (meet : ∀ P Q, M (P ⊓ Q) = M P ⊓ M Q)
    (e : B = A + b.cost i 2)
    (hx : x ∈ M B) (hy : y ∈ M B) (m : b.ink i true * x = b.ink i false * y) :
    ∃ z ∈ M A, b.ink i false * z = x ∧ b.ink i true * z = y := by
  obtain ⟨r,h,p⟩ := s.pair i
  have both (j) : ∃ z ∈ M (A + r j), b.ink i false * z = x ∧ b.ink i true * z = y := by
    obtain ⟨u,v,hf,g⟩ := p j
    have hh := (M _).add_mem (g _ _ hx).1 (g _ _ hy).2
    rw [e,add_sub_cancel_right] at hh
    refine ⟨_,hh,?_,?_⟩
    · unfold Box.ink at *
      linear_combination x * hf - v * m
    · unfold Box.ink at *
      linear_combination y * hf + u * m
  obtain ⟨z,hz,f,g⟩ := both false
  obtain ⟨z',hz',f',g'⟩ := both true
  have zz := s.ink_inj (f.trans f'.symm) (g.trans g'.symm)
  subst z'
  refine ⟨z,?_,f,g⟩
  rw [← add_zero A, ← h, add_inf,meet]
  exact ⟨hz,hz'⟩

variable [TorsionLaws]

theorem ink_mem (e : B = A + b.cost i 2) (hx : x ∈ M A) (j) :
    b.ink i j * x ∈ M B := by
  have q := s.unary i _ _ (col_mem j) _ _ hx
  push_cast at q
  subst B
  exact q

private def wire (h : b.Valid) (e : B = A + b.cost i 2) (j : Bool) :
    M A →ₗ[E.R] M B where
  toFun x := ⟨_, s.ink_mem e x.property j⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' r x := by
    let f : R →+ R := ⟨⟨(b.ink i j * ·),mul_zero _⟩,mul_add _⟩
    exact Subtype.ext (Point.Equivar.map_smul (f := f) (h.equiv i _ _ (col_mem j)) r x)

theorem fill [IsOrderedAddMonoid Γ] (h : b.Valid) (meet : ∀ P Q, M (P ⊓ Q) = M P ⊓ M Q)
    (e : B = A + b.cost i 2) (e' : C = B + b.cost i 2)
    (size : E.length (M A) + E.length (M C) = E.length (M B) + E.length (M B))
    (fin : E.length (M B) ≠ ⊤) (hz : z ∈ M C) :
    ∃ x ∈ M B, ∃ y ∈ M B, b.ink i false * y - b.ink i true * x = z := by
  let f := (s.wire h e false).prod (s.wire h e true)
  let g := (s.wire h e' false).comp (LinearMap.snd E.R (M B) (M B)) -
    (s.wire h e' true).comp (LinearMap.fst E.R (M B) (M B))
  have k : g.ker ≤ f.range := by
    rintro ⟨x,y⟩ hx
    have m : b.ink i false * y - b.ink i true * x = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    obtain ⟨a,ha,ax,ay⟩ := s.lift meet e x.property y.property (sub_eq_zero.mp m).symm
    exact ⟨⟨a,ha⟩,Prod.ext (Subtype.ext ax) (Subtype.ext ay)⟩
  have st := fun A => h.stone.submodule (s.compact A)
  obtain ⟨⟨x,y⟩,p⟩ := final_epi f g ((st _).prod (st _)) (st _)
    (size.trans E.length_prod.symm)
    ((E.length_prod (X := M B) (Y := M B)).trans_ne (ENNReal.add_ne_top.mpr ⟨fin,fin⟩)) k ⟨z,hz⟩
  exact ⟨_,x.property,_,y.property, congrArg Subtype.val p⟩

end Supports

namespace Track

variable (t : b.Track S) (h : b.Valid)
include t h

theorem meet (P Q) : S.Z (P ⊓ Q) = S.Z P ⊓ S.Z Q := by
  rw [t.pull (inf_le_left (a := P) (b := Q)), h.meet]
  apply le_antisymm
  · rw [← h.meet, ← t.pull inf_le_left]
    exact le_inf (t.mono inf_le_left) (t.mono inf_le_right)
  · exact le_inf (inf_le_inf (t.le _) (t.le _)) inf_le_left

omit h in
private theorem affine
    (e : B = A + b.cost i 2) (e' : C = B + b.cost i 2)
    (ha : b.Wide S A) (hb : b.Wide S B) (hc : b.Wide S C) :
    b.volume A + b.volume C = b.volume B + b.volume B ∧
    b.slotVolume S A + b.slotVolume S C = b.slotVolume S B + b.slotVolume S B := by
  rw [vol_wide (t.wider ha), vol_wide (t.wider hb), vol_wide (t.wider hc),e',e]
  fin_cases i <;>
    simp [x,y,z,cost,slotVolume,fee] <;>
    constructor <;> ring

variable [IsOrderedAddMonoid Γ]

theorem slot_inj (e : B = A + b.cost i 2) (z : R)
    (hx : b.ink i false * z ∈ S.Z B)
    (hy : b.ink i true * z ∈ S.Z B) : z ∈ S.Z A := by
  have s := t.supports h
  obtain ⟨w,hw,x,y⟩ := s.lift (t.meet h) e hx hy (mul_left_comm ..)
  rwa [← s.ink_inj x y]

variable [TorsionLaws]
variable (e : B = A + b.cost i 2) (e' : C = B + b.cost i 2)
variable (ha : b.Wide S A) (hb : b.Wide S B) (hc : b.Wide S C)
include e e' ha hb hc

private theorem fill_z (hz : z ∈ S.Z C) :
    ∃ x ∈ S.Z B, ∃ y ∈ S.Z B, b.ink i false * y - b.ink i true * x = z := by
  apply (t.supports h).fill h (t.meet h) e e' _ (h.z_finite t _) hz
  obtain ⟨v,w⟩ := t.affine e e' ha hb hc
  rcases t with rfl | s
  · rfl
  · apply ((h.z_length s ha).add (h.z_length s hc)).eq
    rw [sub_add_sub_comm,v,w, ← sub_add_sub_comm]
    exact (h.z_length s hb).add (h.z_length s hb)

theorem fill (hz : z ∈ b.W C) :
    ∃ x ∈ b.W B, ∃ y ∈ b.W B, b.ink i false * y - b.ink i true * x = z := by
  apply h.supports.fill h h.meet e e' _ (h.w_length B).finite hz
  apply ((h.w_length A).add (h.w_length C)).eq
  rw [(t.affine e e' ha hb hc).1]
  exact (h.w_length B).add (h.w_length B)

theorem slot_lift (hx : x ∈ b.W B) (hy : y ∈ b.W B)
    (m : b.ink i false * y - b.ink i true * x ∈ S.Z C) :
    ∃ z ∈ b.W A, x - b.ink i false * z ∈ S.Z B ∧ y - b.ink i true * z ∈ S.Z B := by
  obtain ⟨p,hp,q,hq,k⟩ := t.fill_z h e e' ha hb hc m
  obtain ⟨z,hz,x',y'⟩ := h.supports.lift h.meet e
    ((b.W B).sub_mem hx (t.le _ hp)) ((b.W B).sub_mem hy (t.le _ hq))
    (by linear_combination k)
  exact ⟨z,hz,by rwa [x',sub_sub_cancel],by rwa [y',sub_sub_cancel]⟩

end Track

end OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
