module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Thin
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Sheet
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Overlap
open Sheet Table Arr Coh

@[expose] public section

structure Scene (W : Coh) [W.Here] where
  complete : W.TorComplete
  F : W.C.RF
  P : GoodSet
  ok : F.PeriodRF P
  p : Nat.Primes
  good : p ∈ P
  lower : F.LowerDepth p
  slope (B : Box) (u v : ℝ) : u ≤ v →
    W.d (F.S B v) - W.d (F.S B u) ≤ F.ρ * B.vol * (v-u)
  M : Box
  D : ℝ
  nn : 0 ≤ D

namespace Scene
variable {W : Coh} [W.Here] (s : Scene W)

abbrev lip := logPrime s.p
abbrev pl := W.place s.p
abbrev room (w) := s.pl.red s.D (s.F.S s.M w)

theorem pos : 0 < s.lip := logPrime_pos _

theorem tor (w) : W.Tor (s.room w) := s.pl.tor_red s.nn _

def L (w) := OrderDual (Set.Iic (s.room w).full)

instance (w) : Lattice (s.L w) := fast_instance% inferInstanceAs (Lattice (OrderDual _))

instance (w) : BoundedOrder (s.L w) := fast_instance% inferInstanceAs (BoundedOrder (OrderDual _))

instance (w) : IsModularLattice (s.L w) :=
  inferInstanceAs (IsModularLattice (OrderDual (Set.Iic (s.room w).full)))

variable {s} {w : ℝ}

def L.of (U) (le : U ≤ (s.room w).full) : s.L w := OrderDual.toDual ⟨U,le⟩

def L.cut (x : s.L w) : W.C.Cut := (OrderDual.ofDual x).val

@[wt] theorem L.le (x : s.L w) : x.cut ≤ (s.room w).full :=
  (OrderDual.ofDual x).property

theorem exists_glb (S : Set (s.L w)) : ∃ x, IsGLB S x := by
  let := s.complete
  let U := L.cut '' S
  have b : ∀ x ∈ U, x ≤ (s.room w).full := by rintro _ ⟨x,_,rfl⟩; exact x.le
  have h := (TorComplete.completeOn (s.tor w)).loc.isLUB_sSup
    (s := U) (fun x ↦ b x)
  refine ⟨L.of _ (h.2 (fun x ↦ b x)), (fun x hx ↦ h.1 ⟨x,hx,rfl⟩), ?_⟩
  intro y hy
  change sSup U ≤ y.cut
  exact h.2 (by rintro _ ⟨x,hx,rfl⟩; exact hy hx)

theorem exists_lub (S : Set (s.L w)) : ∃ x, IsLUB S x :=
  let ⟨x,h⟩ := exists_glb (upperBounds S)
  ⟨x,isGLB_upperBounds.mp h⟩

instance : CompleteLattice (s.L w) where
  sSup S := (exists_lub S).choose
  sInf S := (exists_glb S).choose
  isLUB_sSup S := (exists_lub S).choose_spec
  isGLB_sInf S := (exists_glb S).choose_spec

theorem L.ext {x y : s.L w} (eq : x.cut = y.cut) : x = y := Subtype.ext eq

theorem L.le_iff {x y : s.L w} : x ≤ y ↔ y.cut ≤ x.cut := .rfl

theorem L.cut_inf (x y : s.L w) : (x ⊓ y).cut = x.cut ⊔ y.cut := rfl
theorem L.cut_sup (x y : s.L w) : (x ⊔ y).cut = x.cut ⊓ y.cut := rfl
theorem L.cut_bot : (⊥ : s.L w).cut = (s.room w).full := rfl

variable (s)

/-- Dual length. -/
def wtL (x : s.L w) : ℝ := W.d (s.room w) - W.charge x.cut

theorem strict : StrictMono (s.wtL (w := w)) :=
  fun x _ h ↦ sub_lt_sub_left ((s.tor w).strict.mono_lt x.le h) _

@[simp] theorem wtL_bot : s.wtL (⊥ : s.L w) = 0 := sub_self _

theorem wtL_val (x y : s.L w) :
    s.wtL (x ⊔ y) + s.wtL (x ⊓ y) = s.wtL x + s.wtL y := by
  unfold wtL
  rw [L.cut_sup, L.cut_inf]
  linarith only [W.charge.val x.cut y.cut]

theorem wtL_of_ker {f : W.C.Arr} (t : f.src = s.room w)
    {x : s.L w} (eq : x.cut = f.ker) :
    s.wtL x = W.charge f.im := by
  rw [wtL, eq, ← t, ← W.charge_obj, ← W.charge.arr_add_ker, add_sub_cancel_right]
  rfl

/-! ## Moving by the radix -/

@[wt] theorem valid : s.F.Valid := s.ok.valid
@[wt] theorem bundle (i) : W.Bundle (s.F.obj i) := s.ok.bundle i

abbrev slopeArr (u v) := s.pl.redArr s.D ((s.F.slot s.M).rad s.p u v)

theorem slopeArr_on (u v) :
    s.slopeArr u v :ₒ s.room u ⟶ s.room v :=
  s.pl.redArr_on _ ((s.ok.valid.slot _).rad ..)

def move (u : ℝ) (x : s.L w) : s.L u :=
  L.of ((s.slopeArr u w).comap x.cut) (by wt)

theorem cut_move (u) (x : s.L w) :
    (s.move u x).cut = (s.slopeArr u w).comap x.cut := rfl

theorem gc (u w) :
    GaloisConnection (s.move u (w := w))
      (fun y ↦ L.of ((s.slopeArr u w).map y.cut) (by wt)) :=
  by
    intro x y
    change y.cut ≤ (s.slopeArr u w).comap x.cut ↔ (s.slopeArr u w).map y.cut ≤ x.cut
    rwₒ [Arr.map_le_iff_le_comap]

@[gcongr]
theorem move_mono (u) {x y : s.L w} (le : x ≤ y) : s.move u x ≤ s.move u y :=
  (s.gc u w).monotone_l le

theorem move_sup (u) (x y : s.L w) :
    s.move u (x ⊔ y) = s.move u x ⊔ s.move u y :=
  (s.gc u w).l_sup

theorem move_bot (u) : s.move u (⊥ : s.L w) = ⊥ :=
  (s.gc u w).l_bot

theorem move_self (x : s.L w) : s.move w x = x := by
  apply L.ext
  rw [cut_move, slopeArr, (s.ok.slot_laws _).rad_self s.good, s.pl.redArr_id,
    Ob.comap_id]
  exact inf_of_le_left x.le

theorem move_move {u v} (uv : u ≤ v) (vw : v ≤ w) (x : s.L w) :
    s.move u (s.move v x) = s.move u x := by
  apply L.ext
  simp only [cut_move, slopeArr]
  rwₒ [← comap_comp, ← s.pl.redArr_comp, (s.ok.slot_laws _).rad_comp _ uv vw]

/-- Monotonicity of the loss of length under a radix. -/
theorem drop_mono {x y : s.L w} (h : x ≤ y) (u : ℝ) :
    s.wtL x - s.wtL (s.move u x) ≤ s.wtL y - s.wtL (s.move u y) := by
  simp only [wtL, cut_move, W.charge.comap]
  have le : (s.slopeArr u w).im ⊔ y.cut ≤ (s.slopeArr u w).im ⊔ x.cut :=
    sup_le_sup le_rfl h
  linarith only [(s.tor w).strict.mono_le (by wt) le,
    W.charge.val (s.slopeArr u w).im y.cut, W.charge.val (s.slopeArr u w).im x.cut]

end Scene
end
end OAI.NumberTheory.BSD.RADCOM.C04.Overlap
