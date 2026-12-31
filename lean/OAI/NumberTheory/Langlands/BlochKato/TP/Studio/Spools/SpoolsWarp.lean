module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Puissance

/-!
# The coefficient warp

From a coefficient functor take digit towers. Slot flatness for regular
slots even with infinite denominator set; it suffices to check regularity
modulo p.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools

open Function DC Tower

variable {R D : Type} [Ring R] [PartialOrder D] (S : Spools R D) {p : ℕ}

structure Rail (p : ℕ) where
  M : ℕ → Coef
  down : ∀ {m n}, m ≤ n → (M n →+ M m)
  down_self : ∀ n, down (le_refl n) = AddMonoidHom.id _
  down_down : ∀ {l m n} (h : l ≤ m) (k : m ≤ n), (down h).comp (down k) = down (h.trans k)
  epi : ∀ {m n} (h : m ≤ n), Surjective (down h)
  u : ∀ n, M n →+ M (n+1)
  inj : ∀ n, Injective (u n)
  exact : ∀ n, Exact (u n) (down (Nat.succ_pos n))
  u_down : ∀ n, (u n).comp (down (Nat.le_succ n)) = p • AddMonoidHom.id _

variable (r : Rail p)

@[instance_reducible]
def byRail : Warp R D where
  F n := S.F (r.M n)
  down h := S.map (r.down h)
  goes h := S.goes (r.down h)
  down_self n x := by rw [r.down_self, map_id]; rfl
  down_down h k x := by rw [← r.down_down h k, map_comp]; rfl

section
variable {S}

lemma Vertical.flat (v : S.Vertical) : (S.byRail r).Flat p := by
  intro d
  have h (n) := v.w_ses d (r.u n) (r.down (Nat.succ_pos n)) (r.inj n) (r.exact n) (r.epi _)
  refine ⟨⟨⟨fun n => (S.wmap (r.u n) d).f, fun n => (h n).inj, fun n => (h n).2, ?_⟩⟩,
    fun {_ _} h => (v.w_ses d).surjective _ (r.epi h)⟩
  intro n x
  change ((S.wmap _ d).comp (S.wmap (r.down _) d)).f x = _
  rw [← wmap_comp, r.u_down, wmap_nsmul, wmap_id]
  rfl

variable [AddCommGroup D] [IsOrderedAddMonoid D] {K : Set D}

lemma Vertical.slot_flat (v : S.Vertical) (hr : (S.F (r.M 1)).Reg K) (d) :
    ((S.byRail r).slot K d).Flat p := by
  have h (n) := v.slot_ses (r.u n) (r.down (Nat.succ_pos n))
    (r.inj n) (r.exact n) (r.epi _) hr d
  refine ⟨⟨⟨fun n => (S.slot (r.u n) K d).f, fun n => (h n).inj, fun n => (h n).2, ?_⟩⟩,
    fun {_ _} h => (S.goes (r.down h)).map_surj K ((v.w_ses d).surjective _ (r.epi h))⟩
  intro n x
  change ((S.slot _ K d).comp (S.slot (r.down _) K d)).f x = _
  rw [← slot_comp, r.u_down, slot_nsmul, slot_id]
  rfl

lemma Vertical.reg (v : S.Vertical) (hr : (S.F (r.M 1)).Reg K) (n : ℕ) :
    (S.F (r.M n)).Reg K := by
  have h (n) := (v (r.u n) (r.down (Nat.succ_pos n)) (r.inj n) (r.exact n) (r.epi _)).reg_iff hr
  induction n with
  | zero => exact (h 0).mpr hr
  | succ n ih => exact (h n).mp ih

end

variable (p) [Fact p.Prime] (ι : Type) [Finite ι]

@[instance_reducible]
def singleRail : Rail p where
  M := digit p
  down := digit.down p
  down_self _ := AddMonoidHom.ext (digit.down_self p)
  down_down h k := AddMonoidHom.ext (digit.down_down p h k)
  epi := digit.down_surjective p
  u n := digit.up p n 1
  inj n := digit.up_injective p n 1
  exact n := digit.exact p n 1
  u_down n := AddMonoidHom.ext fun x => (digit.up_down p n 1 x).trans (by rw [pow_one]; rfl)

@[instance_reducible]
def multiRail : Rail p where
  M n := digits p n ι
  down := digits.down p ι
  down_self _ := AddMonoidHom.ext (digits.down_self p ι)
  down_down h k := AddMonoidHom.ext (digits.down_down p ι h k)
  epi := digits.down_surjective p ι
  u n := digits.up p ι n 1
  inj n := digits.up_injective p ι n 1
  exact n := digits.exact p ι n 1
  u_down n := AddMonoidHom.ext fun x => (digits.up_down p ι n 1 x).trans (by rw [pow_one]; rfl)

abbrev warp := S.byRail (singleRail p)
abbrev warps := S.byRail (multiRail p ι)

lemma Vertical.warp_flat {S : Spools R D} (v : S.Vertical) : (S.warp p).Flat p :=
  v.flat _

lemma Vertical.warps_flat {S : Spools R D} (v : S.Vertical) : (S.warps p ι).Flat p :=
  v.flat _

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools
