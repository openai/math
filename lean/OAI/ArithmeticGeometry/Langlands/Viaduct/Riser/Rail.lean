module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.RankHom
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Physical interval
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Riser

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {X Y : C}

structure GapCut (a b u : S.pred X) : Prop where
  sep : a ⊓ u = ⊥
  span : a ⊔ u = b

/-- Rail realizing the interval [a, b] on the wire Y by direct sum
b = a + u and sending u to Y. -/
structure Rail (a b : S.pred X) (Y : C) where
  u : S.pred X
  gap : GapCut a b u
  f : Mor X Y
  size : S.mass Y = rk u
  onto : S.map f u = ⊤

variable {a b u : S.pred X}

private theorem kernel (f : Mor X Y) (x : S.pred X) :
    rk x = rk (x ⊓ S.pre f ⊥) + rk (S.map f x) :=
  S.len.add ..

private theorem mono_kernel (f : Mor X Y) (ha : rk (S.map f a) = rk a) :
    a ⊓ S.pre f ⊥ = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [S.rk_bot]
  linarith [kernel f a]

namespace GapCut

/-- A projection attaining target rank on a (also its own rank) gives a complement. -/
theorem of_projection (f : Mor X Y) (hab : a ≤ b)
    (hy : S.mass Y = rk a) (ha : rk (S.map f a) = rk a) :
    GapCut a b (b ⊓ S.pre f ⊥) := by
  have sep : a ⊓ (b ⊓ S.pre f ⊥) = ⊥ := by
    rw [← inf_assoc, inf_eq_left.mpr hab, mono_kernel f ha]
  refine ⟨sep, eq_of_le_of_rk_ge (sup_le hab inf_le_left) ?_⟩
  have h := rk_sup_add_rk_inf a (b ⊓ S.pre f ⊥)
  rw [sep, S.rk_bot] at h
  linarith [kernel f b, S.rk_le_mass (S.map f b)]

variable (g : GapCut a b u)
include g

theorem lower : a ≤ b := g.span ▸ le_sup_left

theorem upper : u ≤ b := g.span ▸ le_sup_right

theorem rk : rk u = rk b - rk a := by
  have h := rk_sup_add_rk_inf a u
  rw [g.span, g.sep, S.rk_bot] at h
  linarith

theorem cyl (Y : C) : GapCut (S.ten.cyl Y a) (S.ten.cyl Y b) (S.ten.cyl Y u) := by
  constructor
  · rw [← S.ten.cyl_inf, g.sep, S.ten.cyl_bot]
  · rw [← S.ten.cyl_sup, g.span]

end GapCut

namespace Rail

variable (r : Rail a b Y)

def rebase (i : S.Emb T) : Rail (i a) (i b) Y where
  u := i r.u
  gap := ⟨by rw [← i.app_inf, r.gap.sep, i.app_bot], by rw [← i.app_sup, r.gap.span]⟩
  f := r.f
  size := by rw [← i.mass_eq, r.size, i.rk_app]
  onto := by rw [← i.app_map, r.onto, i.app_top]

include r in
theorem mass : S.mass Y = rk b - rk a := r.size.trans r.gap.rk

/-- Packing, used on [a, b]. -/
def pack (x : S.pred X) : S.pred Y := S.map r.f (x ⊓ r.u)

theorem pack_emb (i : S.Emb T) (x : S.pred X) : i (r.pack x) = (r.rebase i).pack (i x) := by
  simp [pack, rebase]

def unpack (y : S.pred Y) : S.pred X := r.u ⊓ S.pre r.f y ⊔ a

theorem unpack_lower (y) : a ≤ r.unpack y := le_sup_right

theorem unpack_upper (y) : r.unpack y ≤ b :=
  sup_le (inf_le_left.trans r.gap.upper) r.gap.lower

theorem ker : r.u ⊓ S.pre r.f ⊥ = ⊥ :=
  mono_kernel r.f (by rw [r.onto, S.rk_top, r.size])

theorem pack_unpack (y) : r.pack (r.unpack y) = y := by
  rw [pack, unpack, sup_inf_assoc_of_le _ inf_le_left, r.gap.sep, sup_bot_eq,
    S.map_inf_pre, r.onto, top_inf_eq]

theorem unpack_pack {x} (hx : a ≤ x) (hx' : x ≤ b) : r.unpack (r.pack x) = x := by
  rw [unpack, pack, S.pre_map, ← inf_sup_assoc_of_le _ inf_le_right, r.ker, bot_sup_eq,
    inf_sup_assoc_of_le _ hx, sup_comm, r.gap.span, inf_eq_left.mpr hx']

theorem pack_mono : Monotone r.pack :=
  fun _ _ h => S.map_mono _ (inf_le_inf h le_rfl)

theorem unpack_mono : Monotone r.unpack :=
  fun _ _ h => sup_le_sup (inf_le_inf le_rfl (S.pre_mono _ h)) le_rfl

theorem rk_pack {x} (hx : a ≤ x) (hx' : x ≤ b) :
    rk (r.pack x) = rk x - rk a := by
  have e : x ⊔ r.u = b :=
    le_antisymm (sup_le hx' r.gap.upper)
      (r.gap.span.ge.trans (sup_le_sup hx le_rfl))
  have h := rk_sup_add_rk_inf x r.u
  rw [e, r.gap.rk] at h
  have h' := kernel r.f (x ⊓ r.u)
  rw [inf_assoc, r.ker, inf_bot_eq, S.rk_bot] at h'
  unfold pack
  linarith

def orderIso : RankIcc r.gap.lower ≃o S.pred Y where
  toFun x := r.pack x.val
  invFun y := ⟨r.unpack y, r.unpack_lower _, r.unpack_upper _⟩
  left_inv x := RankIcc.val_injective (r.unpack_pack x.lower x.upper)
  right_inv := r.pack_unpack
  map_rel_iff' := by
    intro x y
    change _ ↔ x.val ≤ y.val
    refine ⟨fun h => ?_, fun h => r.pack_mono h⟩
    rw [← r.unpack_pack x.lower x.upper, ← r.unpack_pack y.lower y.upper]
    exact r.unpack_mono h

def rankHom : RankHom (RankIcc r.gap.lower) (S.pred Y) where
  toFun := r.orderIso
  map_bot' := map_bot _
  map_top' := map_top _
  map_inf' := map_inf _
  map_sup' := map_sup _
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by rw [one_mul]; exact r.rk_pack x.lower x.upper

end Rail
end OAI.ArithmeticGeometry.Langlands.Viaduct.Riser

