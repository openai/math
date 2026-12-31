module

public import OAI.Geometry.Langlands.EF.Assembly.Outer.Link
import OAI.Geometry.Langlands.EF.BatchVolume

/-!
# Volume in one router bin
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Outer

def calls (s : Scale) := s.H * (Nat.card s.Core * slots s)
def rows (s : Scale) := 2 * src s + calls s
def cheapCost (s : Scale) :=
  (calls s * (12 * s.n^12) + 126 * rows s * (s.Q + Nat.clog 2 (rows s) + 1) *
    (Nat.clog 2 (rows s) + 1)^2) + calls s * s.Q

end OAI.Geometry.Langlands.EF.Assembly.Outer
end
end

noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly.Outer
variable (s : Scale)

private abbrev Key := Bool × BitVec (s.n^10 * 10)

private theorem span_eq : 2 ^ (s.n^10 * 10) = src s := by rw [pow_mul, src, s.T_eq]

private def key (w : BitVec (s.n^12)) : Key s :=
  let a := w.setWidth (s.n^10 * 10)
  (w.ule (a.setWidth _), a)

private theorem key_cost : TC (12 * s.n^12) (key s) := by
  unfold key; tvolume; simp

private def bank (x : Fin (src s) → Chunk s) (k : Key s) :=
  if k.1 then x ⟨k.2.toNat, (span_eq s) ▸ k.2.isLt⟩ else fun _ => false

private theorem bank_wire : Rewire (bank s) := by
  refine Rewire.pi fun k => ?_
  unfold bank; split
  · exact .eval _
  · exact .const _

private theorem bank_key (x w) : bank s x (key s w) = gather x w := by
  unfold bank key gather
  simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_setWidth, span_eq]
  by_cases h : w.toNat < src s
  · simp only [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt w.isLt, ite_eq_left (le_refl _), dite_eq_left h]
  · have a := Nat.mod_lt w.toNat (show 0 < src s by rw [← span_eq]; exact Nat.two_pow_pos _)
    rw [ite_eq_right, dite_eq_right h]
    exact not_le.mpr ((Nat.mod_le ..).trans_lt (a.trans_le (not_lt.mp h)))

private abbrev Posn := s.Lane × s.Core × Fin (slots s)

private theorem cheap_tv : TV (cheapCost s) (fun x :
    ((Fin (src s) → Chunk s) × (Posn s → BitVec (s.n^12))) × (Posn s → Chunk s) =>
      iv ((fun p => gather x.1.1 (x.1.2 p)) = x.2)) := by
  simp_rw [← bank_key s]
  change TV _ (fun x : ((Fin (src s) → Chunk s) × (Posn s → BitVec (s.n^12))) ×
    (Posn s → Chunk s) => iv (batch (bank s x.1.1) (fun p => key s (x.1.2 p)) = x.2))
  tvolume [key_cost s, TC.rewire (bank_wire s)]
  have kc : Nat.card (Key s) = 2 * src s := by
    rw [Bits.card]
    simp [Key, pow_add, span_eq]
  simp [Chunk, kc, cheapCost, rows, calls, s.H_eq, finsum_eq_sum_of_fintype]
  omega

public theorem cheap {d : Shape} {α : Type} [Bits α]
    {p : Page.Layout d.s (d.Port α)} {e : Flatten d.s}
    (h : cheapCost d.s ≤ d.raw * d.s.H) (F : Fabric d p e) :
    F.Cheap := by
  let r (x : d.s.Lane → d.Box) :=
    ((F.unpack (fun l => (x l).1),
      fun i : Posn d.s => (x i.1).2.1 i.2.1 i.2.2),
      fun i : Posn d.s => (x i.1).2.2 i.2.1 i.2.2)
  have hr : Rewire r :=
    .pair (.pair (F.unpack_wire.comp (.pi fun l => .comp .fst (.eval l)))
      (fun ⟨i,k⟩ => Or.inl ⟨⟨i.1, .inr (.inl ⟨i.2.1,i.2.2,k⟩)⟩, rfl⟩))
      (fun ⟨i,k⟩ => Or.inl ⟨⟨i.1, .inr (.inr ⟨i.2.1,i.2.2,k⟩)⟩, rfl⟩)
  refine (((cheap_tv d.s).rewire hr).mono h).congr fun x => ?_
  refine congrArg iv (propext ?_)
  exact ⟨fun h l j => funext fun i => (congrFun h (l,j,i)).symm,
    fun h => funext fun i => (congrFun (h i.1 i.2.1) i.2.2).symm⟩

end OAI.Geometry.Langlands.EF.Assembly.Outer
