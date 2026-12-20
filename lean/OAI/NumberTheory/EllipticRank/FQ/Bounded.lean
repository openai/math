module
public import OAI.NumberTheory.EllipticRank.FQ.Good
public import OAI.NumberTheory.EllipticRank.FQ.Voice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096

open Flow

def Capped (f : Oracle.Reader) := ∃ b, ∀ w, |f w| ≤ b

theorem Capped.zero : Capped fun _ => 0 := ⟨0, by simp⟩

theorem Capped.const_mul {f} (h : Capped f) (a : ℝ) : Capped fun w => a * f w :=
  let ⟨_,h⟩ := h
  ⟨_, fun w => (abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (h w) (abs_nonneg a))⟩

theorem Capped.sum {ι : Type*} {f : ι → Oracle.Reader} (h : ∀ i, Capped (f i))
    (s : Finset ι) : Capped fun w => ∑ i ∈ s, f i w := by
  choose b h using h
  exact ⟨_, fun w => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i w)⟩

namespace Reader

variable {P : Inv.Palette} {E : P.Extra} {b : Book P.K} (r : Reader P E b)

private theorem clamp_bound {ports : Ports}
    (B : Block P.C.tokens.Sym ports) : ∃ d, 0 ≤ d ∧ B.Clamp d := by
  classical
  obtain ⟨s,u⟩ := (Set.finite_range (fun i => |B.s i|)).bddAbove
  obtain ⟨t,v⟩ := ((Finset.finite_toSet B.t.reads.toFinset).image Read.depth).bddAbove
  exact ⟨max (max s t) 0, le_max_right _ _,
    fun i => (u ⟨i,rfl⟩).trans (le_max_of_le_left (le_max_left _ _)),
    fun x h => (v ⟨x,Multiset.mem_toFinset.mpr h,rfl⟩).trans (by simp)⟩

theorem quote_capped (q) : Capped (r.quote q) := by
  let B := Block.mk q.c q.s q.t
  obtain ⟨d,hd,c⟩ := clamp_bound (P := P) B
  exact ⟨_,fun w => (r.blanket w).bound q.v B hd c⟩

theorem fresh_capped (q) : Capped (r.fresh q) := r.quote_capped _

theorem spend_capped (t) : Capped (r.spend t) :=
  ⟨_,fun w => by rw [spend,abs_of_nonneg ((r.cap w).nn t)]; exact (r.cap w).le t⟩

end Reader

namespace Frame
variable (F : Frame) {a b : Shape F.g}

theorem feeMap_capped (x) (f : a.Hom b) : Capped (F.feeMap x f) :=
  F.reader.fresh_capped _

theorem meter_capped (p x) {r : Voice a} (t : F.Cmd r) : Capped (F.meter p x t) :=
  Capped.sum (fun _ => (F.reader.fresh_capped _).const_mul _) _

theorem joint_capped (x) (r : Voice a) : Capped (F.joint x r) :=
  F.reader.fresh_capped _

end Frame

namespace Input

variable (z : Input) {a b : z.Reg}

theorem feeMap_bounded (x : z.Ore a) (f : z.Map a b) : Oracle.Bounded (z.feeMap x f) := by
  fqstd; exact F.feeMap_capped x f

theorem meter_bounded (p : z.P) (x : z.Ore a) {r} (t : z.Cmd r) :
    Oracle.Bounded (z.meter p x t) := by
  fqstd; exact F.meter_capped p x t

theorem joint_bounded (x : z.Ore a) (r : z.Voices a) :
    Oracle.Bounded (z.joint x r) := by fqstd; exact F.joint_capped x r

theorem clear_of {x : z.Ore a} (hx : z.Fine x) {r}
    (h : ∀ w, z.Good w → z.joint x r w ≤ₐ[z.G.v] z.normOre x) :
    z.Clear x r :=
  ⟨hx,fun ω => z.eval_le ω (z.joint_bounded x r) h⟩
