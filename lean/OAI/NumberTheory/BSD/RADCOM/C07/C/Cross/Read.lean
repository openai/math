module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Wire
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Select
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Arrows
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

/-!
# Reading one packet

Rank rule for a single shuttle or rail tested at one site, tensored
with an arbitrary spectator arrow into a flat target.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory Filter

section
variable [EvalTheory] {W : Coh} [W.Strict] {v : W.Place}
    {d : ℝ} {ω : v.Ev}

/-- Swap factors in rank; a local target on either side suffices. -/
theorem rank_swap (ω : v.Ev) (f g : W.C.Arr) (h : v.Local f.tgt) :
    ω.len.arr (f * g) = ω.len.arr (g * f) := by
  have loc : ω.len.Local (f*g).im :=
    .of_tgt (by rw [Arr.tgt_mul]; exact ω.local_full (h.mul_right _))
  rw [← ω.len.arr_mono_comp _ (Ob.mono_swap f.tgt g.tgt) loc,
    Ob.swap_nat, ω.len.arr_comp_epi _ (Ob.epi_swap ..)] <;> simp

variable [EvalFlatTheory]

private theorem tensor_epi_left {f g : W.C.Arr} (epi : f.Epi)
    (hf : v.Flat d f.tgt) (hg : v.Flat d g.tgt) :
    ω.len.arr (f * g) = ω.len.obj f.tgt * ω.len.arr g / d := by
  unfold LocLen.arr
  rw [Arr.im_mul, epi.im]
  exact hf.len_full_mul hg.killed g.im_le_full _

private theorem tensor_sector {a f g : W.C.Arr} {X : W.C.Ob}
    (ha : a :ₒ X ⟶ X) (hx : v.Flat d X)
    (full : ω.len.arr a = ω.len.obj X)
    (hf : f.tgt = X) (hg : v.Flat d g.tgt) :
    ω.len.arr ((a ⊚ f) * g) = ω.len.arr (f * g) := by
  rw [← rank_swap ω g _ hg.killed.isLocal, ← rank_swap ω g f hg.killed.isLocal]
  have e : g * (a ⊚ f) = g.tgt.id * a ⊚ g * f := by
    rw [← Arr.comp_mul_comp (by simp) (hf.trans ha.src.symm), Arr.id_comp rfl]
  rw [e]
  apply ω.len.arr_comp_eq_right
  · simp [hf, ha.src]
  · simpa [ha.src] using (hg.mul hx).killed.isLocal
  · rw [tensor_epi_left (by simp) (by simpa) (by rwa [ha.tgt]), full]
    simp [ha.src, hg.len_mul hx.killed]

end

variable [EvalTheory] {T : Tower} {W : Coh} [W.Strict] [W.C.Linear KB] {J : Type}
    {v : W.Place} {ω : v.Ev} {d : ℝ} {Y : Tests T W.C} {c : Widths}

namespace Rail.Valid

variable {A : Rail T W.C J} {z : ℕ} (h : A.Valid d ω z)
    (hc : Above 1 c)
include h hc

theorem read_tgt (j) : v.Flat d (A.read j c).tgt :=
  (((h.read j).on hc).tgt).symm ▸ (h.pkt j).all hc

/-- Add a horizontal reading for free. -/
theorem rank [EvalFlatTheory] (hd : 0 < d) (j)
    {g : W.C.Arr} (hg : v.Flat d g.tgt) :
    ω.len.arr (g * A.read j c) = ω.len.arr g := by
  rw [rank_swap _ _ _ hg.killed.isLocal,
    tensor_epi_left ((h.read j).epi hc) (h.read_tgt hc j) hg,
    ((h.read j).on hc).tgt, h.size hc j]
  field_simp

end Rail.Valid

namespace Shuttle.Valid

variable {L : Shuttle T W.C J} {y} (h : L.Valid d ω y)
    (hc : Above 1 c) {m} (hm : Borel m)
include h hc hm

theorem signal_tgt (j) : v.Flat d (L.signal j m c).tgt :=
  (((h.signal j hm).on hc).tgt).symm ▸ (h.pkt j).all hc

theorem act_tgt : v.Flat d (L.act m c).tgt :=
  (((h.act hm).on (hc.mono zero_le_one)).tgt).symm ▸ h.out.all (hc.mono zero_le_one)

variable {n : ℕ} (hy : c y = n)
include hy

theorem selective (u : Fin n ↪ J) :
    Selective (L.src.obj c) (fun i => L.signal (u i) m c) := by
  rw [← ((h.act hm).on (hc.mono zero_le_one)).src]
  exact (h.packet hm hc hy u).selective.comp _

/-- Packet-contracted rank of the signal on one vertical shuttle,
with spectator. -/
theorem rank [EvalFlatTheory] [Infinite J] (j)
    {g : W.C.Arr} (hg : v.Flat d g.tgt) :
    ω.len.arr (L.signal j m c * g) = ω.len.arr (L.act m c * g) / n := by
  have hc' := hc.mono zero_le_one
  have hn : (0 : ℚ) < n := hy ▸ hc' y
  rw [Shuttle.signal,
    tensor_sector ((h.sector j).on hc) ((h.pkt j).all hc) (h.sector_rank hc j)
      (by rw [Arr.tgt_comp, ((h.read j).on hc).tgt]) hg]
  refine uniform_of_sum (by exact_mod_cast hn)
    (fun k => ω.len.arr ((L.read k c ⊚ L.act m c) * g)) ?_ j
  intro u
  refine (h.packet hm hc hy u).rank _ ?_
  rw [((h.act hm).on hc').src]
  exact ω.local_full ((h.src.all hc').killed.isLocal.mul_right _)

end Shuttle.Valid

omit [W.C.Linear KB] in
lemma flat_tgt_mul [EvalFlatTheory] {a b : W.C.Arr} (ha : v.Flat d a.tgt) (hb : v.Flat d b.tgt) :
    v.Flat d (a*b).tgt := by rw [Arr.tgt_mul]; exact ha.mul hb

end OAI.NumberTheory.BSD.RADCOM.Braid
