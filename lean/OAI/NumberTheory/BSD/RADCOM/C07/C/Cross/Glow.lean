module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Mesh
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Arrows
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

/-!
# Growth for the two vertical shuttles before reading any packets
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory Filter

variable {s : Fin 4 → ℍ} {r ε : ℝ} {k : ℕ}

private lemma mesh_sum (m : Mesh s r ε k) (j) (f : Mask → ℝ)
    (add : ∀ ⦃a b⦄, MeasurableSet a → MeasurableSet b → Disjoint a b →
      f (a ∪ b) ≤ f a + f b) :
    f (coarse s r j).1 ≤ ∑ l, f (m.piece j l).1 := by
  let g l := (m.piece j l).1
  have aux (t : Finset (Fin k)) (ht : t.Nonempty) :
      f (⋃ l ∈ t, g l) ≤ ∑ l ∈ t, f (g l) := by
    induction ht using Finset.Nonempty.cons_induction with
    | singleton => simp
    | cons i t hi ht ih =>
      rw [Finset.sum_cons, Finset.cons_eq_insert, Finset.set_biUnion_insert]
      refine (add (m.piece j i).2 (Finset.measurableSet_biUnion _ fun l _ => (m.piece j l).2) ?_).trans
        (add_le_add_right ih _)
      simpa using fun l (hl : l ∈ t) => m.apart j (show i ≠ l from ne_of_mem_of_not_mem hl hi |>.symm)
  rw [← m.union j]
  simpa [g] using aux Finset.univ ⟨⟨0,m.pos⟩,Finset.mem_univ _⟩

private lemma Splits.refine {M : Type*} [Add M] {f : Masks → M}
    (hf : Splits f) (ρ : M → ℝ)
    (sub : ∀ ⦃a b⦄, Borel a → Borel b → ρ (f a + f b) ≤ ρ (f a) + ρ (f b))
    (m : Mesh s r ε k) (i j) :
    ρ (f ((coarse s r i).1, (coarse s r j).1)) ≤
      ∑ p : Fin k × Fin k, ρ (f ((m.piece i p.1).1, (m.piece j p.2).1)) := by
  rw [Fintype.sum_prod_type]
  have hj := (coarse s r j).2
  refine (mesh_sum m i (fun a => ρ (f (a,(coarse s r j).1))) ?_).trans ?_
  · intro a b ha hb h
    rw [hf.left ha hb hj h]
    exact sub ⟨ha,hj⟩ ⟨hb,hj⟩
  · refine Finset.sum_le_sum fun l _ => mesh_sum m j (fun a => ρ (f ((m.piece i l).1,a))) ?_
    intro a b ha hb h
    have hi := (m.piece i l).2
    rw [hf.right hi ha hb h]
    exact sub ⟨hi,ha⟩ ⟨hi,hb⟩

variable [EvalTheory] {T : Tower} {W : Coh} [W.Strict] [W.C.Linear KB] {J : Type}
    {v : W.Place} {ω : v.Ev} {d : ℝ} {Y : Tests T W.C} {c : Widths}

def Bench.glow (F : Bench T W.C J) (ω : v.Ev) (m : Tile) (c : Widths) : ℝ :=
  ω.len.arr (F.L.act m.left c * F.R.act m.right c)

namespace Bench.Valid

variable {F : Bench T W.C J} (h : F.Valid d ω)
include h

lemma glow_local (hc : Above 0 c) {m n} (hm : Borel m) :
    ω.len.Local (F.L.act m c * F.R.act n c).im := by
  apply LocLen.Local.of_tgt
  rw [Arr.tgt_mul, ((h.left.act hm).on hc).tgt]
  exact ω.local_full ((h.left.out.all hc).killed.isLocal.mul_right _)

theorem glow_mesh (hc : Above 1 c) (m : Mesh s r ε k) :
    F.glow ω (coarse s r) c ≤ ∑ i, F.glow ω (m.fine i) c := by
  have hc' := hc.mono zero_le_one
  rw [Fintype.sum_prod_type]
  refine ((h.left.add hc).refine
    (fun a => ω.len.arr (a * F.R.act (coarse s r).right c)) ?_ m 0 1).trans ?_
  · intro a b ha hb
    rw [Arr.add_mul_arr (((h.left.act ha).on hc').par ((h.left.act hb).on hc'))]
    exact ω.len.arr_add_le (h.glow_local hc' ha) (h.glow_local hc' hb)
  · refine Finset.sum_le_sum ?_
    intro p _
    let l := ((m.piece 0 p.1).1, (m.piece 1 p.2).1)
    have hl : Borel l := ⟨(m.piece _ _).2, (m.piece _ _).2⟩
    refine (h.right.add hc).refine (fun a => ω.len.arr (F.L.act l c * a)) ?_ m 2 3
    intro a b ha hb
    rw [Arr.mul_add_arr _ (((h.right.act ha).on hc').par ((h.right.act hb).on hc'))]
    exact ω.len.arr_add_le (h.glow_local hc' hl) (h.glow_local hc' hl)

lemma yw : F.x.y ≠ F.x.w := by
  have hn := h.axes.nodup
  simp at hn
  exact hn.1.1

variable [EvalFlatTheory] [T.Laws] [Pen.Laws] [W.C.Compatible KB]
  (e : Engine d ω Y)
include e

theorem scales (m) :
    Scales F.x.y (F.glow ω m) ∧ Scales F.x.w (F.glow ω m) := by
  have hd : Disjoint ({F.x.y} : Finset ℕ) {F.x.w} := by simp [h.yw]
  have y : F.x.y ∉ ({F.x.w} : Finset ℕ) := by simp [h.yw]
  have w : F.x.w ∉ ({F.x.y} : Finset ℕ) := by simp [Ne.symm h.yw]
  have src := h.left.src.mul h.right.src e.pos.le hd
  have out := h.left.out.mul h.right.out e.pos.le hd
  have hom := (h.left.act m.bleft).mul (h.right.act m.bright)
  have loc : ∀ ⦃A⦄, v.Flat d A → ω.len.Local A.full := fun _ h => ω.local_full h.killed.isLocal
  exact ⟨hom.scales e.closed loc src out (by simp)
    (h.left.src_grows.mul_right h.left.src h.right.src y)
    (h.left.out_grows.mul_right h.left.out h.right.out y),
    hom.scales e.closed loc src out (by simp)
    (h.right.src_grows.mul_left h.left.src h.right.src w)
    (h.right.out_grows.mul_left h.left.out h.right.out w)⟩

theorem glow_pos
    (left : F.L.Visible ω F.x.y (s 0) (s 1))
    (right : F.R.Visible ω F.x.w (s 2) (s 3))
    (hr : 0 < r) (hc : Above 0 c) :
    0 < F.glow ω (coarse s r) c := by
  let m := coarse s r
  obtain ⟨sy,sw⟩ := h.scales e m
  obtain ⟨a,ha,left⟩ := left
  obtain ⟨b,hb,right⟩ := right
  refine Scales.positive h.yw sy sw ha hb ?_ hc
  intro c hc hy hw
  have op (j) : IsOpen (m j).1 := Metric.isOpen_ball
  have mem (j) : s j ∈ (m j).1 := Metric.mem_ball_self (half_pos hr)
  obtain ⟨f,ft,fe,fl,fp⟩ := left hc hy (op _) (op _) (mem 0) (mem 1)
  obtain ⟨g,gt,ge,gl,gp⟩ := right hc hw (op _) (op _) (mem 2) (mem 3)
  change 0 < ω.len.arr (F.L.act m.left c * F.R.act m.right c)
  refine lt_of_lt_of_le ?_ (ω.len.arr_comp_le_right (f*g) (h.glow_local hc m.bleft))
  unfold Tile.left Tile.right
  rw [← Arr.comp_mul_comp ft.symm gt.symm, ω.len.arr_of_epi (fe.mul ge),
    Arr.tgt_mul, Arr.tgt_comp, Arr.tgt_comp]
  exact ω.len_mul_pos fl gl fp gp

end Bench.Valid
end OAI.NumberTheory.BSD.RADCOM.Braid
