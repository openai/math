module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Outer
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Extend
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Ultra
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.CellProof
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.AverageMark
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.WindowProof
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.ScaleBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedMap
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Complete

/-!
# Completing the collapse in the averaging limit

Provides `PairCollapse`.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Filter Topology

variable [UPTheory]

namespace PairData

variable {C : Sheet} [C.Length]

private theorem eq_up {U : Ultrafilter ℕ} {f g : ℕ → C.Arr}
    (hf : UP.FitsArr U f) (hg : UP.FitsArr U g)
    (p : ∀ n, (f n).Par (g n))
    (h : Tendsto (fun n => OAI.NumberTheory.HeckeWeil.AR.len (f n - g n)) U (𝓝 0)) :
    UP.arr U f = UP.arr U g := by
  have z := Arr.len_eq_zero.mp (tendsto_nhds_unique (UP.arr_len hf.sub) h)
  rw [UP.arr_sub hf hg] at z

  have q := UP.arr_par (U := U) (.of_forall p)
  apply Arr.ext q.1 q.2
  intro x
  rw [← sub_eq_zero, ← Arr.sub_apply q, z]
  rfl

variable [C.Tensor] [C.Linear KB]
variable {a : PairData} {T : Tower} [T.Laws] {Y : TensorWalls C}
variable (U : Ultrafilter ℕ) (B : ℕ → a.Packet T Y)

private noncomputable abbrev seq := fun i => (B i).avg

omit [UPTheory] [T.Laws] in
private theorem rk {s A} (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) :
    Tendsto (fun i => ((seq B i).X s A).rk) U (𝓝 (a.volume s A)) :=
  tendsto_const_nhds.congr fun i => ((B i).len hs v).symm

omit [UPTheory] in
private theorem data : Padded.UData U (seq B) a.pad a.finalDom WallDom.rat
    (fun _ => a.grade) (fun _ => Y) where
  frame := a.frame
  fits _ _ hs v := .of_tendsto (rk U B hs v)
  pad := .const ..
  action := .of_eventually (.of_forall fun i => (B i).action)
  compat := .of_eventually (.of_forall fun i => (B i).compat)
  laws hs := .of_eventually (.of_forall fun i => (B i).wall hs)
  linear hs := .of_eventually (.of_forall fun i => (B i).linear hs)
  add hs := {
    on _ _ _ := .of_forall fun i => (B i).mark_on
    one v := .of_forall fun i => (B i).one hs v
    add v g x y := .of_forall fun i => (B i).add hs v g x y
    comm v g x p := .of_forall fun i => (B i).comm hs v g x p
  }

variable (loss : ∀ H, a.grade H → Tendsto (fun i => (B i).w.loss H) U (𝓝 0))
include loss

omit [UPTheory] [T.Laws] in
private theorem small {H} {f : ℕ → ℝ} {r : ℝ} (g : a.grade H)
    (hf : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ (B i).w.loss H * r) :
    Tendsto f U (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (zero_mul r ▸ (loss H g).mul_const r) hf hi

private theorem mul {s} (hs : s ⊆ a.pad) :
    WallRep.MarkMulAtLimit U (a.finalDom s) a.grade (fun i => (seq B i).mark s) := by
  intro A H K x y v g j u z
  have d := (data U B).wall hs
  have xy : y*x ∈ T.H (H+K) := by rw [mul_comm]; exact T.mul_mem u z
  refine eq_up (d.fits_mark v (g.add j) xy)
    ((d.fits_mark (a.frame.mark v g) j z).comp (d.fits_mark v g u)) ?_ ?_
  · intro i
    exact (B i).mark_on.par
      (add_assoc A H K ▸ (B i).mark_on.comp (B i).mark_on)
  · exact small U B loss g (fun _ => Arr.len_nonneg _)
      (fun i => (B i).mul_error hs v g j u z)

private theorem markCover {s} (hs : s ⊆ a.pad) :
    ((Padded.ultra U (seq B)).wall s).MarkCover (a.finalDom s) a.grade
      ((Padded.ultra U (seq B)).mark s) := by
  intro A H x y v g j p n
  have pos : a.volume s A ≠ 0 := by
    rw [← WallRep.ultra_rk (W := fun i => (seq B i).wall s) (rk U B hs v),
      Ne, Ob.rk_eq_zero]
    exact n
  have d := (data U B).wall hs
  have v' := a.frame.mark v g
  have t := d.fits (a.frame.mark v' g)
  have x' := d.fits_mark v' g p.left
  have y' := d.fits_mark v' g p.right
  simp only [Padded.ultra, TensorWalls.ultra, MarkMap.ultra, WallRep.ultra_X]
  rw [← UP.cut_full t, ← UP.cut_im y', ← UP.cut_im x', ← UP.cut_sup y'.im x'.im]
  refine le_antisymm (UP.cut_mono t.full (.of_forall ?_))
    ((UP.cut_le_iff t.full (y'.im.sup x'.im)).mpr ?_)
  · intro i
    have sub {f : C.Arr} {x y : C.Ob} (h : f :ₒ x ⟶ y) : f.im ≤ y.full := h.tgt ▸ Arr.im_le_full _
    exact sup_le (sub (B i).mark_on) (sub (B i).mark_on)
  · exact small U B loss g.neg (fun _ => OAI.NumberTheory.HeckeWeil.AR.gap_nonneg _ _)
      (fun i => (B i).pencil_error hs v g j p pos)

variable [C.Ab] [C.Ranked] [C.Rectangle] [C.ProductLength]

private theorem extend_seq [FreeUl U] : CanExtend T Y a.L a.pad :=
  ⟨U, inferInstance, Padded.ultra U (seq B), {
    toLaws := (data U B).ultra_laws (fun _ => mul U B loss)
    cover hs := ((data U B).wall hs).cover (.of_eventually (.of_forall fun i => (B i).cover hs))
    markCover := markCover U B loss
    rk hs v := WallRep.ultra_rk (rk U B hs v)
  }⟩

omit loss
variable [C.Biexact] [C.Compatible KB] (a)

omit [UPTheory] [C.Ab] in
private theorem packet (sc : Scales C) (hy : Y.IsStd a.pad true)
    {W : Padded T C} (hw : a.Folded W Y 1) (w : a.Window) :
    ∃ b : a.Packet T Y, b.w = w := by
  obtain ⟨R, hr⟩ := sc _ w.pos.le
  obtain ⟨V, h⟩ := a.cells (a.scale hy hw R)
  rw [hr] at h
  exact ⟨⟨w,V,h,{
    d hs v p := (hy.std hs).laws.on (v.lift _) (p.lift _)
    mul hs ht e v z := hy.coherent.on hs ht e (v.lift _) (z.lift _)
    unit := hy.coherent.unit
  }⟩,rfl⟩

include U in
private theorem extend_folded [FreeUl U] (sc : Scales C) (hy : Y.IsStd a.pad true)
    {W : Padded T C} (hw : a.Folded W Y 1) : CanExtend T Y a.L a.pad := by
  obtain ⟨w, hw'⟩ := a.windows
  choose b hb using fun i => a.packet sc hy hw (w i)
  exact extend_seq U b fun H h => by
    simpa only [hb] using (hw' H h).mono_left (FreeUl.le_atTop U)

private theorem collapse [Iteration] (sc : Scales C)
    (hy : Y.IsStd a.pad true)
    {U : Ultrafilter ℕ} [FreeUl U] {W : ℕ → Padded T C} {r c}
    (h : Padded.CoupledLimit W a.k a.p a.b Y U r c) :
    CanExtend T Y a.L a.pad := by
  obtain ⟨V, _, Z, hz⟩ := a.folded sc hy h
  apply CanExtend.of_up (V := V)
  exact a.extend_folded U (sc.map (UP.diag V C))
    (hy.map _ (UP.injective_diag_ob V)) hz

end PairData

public theorem collapseProof [Iteration] : PairCollapse where
  collapse sc _ _ _ _ _ hp hc _ hy _ _ _ _ _ h :=
    PairData.collapse ⟨_, _, _, _, hp, _, hc⟩ sc hy h

end OAI.NumberTheory.BSD.RADCOM.C05
