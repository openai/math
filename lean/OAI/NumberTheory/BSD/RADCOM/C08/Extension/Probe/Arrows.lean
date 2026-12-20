module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Probe.Plan
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Output
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.SatMono
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.MapAdd
import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew.Probe
open Sheet

variable {T : Tower} {x y : ℕ} {D : Coh}

namespace Pair
variable {d : HMat ℕ} [D.C.Linear KB] (p : Pair T d) {M : Pen T D.C}

/-- The column of a pencil is a saturated mono. -/
theorem satMono_col (h : M.Family) {u} (hu : u ∈ M.dom)
    (hd : d.On M.supp) (step : d.Step) :
    D.SatMono (M.col u d p.s p.t) := by
  have hv := h.domain.add_step hu hd step
  have hw := h.domain.add_step hv hd step
  apply Coh.SatMono.of_shortExact (h.ex.exAt hu hd step p.pen)
  · rw [Pen.tgt_col]
    exact (h.bun hv).plus (h.bun hv)
  · rw [Pen.tgt_row]
    exact h.bun hw

/-- Epimorphicity of row action from any width. -/
theorem epi [T.Laws] (h : M.Family) {u} (hu : u ∈ M.dom)
    (hd : d.On M.supp) (step : d.Step) :
    ((M.map u (u+d) (p.r false)).copair (M.map u (u+d) (p.r true))).Epi := by
  have hw := h.mem ((h.toWidths.width hu).sub (step.width hd))
  have hv := h.domain.add_step hu hd step
  have ep := h.epi hw hd step p.pen
  rw [Pen.row, sub_add_cancel, ← h.act.map_neg hu hv (p.pen.right_at u)] at ep
  exact ep

end Pair

/-! Block diagonal post- or pre-composition tests. -/

private theorem blockTest (f g : Bool → D.C.Arr) {A B C : D.C.Ob}
    (hf : ∀ i, f i :ₒ A ⟶ B) (hg : ∀ j, g j :ₒ B ⟶ C)
    {t : D.C.Arr} (ht : t :ₒ A ⟶ C)
    (comp : ∀ j i, g j ⊚ f i = if i = j then t else A.zero C) :
    (D.Bundle B → D.SatMono t → D.SatMono ((f false).copair (f true))) ∧
    (t.Epi → ((g false).pair (g true)).Epi) := by
  have s := (hg false).par (hg true)
  have eq : (g false).pair (g true) ⊚ (f false).copair (f true) = t ⊞ t := by
    rw [Arr.comp_copair _ ((hf false).par (hf true)).2,
      Arr.pair_comp s.1, Arr.pair_comp s.1, comp, comp, comp, comp]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    rw [Arr.pair_zero_right, Arr.pair_zero_left _ ht.src, Arr.plus_eq_copair,
      ht.tgt]
  have tf := ((hf false).copair (hf true)).tgt
  have sg := ((hg false).pair (hg true)).src
  constructor
  · intro b m
    exact Coh.SatMono.of_comp (by rw [eq]; exact m.plus m)
      (tf.trans sg.symm) (tf.symm ▸ b)
  · intro e
    exact Arr.Epi.of_comp (show ((g false).pair (g true) ⊚
      (f false).copair (f true)).Epi by rw [eq]; exact e.plus e)

namespace Plan
variable (p : Plan T x y)

/-- Probe stack. -/
def rack (p : Plan T x y) (C : Sheet) [C.Tensor] : C.Stack p.I :=
  Sheet.stack (fun _ => 1)

abbrev N (p : Plan T x y) (C : Sheet) [C.Tensor] : C.Ob := (p.rack C).total

@[simp] theorem rack_part {C : Sheet} [C.Tensor] (i : p.I) : (p.rack C).part i = 1 := rfl

theorem bundle_N : D.Bundle (p.N D.C) :=
  (D.bundle_stack_iff _).mpr (fun _ => D.bundle_one)

variable {C : Sheet} [C.Tensor]

/-- Vertical probe component. -/
def vf (K : Pen T C) (i : Bool) : C.Arr :=
  ((p.rack C).tensorLeft (K.obj p.u)).lift (K.obj p.a)
    (fun k => K.map p.a p.u (p.ver i k))

/-- Horizontal probe component. -/
def hg (H : Pen T C) (j : Bool) : C.Arr :=
  ((p.rack C).tensorRight (H.obj p.b)).desc (H.obj p.v)
    (fun k => H.map p.b p.v (p.hor j k))

/-- Vertical probe arrow. -/
def f (K : Pen T C) : C.Arr :=
  (p.vf K false).copair (p.vf K true)

/-- Horizontal probe arrow. -/
def g (H : Pen T C) : C.Arr :=
  (p.hg H false).pair (p.hg H true)

section
variable (K H : Pen T C)

theorem vf_on (i) :
    p.vf K i :ₒ K.obj p.a ⟶ K.obj p.u * p.N C := by
  apply Stack.lift_on

theorem hg_on (j) :
    p.hg H j :ₒ p.N C * H.obj p.b ⟶ H.obj p.v := by
  apply Stack.desc_on

theorem f_on :
    p.f K :ₒ K.obj p.a ⊞ K.obj p.a ⟶ K.obj p.u * p.N C :=
  (p.vf_on ..).copair (p.vf_on ..)

theorem g_on :
    p.g H :ₒ p.N C * H.obj p.b ⟶ H.obj p.v ⊞ H.obj p.v :=
  (p.hg_on ..).pair (p.hg_on ..)

theorem ver_on (i k) :
    K.map p.a p.u (p.ver i k) :ₒ K.obj p.a ⟶
      ((p.rack C).tensorLeft (K.obj p.u)).part k := by
  rw [Stack.tensorLeft_part, rack_part, mul_one]
  exact K.map_on ..

theorem hor_on (j k) :
    H.map p.b p.v (p.hor j k) :ₒ
      ((p.rack C).tensorRight (H.obj p.b)).part k ⟶ H.obj p.v := by
  rw [Stack.tensorRight_part, rack_part, one_mul]
  exact H.map_on ..

theorem pr_vf (i k) :
    ((p.rack C).tensorLeft (K.obj p.u)).pr k ⊚ p.vf K i =
      K.map p.a p.u (p.ver i k) :=
  Stack.pr_lift _ (p.ver_on K i) k

theorem hg_inc (j k) :
    p.hg H j ⊚ ((p.rack C).tensorRight (H.obj p.b)).inc k =
      H.map p.b p.v (p.hor j k) :=
  Stack.desc_inc _ (p.hor_on H j) k

end

section
variable [D.C.Linear KB] {K H : Pen T D.C}

theorem satMono_f (k : Unary x K) : D.SatMono (p.f K) := by
  obtain ⟨q, pad⟩ := p.pad_ver
  choose j entry using pad
  let π := ((p.rack D.C).tensorLeft (K.obj p.u)).pr
  have wt (i) : π i :ₒ K.obj p.u * p.N D.C ⟶ K.obj p.u :=
    ⟨by simp [π], by simp [π]⟩
  have ha := k.mem p.a_width
  have hu := k.mem p.u_width
  have hd : (p.u-p.a).On K.supp := k.supp.symm ▸ p.ver_width.on
  have col := q.satMono_col k.family ha hd p.ver_step
  rw [Pen.col, add_sub_cancel] at col
  let t := (K.map p.a p.u q.s).pair (K.map p.a p.u q.t)
  have ht : t :ₒ K.obj p.a ⟶ K.obj p.u ⊞ K.obj p.u :=
    (K.map_on ..).pair (K.map_on ..)
  refine (blockTest (p.vf K) (fun i => (π (j i false)).pair (π (j i true)))
    (p.vf_on K) (fun _ => (wt _).pair (wt _)) ht ?_).1
    ((k.bun hu).mul p.bundle_N) col
  intro l i
  dsimp only [π]
  rw [Arr.pair_comp ((wt _).par (wt _)).1, p.pr_vf, p.pr_vf, entry, entry]
  split
  · rfl
  · rw [k.toAct.map_zero ha hu, Arr.pair_zero_zero]

theorem epi_g [T.Laws] (h : Unary y H) : (p.g H).Epi := by
  obtain ⟨q, pad⟩ := p.pad_hor
  choose j entry using pad
  let ι := ((p.rack D.C).tensorRight (H.obj p.b)).inc
  have wt (i) : ι i :ₒ H.obj p.b ⟶ p.N D.C * H.obj p.b :=
    ⟨by simp [ι], by simp [ι]⟩
  have hb := h.mem p.b_width
  have hv := h.mem p.v_width
  have hd : (p.v-p.b).On H.supp := h.supp.symm ▸ p.hor_width.on
  have ep := q.epi h.family hb hd p.hor_step
  rw [add_sub_cancel] at ep
  let t := (H.map p.b p.v (q.r false)).copair (H.map p.b p.v (q.r true))
  have ht : t :ₒ H.obj p.b ⊞ H.obj p.b ⟶ H.obj p.v :=
    (H.map_on ..).copair (H.map_on ..)
  refine (blockTest (fun i => (ι (j i false)).copair (ι (j i true))) (p.hg H)
    (fun _ => (wt _).copair (wt _)) (p.hg_on H) ht ?_).2 ep
  intro l i
  dsimp only [ι]
  rw [Arr.comp_copair _ ((wt _).par (wt _)).2, p.hg_inc, p.hg_inc, entry, entry]
  simp only [eq_comm (a := l) (b := i)]
  split
  · rfl
  · rw [h.toAct.map_zero hb hv, Arr.copair_zero_zero]

end

/-! Incidence at the joint host. -/

section
variable (K H : Pen T D.C)

def enter : D.C.Arr :=
  (p.vf K false * (H.obj p.b).id).copair (p.vf K true * (H.obj p.b).id)

def leave : D.C.Arr :=
  ((K.obj p.u).id * p.hg H false).pair ((K.obj p.u).id * p.hg H true)

theorem enter_on :
    p.enter K H :ₒ
      K.obj p.a * H.obj p.b ⊞ K.obj p.a * H.obj p.b ⟶
      K.obj p.u * p.N D.C * H.obj p.b :=
  ((p.vf_on ..).mul ⟨rfl,rfl⟩).copair ((p.vf_on ..).mul ⟨rfl,rfl⟩)

theorem leave_on :
    p.leave K H :ₒ
      K.obj p.u * p.N D.C * H.obj p.b ⟶
      K.obj p.u * H.obj p.v ⊞ K.obj p.u * H.obj p.v := by
  rw [mul_assoc]
  unfold leave
  exact Arr.On.pair (Arr.On.mul ⟨rfl,rfl⟩ (p.hg_on ..))
    (Arr.On.mul ⟨rfl,rfl⟩ (p.hg_on ..))

private theorem enter_eq :
    p.enter K H = (p.f K * (H.obj p.b).id) ⊚
      ((K.obj p.a).plusMul (K.obj p.a) (H.obj p.b)).inv := by
  rw [f, Ob.copair_mul (p.vf_on ..).src (p.vf_on ..).src rfl
    ((p.vf_on ..).par (p.vf_on ..)).2]
  rw [Ob.src_id, Arr.comp_assoc, (Ob.iso_plusMul ..).comp_inv, Ob.tgt_plusMul]
  exact (Arr.comp_id (p.enter_on K H).src).symm

private theorem leave_eq :
    p.leave K H =
      (K.obj p.u).mulPlus (H.obj p.v) (H.obj p.v) ⊚
        ((K.obj p.u).id * p.g H) :=
  (Ob.mulPlus_pair (p.hg_on ..).tgt (p.hg_on ..).tgt rfl
    ((p.hg_on ..).par (p.hg_on ..)).1).symm

def vCut : D.G.Cut := (D.η.arr (p.f K)).im
def hCut : D.G.Cut := (D.η.arr (p.g H)).ker


theorem im_enter [D.Strict] :
    (D.η.arr (p.enter K H)).im = p.vCut K * (D.η.ob (H.obj p.b)).full := by
  rw [enter_eq, D.η.arr_compT,
    (D.η.iso_arrT (Ob.iso_plusMul ..).inv).epi.im_comp,
    D.η.arr_mulT, D.η.arr_idT, Arr.im_mul, Ob.im_id, vCut]
  · simp [(p.f_on K).src]
  · simp [(p.f_on K).src]

theorem ker_leave [D.Strict] :
    (D.η.arr (p.leave K H)).ker = (D.η.ob (K.obj p.u)).full * p.hCut H := by
  rw [leave_eq, D.η.arr_compT,
    (D.η.iso_arrT (Ob.iso_mulPlus ..)).mono.ker_comp,
    D.η.arr_mulT, D.η.arr_idT, (Ob.flat _).ker_id_mul, hCut]
  · simp [(p.g_on H).tgt]
  · simp [(p.g_on H).tgt]

end

private theorem satMono_enter [D.C.Linear KB] {K H : Pen T D.C}
    (k : Unary x K) (h : Unary y H) :
    D.SatMono (p.enter K H) := by
  have b := h.bundle p.b_width
  rw [enter_eq]
  refine ((p.satMono_f k).mul_id b).comp
    (Coh.SatMono.of_iso ?_ (Ob.iso_plusMul ..).inv) ?_
  · rw [Arr.tgt_inv, Ob.src_plusMul]
    have a := k.bundle p.a_width
    exact (a.plus a).mul b
  · simp [(p.f_on K).src]

private theorem map_sum {M : Pen T D.C} {a b : HMat ℕ}
    (h : M.Act) (ha : a ∈ M.dom) (hb : b ∈ M.dom)
    {I : Type} [Fintype I] (s : I → T.A) (hs : ∀ i, s i ∈ T.H (b-a)) :
    M.map a b (∑ i, s i) =
      (M.obj a).sumAll (M.obj b) (fun i => M.map a b (s i)) := by
  classical
  rw [Ob.sumAll_eq]
  induction (Finset.univ (α := I)) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.map_zero ha hb, Ob.sum_empty]
  | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Ob.sum_insert hi (M.map_on ..),
        h.map_add ha hb (hs i) (sum_mem (fun i _ => hs i)), ih]

private theorem rawEntry (K H : Pen T D.C) (i j : Bool) :
    ((K.obj p.u).id * p.hg H j) ⊚ (p.vf K i * (H.obj p.b).id) =
      (K.obj p.a * H.obj p.b).sumAll (K.obj p.u * H.obj p.v)
        (fun k => K.map p.a p.u (p.ver i k) * H.map p.b p.v (p.hor j k)) := by
  have kId : (K.obj p.u).id :ₒ K.obj p.u ⟶ K.obj p.u := ⟨rfl,rfl⟩
  have hId : (H.obj p.b).id :ₒ H.obj p.b ⟶ H.obj p.b := ⟨rfl,rfl⟩
  rw [vf, hg, ← Stack.tensorRight_lift _ (p.ver_on K i) hId,
      ← Stack.tensorLeft_desc _ (p.hor_on H j) kId,
      ← Stack.tensorLeft_tensorRight, Stack.desc_lift]
  · apply Ob.sumAll_congr
    intro k
    simpa only [Pen.src_map, Pen.tgt_map] using
      ((K.map p.a p.u (p.ver i k)).mul_eq_comp' (H.map p.b p.v (p.hor j k))).symm
  · intro k
    rw [Stack.tensorRight_part]
    exact (p.ver_on ..).mul hId

variable [T.Laws] [D.C.Linear KB]

/-- A product input at the specified axes. -/
structure Trial (x y : ℕ) (K H M : Pen T D.C) : Prop where
  ver : Unary x K
  hor : Unary y H
  prod : M.Family
  joint : M.Joint K H

namespace Trial
variable {K H M : Pen T D.C} (h : Trial x y K H M)
include h

omit [T.Laws] in
theorem supp : M.supp = axes x y := by rw [h.joint.supp, h.ver.supp, h.hor.supp, axes]

omit [T.Laws] in
theorem mem : p.w ∈ M.dom :=
  h.prod.mem (h.supp.symm ▸ p.w_width)

omit [T.Laws] in
theorem mem_next : p.w+p.d ∈ M.dom :=
  h.prod.domain.add_step (h.mem p) (h.supp.symm ▸ p.d_width.on) p.d_step

omit [T.Laws] in
theorem mem_next_next : p.w+p.d+p.d ∈ M.dom :=
  h.prod.domain.add_step (h.mem_next p) (h.supp.symm ▸ p.d_width.on) p.d_step

theorem entry (i j : Bool) :
    ((K.obj p.u).id * p.hg H j) ⊚ (p.vf K i * (H.obj p.b).id) =
      M.map (p.w+p.d+p.d) (p.w+p.d+p.d+p.e) (p.c.c j) ⊚
      M.map (p.w+p.d) (p.w+p.d+p.d) (p.r.r i) := by
  have a := h.ver.mem p.a_width
  have b := h.hor.mem p.b_width
  have u := h.ver.mem p.u_width
  have v := h.hor.mem p.v_width
  have rc : p.r.r i ∈ T.H ((p.w+p.d+p.d)-(p.w+p.d)) := by
    rw [add_sub_cancel_left]; exact p.r.r_mem i
  have cc : p.c.c j ∈ T.H ((p.w+p.d+p.d+p.e)-(p.w+p.d+p.d)) := by
    rw [add_sub_cancel_left]; exact p.c.c_mem j
  rw [h.prod.map_comp (h.mem_next p) (h.mem_next_next p) (p.stop.symm ▸ h.joint.mem u v)
    rc cc, p.factor, p.stop, p.start, rawEntry,
    map_sum h.prod.act (h.joint.mem a b) (h.joint.mem u v) _,
    h.joint.obj a b, h.joint.obj u v]
  · exact Ob.sumAll_congr _ _ (fun k =>
      (h.joint.map a u b v (p.ver_mem i k) (p.hor_mem j k)).symm)
  · intro k
    rw [show p.u+p.v-(p.a+p.b) = (p.u-p.a)+(p.v-p.b) by abel]
    exact T.mul_mem (p.ver_mem i k) (p.hor_mem j k)

theorem factor :
    p.leave K H ⊚ p.enter K H =
      M.col (p.w+p.d+p.d) p.e p.c.s p.c.t ⊚ M.row p.w p.d p.r.s p.r.t := by
  have same : ((K.obj p.u).id * p.hg H false).src =
      ((K.obj p.u).id * p.hg H true).src := by simp [(p.hg_on H _).src]
  have same' : (p.vf K false * (H.obj p.b).id).tgt =
      (p.vf K true * (H.obj p.b).id).tgt := by simp [(p.vf_on K _).tgt]
  rw [leave, enter, Pen.col, Pen.row,
    ← h.prod.act.map_neg (h.mem_next p) (h.mem_next_next p) (p.r.pen.right_at _),
    Arr.pair_comp same, Arr.comp_copair _ same', Arr.comp_copair _ same',
    h.entry p, h.entry p, h.entry p, h.entry p]
  rw [Arr.pair_comp (by simp), Arr.comp_copair _ (by simp), Arr.comp_copair _ (by simp)]
  rfl

open OAI.NumberTheory.HeckeWeil.AR in
/-- Compute incidence on a probe. -/
theorem incidence [D.Strict] :
    let obj := K.obj p.u * p.N D.C * H.obj p.b
    let X := p.vCut K * (D.η.ob (H.obj p.b)).full
    let Y := (D.η.ob (K.obj p.u)).full * p.hCut H
    D.deg obj (X ⊓ Y) + D.deg obj (X ⊔ Y) = D.deg obj X + D.deg obj Y ∧
      len (X ⊓ Y) = D.r (M.obj p.w) ∧ D.deg obj (X ⊓ Y) = D.d (M.obj p.w) := by
  have sf := p.satMono_enter h.ver h.hor
  have sq := p.c.satMono_col h.prod (h.mem_next_next p)
    (h.supp.symm ▸ p.e_width.on) p.e_step
  have ex := h.prod.ex.exAt (h.mem p) (h.supp.symm ▸ p.d_width.on) p.d_step p.r.pen
  have eq := sf.pivot sq ((p.enter_on K H).tgt.trans (p.leave_on K H).src.symm)
    (by simp) (h.factor p) ex
  rw [p.im_enter, p.ker_leave, (p.enter_on K H).tgt, Pen.src_col] at eq
  exact eq

end Trial
end Plan
end OAI.NumberTheory.BSD.RADCOM.Renew.Probe
