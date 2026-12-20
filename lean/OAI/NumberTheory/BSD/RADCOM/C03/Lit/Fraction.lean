module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Prim
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Clear
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.ReadingOps
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-! # From primitive-entry to global matrices on basic shapes

The generic reading extends by fractions. Uses Rank for generic
invertibility of scalars, and arithmetic clearing.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Mold Mold.Mat Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology Budget

variable {g : Ground} {X Y Z T : Mold} {A : X.Mat Y} {s t : ℕ → KB}

namespace Mold.Mat

/-- Global admissibility on basic shapes. -/
public structure Raw (g : Ground) (A : X.Mat Y) : Prop where
  src : X.Basic
  tgt : Y.Basic
  global : A.Global g

public lemma Prim.raw (h : A.Prim g) : A.Raw g :=
  ⟨h.src,h.tgt,h.global⟩

public lemma raw_num (b : Based g (scalar s)) (p : Paid (scalar s)) : (num s).Raw g :=
  ⟨basic_one,basic_one, global_num.mpr ⟨b,p⟩⟩

public lemma _root_.OAI.NumberTheory.BSD.RADCOM.Budget.Realizes.raw {d : Bill} (h : Realizes g d s) : (num s).Raw g :=
  raw_num h.based h.pays.paid

public lemma Raw.smul (a : A.Raw g) (h : (num s).Raw g) : (s • A).Raw g :=
  ⟨a.src,a.tgt,a.global.smul h.global⟩

public instance : Domains Basic (fun A => A.Raw g) where
  src := Raw.src
  tgt := Raw.tgt
  good a := a.global.toGood.mono le_top
  congr a e := ⟨a.src,a.tgt,a.global.congr e⟩
  id x := (prim_id x).raw
  zero x y d := (prim_zero x y d).raw
  add a b := ⟨a.src,a.tgt,a.global.add b.global⟩
  neg a := ⟨a.src,a.tgt,a.global.neg⟩
  comp a b := ⟨b.src,a.tgt,a.global.comp b.global⟩
  ten a b := ⟨a.src.mul b.src,a.tgt.mul b.tgt,a.global.ten b.global⟩
  pair a b := ⟨a.src,a.tgt.add b.tgt (a.global.grade.symm.trans b.global.grade),
    a.global.pair b.global⟩
  copair a b := ⟨a.src.add b.src (a.global.grade.trans b.global.grade.symm),a.tgt,
    a.global.copair b.global⟩
  move m x y := (prim_move m x y).raw

public lemma rank_smul (A : X.Mat Y) {D} (h : s D ≠ 0) :
    ((s • A) D).rank = (A D).rank := by
  simpa using (Matrix.rank_mul_eq_right_of_isUnit_det (s D • 1) (A D)
    (by simp [isUnit_iff_ne_zero, pow_ne_zero _ h]))

private structure Denom (g : Ground) (s : ℕ → KB) : Prop where
  nz : ∀ D, s D ≠ 0
  prim : (num s).Prim g

private lemma denom_one : Denom g 1 :=
  ⟨fun _ => one_ne_zero, by rw [Mold.num_one]; exact prim_id basic_one⟩

private lemma Denom.mul (s' : Denom g s) (t' : Denom g t) : Denom g (s*t) :=
  ⟨fun D => mul_ne_zero (s'.nz D) (t'.nz D), by rw [Mold.num_mul]; exact s'.prim.comp t'.prim⟩

public lemma Raw.clear (a : A.Raw g) {d : Bill} (hd : d.Over g) (hd0 : 0 ≤ d)
    (pay : Pays d (entries A)) :
    ∃ s, Realizes g (d.deg • Bill.atRP none - d) s ∧
      (num s).Prim g ∧ (s • A).Prim g := by
  obtain ⟨s,r,w,h⟩ := exists_clear hd hd0 a.global.based
    (Eventually.of_forall (fun D => entries_finite A D)) pay
  exact ⟨s,r,prim_num.mpr ⟨r.based, r.pays.paid, w⟩,
    (a.smul r.raw).global.prim a.src a.tgt (by rw [entries_smul]; exact h)⟩

private lemma Raw.denom (a : A.Raw g) : ∃ s, Denom g s ∧ (s • A).Prim g := by
  obtain ⟨_,hd,hd0,pay⟩ := a.global.bounded.exists_over g
  obtain ⟨s,r,sp,sa⟩ := a.clear hd hd0 pay
  exact ⟨s, ⟨r.nz,sp⟩, sa⟩

end Mold.Mat

namespace Coh

variable {W : Coh} [W.Strict]

open Sheet.Ob Sheet.Arr

namespace Reading

variable {ob : Mold → Prop} {adm : {X Y : Mold} → X.Mat Y → Prop}
  [Domains ob @adm] [Shapes ob] (R : W.Reading ob @adm)

public lemma len_num (h : adm (num s)) (nz : ∀ D, s D ≠ 0) :
    len (R.map (num s)) = 1 := by
  rw [R.len_eq_len h (Domains.id Shapes.one) rfl, R.map_id Shapes.one, R.obj_one, W.η.ob_one,
    len_id, rk_one]
  exact Eventually.of_forall fun D => by rw [Mold.num_smul, rank_smul _ (nz D)]

public lemma iso_num (h : adm (num s)) (nz : ∀ D, s D ≠ 0) :
    (R.map (num s)).Iso := by
  constructor
  · rw [mono_iff_len, R.len_num h nz, (R.map_num_on _).src, rk_one]
  · rw [epi_iff_len, R.len_num h nz, (R.map_num_on _).tgt, rk_one]

end Reading

namespace Prim

variable {F : NF} (P : W.Prim F)

private lemma num_comm (s : ℕ → KB) (g : W.G.Arr) :
    Commute (P.map (num s)) g :=
  commute_of_apart (by rw [(P.map_num_on _).src]; exact one_apart _)
    (by rw [(P.map_num_on _).tgt]; exact one_apart _)

omit [W.Strict] in
private lemma tensor_eq_comp {f g : W.G.Arr} (hf : f.src = 1) (hg : g.tgt = 1) :
    f * g = f ⊚ g := by rw [mul_eq_comp, hg, hf, Ob.id_one, mul_one, one_mul]

private lemma num_mul_tensor (hs : (num s).Prim F) (ht : (num t).Prim F) :
    P.map (num (s*t)) = P.map (num s) * P.map (num t) := by
  rwₒ [tensor_eq_comp, P.map_num_mul hs ht]

private lemma num_unit (hs : Denom F s) : IsUnit (P.map (num s)) := by
  have i := P.iso_num hs.prim hs.nz
  exact ⟨⟨_, (P.map (num s)).inv,
    by rwₒ [tensor_eq_comp, i.comp_inv, (P.map_num_on _).tgt, Ob.id_one],
    by rwₒ [tensor_eq_comp, i.inv_comp, (P.map_num_on _).src, Ob.id_one]⟩, rfl⟩

/-- Simultaneously solves all fraction equations; base denominator
only needed in the proof. -/
private lemma exists_solution (A : X.Mat Y) :
    ∃ f, (f :ₒ W.η.ob (P.obj X) ⟶ W.η.ob (P.obj Y)) ∧
      ∀ s, Denom F s → (s • A).Prim F → P.map (num s) * f = P.map (s • A) := by
  by_cases h : ∃ t, Denom F t ∧ (t • A).Prim F; swap
  · exact ⟨_, P.map_on A, fun s d a => (h ⟨s,d,a⟩).elim⟩
  obtain ⟨t,dt,ta⟩ := h
  obtain ⟨g,hg⟩ := (P.num_unit dt).exists_right_inv
  let f := g * P.map (t • A)
  have tf : P.map (num t) * f = P.map (t • A) := by
    unfold f; rw [← mul_assoc, hg, one_mul]
  refine ⟨f, ?_, fun s d a => (P.num_unit dt).mul_left_cancel ?_⟩
  · constructor
    · simpa [P.obj_one, W.η.ob_one] using congrArg Arr.src tf
    · simpa [P.obj_one, W.η.ob_one] using congrArg Arr.tgt tf
  · rw [(P.num_comm t _).left_comm, tf, ← P.map_smul d.prim ta,
      ← P.map_smul dt.prim a, smul_comm s t]

private def solution (A : X.Mat Y) := (P.exists_solution A).choose

private lemma solution_on (A : X.Mat Y) :
    P.solution A :ₒ W.η.ob (P.obj X) ⟶ W.η.ob (P.obj Y) :=
  (P.exists_solution A).choose_spec.1

private lemma solve (d : Denom F s) (a : (s • A).Prim F) :
    P.map (num s) * P.solution A = P.map (s • A) :=
  (P.exists_solution A).choose_spec.2 _ d a

private lemma solution_prim (a : A.Prim F) : P.solution A = P.map A := by
  simpa only [P.map_num_one, Ob.id_one, one_mul, one_smul] using
    P.solve denom_one (A := A) (by simpa)

private lemma solution_add {B : X.Mat Y} (a : A.Raw F) (b : B.Raw F) :
    P.solution (A+B) = P.solution A + P.solution B := by
  obtain ⟨s,d,sa⟩ := a.denom
  obtain ⟨t,e,tb⟩ := b.denom
  have u := d.mul e
  have ua : ((s*t) • A).Prim F := by rw [mul_comm, mul_smul]; exact sa.smul e.prim
  have ub : ((s*t) • B).Prim F := by rw [mul_smul]; exact tb.smul d.prim
  have uab : ((s*t) • (A+B)).Prim F := by rw [smul_add]; exact ua.add ub
  apply (P.num_unit u).mul_left_cancel
  rw [P.solve u uab, mul_add_arr _ ((P.solution_on A).par (P.solution_on B)),
    P.solve u ua, P.solve u ub, smul_add, P.map_add ua ub]

private lemma solution_comp {B : Z.Mat X} (a : A.Raw F) (b : B.Raw F) :
    P.solution (A ⊚ₘ B) = P.solution A ⊚ P.solution B := by
  obtain ⟨s,d,sa⟩ := a.denom
  obtain ⟨t,e,tb⟩ := b.denom
  have h : (s*t) • (A ⊚ₘ B) = (s • A) ⊚ₘ (t • B) := by
    rw [Mat.smul_comp, Mat.comp_smul, mul_smul]
  have ab : ((s*t) • (A ⊚ₘ B)).Prim F := by rw [h]; exact sa.comp tb
  apply (P.num_unit (d.mul e)).mul_left_cancel
  have := P.solution_on A
  have := P.solution_on B
  rwₒ [P.solve (d.mul e) ab, h, P.map_comp sa tb,
    P.map_num_mul d.prim e.prim, comp_mul_comp, P.solve d sa, P.solve e tb]

private lemma solution_ten {B : Z.Mat T} (a : A.Raw F) (b : B.Raw F) :
    P.solution (A.ten B) = P.solution A * P.solution B := by
  obtain ⟨s,d,sa⟩ := a.denom
  obtain ⟨t,e,tb⟩ := b.denom
  have h : (s*t) • (A.ten B) = (s • A).ten (t • B) := by
    rw [Mat.smul_ten, Mat.ten_smul, mul_smul]
  have ab : ((s*t) • (A.ten B)).Prim F := by rw [h]; exact sa.ten tb
  apply (P.num_unit (d.mul e)).mul_left_cancel
  rw [P.solve (d.mul e) ab, h, P.map_ten sa tb,
    P.num_mul_tensor d.prim e.prim, (P.num_comm t _).mul_mul_mul_comm,
    P.solve d sa, P.solve e tb]

private lemma solution_rank (a : A.Raw F) :
    Tendsto A.rate P.ultra (𝓝 (len (P.solution A))) := by
  obtain ⟨s,d,sa⟩ := a.denom
  have r := P.rank sa
  have eq : (s • A).rate = A.rate := by
    ext D
    rw [Mat.rate, Mat.rate, rank_smul _ (d.nz D)]
  rwa [← P.solve d sa, len_mul, P.len_num d.prim d.nz, one_mul, eq] at r

/-- The extended reading on all raw (global, basic-shape) matrices. -/
public def frac : W.Reading Basic (fun A => A.Raw F) :=
  { P.toReading with
    map := P.solution
    map_on := P.solution_on
    map_id := fun x => (P.solution_prim (prim_id x)).trans (P.map_id x)
    map_add := P.solution_add
    map_comp := P.solution_comp
    map_ten := P.solution_ten
    map_fst := fun x y d => (P.solution_prim (prim_fst x y d)).trans (P.map_fst x y d)
    map_snd := fun x y d => (P.solution_prim (prim_snd x y d)).trans (P.map_snd x y d)
    map_swap := fun x y => (P.solution_prim (prim_swap x y)).trans (P.map_swap x y)
    map_lunit := fun x => (P.solution_prim (prim_lunit x)).trans (P.map_lunit x)
    map_runit := fun x => (P.solution_prim (prim_runit x)).trans (P.map_runit x)
    map_assoc := fun x y z => (P.solution_prim (prim_assoc x y z)).trans (P.map_assoc x y z)
    rank := P.solution_rank }

public lemma frac_obj (X) : P.frac.obj X = P.obj X := by unfold frac; rfl

public lemma frac_map (a : A.Prim F) : P.frac.map A = P.map A := P.solution_prim a

end Prim
end Coh
end OAI.NumberTheory.BSD.RADCOM
