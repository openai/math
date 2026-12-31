module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Shear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.SlideConvex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Solo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.QuoteTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.QuoteCaps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
Independent oscillator cost and cut upper bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {c : LocalScene p N} {K : Kit c.s p N L}
  {T : Stamp c.s p N L}
variable [Process] [Helpers] {o : Var} {r : Port} {Z : Signal p L}

omit [Process] [Helpers] [Finite L] in
theorem ins_legal {K : Kit s p N L} {T : Stamp s p N L} (h : K.Good)
    (g : (K.insert o r Z).Good) (ht : T.Legal K.osc) : T.Legal (K.insert o r Z).osc :=
  ht.extend Osc.sub_union_left h.toValid g.toValid

theorem independent (h : K.Good) (ho : o ∉ K.osc.dom)
    (hr : r.Good) (hlt : r.bPower < r.bRow)
    (ht : T.Legal K.osc) {d : Penalty} (hd : d o = none) :
    c.frame.damp c.reader (K.insert o r 0).osc d T =
      (c.frame.damp c.reader K.osc d T).shift (cutPrice c.frame r) := by
  have g := h.insert ho (Kit.ready_zero hr)
  let M : Osc p L := Osc.single o r 0
  have m : M.Valid := Osc.valid_single_zero hr
  have dj : Disjoint K.osc.dom M.dom := by simp [M,ho]
  rw [Frame.damp_same c.readerLaw d g.toValid (ins_legal h g ht)
    (.symm (.pair_one T))]
  change c.frame.damp c.reader (K.osc.union M) _ _ = _
  have e : c.frame.damp c.reader M d .one = c.frame.quote c.reader M .one :=
    Frame.damp_congr c.readerLaw m Stamp.legal_one (by simpa [M,noPenalty] using hd)
  rw [Frame.damp_union c.readerLaw d h.toValid m dj ht Stamp.legal_one,e,solo c o hr hlt,
    Probe.shift_eq]

variable {P : Probe c.D.data L}

theorem total_independent (h : K.Good) (ho : o ∉ K.osc.dom)
    (hr : r.Good) (hlt : r.bPower < r.bRow) (ht : T.Legal K.osc) :
    total c P (K.insert o r 0) T = (total c P K T).shift (cutPrice c.frame r) := by
  rw [total,total, ← Probe.mul_shift]
  congr 1
  unfold bill
  simp only [Probe.iSup_shift]
  exact iSup_congr fun _ ↦ iSup_congr fun hw ↦ independent h ho hr hlt
    (hw.roll_legal h.legal ht) rfl

variable [Nontrivial N]

private theorem at_end (k : End) (h : K.Good) (ho : o ∉ K.osc.dom)
    (hr : r.Good) (hlt : r.bPower < r.bRow)
    (live : K.Live (k.time r) Z) (hs : Supply c P K (0,k.time r) Z (k.b r))
    (ht : T.Legal K.osc) :
    allSafe c (K.insert o r Z).osc noPenalty T ∧
    P * c.frame.quote c.reader (K.insert o r Z).osc T ≤
      (total c P K T).shift (cutPrice c.frame r) := by
  have g := h.insert ho (Kit.ready_zero hr)
  have rot : Rotation k K o r Z 0 Z := ⟨h,ho,g,live,(zero_add _).symm⟩
  have u := rot.upper hs (ins_legal h g ht)
  rw [transStamp_fixed h.toValid ho k Z ht, total_independent h ho hr hlt ht] at u
  rw [Frame.quote,Frame.damp,Probe.mul_iSup]
  exact ⟨fun q ↦ (u q).1,iSup_le fun q ↦ (u q).2⟩

theorem cut_upper (h : K.Good) (ho : o ∉ K.osc.dom)
    (g : (K.insert o r Z).Good) (hlt : r.bPower < r.bRow)
    (live : K.Live r.cut Z) (hs : Supply c P K (0,r.cut) Z (cutLine r r.cut))
    (ht : T.Legal K.osc) :
    total c P (K.insert o r Z) T ≤ (total c P K T).shift (cutPrice c.frame r) := by
  obtain ⟨W,y,hp,ends⟩ := slide_ends (insert_port_good ho g.toValid)
  refine total_le_iff.mpr fun w hw ↦ ?_
  have hwt := hw.roll_legal h.legal ht
  have E (i) : allSafe c (K.insert o (y i) Z).osc noPenalty (roll w T) ∧
      P * c.frame.quote c.reader (K.insert o (y i) Z).osc (roll w T) ≤
        (total c P K (roll w T)).shift (cutPrice c.frame r) := by
    obtain ⟨good,k,time,rate⟩ := ends i
    rw [←(hp.par i).price]
    exact at_end k h ho good ((hp.par i).strict hlt)
      (time.symm ▸ live) (by rw [time,rate]; exact hs) hwt
  have le := slide_le hp ho (d := noPenalty) rfl
    (safe g.toValid (ins_legal h g hwt) _) (fun i ↦ (E i).1)
  refine (mul_le_mul_right le P).trans ?_
  rw [Probe.mul_iSup]
  exact (iSup_le fun i ↦ (E i).2).trans (Probe.shift_mono (total_roll_le hw) le_rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
