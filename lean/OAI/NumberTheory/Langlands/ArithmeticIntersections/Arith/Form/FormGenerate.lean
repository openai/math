module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic

/-!
# Generation of lattices

Smallest form containing specified arrow images, given full form floor and ceiling.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac
variable {R : Arith} {P : R.G}

structure Dart (P : R.G) where
  src : R.G
  fee : Form src
  map : Mor src P

/-- Generation universal property with mandatory floor. -/
structure DartSpans (F : Form P) {ι : Sort*} (d : ι → Dart P) (L : Form P) : Prop where
  floor : F ≤ L
  mem (i) : (d i).fee.Integral L (d i).map
  test {Q : R.G} {M : Form Q} {f : Mor P Q} :
    F.Integral M f → (∀ i, (d i).fee.Integral M ((d i).map ≫ₐ f)) → L.Integral M f

variable {F L : Form P} {ι : Sort*} {d : ι → Dart P}

theorem DartSpans.le (s : DartSpans F d L) {U : Form P} (a : F ≤ U)
    (h : ∀ i, (d i).fee.Integral U (d i).map) : L ≤ U :=
  (le_iff ..).mpr (s.test ((le_iff ..).mp a) (by simpa))

theorem DartSpans.unique (s : DartSpans F d L) {M : Form P} (t : DartSpans F d M) : L = M :=
  le_antisymm (s.le t.floor t.mem) (t.le s.floor s.mem)


private theorem exists_of_monic {Q : R.G} (M : Form Q) (i : Mor P Q) (hi : i.Monic)
    (hr : M.Rational i.range) :
    ∃ K : Form P, ∀ {Z} (N : Form Z) (g : Mor Z P), N.Integral K g ↔ N.Integral M (g ≫ₐ i) := by
  let A := M.rep
  let S := A.sat i.range
  let B := A.sub S i hi hr.fiber_sat
  have e : B.map A S.incl = i := A.sub_map ..
  refine ⟨B.form, fun {Z} N g => ?_⟩
  nth_rw 1 [← N.form_rep]
  rw [Bundle.integral_form]
  refine ⟨fun h => h.seq ⟨_,e⟩, ?_⟩
  change N.rep.Integral A (g ≫ₐ i) → _
  rintro ⟨j, z⟩
  obtain ⟨k,rfl⟩ := S.incl_monic.exists_lift j (by
    rw [Sb.range_incl]
    refine hr.le_sat_iff.mpr ?_
    rw [Bundle.fiber_range N.rep A,z]
    exact Mor.range_seq_le ..)
  exact ⟨k,hi.cancel.mp (by rwa [Bundle.map_seq _ B,e] at z)⟩

/-- Strong domain of definition exists if defined somewhere. -/
theorem exists_strongDomain {Q : R.G} (hle : F ≤ L) {M : Form Q} {f : Mor P Q}
    (hp : F.Integral M f) :
    ∃ K : Form P, ∀ {Z} (N : Form Z) (g : Mor Z P),
      N.Integral K g ↔ N.Integral L g ∧ N.Integral M (g ≫ₐ f) := by
  have r := pole_lt_top.mp (pole_lt_of_integral hle hp)
  rw [← bip.range_graph] at r
  obtain ⟨K, h⟩ := exists_of_monic _ _ (bip.monic_graph _) r
  refine ⟨K, fun {Z} N g => ?_⟩
  rw [h,integral_to_bip_iff]; simp

theorem exists_spans [R.Complete] (hle : F ≤ L)
    (hp : ∀ i, (d i).fee.Integral L (d i).map) :
    ∃ K, DartSpans F d K := by
  let A := L.rep
  have low : F ≤ A.form := hle.trans_eq L.form_rep.symm
  let S := A.shadow F
  have : IsTorsion S.quot := (A.fiber_eq_top _).mp (A.fiber_shadow low)
  have draw i : (d i).fee.rep.Integral A (d i).map := hp i
  let X i := (draw i).lift.range
  let T := S.proj.pull (⨆ i, S.proj.push (X i))
  have g : S ≤ T := S.ker_proj.ge.trans (Mor.ker_le_pull ..)
  obtain ⟨K,b,k⟩ := A.exists_shadow T (top_unique
    ((A.fiber_shadow low).ge.trans (A.monotone_fiber g)))
  have iff (i) (M : Form P) (m : M ≤ A.form) :
      X i ≤ A.shadow M ↔ (d i).fee.Integral M (d i).map := by
    simpa only [Bundle.Integral.map_lift] using!
      A.range_le_shadow_iff m (d i).fee.rep (draw i).lift
  have fk : F ≤ K := (A.shadow_le_shadow low b).mp (k.ge.trans' g)
  have drawn i : (d i).fee.Integral K (d i).map :=
    (iff i K b).mp (k.ge.trans' ((Mor.push_le_iff ..).mp (le_iSup (fun i => S.proj.push (X i)) i)))
  refine ⟨K,fk,drawn,?_⟩
  intro Q M f p h
  obtain ⟨D,dh⟩ := exists_strongDomain hle p
  have key (N : Form P) : N ≤ D ↔ N ≤ L ∧ N.Integral M f := by
    rw [le_iff,dh, Mor.aid_seq,le_iff]
  have dlow := (key F).mpr ⟨hle,p⟩
  have dtop : D ≤ A.form := ((key D).mp le_rfl).1.trans_eq L.form_rep.symm
  suffices u : A.shadow K ≤ A.shadow D from ((key K).mp ((A.shadow_le_shadow b dtop).mp u)).2
  have s : S ≤ A.shadow D := (A.shadow_le_shadow low dtop).mpr dlow
  have v : T ≤ S.proj.pull (S.proj.push (A.shadow D)) := S.proj.pull_mono
    (iSup_le fun i => S.proj.push_mono ((iff i _ dtop).mpr ((dh ..).mpr ⟨hp i,h i⟩)))
  rwa [Mor.pull_push,S.ker_proj,sup_eq_left.mpr s,←k] at v

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
