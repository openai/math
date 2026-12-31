module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Plays.Noon
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Mast
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dawn.Apogee
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Ribbon

/-!
# Rectangle launch
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Studio.Fabric Studio.Fabric.Op

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}


variable {U P X : Hull E I K} {D ι : Type} [Fintype D] [Fintype ι]
variable {p : Panel K} {S : Finset (Place ℚ)} {π : I.Blocks}
variable {m : Dock U P X} {mp : Roll P.F (D × ι)} {mx : Roll X.F (D × ι)}
variable {w : Wind ι} {x y : ℕ} {G H : HS I K} {d e : HD I K}

open HB (natScale cubeFee)
open scoped Studio.RowGrowth Studio.Slices

variable [DecidableEq D] [DecidableEq ι]

local notation "key" T => (HP.stamp T cubeFee : HP I K)

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

theorem key_laid (S : Finset (Place ℚ)) : Laid I.all (key S) := by ultra; simp

private abbrev token : HB I := cubeFee ^ 2 * natScale ^ 3

private theorem token_nn : 0 ≤ (token : HB I) :=
  mul_nonneg (pow_nonneg HB.cubeFee_nonneg _) (pow_nonneg HB.natScale_nonneg _)

private theorem token_two : token + (token : HB I) ≤ cubeFee := by
  rw [← two_mul]
  unfold token
  row_growth []

theorem cube_payment : cubeFee ^ 2 * natScale ^ 3 ≤ (cubeFee : HB I) :=
  (le_add_of_nonneg_right token_nn).trans token_two

private theorem token_laid : Laid I.all (HP.stamp S token : HP I K) := by
  unfold token; ultra; simp

private theorem token_mark (x : ℕ) :
    mark x (HP.stamp S token) + mark x (HP.stamp S token) ≤ (mark x (key S) : HD I K) := by
  rw [← map_add, ← HP.stamp_add]
  exact mark_le_mark.mpr (HP.stamp_mono S token_two)
end

/-- Criterion to obtain the mast. -/
structure Launch (p : Panel K) (S : Finset (Place ℚ)) (π : I.Blocks)
    (m : Dock U P X) (mp : Roll P.F (D × ι)) (mx : Roll X.F (D × ι)) (w : Wind ι) : Prop
    extends Singing p S m mp mx w where
  ok : p.OK
  out (v) : Place.infinite v ∈ S
  long : LongBlocks π
  glide : mx.Glides (Envoy S)
  sample {x y : ℕ} {G : HS I K} : x ≠ y → Sample p.P G →
    ∃ (q : ℕ) (_inst : Fact q.Prime) (r : Rotor K q (D × ι)), ∃ l dial,
      Plays (X := X) p dial l r x y (HP.stamp S cubeFee) G (mx.move x y G _)

namespace Launch

variable (L : Launch p S π m mp mx w)
include L

local notation "W" => Bed.w (p.bed I)

omit L [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem deep (ok : p.OK) (y : ℕ) :
    slack ≤ (p.bed I).b y := by
  change slack ≤ HB.const I (p.b y)
  exact (slack_small.trans_nano (by simpa using HB.nano_const (I := I.idx) 1 (ok y))).le

omit L [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem dawn (ok : p.OK) (a : Angle p x y (natScale^20) ∅ d)
    (hx : 1 ≤ W d x) : Dawn p d y where
  rect := a.unary
  cold := by rw [a.cool,neg_neg]; exact slack_nonneg.trans (deep ok _)
  high i hi := by
    by_cases he : i = x
    · subst i; exact zero_le_one.trans hx
    exact a.watch he hi.symm (by simp)
  low i := (a.bound i).mono (le_abs_self _) le_rfl
  enough := (a.bound y).mono (neg_le_abs _) le_rfl

theorem stirs (ne : x ≠ y) (g : Sample p.P G) :
    X.Stirring (mx.move x y G (mark x (key S))) := by
  intro f
  exact L.xs ((g.pencil π).envoy ne cube_payment)
    (Laid.of_all g.flat _) (((key_laid S).of_all _).mark _)

variable [ForestTheorem]
local notation "rack" => standard p S π m mp mx x y

theorem epic (ne : x ≠ y) (a : Angle p x y (natScale^20) ∅ d)
    (hx : 1 ≤ W d x) (g : Sample p.P G) :
    (rack).Epic G ∅ d 1 := by
  obtain ⟨q,inst,r,l,dial,plays⟩ := L.sample ne g
  have z := dawn L.ok a hx
  refine plays.burst L.ok (L.stirs ne g) (key_laid S) L.nat.xTuned L.nat.xWin a.laid
    L.long z (slack_small.le.trans hx) ?_
  intro A ha aw

  have z' := z.sub ne.symm (by simpa using HP.width_mono ha)
    (aw.trans_le (sub_le_self _ slack_nonneg))
  rw [add_sub_right_comm, sub_right_comm]
  exact z'.pallet L.nat.xUse ne (g.pencil π) S (by simp [Bed.w_sub,aw]) 1 (by decide)

private theorem loud (ne : x ≠ y) (a : Angle p x y (natScale^20) ∅ d)
    (hx : 1 ≤ W d x) (h : Sample p.P H) :
    X.Loud (Rotor.dCount (mx.move y x H (mark y (key S)))) ∅ d 1 := by
  obtain ⟨q,inst,r,l,dial,plays⟩ := L.sample ne.symm h
  have z := dawn L.ok a hx
  refine plays.loud L.ok (L.stirs ne.symm h) (key_laid S) L.nat.xTuned L.nat.xWin a.laid
    L.long z (by simpa [a.cool] using deep L.ok y (I := I)) ?_
  intro A ha aw
  have z' := z.add (by simpa using HP.width_mono ha)
    (aw.trans_le (sub_le_self _ slack_nonneg))
  exact z'.post L.nat.xUse ne.symm (h.pencil π) S (by simp [Bed.w_add,aw]) 0 (by decide)

omit L [Stabilizers K] [SecondCountableTopology K] [HasContact K] [ForestTheorem] in
private theorem regular (F : Fabric E.R (HD I K)) {a : HD I K} (ha : 0 ≤ a) :
    F.Reg {a} := by
  rintro _ rfl t sub ht
  have : t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hi => ht (by
    obtain rfl := Set.mem_singleton_iff.mp (sub hi); exact hi)
  subst t
  exact F.monic_empty ha

variable [HitchAPI K]

theorem detect (ne : x ≠ y) (a : Angle p x y 1 ∅ d)
    (hx : 1 ≤ W d x) (h : Sample p.P H) :
    ((rack).Connect ∅ d 1 ∧ (rack).Ports ∅ d 1) ∧
    Tie E (P.dot ∅ d 1) (X.dot ∅ d 1) ∧
    ∃ b e, ∃ de : d+b ≤ e,
      Envoy S y x H b ∧ Pier (E := E) p.Use {seam y x H} e 1 ∧
      X.Clear (Rotor.dCount (mx.move y x H b)) (Set.empty_subset _) de 1 ∧
      ∀ v w', (v,w') ∈ (rack).gamma ∅ d 1 → ∀ j, m.Pair
        (P.ping (Rotor.dCount (mp.move y x H b)) (Set.empty_subset _) de 1 v j)
        (X.ping (Rotor.dCount (mx.move y x H b)) (Set.empty_subset _) de 1 w' j) := by
  have a' := a.mono one_enough
  have z := dawn L.ok a' hx
  have cold : slack ≤ -(W d y) := by rw [a.cool,neg_neg]; exact deep L.ok y
  have tie := z.tie L.ok L.nat.pUse L.nat.xUse L.nat.pWin L.nat.xWin
    (fun i => (a.bound i).mono (le_abs_self _) le_rfl)
    ((a.bound y).mono (neg_le_abs _) le_rfl)
  have pe := h.pencil π
  let b : HD I K := mark y (HP.stamp S token)
  have ev : Envoy S y x H b := pe.envoy ne.symm le_rfl
  have b2 := token_mark (I := I) (K := K) (S := S) y
  have one : b ≤ mark y (key S) := (le_add_of_nonneg_right ev.fee_nonneg).trans b2
  have lb : Laid I.all b := token_laid.mark _
  have lh : Laid I.all H := h.flat
  have le := a.laid.add ((key_laid S).mark y)
  let fp := Rotor.dCount (mp.move y x H b)
  let fx := Rotor.dCount (mx.move y x H b)
  have sub : (∅ : Set (HD I K)) ⊆ {seam y x H} := Set.empty_subset _
  have spread : Spread I.all {seam y x H} := .singleton (lh.seam ..)
  have de := add_le_add_right one d
  have clear : X.Clear fx sub de 1 :=
    Hull.clear_glide L.glide ev (pe.envoy ne.symm cube_payment) one (L.loud ne a' hx h)
  have top : Pier (E := E) p.Use {seam y x H} (d+mark y (key S)) 1 :=
    ⟨Set.finite_singleton _, fun F u =>
      ⟨regular _ (seam_nonneg h.nonneg), z.post u ne.symm pe S cold⟩⟩
  have stp : ∀ j k, (fp j k).Stirs P.spin P.spin I.τ :=
    fun _ _ => L.ps ev (lh.of_all _) (lb.of_all _) _ _
  have stx : ∀ j k, (fx j k).Stirs X.spin X.spin I.τ :=
    fun _ _ => L.xs ev (lh.of_all _) (lb.of_all _) _ _
  have hook : ∀ G, (rack).allowed G → Rack.Hook m p.Use
      ((rack).gmP G) ((rack).gmX G) fp fx ∅ π de 1 := by
    intro G hg
    change Pencil π p.P G at hg
    have lg : Laid π.ν G := hg.flat
    have c : Rim p S π x y G H (mark x (key S)) b b {seam x y G, seam y x H} :=
      ⟨hg.envoy ne cube_payment, ev, ev.fee_nonneg,
        hg.hitch pe ne L.out L.long le_rfl,
        lg,lh.of_all _,((key_laid S).mark _).of_all _,lb.of_all _,
        Set.mem_insert .., by simp,
        .insert (lg.seam ..) (.singleton ((lh.of_all _).seam ..))⟩
    refine c.hook L.toSinging (a.laid.of_all _) (le.of_all _) ?_ _ _
    rw [add_assoc]; exact add_le_add_right b2 d
  refine ⟨(rack).ignite (A := H) L.nat.toRocks sub de spread a.laid le stp stx hook
    pe .empty tie ?_ top (L.epic ne a' hx h) clear,
    tie, b, _, de, ev, top, clear, fun _ _ =>
      (rack).pings L.nat.toRocks sub de spread a.laid le stp stx hook⟩
  rw [show insert ((rack).cut H) ∅ = {(rack).cut H} by simp]
  exact ⟨Set.finite_singleton _, fun F u =>
    ⟨regular _ (seam_nonneg h.nonneg), z.pallet u ne pe S (slack_small.le.trans hx)⟩⟩

theorem connect (ne : x ≠ y) (a : Angle p x y 1 ∅ d)
    (hx : 1 ≤ W d x) (h : Sample p.P H) :
    (rack).Connect ∅ d 1 ∧ (rack).Ports ∅ d 1 :=
  (L.detect ne a hx h).1

end Launch
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
