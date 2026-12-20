module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.DigitBasis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Pack
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Veil

/-!
# Outer transfer

Given a neutral pre-push bundle, construct a post-push bundle with
horizontal subspaces matching under the digit chart. This folds into
the fixed-width band.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}


open Scheme Panel Jet Board

variable (P : Panel k d)
variable {R : ℕ} [NeZero R] {n : ℕ}
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Matching horizontal subspaces. -/
def Stitch (E : (P.D (R*n)).TB I) (F : (P.D n).TB (Digit R × I)) : Prop :=
  ∀ b w x, splitBand R n w x ∈ P.horSide (digitMargin R b) w F ↔
    x ∈ horiz P ((R:ℤ)*b) (R*w) E

structure Transfer (U : P.Tilt R) (E : (P.D (R*n)).TB I)
    (F : (P.D n).TB (Digit R × I)) : Prop where
  pushed : Pushed (U.totalD n) E F
  stitch : Stitch P E F
  more (T) : Stitch P (P.more (R*T) E) (P.more T F)

omit [IsAlgClosed k] [Fintype I] [DecidableEq I] in
lemma splitBand_lamp (w) (x : I → Band k (Mark d) (R*n) (R*w)) (c) :
    splitBand R n w ((lamp c : Band k (Mark d) (R*n) (R*w)) • x) =
      (lamp c : Band k (Mark d) n w) • splitBand R n w x := by
  rw [← splitBand_smul, lamp,lamp,boost_cn]

variable {E : (P.D (R*n)).TB I} {F : (P.D n).TB (Digit R × I)}

variable {P} in
lemma Stitch.detect (h : Stitch P E F) {b w : ℕ}
    (hd : P.WDetect (digitMargin R b) w F) {x}
    (hx : x ∈ horiz P ((R:ℤ)*b) (R*w) E)
    (hz : (lamp .W : Band k (Mark d) (R*n) (R*w)) • x = 0) : x = 0 := by
  obtain ⟨z,mz,iz,ez⟩ := mem_horSide.mp ((h b w x).mpr hx)
  have := splitBand_lamp w x .W
  rw [hz,map_zero, ← ez] at this
  have e := hd z mz iz (fun i ↦ congrFun this.symm i)
  apply (splitBand R n w).injective
  rw [← ez,e,map_zero,map_zero]

private lemma stitch_of_mer (h : ∀ z, z ∈ P.mer F ↔ pack R z ∈ P.mer E) :
    Stitch P E F := by
  intro b w x
  rw [horiz, mem_horSide, mem_horSide]
  constructor
  · rintro ⟨z,mz,iz,ez⟩
    exact ⟨pack R z, (h z).mp mz, (pack_inside R b).mpr iz,
      (splitBand R n w).injective (by rw [splitBand_tip,ez])⟩
  · rintro ⟨y,my,iy,rfl⟩
    obtain ⟨z,rfl⟩ := (pack R (n := n)).surjective y
    exact ⟨z, (h z).mpr my, (pack_inside R b).mp iy, (splitBand_tip ..).symm⟩

variable [ExpansionLaw]

private def Presentation (a : ℕ) (E : (P.D n).TB I) (z : I → Jet k (Mark d) n) : Prop :=
  ∃ r, (P.more (2*a) E).Reg r ∧
    (fun i ↦ P.expn n (r i)) = (prodAxis ^ a : Jet k (Mark d) n) • z

private lemma mer_cofinal (r : ℕ) (hr : 0 < r) (E : (P.D n).TB I) (z : I → Jet k (Mark d) n) :
    z ∈ P.mer E ↔ ∃ a, Presentation P (r*a) E z := by
  constructor
  · intro hz
    obtain ⟨a,h⟩ := Filter.eventually_atTop.1 (P.eventually_of_mer hz)
    obtain ⟨s,hs,e⟩ := h (r*a) (Nat.le_mul_of_pos_left _ hr)
    exact ⟨a,s,hs,funext e⟩
  · rintro ⟨a,s,hs,e⟩
    exact P.mem_mer_iff.mpr ⟨_,s,hs,fun i ↦ congrFun e i⟩

private lemma stitch_of_present
    (h : ∀ z a, Presentation P a F z ↔ Presentation P (R*a) E (pack R z)) :
    Stitch P E F := by
  apply stitch_of_mer
  intro z
  rw [mer_cofinal P 1 (by decide), mer_cofinal P R (NeZero.pos _)]
  exact exists_congr (fun a ↦ by rw [one_mul,h])

omit [IsAlgClosed k] [ExpansionLaw] in
lemma more_add (E : (P.D n).TB I) (a b) :
    P.more (a+b) E = P.more b (P.more a E) := by
  unfold more; rw [TB.twist_twist,pow_add]

omit [IsAlgClosed k] [ExpansionLaw] in
lemma more_zero (E : (P.D n).TB I) : P.more 0 E = E := by simp [more]

lemma exists_transfer [PushLaw] (U : P.Tilt R) (o : U.Over) (hn : 0 < n)
    (he : E.Neutral) : ∃ F, Transfer P U E F := by
  have := noetherian_D P n
  have := U.totalD_finite n
  have := U.totalD_flat n
  obtain ⟨b,hb,exp⟩ := digit_basis P U o hn
  obtain ⟨F,push,reg⟩ := PushLaw.push _ (rank_totalD P U) hb he
  let act (v : Digit R × I → (P.D n).R0) (i : I) :=
    unbase (U.totalD n) b (fun j ↦ v (j,i))
  have surj : Function.Surjective act := by
    intro r
    choose v hv using fun i ↦ hb.2 (r i)
    exact ⟨fun u ↦ v u.2 u.1, funext hv⟩
  have ex (v) : pack R (fun j ↦ P.expn n (v j)) =
      (fun i ↦ P.expn (R*n) (act v i)) := by
    funext i
    rw [pack_apply]
    exact (exp (fun j ↦ v (j,i))).symm
  have charge (a) (v) : (P.more a F).Reg v ↔ (P.more (R*a) E).Reg (act v) := by
    rw [more,reg,map_pow,U.onD_line,← pow_mul]

  have eq := U.inflate_prodAxis (n := n) o le_rfl
  rw [inflate_full] at eq
  have stitch (T) : Stitch P (P.more (R*T) E) (P.more T F) := by
    apply stitch_of_present
    intro z a
    unfold Presentation
    rw [← more_add, ← more_add]
    rw [surj.exists]
    exact exists_congr fun v ↦ by
      rw [charge, Nat.mul_add, Nat.mul_left_comm R 2,
        ← (pack R).injective.eq_iff, pack_smul, ex, map_pow,eq, ← pow_mul]
  exact ⟨F,push,by simpa only [mul_zero,more_zero] using stitch 0, stitch⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
