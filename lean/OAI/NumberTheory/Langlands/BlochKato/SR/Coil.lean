module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Solar
public import OAI.NumberTheory.Langlands.BlochKato.SR.Trestle

/-!
# Ladder with spaced colors

Wiring of the coils: on rung j the exponent is d(j+1),
and the coil entry uses incidence with a constant
pick of the binomial coefficient times the Tate incidence.
Every pitch is allowed in this wiring; only the estimates
of transformed matrices use narrow pitch bands.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open _root_.Matrix

namespace Ladder

lemma coils_vec {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] {t}
    (c : Fin t → R) (x : ι → R) (j : Fin t) (i : ι) :
    (coils c *ᵥ x) ⟨j,i⟩ = c j * x i := by
  simp [mulVec,coils,dotProduct]

lemma rung {ι R : Type} [DecidableEq ι] [Ring R] {t}
    (c : Fin t → R) (j : Fin t) :
    (coils (ι := ι) c).submatrix (Sigma.mk j) id = c j • 1 := by
  ext i k
  simp [coils,Matrix.one_apply]

end Ladder

/-- Layout for the twist train. -/
structure Rotor (T : Screen B S) where
  t : ℕ
  room : B.d ≤ T.top
  range : B.d*t ≤ T.top

namespace Rotor
variable (R : Rotor T) (o : Bool)

abbrev power (j : Fin R.t) := B.d*(j.val+1)

lemma fits (j) : R.power j ∈ Set.Icc B.d T.top :=
  ⟨Nat.le_mul_of_pos_right _ (by omega), (Nat.mul_le_mul_left _ j.isLt).trans R.range⟩

abbrev shade (j) := Shade.nat (R.power j) (R.fits j).2

abbrev rack (j) := portKit n o false (R.shade j) 0

abbrev rungs : T.R := kitOf (Rungs (Entries n) R.t)
  (.sigma fun j => (R.rack o j).stack)

abbrev allR := (T.bedPart o).sum (R.rungs o)

abbrev scalar (ξ) (i) (g) (j : Fin R.t) :=
  T.pick i (Ladder.coeff B.d ξ j) * T.twist i true (R.power j) g

abbrev cpx (ξ) (z : T.music.Time) :=
  Ladder.coilsAt R.t B.d (z.1.toAdd + ξ)

end Rotor

namespace Lantern
variable {I : Type} {U : UFrame I} (l : Lantern T U)

lemma sigma {α β : Type} {δ : α → Type} [Fintype β] [Fintype α] [∀ i, Fintype (δ i)]
    {a : Stack (Blocks n T.top) β} (b : ∀ i, Stack (Blocks n T.top) (δ i))
    {A : ∀ i, Matrix (Σ j, δ j) β (l.Letter i)} {M}
    (h : ∀ j, l.circuit a (b j)
      (fun i => (A i).submatrix (Sigma.mk j) id) (M.submatrix (Sigma.mk j) id)) :
    l.circuit a (.sigma b) A M := by
  rw [l.circuit.row_blocks]
  intro d hd
  obtain ⟨j,d,mem,rfl⟩ := Stack.mem_sigma.mp hd
  exact (l.circuit.row_blocks ..).mp (h j) d mem

namespace Timbre
variable {l} {o g z} (h : l.Timbre o g z) (R : Rotor T) (ξ : ℝ)
include h

lemma power (s) (j) :
    l.circuit (T.spotlight o s).stack (R.rack o j).stack
      (fun i => T.twist _ true (R.power j) (g i) • 1)
      ((Real.exp (-((R.power j:ℕ) : ℝ)*z.1.toAdd) : ℂ) • 1) := by
  have k := h.tate false (Shade.central _) (R.shade j) s 0
  have e : (R.shade j).val - (Shade.central T.top).val = ((R.power j:ℕ) : ℤ) := sub_zero _
  simp only [e,zpow_natCast,Units.val_pow_eq_pow_val,Int.cast_natCast] at k
  cases o <;> exact k

lemma spun (s) (j) :
    l.circuit (T.spotlight o s).stack (R.rack o j).stack
      (fun i => R.scalar ξ _ (g i) j • 1)
      (R.cpx ξ z j • 1) := by
  refine l.circuit.congr (l.circuit.mul
    (l.picked _ _ _ _ (tendsto_const_nhds (x := (Ladder.coeff B.d ξ j:ℂ))))
    (h.power R s j)) (Eventually.of_forall fun i => ?_) ?_
  · rw [Matrix.smul_mul,Matrix.one_mul,smul_smul]
  · rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,←Complex.ofReal_mul]
    simp only [Rotor.power,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Ladder.coeff_glow]
    rfl

lemma coils (s) :
    l.circuit (T.spotlight o s).stack (R.rungs o).stack
      (fun i => Ladder.coils (R.scalar ξ _ (g i)))
      (Ladder.coils (R.cpx ξ z)) := by
  apply l.sigma
  intro j
  simp only [Ladder.rung]
  exact h.spun R ξ _ j

lemma inv_center (s t) :
    l.circuit (T.spotlight (!o) s).stack (T.spotlight o t).stack
      (fun i => T.V _ (g i)⁻¹) (T.audio z⁻¹) := by
  have e := h.inv (Shade.central _) s t
  cases o <;> exact e

lemma mainA :
    l.circuit (T.spotlight o 1).stack (R.allR o).stack
      (fun i => Ladder.mainA (R.scalar ξ _ (g i))) (Ladder.mainA (R.cpx ξ z)) :=
  l.circuit.rows (l.circuit.neg (l.level _ _ _ _)) (h.coils R ξ _)

lemma mainB :
    l.circuit (T.spotlight (!o) 1).stack (R.allR o).stack
      (fun i => Ladder.mainB (R.scalar ξ _ (g i)) (T.V _ (g i)⁻¹))
      (Ladder.mainB (R.cpx ξ z) (T.audio z⁻¹)) :=
  l.circuit.rows (l.circuit.zero _ _) (l.circuit.mul (h.coils R ξ 1) (h.inv_center _ _))

end Timbre
end Lantern

lemma single_output {A : Lab finiteKit} {E F : Type}
    (p : E → F) (hp : Function.Injective p)
    {f : A → E} {g : A → F} (h : ∀ x, p (f x) = g x)
    (s) : Tone.single f s = Tone.single g s := by
  funext x y
  rw [←show (fun x => p (f x)) = g from funext h]
  unfold Tone.single
  by_cases e : f x = f y
  · rw [ite_eq_left e,ite_eq_left (congrArg p e)]
  · rw [ite_eq_right e,ite_eq_right (fun h => e (hp h))]

namespace Rotor
variable (R : Rotor T) (o : Bool) (ξ : ℝ)

abbrev reel (i) (g : T.Label i) : T.Trace i (R.allR o).ι :=
  fun y => Sum.elim 0 (Ladder.coils (R.scalar ξ i g) *ᵥ T.tilde i o g y)

abbrev sputter : Brush T (T.reg · (R.allR o)) :=
  fun i g => T.fire i (.refl _) (R.reel o ξ i g) 1

private def roll (i : T.I) :
    (Ladder (Entries n) R.t → T.Letter i) ≃ (Option (Fin R.t) → T.Block i) where
  toFun f j := match j with
    | none => f ∘ Sum.inl
    | some j => fun x => f (.inr ⟨j,x⟩)
  invFun f := Sum.elim (f none) (fun j => f (some j.1) j.2)
  left_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
  right_inv _ := funext fun | none => rfl | some _ => rfl

private lemma roll_add (i x y) : R.roll i (x+y) = R.roll i x + R.roll i y :=
  funext fun | none => rfl | some _ => rfl

lemma sputter_masked : (R.sputter o ξ).Masked o true (R.t+1) := by
  refine ⟨Option (Fin R.t),inferInstance,by simp,fun i =>
    ⟨_,fun j g y => R.roll i (R.reel o ξ i g y) j,(R.roll i).surjective,R.roll_add i,
      ?_,fun g => single_output _ (R.roll i).injective (fun x =>
        (R.roll_add i _ _).trans (add_comm ..)) 1⟩⟩
  rintro (_|j)
  · exact ⟨B.d,⟨le_rfl,R.room⟩,0,true,fun _ _ => by rw [zero_mul,zero_smul]; rfl⟩
  · exact ⟨_,R.fits j,_,true,fun _ _ => funext fun _ => Ladder.coils_vec ..⟩

lemma all_grain : grain n (R.allR o).ι = R.t+1 := by
  change grain n (Entries n ⊕ (Σ _ : Fin R.t, Entries n)) = _
  rw [grain_sum,T.entries_grain]
  suffices grain n (Σ _ : Fin R.t, Entries n) = R.t by rw [this,add_comm]
  have e := T.entries_grain
  unfold grain at *
  rw [Fintype.card_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,Nat.cast_mul,mul_left_comm,e,mul_one]

end Rotor

namespace Sky
variable (Y : Sky T) (R : Rotor T) (o : Bool)

abbrev finial : Briar Y.g (R.allR o) :=
  (Y.star o 0).patch.tack (.plain _ (R.rungs o))

abbrev liftTag (f) (w : Y.stage.FaceSpot f) : (Y.roof o w).TraceOf (R.allR o) :=
  (Y.roof o w).extra _ (Y.weft o w)

variable (ξ : ℝ) {r : Ribbon T.music} (v : Y.stage.FaceSpot (some r))

abbrev reelTag : (Y.roof o v).TraceOf (R.allR o) :=
  fun i => R.reel o ξ _ (Y.stage.poseNote r i)

lemma reel_score (s) :
    Y.reflected o v (R.sputter o ξ) s =
      (Y.roof o v).pay (.refl _) (Y.reelTag R o ξ v) s :=
  congrArg (Y.roof o v).score (funext fun _ => single_smul ..)

namespace Ignited
variable {Y} (h : Y.Ignited)
include h

lemma finial [Compression] [Hearing] :
    Y.Scorched o (Y.finial R o) (Y.liftTag R o) :=
  (h.solo_scorched _ (h.levels _)).tack _

lemma reel {z} (hz : Y.stage.Near r v z) :
    Y.Clearcast o v (Y.liftTag R o _ v) (Y.reelTag R o ξ v)
      (Ladder.mainA (R.cpx ξ z)) (Ladder.mainB (R.cpx ξ z) (T.audio z⁻¹)) := by
  have g := h.chord o hz
  refine ⟨_,_,g.mainA R ξ,g.mainB R ξ,Eventually.of_forall fun i y => ?_⟩
  simp only [Ladder.mainA,Ladder.mainB,fromRows_mulVec,neg_mulVec,one_mulVec,zero_mulVec]
  rw [reelTag,Rotor.reel,h.split_tilde o v,mulVec_add,mulVec_mulVec]
  funext k
  rcases k with (k|k)
  · exact (zero_sub _).trans (add_zero _).symm
  · exact (sub_zero _).trans (add_comm ..)

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
