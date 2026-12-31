module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Rime
import OAI.NumberTheory.Langlands.BlochKato.Cal.Saturation
import OAI.NumberTheory.Langlands.BlochKato.Cal.Complement
import OAI.NumberTheory.Langlands.BlochKato.SR.Rays

/-!
# The cooling brushes for Lit

Constant inclusions and either sign graph have the literal
representatives on the word alphabet.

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

section
variable {I J F R : Type} [CommRing R] [Fintype F] {A : Matrix I F R} {B : Matrix J F R}

lemma into_rows_left (h : Into A) : Into (fromRows A B) := by
  intro v w e
  rw [fromRows_mulVec,fromRows_mulVec] at e
  exact h (funext fun i => congrFun e (.inl i))

lemma into_rows_right (h : Into B) : Into (fromRows A B) := by
  intro v w e
  rw [fromRows_mulVec,fromRows_mulVec] at e
  exact h (funext fun i => congrFun e (.inr i))

end

lemma grain_sum (n : ℕ) (I J : Type) [Fintype I] [Fintype J] :
    grain n (I ⊕ J) = grain n I + grain n J := by
  simp [grain,mul_add]

namespace Screen
variable (T : Screen B S) (o : Bool)

include T in
lemma pair_grain : grain n (PairIx (Entries n)) = 2 := by
  rw [grain_sum,T.entries_grain]; norm_num

lemma table_size : T.size (T.table o) = mass n m + 4 := by
  change _ + grain n (PairIx (Entries n) ⊕ _) = _
  rw [grain_sum,T.pair_grain]; norm_num
end Screen

namespace Sky.Ignited
variable [Hearing] [Compression] {Y : Sky T} (h : Y.Ignited) (o : Bool)
include h

lemma second : (h.platform o).Cold (secondCol _) 1 := by
  rw [←T.entries_grain]
  refine h.cold_of_wire o (T.bedPart (!o)).stack
    (fun _ => fromRows (fromRows 0 1) 0)
    (fun _ => into_rows_left (into_fromRows_one _))
    (into_rows_left (into_fromRows_one _)) ?_
  intro r w
  let c := (Y.roof o w).circuit
  exact c.rows (c.rows (c.zero _ _) (c.id _)) (c.zero _ _)

lemma aux : (h.platform o).Cold (auxCol _) 1 := by
  rw [←T.entries_grain]
  refine h.cold_of_wire o (T.bedPart o).stack
    (fun _ => fromRows 0 (fromRows 1 0))
    (fun _ => into_rows_right (into_rows_left into_one))
    (into_rows_right (into_rows_left into_one)) ?_
  intro r w
  let c := (Y.roof o w).circuit
  exact c.rows (c.zero _ _) (c.rows (c.id _) (c.zero _ _))

lemma graph (b : Bool) : (h.platform o).Cold (graphCol _ b) 2 := by
  rw [←T.pair_grain]
  refine h.cold_of_wire o (T.pit o).stack
    (fun _ => fromRows 1 (if b then -1 else 1))
    (fun _ => into_rows_left into_one)
    (into_rows_left into_one) ?_
  intro r w
  let c := (Y.roof o w).circuit
  cases b
  · exact c.rows (c.id _) (c.id _)
  · exact c.rows (c.id _) (c.neg (c.id _))

lemma lit (g : (h.platform o).Warm) : (h.platform o).Lit :=
  ⟨g,h.second o,h.aux o,h.graph o,fun w _ hz => h.sunny o w hz,(T.table_size o).le⟩

end Sky.Ignited
end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Heating rows by complements

Reaction on an activated marker uses Dock; if a particular
reading is already in the span of the marker port via a
surjective wire with wired column complement, one gets full
heating saturation instead.

-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open Probability.Langlands.Cov _root_.Matrix

namespace Kiln
variable {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)}
    (p : Kiln T U G) {q : Briar G a}
    {E F : Type} [Fintype E] [Fintype F]
    (d : p.TraceOf a) (A : ∀ i, Matrix E a.ι (p.Letter i))

abbrev toast (s : ℝ) : Probes (p.reg a) :=
  fun i => Cal.heat (p.port d i) (A i) s

variable {p d A}

lemma Valid.toast (h : p.Valid) (v : ∀ i, On (A i)) {s : ℝ} (hs : 0 ≤ s) :
    p.Dose (p.toast d A s) (s*s*grain n E) := by
  intro i
  rw [←h.rate i]
  exact (v i).beam _ hs hs

namespace Fired
variable [Hearing] (h : p.Fired q d)
    {c : Stack (Blocks n T.top) F}
    {M : Matrix E a.ι ℂ} {D N} (k : p.circuit c a.stack D N)
    (v : ∀ i, Complement (A i) (D i)) (z : Complement M N)
    (x : G.X (.nil _)) {s : ℝ} (hs : 0 ≤ s)
include h k v z

lemma hotSat : SatHot (p.ink q x) (p.port d) A M :=
  (h.columns k (fun i => (v i).into) z.into x).to_hot (h.law x) h.rate
    (Eventually.of_forall v) z (h.single_heat x)

include hs

lemma hotSlope (Q) {r} (hr : 0 ≤ r) :
    let f := fun P => p.score (p.toast d A s) (q.inflate x P)
    s*r*grain n E ≤ f (hot Q M r) - f Q := by
  have e := (satHot_iff ..).mp (h.hotSat k v z x) s hs Q r hr
  change _ ≤ p.ink q x (p.toast d A s) _ - p.ink q x (p.toast d A s) _ at e
  rw [h.ink_sub (h.valid.toast (fun i => (v i).onto) hs).calm,le_div_iff₀ h.rate.pos] at e
  exact le_trans (le_of_eq (by unfold grain; ring)) e

lemma hotSlopes (Q) {r} (hr : 0 ≤ r) :
    let f := fun P => p.score (p.toast d A s) (q.inflate x P)
    s * (2*r*grain n E) ≤ f (hot Q M r) - f (hot Q M (-r)) := by
  refine le_trans ?_ (h.double x _ (dist_hot_sq Q M)
    (h.valid.toast (fun i => (v i).onto) hs) r)
  simp only [hot_zero]
  linear_combination 2*(h.hotSlope k v z x hs Q hr)

end Fired
end Kiln

namespace Arc
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R)

abbrev row : Matrix ι (FullIx ι) R :=
  fromCols (fromCols M 1) 0

abbrev ker : Matrix (FullIx ι) (ι ⊕ PairIx ι) R :=
  fromRows (fromRows (fromCols 1 0) (fromCols (-M) 0)) (fromCols 0 1)

lemma read (x) :
    row M *ᵥ x = M *ᵥ x ∘ Sum.inl ∘ Sum.inl + x ∘ Sum.inl ∘ Sum.inr := by
  rw [row,fromCols_mulVec,zero_mulVec,add_zero,fromCols_mulVec,one_mulVec]
  rfl

lemma comp : Complement (row M) (ker M) where
  onto := by
    intro x
    refine ⟨Sum.elim (Sum.elim 0 x) 0, ?_⟩
    rw [read]; change M *ᵥ 0 + x = x; simp
  into := by
    intro x y e
    simp only [ker,fromRows_mulVec,fromCols_mulVec,one_mulVec,zero_mulVec,zero_add,add_zero] at e
    funext i
    rcases i with (i|i)
    · exact congrFun e (.inl (.inl i))
    · exact congrFun e (.inr i)
  dim := by simp [FullIx,PairIx,add_assoc]
  mul := by
    rw [row,ker,fromCols_mul_fromRows,Matrix.zero_mul,add_zero,
      fromCols_mul_fromRows,mul_fromCols,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero]
    ext i (j|j) <;> simp

end Arc

namespace Lantern.Timbre
variable {I : Type} {U : UFrame I} {l : Lantern T U}
    {g : ∀ i, T.Label (l.i i)} {z : T.music.Time} {o : Bool}

lemma center (h : l.Timbre o g z) (s t) :
    l.circuit (centerKit n _ o s).stack (centerKit n _ (!o) t).stack
      (fun i => T.V _ (g i)) (T.audio z) := by
  have e := h.op (Shade.central _) s t
  cases o <;> exact e

lemma kernel (h : l.Timbre o g z) :
    l.circuit ((T.bedPart o).sum (T.pit o)).stack (T.table o).stack
      (fun i => Arc.ker (T.V _ (g i))) (Arc.ker (T.audio z)) := by
  let c := l.circuit
  exact c.rows (c.rows (c.cols (c.id _) (c.zero _ _))
      (c.cols (c.neg (h.center _ _)) (c.zero _ _)))
    (c.cols (c.zero _ _) (c.id _))

end Lantern.Timbre
end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Relative heating on the activated main stage

Use the price-eligible bare brush with marker masks V,1.
On the swatch port, at a roof this brush is literally
heating on the row with coefficients V,1; its complementary
column is wired.

-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open _root_.Matrix

lemma single_smul {A : Lab finiteKit} {I : Type} (f : A → I) (s : ℝ) :
    s • Tone.single f 1 = Tone.single f s := by
  funext x y; simp [Tone.single]

namespace Screen
variable (T : Screen B S) (o : Bool)

abbrev naked (i : T.I) (g) (x : T.reg i (T.table o)) :=
  T.O i o g x.1 + x.2 ∘ Sum.inl ∘ Sum.inr + T.V i g *ᵥ x.2 ∘ Sum.inl ∘ Sum.inl

abbrev nude : Brush T (T.reg · (T.table o)) :=
  fun i g => Tone.single (A := (T.reg i (T.table o)).lab) (T.naked o i g) 1

lemma bare : (T.nude o).Bare o :=
  fun _ => ⟨(· ∘ Sum.inl ∘ Sum.inr),(· ∘ Sum.inl ∘ Sum.inl),
    fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

end Screen

namespace Sky.Ignited

open Analysis.Langlands

variable {Y : Sky T} (h : Y.Ignited) (o : Bool) {r : Ribbon T.music}
    (v : Y.stage.FaceSpot (some r))
include h

lemma split_O (i) (y) :
    T.O _ o (Y.stage.poseNote r i) y =
      Y.warp o v i y + T.V _ (Y.stage.poseNote r i) *ᵥ Y.weft o v i y :=
  (h.toStable.stage.venue i.1).splits_O _ o
    (((Y.stage.A i.1).window (some r)).idx _ i.2) i.2 y

lemma split_tilde (i) (y) :
    T.tilde _ o (Y.stage.poseNote r i) y =
      T.V _ (Y.stage.poseNote r i)⁻¹ *ᵥ Y.warp o v i y + Y.weft o v i y :=
  (h.toStable.stage.venue i.1).splits_tilde _ o
    (((Y.stage.A i.1).window (some r)).idx _ i.2) i.2 y

private lemma arc (i) (x) :
    T.naked o _ (Y.stage.poseNote r i) x =
      Arc.row (T.V _ (Y.stage.poseNote r i)) *ᵥ ((Y.roof o v).port (Y.swatch o v) i).read x := by
  rw [Screen.naked,h.split_O o v,Arc.read]
  change _ = _ *ᵥ (Y.weft o v i x.1 + x.2 ∘ Sum.inl ∘ Sum.inl) +
    (Y.warp o v i x.1 + x.2 ∘ Sum.inl ∘ Sum.inr)
  rw [mulVec_add]; abel

private lemma glaze (s) :
    Y.reflected o v (T.nude o) s = (Y.roof o v).score
      ((Y.roof o v).toast (Y.swatch o v)
        (fun i => Arc.row (T.V _ (Y.stage.poseNote r i))) s) := by
  unfold reflected
  refine congrArg _ (funext fun i => ?_)
  change s • T.nude o _ (Y.stage.poseNote r i) = _
  rw [Screen.nude,funext (h.arc o v i)]
  exact single_smul _ _

variable [Hearing] [Compression]

lemma warmPort : (h.platform o).Warm := by
  refine ⟨_,T.bare o,?_⟩
  intro w z hz x Q t ht u hu
  obtain ⟨r,v,E⟩ := h.aim hz
  apply h.declareLow _ E hu (.inr (.inl ⟨rfl,T.bare o⟩))
  dsimp only
  erw [h.foot,h.foot,h.glaze]
  have b := ((h.tray o).fired v).hotSlopes (h.chord o E.near).kernel
    (fun _ => Arc.comp _) (Arc.comp _) x (mul_pos (lt_min zero_lt_one (Age.u_pos z)) hu).le Q ht
  rw [T.entries_grain,mul_one] at b
  exact b

lemma litFull : (h.platform o).Lit :=
  h.lit o (h.warmPort o)

end Sky.Ignited
end OAI.NumberTheory.Langlands.BlochKato.SR
