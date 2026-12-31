module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Note
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Using capital for notes

Basic single-edit API; relates the perturbed degrees to the tap vocabulary
used to analyze kicks in an endpoint experiment.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Lab EN

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {a : T.R} {Y : T.I → ALab finiteKit}

lemma Brush.limited_zero : Limited (0 : Brush T Y) 0 := by
  constructor
  · exact fun _ _ => Tone.good_zero
  simp only [Pi.zero_apply, Tone.state_zero, dist_self, le_refl, implies_true]


variable {t s : Brush T (T.reg · a)} {L M : ℝ} {u : unitInterval} {f : Age B.C.base.G}

theorem Brush.Limited.mono {t : Brush T Y} (h : t.Limited L) (hm : L ≤ M) :
    t.Limited M :=
  ⟨h.good, fun i g => (h.speed i g).trans hm⟩

lemma Edit.valid_single (ht : t.Limited L) (hs : s.Limited M)
    (hf : 0 ≤ f) (hf' : Surface.Short f) :
    (Edit.single u t f s).Valid where
  axis := ⟨L, ht⟩
  rel := ⟨M, hs⟩
  priv i := Empty.elim i
  gentle i := Empty.elim i
  nonneg
    | none => hf
    | some i => Empty.elim i
  short
    | none => hf'
    | some i => Empty.elim i
  disjoint := by
    rintro (_|i)
    · rintro (_|j)
      · exact fun h => (h rfl).elim
      · exact Empty.elim j
    · exact Empty.elim i

lemma zero_short : Surface.Short (0 : Age B.C.base.G) :=
  ⟨0, 0, by norm_num, fun _ _ => rfl⟩

lemma Edit.valid_axis (ht : t.Limited L) : (Edit.single u t 0 0).Valid :=
  valid_single ht Brush.limited_zero le_rfl zero_short

lemma Edit.valid_rel (hf : 0 ≤ f) (hf' : Surface.Short f) (hs : s.Limited M) :
    (Edit.single 0 0 f s).Valid :=
  valid_single Brush.limited_zero hs hf hf'

lemma Edit.valid_zero : (0 : Edit T a).Valid := valid_axis Brush.limited_zero


instance : IsEmpty (Edit.single u t f s).Id := ⟨Empty.elim⟩
instance : IsEmpty (0 : Edit T a).Id := ⟨Empty.elim⟩
instance (N : Note T a) : IsEmpty N.edit.Id := by
  cases N <;> exact ⟨Empty.elim⟩

lemma Note.Limited.valid {N : Note T a} (h : N.Limited L) : N.edit.Valid := by
  cases N
  · exact Edit.valid_axis h
  · obtain ⟨hf,hf',_,hs,_⟩ := h
    exact Edit.valid_rel hf hf' hs

namespace Arena
variable {A : Arena T} (h : A.Capital) (o : Bool)

lemma sees_rep (x : A.g.X a) : A.Sees x (fun i => A.rep i x) := by
  simp [Sees]

lemma delta_no_priv (q : Edit T a) [IsEmpty q.Id] (b) (x : A.g.X a) :
    A.delta o q b x =
      (if b then 0 else q.fill * A.s.vac * A.s.P * A.axis o q.axis x)
        + A.relative o b q.age q.rel x := by
  simp [delta]

namespace Capital
include h

lemma axis_zero (x : A.g.X a) : A.axis o 0 x = 0 := by
  have h := h.horiz (a := a) o Brush.limited_zero
  simpa only [h.center, sub_zero, zero_mul, abs_nonpos_iff] using h.lip x (A.g.o a)

lemma relative_zero (b) (hf : 0 ≤ f) (hf' : Surface.Short f) (x : A.g.X a) :
    A.relative o b f 0 x = 0 := by
  have h := h.rel (a := a) o b hf hf' Brush.limited_zero
  simpa only [h.center, sub_zero, mul_zero, zero_mul, abs_nonpos_iff] using h.lip x (A.g.o a)


lemma tap_of (b) {q : Edit T a} {α c} (ha : 0 < α) (hq : q.Valid)
    {φ} {J : A.g.X a → ℝ} (hc : 0 ≤ c)
    (col : A.Collects φ J L)
    (hJ : ∀ x, α * A.delta o q b x = c * J x) :
    Tap (side ((A.G o).d a) b) (side (A.edited o q) b)
      (A.g.o a) α (fun x => c * J x) (c * L) where
  pos := ha
  dom := by cases b <;> rfl
  hit x _ := by rw [h.cost o hq, mul_add, hJ]
  lip x y := by
    rw [← mul_sub, mul_assoc, dist_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (col.lip y x)) hc
  zero := by rw [col.center, mul_zero]

lemma delta_axis (b) (x : A.g.X a) :
    A.delta o (.single u t 0 0) b x =
      if b then 0 else u * A.s.vac * A.s.P * A.axis o t x := by
  rw [delta_no_priv, Edit.single, h.relative_zero o b le_rfl zero_short, add_zero]

lemma tap_h {α} (ha : 0 < α) (ht : t.Limited L) :
    Tap ((A.G o).d a).h (A.edited o (.single u t 0 0)).h
      (A.g.o a) α
      (fun x => (α * u * A.s.vac * A.s.P) * A.axis o t x)
      ((α * u * A.s.vac * A.s.P) * L) := by
  have hp := A.s.p_pos
  have : 0 ≤ A.s.vac := by linarith [A.s.vac_ge]
  have hu := u.prop.1
  exact h.tap_of o false ha (Edit.valid_axis ht) (by positivity)
    (h.horiz o ht) fun x => by rw [h.delta_axis]; simp; ring


lemma tap_v {α} (ha : 0 < α) (ht : t.Limited L) :
    Tap ((A.G o).d a).v (A.edited o (.single u t 0 0)).v
      (A.g.o a) α 0 0 := by
  have h := h.tap_of o true ha (Edit.valid_axis (u := u) ht) (c := 0) le_rfl
    (h.horiz o ht) fun x => by rw [h.delta_axis]; simp
  simp only [zero_mul] at h
  exact h

lemma tap_rel (b) {α} (ha : 0 < α) (hf : 0 ≤ f) (hf' : Surface.Short f) (hs : s.Limited L) :
    Tap (side ((A.G o).d a) b) (side (A.edited o (.single 0 0 f s)) b)
      (A.g.o a) α
      (fun x => α * A.relative o b f s x)
      (α * (bill b f * L)) := by
  refine h.tap_of o b ha (Edit.valid_rel hf hf' hs) ha.le
    (h.rel o b hf hf' hs) ?_
  intro x
  rw [delta_no_priv]
  simp [Edit.single]

end Capital
end Arena
end OAI.NumberTheory.Langlands.BlochKato.SR
