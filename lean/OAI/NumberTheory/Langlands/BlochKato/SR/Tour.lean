module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Broadcast
public import OAI.NumberTheory.Langlands.BlochKato.SR.Blend

/-!
# Recovery with many copies

We use a fixed schedule of duplicate counts when the outer
sequence tends to infinity. Tax for a meter-free edit vanishes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Stakes
variable (s : Stakes)

/-- Cost coefficient. -/
def crowd : ℝ := ∑ j : Fin (s.K+1), stakeW s.C j ^ 2

lemma crowd_nonneg : 0 ≤ s.crowd := by unfold crowd; positivity

/-- Duplication count at step p. -/
def copies (p : ℕ) : ℕ+ :=
  ⟨⌈s.crowd * (p+1 : ℝ)⌉₊ + 1, Nat.succ_pos _⟩

lemma copies_ge (p : ℕ) : s.crowd * (p+1 : ℝ) ≤ s.copies p := by
  simp only [copies, PNat.mk_coe, Nat.cast_add, Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

lemma tax_copies (p) (a b) :
    s.tax (s.copies p) a b ≤ (a^2+b^2)/(p+1 : ℝ) := by
  change _ / (s.copies p : ℝ) * s.crowd ≤ _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.copies_ge p) (by positivity)

end Stakes

namespace Arena
variable (A : Arena T)

/-- Performance at step p. -/
abbrev tour (o : Bool) (q : Edit T a) (p : ℕ) :=
  A.render o q (A.s.copies p)

lemma tax_tour (U : UFrame ℕ) (hu : U.f ≤ atTop)
    (A : ℕ → Arena T) (o) (q : Edit T a) [IsEmpty q.Id] (u v) :
    Tendsto (fun p => ((A p).tour o q p).tax u v) U.f (𝓝 0) := by
  simp only [Render.tax, tour, Venue.render, Edit.tax, Finset.univ_eq_empty, Finset.sum_empty,
    zero_add]
  apply squeeze_zero (fun p => by unfold Stakes.tax; positivity)
    (fun p => (A p).s.tax_copies p _ _)
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.mono_left hu))


variable {A}

lemma play_dist (r : Render a) (i)
    (f g : A.Clips a) (x y) :
    dist (A.play r f x i) (A.play r g y i) = dist (f x i) (g y i) :=
  (r.engage_iso i).dist_eq _ _

lemma Broadcast.rolls (h : A.Broadcast) (r : Render a) :
    Tracks T.U (A.play r (A.rough _)) := by
  intro x y
  simp only [play_dist]
  exact h.tracks _ _ _

lemma Songs.realizes (h : A.Broadcast) {send : A.Clips a} (s : A.Songs send)
    (r : Render a) (x) :
    (h.rolls r).ur.Realizes (A.play r send x) x := by
  simp only [Tracks.realizes, play_dist]
  exact s.sees x


section
/-! ## Exact recovery at a single arena -/
variable (A : Arena T) (o : Bool) (q : Edit T a)

abbrev LayerFilter (T : Screen B S) := UFrame.omega.prod T.U

abbrev kitSpace (p : ℕ × T.I) := (A.tour o q p.1).World p.2

abbrev kitScore (p : ℕ × T.I) : DegreePair (A.kitSpace o q p) :=
  (A.tour o q p.1).score p.2

abbrev kitRep (send : A.Clips a) (x : A.g.X a) (p) : A.kitSpace o q p :=
  A.play (A.tour o q p.1) send x p.2

variable {A}

lemma Broadcast.total (h : A.Broadcast) :
    Tracks (LayerFilter T) (A.kitRep o q (A.rough a)) :=
  (Tracks.const UFrame.omega (A.g.X a)).prod
    (Z := fun p => (A.tour o q p).World)
    (s := fun p => A.play (A.tour o q p) (A.rough a)) (fun p => h.rolls (A.tour o q p))

lemma Songs.all (h : A.Broadcast) {send : A.Clips a} (s : A.Songs send) (x) :
    (h.total o q).ur.Realizes (A.kitRep o q send x) x :=
  (Tracks.const UFrame.omega (A.g.X a)).combined
    (Z := fun p => (A.tour o q p).World)
    (s := fun p => A.play (A.tour o q p) (A.rough a)) (fun p => h.rolls (A.tour o q p))
    ((Tracks.const _ _).ur.realizes_rep x)
    (fun p => s.realizes h (A.tour o q p) x)


variable {q} [IsEmpty q.Id]

structure Encore (hB : A.Broadcast) (o : Bool) (q : Edit T a)
    (send : A.Clips a) (D : DegreePair (A.g.X a)) (ch cv : ℕ × T.I → ℝ) : Prop
    extends (hB.total o q).ur.RecoversPair D (A.kitScore o q) ch cv where
  lifts {x} : x ∈ D.dom →
    (hB.total o q).ur.LiftsPair D (A.kitScore o q) ch cv (A.kitRep o q send x) x


lemma Songs.encore (h : A.Broadcast) {send : A.Clips a} (s : A.Songs send) (hq : q.Valid) :
    ∃ ch cv, Encore h o q send (A.edited o q) ch cv := by
  choose ch cv g using fun p => s.play o hq (A.s.copies p)
  refine ⟨fun p => ch p.1 p.2, fun p => cv p.1 p.2, ?_, ?_⟩
  · exact (Tracks.const UFrame.omega (A.g.X a)).composePair
      (Z := fun p => (A.tour o q p).World)
      (s := fun p => A.play (A.tour o q p) (A.rough a))
      (fun p => h.rolls (A.tour o q p))
      (Tracks.const_pair _ (A.edited o q))
      (fun p => (g p).toSketchPair)
      (tax_tour UFrame.omega UFrame.omega_le_atTop (fun _ => A) o q)
  · intro x hx
    have hx' := fun p => (g p).hum hx
    refine ⟨⟨s.all o q h x,hx.1,UFrame.omega.eventually_prod.mpr
      (.of_forall fun p => (hx' p).1.dom),?_⟩,
      ⟨s.all o q h x,hx.2,UFrame.omega.eventually_prod.mpr
        (.of_forall fun p => (hx' p).2.dom),?_⟩⟩
    · simp only [UltraRealization.value, Tracks.scale,one_pow,one_mul]
      exact tendsto_prod tendsto_const_nhds (fun p => (hx' p).1.tendsto)
    · simp only [UltraRealization.value, Tracks.scale,one_pow,one_mul]
      exact tendsto_prod tendsto_const_nhds (fun p => (hx' p).2.tendsto)
end
end Arena
end OAI.NumberTheory.Langlands.BlochKato.SR
