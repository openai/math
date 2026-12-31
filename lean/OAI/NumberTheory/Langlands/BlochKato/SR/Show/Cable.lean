module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Stage
public import OAI.NumberTheory.Langlands.BlochKato.SR.Timbre
public import OAI.NumberTheory.Langlands.BlochKato.SR.Rays
import OAI.NumberTheory.Langlands.BlochKato.SR.MarkerFork

/-!
Use physical-to-complex meter wires for pointwise turnstile inequalities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open Analysis.Langlands

open EN Lab Cal _root_.MeasureTheory _root_.Filter
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}


open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

section
variable {ι γ : Type} [DecidableEq ι] [Fintype ι]
abbrev head (R : Type) [CommRing R] (f : γ → ι) := (1 : Matrix ι ι R).submatrix f id
abbrev tail (R : Type) [CommRing R] (f : γ → ι) := (1 : Matrix ι ι R).submatrix id f

lemma head_vec {R : Type} [CommRing R] (f : γ → ι) x :
    head R f *ᵥ x = x ∘ f := by
  ext
  simp [head,Matrix.mulVec,dotProduct,Matrix.one_apply]

omit [Fintype ι] in
lemma tail_eq (f : γ → ι) : tail ℂ f = (sel f)ᴴ := by
  ext i j
  simp [tail,sel,Matrix.one_apply,eq_comm]

end

abbrev Podium (T : Screen B S) :=
  Stack (Blocks n T.top) (Entries n)

variable {I : Type} {U : UFrame I}

abbrev Cord (l : Lantern T U) :=
  ∀ i, Matrix (Entries n) (Entries n) (l.Letter i)
abbrev Cap (n) := Matrix (Entries n) (Entries n) ℂ
abbrev Wire (l : Lantern T U) (p q : Podium T) (D : Cord l) (M : Cap n) :=
  l.circuit p q D M


lemma tail_cable (l : Lantern T U)
    {ι} [Fintype ι] [DecidableEq ι] {c : Stack (Blocks n T.top) ι}
    {b : Podium T} {d} (h : b.Maps c d) :
    l.circuit b c (fun _ => tail _ d) (sel d)ᴴ := by
  have : NeZero n := ⟨T.cast.n_pos.ne'⟩
  rw [←tail_eq]
  exact l.circuit.inclusion h

variable (r : Render a)

/-- Marker stack at a tag. -/
abbrev stand (d : r.Tag) : Podium T := ((r.meter d).kit n).stack

abbrev prong (d : r.Tag) : Entries n ↪ r.kit.ι :=
  ⟨Prod.mk d,fun _ _ e => congrArg Prod.snd e⟩

private lemma cable_maps d :
    (stand r d).Maps r.kit.stack (prong r d) :=
  fun _ h => (Batch.pop r.meter d).right_mem h

lemma head_cable (l : Lantern T U) d :
    l.circuit r.kit.stack (stand r d) (fun _ => head _ (Prod.mk d)) (sel (Prod.mk d)) := by
  have : NeZero n := ⟨T.cast.n_pos.ne'⟩
  exact l.circuit.projection (cable_maps r d)

abbrev MatrixAt (T : Screen B S) i := Matrix (Entries n) (Entries n) (T.Letter i)

abbrev pay i a b c (D D' : MatrixAt T i) x :=
  r.channel i a x - (D *ᵥ r.channel i b x + D' *ᵥ r.channel i c x)

def inject i (a : r.Tag) (v : T.Block i) : r.kit.ι → T.Letter i :=
  tail (T.Letter i) (Prod.mk a) *ᵥ v

def offset i (a : r.Tag) (x : r.full i) (v : T.Block i) : r.full i :=
  (x.1,x.2 + inject r i a v)

namespace Flies

variable {r} {s : ℝ} {R : Ribbon T.music} {t : r.Ray} {d}
    (h : Flies r s R t d) (w : (wing r s R).Spot) (u : T.Rep a)

abbrev light := (wing r s R).lamp w



abbrev patch (p q) := Wire (light w) (stand r p) (stand r q)

/-- Relative gain factor on a link. -/
abbrev weight (α β : ℝ) (M : Cap n) :=
  2 * ‖Real.exp (β-α) • M‖^2

variable [Hearing] [Compression]
include h

lemma linked (a b c)
    {D M D' M'}
    (l : patch w b a D M)
    (l' : patch w c a D' M')
    (hot : ∀ᶠ (i : Sigma r.A.Face) in w.f,
      let pay := pay r i.1 a b c (D i) (D' i)
      ∀ x y, pay x ≠ pay y → d ≤ t i.1 i.2 x y) :
    d - chord t w u a ≤
      weight (r.meter a).r (r.meter b).r M * (d - chord t w u b) +
      weight (r.meter a).r (r.meter c).r M' * (d - chord t w u c) := by
  let C := (light w).circuit
  have wire := C.sub (head_cable r (light w) a)
    (C.add (C.mul l (head_cable r (light w) b))
      (C.mul l' (head_cable r (light w) c)))
  have ht k i : r.heights (k,i) = (r.meter k).r := rfl
  refine tally_lower (h.reaction w u) (h.spot w).rate.pos ((mul_comm ..).trans (speed_one T))
    (ht a) (ht b) (ht c) wire ?_
  intro z lt
  filter_upwards [hot] with i hi
  intro x y
  simp only [Matrix.sub_mulVec,Matrix.add_mulVec,←Matrix.mulVec_mulVec,head_vec]
  exact fun ne => lt.le.trans (hi x y ne)

lemma spare (a : r.Tag)
    (cold : ∀ᶠ (i : Sigma r.A.Face) in w.f, ∀ (x : r.full i.1) (v : T.Block i.1),
      t i.1 i.2 x (offset r i.1 a x v) = 0) :
    chord t w u a = 0 := by
  have ht i : r.heights (a,i) = (r.meter a).r := rfl
  refine tally_zero (h.reaction w u) (h.spot w).rate.pos ht
    (a := Prod.mk a) (B := fun _ => tail _ (Prod.mk a)) (T := stand r a)
    (tail_cable (light w) (cable_maps r a))
    ?_
  intro z lt
  refine cold.mono ?_
  intro i q x v
  exact (q x v).trans_le lt.le

end Flies

/-- Inject leaves all other tags unchanged. -/
lemma offset_channel i a b (ne : a ≠ b) x v :
    r.channel i a (offset r i b x v) = r.channel i a x := by
  funext j
  change x.2 (a,j) + inject r i b v (a,j) = x.2 (a,j)
  suffices inject r i b v (a,j) = 0 by rw [this,add_zero]
  simp [inject, tail, Matrix.mulVec, dotProduct, ne]

lemma offset_take i a b (ne : a ≠ b) x v :
    r.take i a (offset r i b x v) = r.take i a x :=
  Prod.ext rfl (offset_channel r i a b ne x v)

variable {A : Venue T} {o : Bool} {s : ℝ} {R : Ribbon T.music}

lemma timbre (v : A.Good) (hs : 0 < s) (fit : A.fits (some R))
    (w : (face A o s R).Spot) (b : Ribbon T.music) (sub : R.band ⊆ b.band) :
    ∃ z : T.music.Time, z.1.toAdd ∈ Set.Icc b.lo b.hi ∧
    ∃ k, (((face A o s R).lamp w).Timbre o (fun i => T.lamp i.1 k i.2) z) ∧
      ∀ᶠ (i : Sigma A.Face) in w.f,
        T.record i.1 (A.pose R i.1 i.2) = T.lamp i.1 k i.2 := by
  obtain ⟨z,l,_⟩ := A.stage.near R w
  obtain ⟨k,e⟩ := (Venue.stage_fits fit).leg w

  refine ⟨z,?_,k,?_,e.mono (fun i h => congrArg (T.record _) h)⟩
  · refine isClosed_Icc.mem_of_tendsto ((continuous_fst.tendsto z).comp l) ?_
    exact (A.stage.at_pose R w).mono fun i m =>
      ⟨(sub m).1.1.le,(sub m).1.2.le⟩
  · exact v.resonant.timbre o hs (f := some R) (w := w) (k := k)
      (T.cast.paint _) (l.congr' (e.mono fun _ h => congrArg (T.blur _) h))


open Flies

lemma weight_nonneg α β (M : Cap n) : 0 ≤ weight α β M := by unfold weight; positivity

lemma weight_mono {α β a b} (h : β-α ≤ b-a) (M : Cap n) :
    weight α β M ≤ weight a b M := by
  unfold weight
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr

lemma weight_zero α β : weight α β (0 : Cap n) = 0 := by simp [weight]
lemma weight_neg α β (M : Cap n) : weight α β (-M) = weight α β M := by simp [weight]

lemma weight_shift α β (M : Cap n) :
    weight α β M = weight 0 β M * Real.exp (-2*α) := by
  simp only [weight,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [show β-α = β-0 + (-α) by ring, show -2*α = -α + (-α) by ring, Real.exp_add,Real.exp_add]
  ring

lemma silence (T : Screen B S) (a b) {δ} (hd : 0 < δ) :
    ∃ cut, ∀ z : T.music.Time, cut ≤ z.1.toAdd → weight a b (T.audio z) ≤ δ := by
  obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn (T.music.continuous_U.continuousOn)
  have lim : Tendsto (fun x => 2 * (Real.exp (b-a) * ((Real.exp (x/2))⁻¹ * C))^2)
      atTop (𝓝 0) := by
    have l := (Real.tendsto_exp_atTop.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).inv_tendsto_atTop
    simpa using ((((l.mul_const C).const_mul (Real.exp (b-a))).pow 2).const_mul 2)

  obtain ⟨cut,w⟩ := eventually_atTop.mp (lim.eventually_le_const hd)
  refine ⟨cut,fun z hz => le_trans ?_ (w _ hz)⟩
  simp only [weight,Screen.audio,Age.rt,norm_smul,norm_inv,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  exact c _ (Set.mem_univ _)

/-- Also cold link is weak when responding at a low height. -/
lemma light_weight (n : ℕ) {δ} (hd : 0 < δ) :
    ∃ r, weight 0 r (1 : Cap n) ≤ δ := by
  have h := ((((Real.tendsto_exp_atBot.mul_const ‖(1 : Cap n)‖).pow 2).const_mul 2))
  have t : Tendsto (fun r => weight 0 r (1 : Cap n)) atBot (𝓝 0) := by
    simpa [weight, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using h
  exact (t.eventually_le_const hd).exists

end OAI.NumberTheory.Langlands.BlochKato.SR.Show
