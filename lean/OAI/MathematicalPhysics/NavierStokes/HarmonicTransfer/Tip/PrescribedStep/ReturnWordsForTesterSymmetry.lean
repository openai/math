module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.PrescribedStep.ClipConcatenation
public import OAI.Analysis.AsymptoticField.Signature.Sig.Slots


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.PrescribedStep

open Function Set Analysis.AsymptoticField Sig
open scoped FastCol

variable [Scale] [Params]

/-- One fixed symmetry schedule, with slots and a count budget. -/
structure Baton where
  s : Sig.Schedule
  sym : s.symm
  cost : ‖s.n‖ ≤ te 0.0001
  slots : Sig.Slots s

theorem baton [Sig.SymTheory] [FarApart] : Nonempty Baton := by
  have h : 1 < te 0.0001 := Real.one_lt_exp_iff.mpr (by separate)
  obtain ⟨s, cost, sym⟩ := Sig.exists_schedule h
  obtain ⟨slots⟩ := Sig.slots s
  exact ⟨s, sym, cost, slots⟩

structure Duo (r Q : ℝ) (F : Bool → PrescribedStep) : Prop where
  clip b : Clip r Q (F b)
  start b : (F b).p 0 = id

namespace Baton
variable (B : Baton)

abbrev T := B.slots.T
abbrev ρ (i) := B.s.g (B.slots.pair i)
abbrev bit (i) := B.s.b (B.slots.pair i)
abbrev L := ‖B.s.n‖
abbrev side := B.slots.side

theorem ticks : Ticks B.T B.L :=
  ⟨B.slots.start, B.slots.stop, B.s.norm_n.le, B.slots.norm⟩

def flip (b : Bool) (t : 𝓡) := if b then 1 - t else t

def orient (b : Bool) (f : PrescribedStep) := if b then f.reverse else f

def stage (F : Bool → PrescribedStep) (i : Hyper ℕ) : PrescribedStep :=
  orient (B.side i) (rotate (B.ρ i) (F (B.bit i)))

theorem stage_p (F : Bool → PrescribedStep) (i) (t) :
    (B.stage F i).p t =
      conjugate (B.ρ i) ((F (B.bit i)).p (flip (B.side i) t)) := by
  unfold stage orient flip
  cases B.side i <;> rfl

def chorus (F : Bool → PrescribedStep) : PrescribedStep :=
  cat B.T (B.stage F)

variable {r Q : ℝ} {F : Bool → PrescribedStep}

theorem variation {f : 𝓡 → Bool → PrescribedStep}
    (h : ∀ b, Variation (fun z => f z b)) :
    Variation (fun z => B.chorus (f z)) := by
  refine Variation.cat (F := fun i z => B.stage (f z) i) fun i _ => ?_
  unfold stage orient
  cases B.side i
  · exact (h _).rotate _
  · exact ((h _).rotate _).reverse

variable [HarmCol] [HarmColAlgebra]

theorem splice (d : Duo r Q F) : Splice r Q B.L B.T (B.stage F) where
  ticks := B.ticks
  clips {i} _ := by
    unfold stage orient
    cases B.side i
    · exact (d.clip _).rotate _
    · exact ((d.clip _).rotate _).reverse
  seam hi := by
    rw [stage_p, stage_p]
    rcases B.slots.follows hi with ⟨a, b, e⟩ | ⟨a, b, -⟩
    · simp only [side, a, b, ρ, bit, e, flip]
      simp
    · simp [side, a, b, flip, d.start, rotate_id]

omit [HarmCol] in
theorem stage_tracks {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J}
    {f : J → Bool → PrescribedStep} (h : ∀ b, NITracks S (fun j => f j b))
    {i : J → Hyper ℕ} (ni : NearlyInternalOn i S) (hi : MapsTo i S (Iio B.T.n)) :
    NITracks S (fun j => B.stage (f j) (i j)) := by
  have np := B.slots.ni_pair.comp ni hi
  have hp := fun {j} hj => B.slots.mem (hi (x := j) hj)
  let v j := rotate (B.ρ (i j)) (f j (B.bit (i j)))
  have nv : NITracks S v :=
    (NITracks.bit h (B.s.ni_b.comp np @hp)).rotate (B.s.ni_g.comp np @hp)
  refine NITracks.bit (F := fun b j => orient b (v j))
    ?_ (B.slots.ni_side.comp ni hi)
  rintro (_ | _)
  · exact nv
  · exact nv.reverse

theorem clip (d : Duo r Q F) : Clip r (B.L * Q) (B.chorus F) :=
  (B.splice d).clip (B.stage_tracks (f := fun _ => F)
    (fun b => NITracks.const (d.clip b).toShot) NearlyInternalOn.id (mapsTo_id _))

theorem tracks {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J}
    {f : J → Bool → PrescribedStep} (d : ∀ j ∈ S, Duo r Q (f j))
    (h : ∀ b, NITracks S (fun j => f j b)) :
    NITracks S (fun j => B.chorus (f j)) := by
  simp only [chorus]
  apply NITracks.cat (fun j hj => B.splice (d j hj))
  exact B.stage_tracks (S := S ×ˢ Iio B.T.n) (f := fun z => f z.1) (i := Prod.snd)
    (fun b => (h b).comp NearlyInternalOn.id.fst (fun _ hz => hz.1))
    NearlyInternalOn.id.snd (fun _ hz => hz.2)

theorem start (d : Duo r Q F) : (B.chorus F).p 0 = id := by
  rw [chorus, (B.splice d).start, stage_p]
  simp [side, B.slots.first.2, flip, d.start, rotate_id]

theorem stop (d : Duo r Q F) : (B.chorus F).p 1 = (F false).p 1 := by
  obtain ⟨p, v⟩ := B.slots.last B.T.last_add
  rw [chorus, (B.splice d).stop, stage_p]
  simp [ρ, bit, side, p, v, B.s.g_last, B.s.b_last, flip, rotate_one]

end Baton

/-! ### Applying signature symmetry

For a traversal selected by orientation and bit, and also its reversal,
each Tester provides the RHS of the corresponding leg.
-/

namespace Baton

variable {B : Baton} {r Q : ℝ} {f : Bool → PrescribedStep}

private abbrev leg {X Y : Type} (F : Map3 → Op X Y) (f : Bool → PrescribedStep) (c : Bool) :
    Leg X Y :=
  fun g b t => F (conjugate g ((f b).p (flip c t)))

section
variable {X Y : Type} {S : Set X} {A : (X → Y) → Prop} {δ : 𝓡} {F : Map3 → Op X Y}

private theorem replays [HarmCol] [HarmColAlgebra] {f' : Bool → PrescribedStep}
    (d : Duo r Q f') (g : O2) (b : Bool) (e : ∀ k, f' k = f (xor b k)) :
    Replays S A B.s g b (leg F f false) (leg F f true)
      (fun t => F (conjugate g ((B.chorus f').p t))) where
  first i hi t ht u _ := by
    obtain ⟨j, hj, rfl, hf⟩ := B.slots.has1 i hi
    rw [← B.slots.leg1 hj hf, chorus, (B.splice d).stamp hj ht,
      stage_p, e, ← rotate_mul, side, hf]
    exact fun _ _ => rfl
  second i hi ne t ht u _ := by
    obtain ⟨j, hj, rfl, hf⟩ := B.slots.has2 i hi ne
    rw [← (B.slots.leg2 hj hf).2, chorus, (B.splice d).stamp hj ht,
      stage_p, e, ← rotate_mul, side, hf]
    exact fun _ _ => rfl

variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

private theorem leg_ok [HarmColAlgebra] [FarApart] (d : Duo r Q f)
    (h : Tester r S A δ F) (c : Bool) :
    LegOK S A δ (leg F f c) where
  box := h.box
  gain := h.gain
  small _ b _ _ _ m := h.small (((d.clip b).pose _).rotate _) m
  periodic _ _ _ _ _ _ := by rw [leg, rotate_shift]; exact fun _ _ => rfl
  plot g b t _ θ u dθ mθ mu du :=
    h.plot (fun _ _ => ((d.clip b).pose _).rotate _)
      (((d.clip b).pose _).turn ⟨g, θ, dθ, mθ, rfl⟩) mu du
  ni := by
    intro Z Z₀ _ D g b t u ng nb _ nt mu nu
    have nf : NearlyInternalOn (fun z => flip c (t z)) D := by
      cases c
      · exact nt
      · exact (NearlyInternalOn.const _).sub nt
    have n := NITracks.bit (F := fun k _ => f k)
      (fun k => NITracks.const (d.clip k).toShot) nb
    exact h.ni (p := fun z => conjugate (g z) ((f (b z)).p (flip c (t z))))
      (fun _ _ => ((d.clip _).pose _).rotate _)
      ((n.rotate ng).app NearlyInternalOn.id.fst nf.liftLeft NearlyInternalOn.id.snd
        (fun _ hx => hx.1)) mu nu

end

variable [HarmCol] [HarmColAlgebra] [FarApart] [FlowTheory]

theorem compare {f' : Bool → PrescribedStep} (d : Duo r Q f) (d' : Duo r Q f')
    (g g' : O2) (b : Bool) (e : ∀ k, f' k = f (xor b k)) :
    SameAt r 1 (fun t => conjugate g' ((B.chorus f').p t))
      (fun t => conjugate g ((B.chorus f).p t)) := by
  intro X Y X₀ Y₀ _ _ _ _ _ S A δ F h a u v hu hv
  refine Sig.symmetrize B.sym (leg_ok d h false) (leg_ok d h true) ?_
    (replays d' g' b e) (replays d g false (fun _ => by simp)) hu hv
  refine (mul_le_mul B.cost h.bound (norm_nonneg _) (Real.exp_pos _).le).trans_lt ?_
  unfold te
  rw [← Real.exp_add, Real.exp_lt_one_iff]
  separate

theorem parity (d : Duo r Q f) {f' : Bool → PrescribedStep}
    (d' : Duo r Q f') (e : ∀ k, f' k = f (xor true k)) :
    SameAt r 1 (B.chorus f').p (B.chorus f).p := by
  simpa only [rotate_one] using compare (B := B) d d' 1 1 true e

theorem suits (B : Baton) (d : Duo r Q f) (fee : B.L * Q ≤ te 1)
    (support : ∀ x, 1 < ‖x‖ → (f false).p 1 x = x)
    (equiv : ∀ (g : O2) x, (f false).p 1 (g.act x) = g.act ((f false).p 1 x)) :
    Suits r (B.chorus f) where
  toCab := (B.clip d).cab fee (B.start d)
  pose := (B.clip d).pose
  symm g := by
    simpa only [rotate_one] using compare (B := B) d d g 1 false (fun _ => by simp)
  support x hx := by rw [B.stop d]; exact support x hx
  equiv g x := by rw [B.stop d]; exact equiv g x

end Baton
end HarmonicTransfer.Tip.PrescribedStep

/-!
## The beats of an idle trim

One beat is a full chorus of a cheap clip, possibly following an already
accumulated twist. We get a return-word symmetry guarantee up to rotations
even after this prefix (the twist commutes). The guarantee will persist up
to the end of **any** beat, even though the prefixes between beats change.

We allow each comparison to be used in either time orientation. To paste
comparisons on hyperfinitely many pieces, we transport node values to a
fixed time on one of the two paths: consecutive transported values agree,
and we may telescope exactly.
-/

namespace HarmonicTransfer.Tip.PrescribedStep

open Function Set Analysis.AsymptoticField Sig
open scoped FastCol

variable [Scale]

abbrev Path := 𝓡 → Map3

def backPath (p : Path) (t : 𝓡) := p (1 - t)

def EitherWay [Params] (r : ℝ) (p q : Path) :=
  SameAt r 1 p q ∨ SameAt r 1 (backPath p) (backPath q)

abbrev beatI := Icc (0 : 𝓡) 1

private theorem left : (0 : 𝓡) ∈ beatI := left_mem_Icc.mpr zero_le_one
private theorem right : (1 : 𝓡) ∈ beatI := right_mem_Icc.mpr zero_le_one
private theorem reflect {t} (ht : t ∈ beatI) : 1 - t ∈ beatI :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

variable {r : ℝ}

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {S : Set X} {A : (X → Y) → Prop} {δ : 𝓡}

theorem Tester.smul [Params] {F : Map3 → Op X Y} (h : Tester r S A δ F) {d : 𝓡} (hd : ‖d‖ ≤ 1) :
    Tester r S A δ (fun p u => d • F p u) where
  box := h.box
  gain := h.gain
  bound := h.bound
  small _ hp _ m := by
    rw [smul_comm]
    exact h.box.smul hd (h.small hp m)
  ni := by
    intro _ _ _ _ _ _ hp np m n
    exact (NearlyInternalOn.const d).smul (h.ni hp np m n)
  plot _ _ hp dp m du x hx := by
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    exact (Disc.const d).smul (h.plot hp dp m du x hx)

variable {s t : 𝓡} {F G : 𝓡 → Op X Y} {a b : X → Y} {u v : 𝓡 → X → Y}

omit [ModelVectorSpace Y Y₀] in
private theorem adjust (h : Solution S A beatI F a u) (e : EqOn F G beatI)
    (l : EqOn a b S) : Solution S A beatI G b u where
  __ := h
  start := h.start.trans l
  deriv t ht x hx := by rw [← e ht]; exact h.deriv t ht x hx

private theorem affineUnit (hs : s ∈ beatI) (ht : t ∈ beatI) :
    MapsTo (fun z => s + z * (t - s)) beatI beatI :=
  fun _ hz => (convex_Icc _ _).add_smul_sub_mem hs ht hz

variable [SolveTheory]

/-- Uniqueness with data at any time. -/
private theorem unique (h : Evo S A beatI δ F)
    (hu : Solution S A beatI F a u) (hv : Solution S A beatI F b v)
    (hs : s ∈ beatI) (e : EqOn (u s) (v s) S) (ht : t ∈ beatI) :
    EqOn (u t) (v t) S := by
  have m := affineUnit hs ht
  have d := um_sub (timeSet_unit.norm _ ht) (timeSet_unit.norm _ hs)
  have out := solution_unique (evo_affine h timeSet_unit s (t - s) d m)
    (adjust (solution_affine hu _ _ m) (fun _ _ => rfl) e)
    (solution_affine hv _ _ m) 1 right
  simpa only [one_mul, add_sub_cancel] using out

omit [SolveTheory] in
private theorem tset : TimeSet (Icc (-1 : 𝓡) 1) :=
  ⟨ordConnected_Icc, ⟨by simp, zero_le_one⟩, fun t ht => by
    simpa using norm_le_norm_of_abs_le_abs ((abs_le.mpr ht).trans (le_abs_self (1 : 𝓡)))⟩

variable [Params]

/-- We can solve the p-dynamics through prescribed values at a moving
time. Solve in relative time in a whole NI family; we only use
pointwise NI dependence on the time parameter. -/
private theorem shoot {F : Map3 → Op X Y} {p : Path}
    (h : Tester r S A δ F) (hp : ∀ t, Pose r (p t)) (np : NearlyInternal (uncurry p))
    (mv : ∀ s ∈ beatI, A (v s)) (nv : NearlyInternalOn (uncurry v) (beatI ×ˢ S)) :
    ∃ w : 𝓡 → 𝓡 → X → Y,
      (∀ t ∈ beatI, ∀ x ∈ S, NearlyInternalOn (fun s => w s t x) beatI) ∧
      ∀ s ∈ beatI, (∃ b, Solution S A beatI (fun t => F (p t)) b (w s)) ∧
        EqOn (w s s) (v s) S := by
  let J := Icc (-1 : 𝓡) 1
  let g s z := F (p (s + z))
  let c (s t : 𝓡) := -s + t * 1
  have evo s : Evo S A J δ (g s) :=
    h.evo (p := fun z => p (s + z)) (fun _ => hp _)
      (np.after (((NearlyInternalOn.const s).add NearlyInternalOn.id.fst).prod
        NearlyInternalOn.id.snd)) tset
  have mc s (hs : s ∈ beatI) : MapsTo (c s) beatI J := by
    intro t ht
    simp only [c, mul_one]
    exact ⟨(neg_le_neg hs.2).trans (le_add_of_nonneg_right ht.1),
      (add_le_of_nonpos_left (neg_nonpos.mpr hs.1)).trans ht.2⟩
  have n : NearlyInternalOn (fun q => solve (g q.1) (v q.1) q.2.1 q.2.2) (beatI ×ˢ J ×ˢ S) := by
    obtain ⟨C, H⟩ := h.box.bound
    refine ni_solve (S := fun _ => S) (B := fun _ => A)
      (fun s _ => evo s) ⟨C, fun _ _ => H⟩ mv nv ?_
    intro u m n
    change NearlyInternalOn _ (beatI ×ˢ J ×ˢ S) at n
    exact (h.ni (D := beatI ×ˢ J) (p := fun q => p (q.1 + q.2))
      (u := fun q => u q.1 q.2) (fun _ _ => hp _)
      (np.after ((NearlyInternalOn.id.fst.fst.add NearlyInternalOn.id.fst.snd).prod
        NearlyInternalOn.id.snd))
      (fun _ h => m _ h.1 _ h.2) n.assocLeft).assocRight
  refine ⟨fun s t => solve (g s) (v s) (c s t), ?_, ?_⟩
  · exact fun t ht x hx =>
      n.comp (f := fun s => (s, c s t, x))
        (NearlyInternalOn.id.prod ((NearlyInternalOn.id.neg.add (.const (t * 1))).prod (.const x)))
        fun _ hs => ⟨hs, mc _ hs ht, hx⟩
  · intro s hs
    have sol := solve_solution (evo s) (mv s hs)
    refine ⟨⟨_, adjust (solution_affine sol (-s) 1 (mc s hs)) ?_
      (fun _ _ => rfl)⟩, by simpa [c] using sol.start⟩
    simp [g]
    exact fun _ _ => rfl

-- Transport v(s) in p-dynamics; this gives the function w(s,·).
-- If endpoints compare on [s,t] (or [t,s]), w(s,t)=w(t,t) by
-- single-beat symmetry (or the analogous statement at s).
-- Thus w(s,·)=w(t,·). Telescope across all nodes up to g.t i.
private theorem bridge {F : Map3 → Op X Y} {p q : Path}
    (h : Tester r S A δ F) (hp : ∀ t, Pose r (p t)) (np : NearlyInternal (uncurry p))
    (hu : Solution S A beatI (fun t => F (p t)) a u)
    (hv : Solution S A beatI (fun t => F (q t)) a v)
    (g : Grid)
    (matchup : ∀ i ∈ g.n.idx, EitherWay r (p ∘ g.stamp i) (q ∘ g.stamp i))
    {i} (hi : i ∈ g.n.times) :
    EqOn (u (g.t i)) (v (g.t i)) S := by
  have evo := h.evo hp np timeSet_unit
  obtain ⟨w, nw, pty⟩ := shoot h hp np hv.mem hv.ni
  have agree {s t} (hs : s ∈ beatI) (ht : t ∈ beatI)
      (m : SameAt r 1 (fun z => p (s + z * (t - s))) (fun z => q (s + z * (t - s)))) :
      EqOn (w s (g.t i)) (w t (g.t i)) S := by
    obtain ⟨⟨_, a⟩, e⟩ := pty s hs
    obtain ⟨⟨_, b⟩, f⟩ := pty t ht
    have lim := um_sub (timeSet_unit.norm t ht) (timeSet_unit.norm s hs)
    have maps := affineUnit hs ht
    have z := m (h.smul lim)
      (adjust (solution_affine a _ _ maps) (fun _ _ => rfl) e)
      (solution_affine hv _ _ maps)
    rw [one_mul, add_sub_cancel] at z
    exact unique evo a b ht (z.trans f.symm) (g.range hi)
  have step j (hj : j ∈ g.n.idx) :
      EqOn (w (g.t j) (g.t i)) (w (g.t (j + 1)) (g.t i)) S := by
    have l := g.range (g.n.sub hj)
    have r := g.range (g.n.succ hj)
    rcases matchup j hj with m | m
    · have e z : g.t j + z * (g.t (j + 1) - g.t j) = g.stamp j z := by rw [mul_comm]; rfl
      exact agree l r (by simp only [e]; exact m)
    · have e z : g.t (j + 1) + z * (g.t j - g.t (j + 1)) = g.stamp j (1 - z) := by
        unfold Grid.stamp Grid.dur
        ring
      exact (agree r l (by simp only [e]; exact m)).symm
  obtain ⟨⟨_, b⟩, e⟩ := pty 0 left
  refine (unique evo hu b left (hu.start.trans (hv.start.symm.trans e.symm)) (g.range hi)).trans
    (EqOn.trans ?_ (pty _ (g.range hi)).2)
  intro x hx
  have n := (nw _ (g.range hi) x hx).comp g.ni fun _ hj => g.range hj
  simpa only [g.start] using (g.n.telescope n (fun j hj => (step j hj hx).symm) hi).symm

end

variable [Params] {p q : Path}

theorem SameAt.congr (h : SameAt r 1 p q) {p' q' : Path}
    (e : EqOn p p' beatI) (f : EqOn q q' beatI) :
    SameAt r 1 p' q' := by
  intro X Y X₀ Y₀ _ _ _ _ _ S A δ F m a u v hu hv
  exact h m
    (adjust hu (fun _ ht => congrArg F (e ht).symm) (fun _ _ => rfl))
    (adjust hv (fun _ ht => congrArg F (f ht).symm) (fun _ _ => rfl))

theorem EitherWay.congr (h : EitherWay r p q) {p' q' : Path}
    (e : EqOn p p' beatI) (f : EqOn q q' beatI) : EitherWay r p' q' :=
  h.imp (fun m => m.congr e f)
    (fun m => m.congr (fun _ ht => e (reflect ht)) (fun _ ht => f (reflect ht)))

theorem EitherWay.back (h : EitherWay r p q) : EitherWay r (backPath p) (backPath q) := by
  rcases h with m | m
  · have e (p) : backPath (backPath p) = p := funext fun _ => by simp [backPath]
    exact .inr (by rw [e, e]; exact m)
  · exact .inl m

/-- We can prepend a fixed twist to both paths in a comparison:
it may simply be included in the tester. -/
theorem SameAt.after [FarApart] (e : SameAt 1 1 p q) {w} (k : Rotor r w)
    (lo : 1 ≤ r) (up : r ≤ te 1) :
    SameAt r 1 (fun t => p t ∘ w) (fun t => q t ∘ w) := by
  intro X Y X₀ Y₀ _ _ _ _ _ S A δ F h a u v hu hv
  suffices Tester 1 S A δ (fun p => F (p ∘ w)) from e this hu hv
  exact {
    box := h.box
    gain := h.gain
    bound := h.bound
    small _ hp := h.small (hp.rotor k lo up)
    ni := by
      intro Z Z₀ _ D p u hp np m n
      exact h.ni (p := fun z => p z ∘ w) (fun z hz => (hp z hz).rotor k lo up)
        (np.compRight k.reg.ni (mapsTo_univ ..)) m n
    plot p _ hp d := h.plot (p := fun z => p z ∘ w)
      (fun z hz => (hp z hz).rotor k lo up)
      (k.toPocket.fixed d) }

/-- With either orientation: starts at a twist, moves cheaply from that
twist, and admits a tester endpoint comparison (for at least one of the
orientations) when conjugated by rotation. The last property even after
first conjugating by any O(2). -/
structure Beat (r : ℝ) (p : Path) : Prop where
  twist {s} : s = 0 ∨ s = 1 → AxialTwist (p s)
  slow {s} : s = 0 ∨ s = 1 → ∀ t ∈ beatI, ∃ m, Pose 1 m ∧ p t = m ∘ p s
  compare g θ : EitherWay r (conjugate g ∘ p) (conjugate (O2.proper θ * g) ∘ p)

namespace Beat

variable (h : Beat r p)
include h

theorem rotate (g : O2) : Beat r (conjugate g ∘ p) where
  twist hs := (h.twist hs).rotate g
  slow hs t ht := by
    obtain ⟨m, u, e⟩ := h.slow hs t ht
    exact ⟨_, u.rotate g, (congrArg _ e).trans (rotate_comp ..)⟩
  compare k θ := by
    have e k : conjugate k ∘ (conjugate g ∘ p) = conjugate (k * g) ∘ p :=
      funext fun t => (rotate_mul ..).symm
    rw [e, e, mul_assoc]
    exact h.compare ..

omit h [Params] in private theorem flip {s : 𝓡} (e : s = 0 ∨ s = 1) : 1 - s = 0 ∨ 1 - s = 1 := by
  rcases e with rfl | rfl <;> simp

theorem back : Beat r (backPath p) where
  twist hs := h.twist (flip hs)
  slow hs _ ht := h.slow (flip hs) _ (reflect ht)
  compare g θ := (h.compare g θ).back

omit h [Params] in private theorem mem {s : 𝓡} (e : s = 0 ∨ s = 1) : s ∈ beatI := by
  rcases e with rfl | rfl
  · exact left
  · exact right

theorem congr (e : EqOn p q beatI) : Beat r q where
  twist hs := e (mem hs) ▸ h.twist hs
  slow hs _ ht := by rw [← e (mem hs), ← e ht]; exact h.slow hs _ ht
  compare g θ := (h.compare g θ).congr
    (fun _ ht => congrArg (conjugate g) (e ht))
    (fun _ ht => congrArg (conjugate (O2.proper θ * g)) (e ht))

theorem proper (θ) : EitherWay r p (conjugate (O2.proper θ) ∘ p) := by
  have e : conjugate 1 ∘ p = p := funext fun _ => rotate_one _
  simpa only [e, mul_one] using h.compare 1 θ

end Beat

theorem idle_of_beats [SolveTheory] [FarApart]
    {f : PrescribedStep} {Q} (d : Clip r Q f) (g : Grid)
    (h : ∀ i ∈ g.n.idx, Beat r (f.p ∘ g.stamp i)) :
    Idle r f := by
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i hi
    rcases g.n.idx_or_top hi with lo | rfl
    · simpa only [comp_apply, Grid.stamp_zero] using (h i lo).twist (.inl rfl)
    simpa only [comp_apply, Grid.stamp_one, StepCount.last, sub_add_cancel] using
      (h _ g.n.last_mem).twist (.inr rfl)
  · intro i hi t ht
    obtain ⟨s, hs, rfl⟩ := g.reaches hi ht
    obtain ⟨m, u, e⟩ := (h i hi).slow (.inl rfl) s hs
    simp only [comp_apply, Grid.stamp_zero] at e
    rw [e, comp_assoc, show f.p _ ∘ invFun (f.p (g.t i)) = id from
      funext (rightInverse_invFun (d.pose _).bijective.2), comp_id]
    exact u
  · intro i hi θ X Y X₀ Y₀ _ _ _ _ _ S A δ F m a u v hu hv
    exact bridge m d.pose d.ni_p hu hv g (fun j hj => (h j hj).proper θ) hi

/-- A uniform grid of beats. -/
def Cuts (r : ℝ) (n : Count) (p : Path) : Prop :=
  ∀ i ∈ n.idx, Beat r (p ∘ n.tick i)

namespace Cuts

variable {n m : Count}

theorem congr (h : Cuts r n p) (e : EqOn p q beatI) : Cuts r n q :=
  fun i hi => (h i hi).congr fun _ ht => e (n.tick_mem hi ht)

theorem rotate (h : Cuts r n p) (g : O2) : Cuts r n (conjugate g ∘ p) :=
  fun i hi => (h i hi).rotate g

theorem back (h : Cuts r n p) : Cuts r n (backPath p) := by
  intro i hi
  have hj : (n : 𝓡) - 1 - i ∈ n.idx :=
    ⟨sub_mem (n.last_mem.1) hi.1, sub_nonneg.mpr hi.2.2,
      sub_le_self _ hi.2.1⟩
  refine (h _ hj).back.congr fun z _ => congrArg p ?_
  unfold Count.tick
  rw [one_sub_div n.pos.ne']
  ring

theorem concat (h : ∀ i ∈ n.idx, Cuts r m (p ∘ n.tick i)) :
    Cuts r (n.mul m) p := by
  intro k hk
  obtain ⟨i, hi, j, hj, rfl⟩ := n.block m hk
  exact (h i hi j hj).congr fun _ _ => congrArg p (n.tick_block m _).symm

end Cuts

namespace Baton

variable [HarmCol] [HarmColAlgebra] [FarApart]

theorem idle [SolveTheory] (B : Baton)
    {f : Bool → PrescribedStep} {Q n} (d : Duo r Q f)
    (h : ∀ b, Cuts r n (f b).p) :
    Idle r (B.chorus f) := by
  have poly : B.T.n.Poly := B.slots.poly
  have cost : ‖B.T.n.colNat‖ ≤ ‖B.s.n‖ := B.slots.cost
  obtain ⟨g, slots⟩ := Grid.ofLine B.T B.ticks.start B.ticks.stop poly
    (fun k hk => by
      rw [B.slots.norm hk, norm_inv]
      exact inv_anti₀ (norm_pos_iff.mpr (poly.colNat_pos B.T.pos).ne') cost)
  have fine i (hi : i ∈ g.n.idx) :
      Cuts r n ((B.chorus f).p ∘ g.stamp i) := by
    obtain ⟨k, hk, stamp⟩ := slots i hi
    have st : Cuts r n (B.stage f k).p := by
      unfold stage orient
      cases B.side k
      · exact (h _).rotate _
      · exact ((h _).rotate _).back
    exact st.congr fun z hz => by rw [comp_apply, stamp]; exact ((B.splice d).stamp hk hz).symm
  refine idle_of_beats (B.clip d) (g.refineGrid n) ?_
  intro k hk
  obtain ⟨i, hi, j, hj, rfl⟩ := g.n.block n hk
  exact (fine i hi j hj).congr fun z _ =>
    congrArg (B.chorus f).p (g.stamp_refine n hi hj z).symm

/-- An individual beat. For the cheap terminal twist also supply the
low-cost reverse twist. -/
theorem beat [FlowTheory] (B : Baton)
    {f : Bool → PrescribedStep} {Q} (d : Duo 1 Q f)
    {p} (k : Rotor r p) (lo : 1 ≤ r) (up : r ≤ te 1)
    (stop : Rotor 1 ((f false).p 1)) {u} (rev : Rotor 1 u)
    (cancel : u ∘ (f false).p 1 = id) :
    Beat r ((B.chorus f).after p).p := by
  have a : ((B.chorus f).after p).p 0 = p := by rw [after_p, B.start d, id_comp]
  have b : ((B.chorus f).after p).p 1 = (f false).p 1 ∘ p := by rw [after_p, B.stop d]
  constructor
  · rintro s (rfl | rfl)
    · rw [a]; exact k.toAxialTwist
    · rw [b]; exact stop.toAxialTwist.comp k.toAxialTwist
  · rintro s (rfl | rfl) t _
    · rw [a]
      exact ⟨_, (B.clip d).pose t, rfl⟩
    · rw [b]
      refine ⟨_, ((B.clip d).pose t).rotor rev le_rfl te_one, ?_⟩
      rw [comp_assoc, ← comp_assoc u, cancel, id_comp, after_p]
  intro g θ
  have k' := k.rotate g
  refine .inl ?_
  unfold Function.comp
  simp only [after_p, rotate_comp]
  rw [show conjugate (O2.proper θ * g) p = conjugate g p by
    rw [rotate_mul, k'.toAxialTwist.prop]]
  exact (compare (B := B) d d _ g false (fun _ => by simp)).after k' lo up

end Baton
end HarmonicTransfer.Tip.PrescribedStep

end

end OAI.MathematicalPhysics.NavierStokes
