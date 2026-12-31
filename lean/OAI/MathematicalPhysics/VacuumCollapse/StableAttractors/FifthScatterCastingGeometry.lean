module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.Derivation.Extract
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Recipe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthPullFormula

/-!
# Geometry and plane matching on all proper faces

Near the interaction all participating leaf harmonics lie on charge
support. Merge them in proper faces; the recipe forces a mixed charge
with non-characteristic momentum. The projection law at the top
face identifies the outgoing harmonic by its key.

Given any model of the proper faces (Plan), we inductively compare
the actual jets to it. On singletons this is homogeneous transport.
On higher proper faces, the actual field is negligible away from
contact and a global size bound bootstraps downwards using the
algebraic gap, re-extracting symbol estimates after each step.

Build such a model in the matching frame from the pure plane-wave
calculation. Thus for the final equation we can accurately evaluate
the forcing term not involving the final wave itself. See
`Score.away` (missing leaf) and `Score.predicted`: near contact the
forcing is given by the plane residual with incoming jets predicted
by homogeneous transport. This comparison still includes carrier and
transport phases, the tiny input scaling κ, frequency factor squared,
and the frame pullback.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Dominance
set_option autoImplicit false
open scoped Accelerate FastAdditive

/-! ## Pullback on plane data -/

section
namespace Plane
open ER

variable (A : Mat 4)

private theorem unpack_eta_real (i j : Fin 4) : unpack (eta (R := ℂ)) i j = mink 3 i j := by
  rw [eta, unpack_pack_eq]
  · simp [mink, apply_ite Complex.ofReal]
  · intro a b; by_cases h : a = b <;> simp [h, Ne.symm]

private theorem pull_eta (i j : Fin 4) :
    unpack (pullSymℂ A eta) i j = (mink 3).pull A i j := by
  rw [unpack_pullSymℂ, Mat.pull, Mat.mm]
  simp only [Mat.mm, Mat.tp, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul,
    unpack_eta_real]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem det_pull_eta : Raw.det (pullSymℂ A eta) = - ((A.det : ℂ)^2) := by
  let g := (mink 3).pull A
  have e : Raw.det (pullSymℂ A eta) = g.det := by
    change _ = Complex.ofRealHom (Matrix.det (Matrix.of g))
    rw [RingHom.map_det, Raw.det]
    refine congrArg _ (Matrix.ext fun i j => pull_eta A i j)
  simp [e, g, Mat.det_pull, mink_det]

private theorem pullSymℂ_bd {K : Scale} {p} {A : ℋ (Mat 4)} {v : ℋ (Ten ℂ)}
    (ha : K.Bd 0 A) (hv : K.Bd p v) :
    K.Bd p (pullSymℂ A v) := by
  refine .pi fun i => ?_
  induction i using Sym2.inductionOn with
  | _ i j =>
    change K.Bd p (unpack (pullSymℂ A v) i j)
    simp only [unpack_pullSymℂ]
    unfold unpack
    refine .sum _ fun k _ => .sum _ fun l _ => ?_
    dominance only [(ha.coord k).coord i, (ha.coord l).coord j, hv.coord s(k, l)]

end Plane
end

namespace Ep.Cast.Derivation
open scoped Price
open ER

open Cell Fifth Scale
open Far (Charge)
open Finset

variable [Epoch] {N : ℕ} {e : ℝ}

/-! ## Stamped charges on proper faces -/

namespace Play
variable (r : Play N)

def letters (s : Finset (Fin N)) : Far.Word :=
  ∑ i ∈ s, Far.single (r.leaf i) (r.freq i)

omit [Epoch] in
private theorem letters_all : r.letters univ = r.n • r.row.leaves := by
  rw [letters, Far.Row.leaves, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, freq, mul_comm]

omit [Epoch] in
private theorem letters_support (inj : Function.Injective r.leaf) (hne : r.n ≠ 0)
    (s : Finset (Fin N)) :
    (r.letters s).support = s.image r.leaf := by
  apply Subset.antisymm
  · exact Far.support_sum fun i hi => Far.support_single (mem_image_of_mem _ hi)
  intro b hb
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  rw [Finsupp.mem_support_iff, letters, Finsupp.finsetSum_apply, sum_eq_single_of_mem i hi,
    Finsupp.single_eq_same]
  · exact mul_ne_zero (Far.sign_ne i) hne
  exact fun _ _ ne => Finsupp.single_eq_of_ne (inj.ne ne.symm)

variable [Cur]

def key (s : Finset (Fin N)) : Far.Word := r.batch.key r.cell s
def leafPort (i : Fin N) := r.cell.port (r.leaf i)
def leafCharge (i : Fin N) := Charge.harm (r.leafPort i) (r.freq i)

private theorem letters_proj (s : Finset (Fin N)) :
    r.key s = (book.recipe r.cell.vertex).proj (r.letters s) := by
  rw [letters, Far.Recipe.proj_sum]
  rfl

end Play

abbrev CloseBy (r : ℋ (Play N)) (x : ℋ (X 4)) := K.Bd (-a) (x - r.cell.loc)

variable [BeamOK] {r : ℋ (Play N)} {s : Finset (Fin N)} {x : ℋ (X 4)}
namespace SetUp

variable (h : SetUp e r)
include h

private theorem recipe : Ev (book.recipe r.cell.vertex = r.g.recipe) := by
  evt [cellNet, h.gate] with hn hg
  exact congrArg Gate.recipe (hn.wired.get_addr hg)

theorem out_slot : Ev (r.out ∈ r.cell.slots) :=
  h.out_mem.mono fun m => (mem_sdiff.mp m).1

theorem top_stamp : Stamp r.cell (r.key univ) r.topCharge := by
  have k := Stamp.harmonic h.ok h.out_slot h.tone
  refine ⟨k.toKind, k.vertex, ?_⟩
  evt [k.key, h.gate.valid.clear.wf, h.row, h.recipe] with e wf hr g
  rw [Play.topCharge, e, note, Play.letters_proj, Play.letters_all, g]
  obtain ⟨j, hj, rj⟩ := hr
  simpa only [rj] using (wf.proj_row hj r.n).symm

private theorem not_pure (hp : s ≠ univ) (hc : 2 ≤ s.card) :
    Ev (∀ b n, r.key s ≠ (book.recipe r.cell.vertex).proj (Far.single b n)) := by
  have ssub : s ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hp⟩
  evt [h.gate.valid.clear.wf, h.gate.valid.clear.uniform, h.row, h.admits.inj,
      h.tone.nonzero, h.recipe] with wf uni hr inj ne g
  obtain ⟨j, hj, rj⟩ := hr
  change Function.Injective r.leaf at inj
  rw [Play.letters_proj, g]
  apply wf.mixed_proper uni hj
  · rw [rj, Play.letters_support _ inj ne]
    exact ⟨image_subset_image ssub.1, fun d =>
      ssub.2 ((image_subset_image_iff inj).mp d)⟩
  · rw [Play.letters_support _ inj ne, card_image_of_injective _ inj]
    exact hc

theorem interference (hp : s ≠ univ) (hc : 2 ≤ s.card)
    {q : ℋ Charge} (hk : Ev (r.cell.key q = r.key s)) : Interference q := by
  have m : Ev (∃ v w, q = Charge.mixed v w) := ?_
  obtain ⟨v, p⟩ := Ev.exists_iff.mp m
  exact ⟨v, Ev.exists_iff.mp p⟩
  evt [h.not_pure hp hc, hk] with d hk
  rw [←hk, Cell.key] at d
  generalize q = z at *
  cases z with
  | mixed => exact ⟨_, _, rfl⟩
  | harm => exact (d _ _ rfl).elim
  | lf => exact (d r.out 0 (by rw [Finsupp.single_zero]; rfl)).elim

theorem leaf_slot (i : Fin N) : Ev (r.leaf i ∈ r.cell.slots) := h.admits.in_slots i
theorem leaf_port (i : Fin N) : Ev (r.cell.Has (r.leafPort i)) := h.admits.port i
theorem leaf_stamp (i : Fin N) :
    Stamp r.cell (r.key {i}) (r.leafCharge i) := h.admits.stamp i

theorem here (hx : CloseBy r x) : (view r.cell).has x :=
  (contact_near (.all rfl) h.out_port (by price only [a_pos]) hx).view h.out_port

theorem leaf_on (hx : CloseBy r x) (i : Fin N) : On (r.leafCharge i) x := by
  have hp := h.leaf_port i
  have hl : Ev (r.cell.leg = none) := .all rfl
  obtain ⟨_, t, b⟩ := contact_coords hl hp le_rfl (by price only [a_pos]) hx
  refine (charge (h.here hx)).harmonic.mpr ⟨hp, h.freq i, b, t.mono_left ?_⟩
  evt [hl, (duct_bounds hp).born] with l ht
  rw [Cell.lo, ite_eq_left l] at ht
  price

omit h in
private theorem momentum_join {p p' q : ℋ Charge} (hp : Kind r.cell p)
    (hp' : Kind r.cell p') (hq : Kind r.cell q)
    (hx : (view r.cell).has x) (hj : K.Joins carrier p p' q x) :
    K.Bd (-0.99) (momentum r.cell q x - (momentum r.cell p x + momentum r.cell p' x)) := by
  have c := view_carrier r.cell
  have b := Bd.of_dom (c.defect hx hj).val
  refine Bd.pi fun i => ?_
  have e : K.Bd (-0.99) (Complex.I * ν * (carrier.defect p p' q x i)) := by
    dominance only [b.coord i, ν_mag, c.small]
  refine e.neg.congr ?_
  evt [velocity hx hp hj.left, velocity hx hp' hj.right, velocity hx hq hj.out] with e f g
  simp only [Carrier.defect, Pi.sub_apply, Pi.add_apply, Complex.ofReal_sub,
    Complex.ofReal_add, g, e, f]
  ring

end SetUp

/-- Sum of derivative momenta; for comparison to the selected charge's actual momentum. -/
def Play.ripple [Cur] (r : Play N) (s : Finset (Fin N)) (x : X 4) :=
  ∑ i ∈ s, momentum r.cell (r.leafCharge i) x

structure Face (s : Finset (Fin N)) : Prop where
  ne : s.Nonempty
  proper : s ≠ univ

structure Higher (s : Finset (Fin N)) : Prop extends Face s where
  card : 2 ≤ s.card

omit [Epoch] [BeamOK] in
theorem Face.cases (hs : Face s) : (∃ i, s = {i}) ∨ Higher s := by
  rcases (Nat.succ_le_of_lt (card_pos.mpr hs.ne)).eq_or_lt with e|e
  · exact Or.inl (card_eq_one.mp e.symm)
  · exact Or.inr ⟨hs, e⟩

namespace SetUp
variable (h : SetUp e r)
include h

/-- Build by joins at x; thus simultaneously get activity and near-additivity. -/
private theorem build (hx : CloseBy r x) (hs : Face s) :
    ∃ q : ℋ Charge, Stamp r.cell (r.key s) q ∧ On q x ∧
      K.Bd (-0.99) (momentum r.cell q x - r.ripple s x) := by
  induction s using Finset.induction_on with
  | empty => exact (hs.ne.ne_empty rfl).elim
  | @insert i s hi ih =>
    have a := h.leaf_stamp i
    have b := h.leaf_on hx i
    rcases s.eq_empty_or_nonempty with rfl|hn
    · rw [insert_empty_eq]
      exact ⟨_, a, b, by simp only [Play.ripple, sum_singleton, sub_self]; exact .zero⟩
    obtain ⟨p, m, o, d⟩ := ih ⟨hn, by rintro rfl; simp at hi⟩
    have hv := h.here hx
    have c := charge hv
    obtain ⟨q, j⟩ := (view_carrier _).joins hv b o
    have k : Ev (r.cell.key q = r.key (insert i s)) := by
      evt [c.key_add j, a.key, m.key] with k d e
      simp [k, d, e, Play.key, Batch.key, hi]
    have l := h.interference hs.proper
      (by simpa [hi] using Nat.succ_le_of_lt (card_pos.mpr hn)) k
    have t : Kind r.cell q := ⟨j.out.mem, .inl l⟩
    refine ⟨_, ⟨t, c.atVertex j.out, k⟩, j.out, ?_⟩
    refine ((momentum_join a.toKind m.toKind t hv j).add d).congr ?_
    evt []
    unfold Play.ripple
    rw [sum_insert hi]; abel

theorem selects : ∃ q, Selects r.cell r.batch q := by
  have a (s : Finset (Fin N)) : ∃ q : ℋ Charge, s.Nonempty → Stamp r.cell (r.key s) q := by
    by_cases hs : s.Nonempty
    · by_cases e : s = univ
      · subst s; exact ⟨_, fun _ => h.top_stamp⟩
      have hc : CloseBy r r.cell.loc := by simp only [CloseBy, sub_self]; exact .zero
      obtain ⟨q, m, _⟩ := h.build hc ⟨hs, e⟩
      exact ⟨_, fun _ => m⟩
    · exact ⟨default, fun t => (hs t).elim⟩
  choose q k using a
  exact ⟨fun s => q s, k⟩

theorem full : (univ : Finset (Fin N)).Nonempty := by
  rw [← card_pos, card_univ, Fintype.card_fin]
  rcases h.arity with a|a <;> omega

theorem missing_leaf (hx : (view r.cell).has x) (hn : ¬ CloseBy r x) :
    ∃ i : Fin N, ¬ On (r.leafCharge i) x := by
  by_contra! all
  have w (i : Fin N) := ((charge hx).harmonic.mp (all i)).2.2.1
  have m : 2 ≤ N := by rcases h.arity with a|a <;> omega
  obtain ⟨i, j, ne⟩ : ∃ i j : Fin N, i ≠ j := ⟨⟨0, by omega⟩, ⟨1, m⟩, by simp⟩
  apply hn
  refine (SceneOK.bounds h.ok).proximity (.all rfl) (view_loc (.all rfl) hx)
    (h.leaf_port i) (h.leaf_port j) ?_ le_rfl (w i) (w j)
  evt [cellNet, h.ok, h.admits.inj, h.leaf_slot i, h.leaf_slot j] with _e ok f a b
  intro e
  apply f.ne ne
  exact (ok.slot a).symm.trans ((congrArg _ e).trans (ok.slot b))
end SetUp

/-- Selection of charges for the faces of a row. -/
abbrev Votes (N : ℕ) := Finset (Fin N) → Charge

namespace Play
variable [Cur] (r : Play N)

def page (s : Finset (Fin N)) := r.batch.page r.cell r.f s
def env (q : Votes N) (s : Finset (Fin N)) := r.page s (q s)
def jet (q : Votes N) (x : X 4) :=
  stack r.cell r.f (r.batch.page r.cell r.f) q x

def sourceTerm (q : Votes N) (x : X 4) := forcing (low r.f x) (r.jet q x) univ
end Play

/-- A row setup with stamped selection. Thus charges are pinned down
(on nonempty faces), giving activity near contact on proper faces.
And selection lets us use the pointwise equations. -/
structure Score (e : ℝ) (r : ℋ (Play N)) (q : ℋ (Votes N)) : Prop extends SetUp e r where
  chosen : Selects r.cell r.batch q

namespace Score
variable {q : ℋ (Votes N)} (h : Score e r q)
include h

theorem mode (hs : s.Nonempty) : Mode e r.cell (q s) (r.env q s) :=
  h.admits.mode (h.chosen _ hs)

theorem balance (hx : (view r.cell).has x) : Balance (low r.f x) (r.jet q x) :=
  h.admits.balance h.chosen hx

private theorem stamped {p : ℋ Charge} (hs : s.Nonempty) (a : Stamp r.cell (r.key s) p) :
    Ev (q s = p) :=
  let b := h.chosen s hs; a.unique h.ok b.listed b.vertex b.key

theorem leaf (i : Fin N) : Ev (q {i} = r.leafCharge i) :=
  h.stamped (singleton_nonempty _) (h.leaf_stamp _)

theorem active (hx : CloseBy r x) (hs : Face s) :
    On (q s) x ∧ K.Bd (-0.99) (momentum r.cell (q s) x - r.ripple s x) := by
  obtain ⟨_, m, o, b⟩ := h.build hx hs
  have eq := h.stamped hs.ne m
  exact ⟨On.congr o (by evt [eq]; rw [eq]), b.congr (by evt [eq]; rw [eq])⟩

theorem higher (hs : Higher s) : Interference (q s) :=
  h.interference hs.proper hs.card (h.chosen _ hs.ne).key

theorem anchor (hx : (view r.cell).has x) (hs : Higher s) (ho : On (q s) x) :
    CloseBy r x :=
  let ⟨_, _, eq⟩ := h.higher hs; ((charge hx).mixed (On.congr ho eq)).2

end Score

omit [BeamOK] in
theorem Play.jet_eq [Cur] (r : Play N) (q : Votes N) (x : X 4) (hs : s.Nonempty) :
    r.jet q x s = input r.cell (q s) (r.env q s) x := by
  rw [jet, stack, ite_eq_right hs.ne_empty]; rfl

namespace Score
variable {q : ℋ (Votes N)} (h : Score e r q)
include h

/-- Negligibility of final-face forcing away from the contact. -/
theorem away (hx : (view r.cell).has x) (hn : ¬ CloseBy r x) :
    K.Negl (r.sourceTerm q x) := by
  obtain ⟨i, hi⟩ := h.missing_leaf hx hn
  refine (h.balance hx).missing (mem_univ i) ?_
  intro s d m
  have hs : Face s := ⟨⟨i, m⟩, d.ne⟩
  refine ((h.mode hs.ne).quiet hx ?_).congr (.all (r.jet_eq q x hs.ne).symm)
  rcases hs.cases with ⟨j, rfl⟩|hs
  · cases mem_singleton.mp m
    exact fun o => hi (On.congr o (h.leaf i))
  · exact fun o => hn (h.anchor hx hs o)

end Score

/-! ## Comparison to a model on overlap -/

namespace Play
variable [Cur] (r : Play N)

def leafAngle (i : Fin N) (x : X 4) : ℝ :=
  phase r.cell (r.leafCharge i) x +
    let d := r.cell.tube (r.leafPort i)
    r.freq i * shift d r.f r.cell.lo (d.time x) (d.labels x)

/-- Predicted singleton field near contact. Includes κ, carrier and LF phases. -/
def forecast (i : Fin N) (x : X 4) :=
  (cis (r.leafAngle i x) * κ) • nominalIn r.cell (r.leaf i) (r.u (r.leaf i)) x

end Play

/-- Requirements for a comparison model at a point near contact.
Zero model residual required only on higher proper faces. Top
entry set to zero so model residual there predicts the forcing. -/
structure Plan (e : ℝ) (r : ℋ (Play N)) (q : ℋ (Votes N))
    (x : ℋ (X 4)) (k : ℋ (Stack (Fin N))) : Prop where
  medium : Close (prec e) 0 (low r.f x).j (k ∅)
  leaf (i : Fin N) :
    Close (prec e) 0 (plane (momentum r.cell (r.leafCharge i) x) (r.forecast i x)) (k {i})
  higher {s : Finset (Fin N)} (_ : Higher s) :
    Ev (residual k 0 s = 0) ∧
    ∃ w : ℋ (Ten ℂ), Close (prec e) 0 (k s) (plane (momentum r.cell (q s) x) w)
  top : Ev (k univ = 0)

variable {q : ℋ (Votes N)}

theorem elapsed_zero (hx : (view r.cell).has x) : elapsed r.cell x = 0 := by
  have d := (elapsed_bounds hx).2
  rw [SetUp.duration_zero r] at d
  exact le_antisymm d.2 d.1

omit [Epoch] [BeamOK] in
theorem cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp [cis, mul_add, Complex.exp_add]

namespace Score
variable (h : Score e r q)
include h

theorem first (hx : CloseBy r x) (i : Fin N) :
    Close (prec e) 0 (r.jet q x {i})
      (plane (momentum r.cell (r.leafCharge i) x) (r.forecast i x)) := by
  let a : ℋ CTenF := r.page {i} (r.leafCharge i)
  let u : ℋ Profile := r.batch.data i
  have m : Solo e r.cell (r.leafPort i) (r.freq i) r.f a u := h.admits.solo h.chosen i
  have hu : Meets u (-0.0000001) := (h.data i).pays
  have hv := h.here hx
  have hm := h.leaf_on hx i
  have b := m.field hu hv ((charge hv).harmonic.mp hm).2.2.1
  rw [SetUp.duration_zero r] at b
  have g : K.Sym e 0 a x := by
    refine m.price_local hv fun y hy _ => (m.budget hu (m.forces _) _ hy).mono ?_
    rw [elapsed_zero hy]
    have : Ladder := inferInstance
    price only
  have ek : Eikonal e r.cell (r.leafCharge i) x :=
    eikonal hv m.freq m.kind hm
  have w := (cis_mag (phase r.cell (r.leafCharge i) x)).bd
  have c : Close (prec e) 0 (r.forecast i x) (emit r.cell (r.leafCharge i) a x) := by
    refine .of_bd ((w.smul g.kval).mono (by price)) (by unfold prec; price only [m.freq.2]) ?_
    refine ((w.smul b).neg.mono (by unfold prec; price)).congr ?_
    evt []
    rw [emit, smul_sub, neg_sub]
    refine congrArg (· - _) ?_
    simp only [free, rotation, u, Play.batch, Pi.smul_apply,
      Matrix.mulVec_smul, Play.forecast, Play.leafAngle, cis_add, mul_smul]
    rfl
  have d := (ek.plane_close (by price only [m.freq.2]) g).weaken
    (show e-1 ≤ prec e by unfold prec; price only [m.freq.pos])
  refine (d.trans ((Close.refl _ ek.active).plane c.symm)).congr ?_ (.all rfl)
  evt [h.leaf i] with t
  rw [r.jet_eq q x (singleton_nonempty _), Play.env, t]

theorem forecast_bd (hx : CloseBy r x) (i : Fin N) : K.Bd 0 (r.forecast i x) :=
  .pi fun j => (h.first hx i).right.coord (.g j)

/-- Pointwise step: assuming comparison on subfaces, a price p ≥ 0
gives comparison (all sizes shifted by p) by non-characteristic gap,
thus also gives an improved price. -/
private theorem improve {k : ℋ (Stack (Fin N))}
    (hx : CloseBy r x) (m : Plan e r q x k)
    (hs : Higher s)
    (agree : ∀ t, t ⊂ s → Close (prec e) 0 (r.jet q x t) (k t))
    {p : ℝ} (hp : 0 ≤ p) (b : K.Sym e p (r.env q s) x) :
    Close (prec e) p (r.jet q x s) (k s) ∧ K.Bd (max 0 (p-0.5)) (r.env q s x) := by
  have hv := h.here hx
  have he := h.lf.cap
  have hm := (h.active hx hs.toFace).1
  have ek := eikonal hv he (h.mode hs.ne).kind hm
  have d := (ek.plane_close (by price only [he.2]) b).weaken
    (show e-1 ≤ prec e by unfold prec; price only [he.pos])
  obtain ⟨eqn, w, c⟩ := m.higher hs
  obtain ⟨a, j⟩ := (h.balance hv).off (fog h.lf hv) hp ek.active
    (gap hv (h.higher hs) hm) hs.ne agree eqn
    (d.congr (.all (r.jet_eq q x hs.ne).symm) (.all rfl)) c
  have w₀ : K.Bd 0 w := .pi fun i => c.right.coord (.g i)
  have v : K.Bd (max 0 (p-0.5)) (emit r.cell (q s) (r.env q s) x) := by
    have small : p+prec e ≤ max 0 (p-0.5) := by
      apply le_max_of_le_right; unfold prec; price only [he.2]
    simpa only [sub_add_cancel] using (a.error.mono small).add (w₀.mono (le_max_left ..))
  unfold emit at v
  exact ⟨j, by dominance only [v, cis_mag (phase r.cell (q s) x)]⟩

variable {k : ℋ (X 4 → Stack (Fin N))}
    (model : ∀ x : ℋ (X 4), CloseBy r x → Plan e r q x (k x))
include model

/-- Induct on faces. Bootstrap within each higher face: enrich value
bounds to derivative bounds; improve until price zero. -/
private theorem proper (hs : s ≠ univ) :
    ∀ x : ℋ (X 4), CloseBy r x → Close (prec e) 0 (r.jet q x s) (k x s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hn
    · exact fun x hx => (model _ hx).medium.congr ((h.balance (h.here hx)).base.mono Eq.symm)
        (.all rfl)
    rcases (Face.cases ⟨hn, hs⟩) with ⟨i, rfl⟩|hs'
    · exact fun x hx => (h.first hx i).trans ((model _ hx).leaf i)
    have go (x : ℋ (X 4)) (hx : CloseBy r x) (p) (hp : 0 ≤ p) :=
      h.improve hx (model _ hx) hs' (fun t ht => ih t ht
        (by rintro rfl; exact ht.2 (subset_univ _)) x hx) hp
    have m := h.mode hn
    let P (p : ℝ) := ∀ x : ℋ (X 4), (view r.cell).has x → K.Bd p (r.env q s x)
    have enrich {x : ℋ (X 4)} {p} (hx : CloseBy r x) (b : P p) :=
      m.price_local (h.here hx) (fun y hy _ => b y hy)
    suffices b : P 0 from fun x hx => (go x hx 0 le_rfl (enrich hx b)).1
    obtain ⟨r₀, c⟩ := m.crude
    refine arch_back P (d := 0.5) (by norm_num) r₀ (fun _ hr x hx => (c x hx).kval.mono hr) ?_
    intro p hp b x hv
    by_cases ho : On (q s) x
    · have hx := h.anchor hv hs' ho
      simpa only [add_sub_cancel_right, max_eq_right hp] using
        (go x hx (p+0.5) (by positivity) (enrich hx b)).2
    exact (m.silent hv ho _).kval

theorem top_comparison (hx : CloseBy r x) :
    Close (prec e) 0 (((low r.f x).det ^ 2) • r.sourceTerm q x)
      (residual (k x) 0 univ) :=
  Balance.final_residual (fog h.lf (h.here hx)) univ
    (fun _ ht => h.proper model ht.ne _ hx) (model _ hx).top

end Score

/-! ## The pulled-back Minkowski model -/

section
omit [Epoch] [BeamOK]

variable (A : Mat 4) (P : Collision N) (ω : ℂ) (v : Fin N → Ten ℂ)

def idealCovector (i : Fin N) :=
  ω • Plane.pullVec A (Plane.weights P i)

def idealStack (s : Finset (Fin N)) :=
  plane (∑ i ∈ s, idealCovector A P ω i) (pullSymℂ A (Plane.fill P v s))

private theorem lists_plane (p : Fin N → Four ℂ) (g : Ten (Nil (Fin N) ℂ)) :
    lists (fun s => plane (∑ i ∈ s, p i) (fun k => (g k).coeff s)) = Plane.inp p g := by
  funext i
  cases i <;> rfl

private theorem lists_ideal :
    lists (idealStack A P ω v) = Plane.inp (idealCovector A P ω)
      (Plane.pullAll A (Plane.solve (Plane.weights P) (Plane.invSym P) v)) :=
  lists_plane (idealCovector A P ω)
    (Plane.pullAll A (Plane.solve (Plane.weights P) (Plane.invSym P) v))

private theorem term_eq (z : Nil (Fin N) ℂ) (s : Finset (Fin N)) (c : ℂ)
    (h : z.coeff s = c) : term s z = c := h

/-- Translate plane solution's residual into stack notation. -/
theorem ideal_residual (hd : A.det ≠ 0) (hp : P.Ok) (s : Finset (Fin N)) :
    residual (idealStack A P ω v) 0 s =
      if s = univ then
        ((A.det : ℂ)^4 * ω^2) • pullSymℂ A (Plane.fire P v)
      else 0 := by
  have z : (fun _ : IdS => Nil.C (0 : ℂ)) = (0 : Ten (Nil (Fin N) ℂ)) := by
    funext; exact map_zero _
  funext i
  simp only [residual, resid, lists_ideal, Pi.zero_apply, z, smul_zero, sub_zero]
  have e := term_eq _ _ _ (Plane.pull_residual hp v hd ω s i)
  exact e.trans (by split <;> rfl)

end

namespace Play
variable [Cur] (r : Play N)

abbrev collision : Collision N := r.row.collision r.L
abbrev map (x : X 4) := r.A.ortho x

def scale (x : X 4) : ℂ := r.n * (r.A.invOmega x : ℂ)

def incident (x : X 4) (i : Fin N) :=
  pullSymℂ (r.map x).inv (r.forecast i x)

/-- Model stack: plane solution in matching frame with singleton
forecasts as input; use only near contact. -/
def model (x : X 4) : Stack (Fin N) :=
  idealStack (r.map x) r.collision (r.scale x) (r.incident x)

/-- Predicted top forcing from that solution. -/
def flash (x : X 4) : Ten ℂ :=
  (r.scale x)^2 • pullSymℂ (r.map x) (Plane.fire r.collision (r.incident x))

end Play

namespace SetUp
variable (h : SetUp e r)
include h

theorem reg : Collision.Reg K r.collision := by
  obtain ⟨_, hi⟩ := Ev.exists_iff.mp h.row
  exact h.gate.valid.clear.collision (hi.mono And.left) (hi.mono And.right)

omit [BeamOK] in
theorem prec_nonpos : prec e ≤ 0 := by unfold prec; price only [h.lf.cap.2]

omit [BeamOK] in
theorem tol : -0.99 ≤ prec e := by unfold prec; price only [h.lf.cap.pos]

theorem site (hx : CloseBy r x) : Match r.g r.ep x r.A := h.frame x (h.here hx)

theorem invertible (hx : CloseBy r x) : Ev ((r.map x).det ≠ 0) :=
  (h.site hx).det.lo.ne_zero

omit [BeamOK] in
theorem approx {E : Type} [NormedAddCommGroup E] {u v : ℋ E}
    (hu : K.Bd 0 u) (d : K.Bd (-0.99) (u-v)) : Close (prec e) 0 u v :=
  .symm (.of_bd hu h.prec_nonpos (by simpa only [neg_sub] using d.neg.mono h.tol))

theorem base (hx : CloseBy r x) :
    Close (prec e) 0 (low r.f x).j (plane 0 (pullSymℂ (r.map x) Plane.eta)) := by
  have j := (fog h.lf (h.here hx)).compare.j
  have c : Close (prec e) 0 (nominal x).j.g (pullSymℂ (r.map x) Plane.eta) := by
    refine h.approx j.metric.right (.pi fun k => ?_)
    induction k using Sym2.inductionOn with
    | _ i l =>
      refine (((h.site hx).metric.coord i).coord l).mono_left ?_
      evt []
      rw [Pi.sub_apply, nominal_g]
      change ‖(g0 x s(i, l) : ℂ) - unpack (pullSymℂ (r.map x) Plane.eta) i l‖ ≤ _
      rw [Plane.pull_eta, ←Complex.ofReal_sub, Complex.norm_real]
      exact le_rfl
  refine j.trans ((Close.zero.plane c).congr ?_ (.all rfl))
  evt []
  simp only [plane, Pi.zero_apply, zero_smul, smul_zero, Ground.flat]
  rfl

open Complex (I)

omit h [Epoch] [BeamOK] in
private theorem covector_eq (r : Play N) (x : X 4) (i : Fin N) (k : Fin 4) :
    idealCovector (r.map x) r.collision (r.scale x) i k =
      I * r.freq i *
        ((r.A.invOmega x • (r.map x).tp.mv (r.L (r.leaf i)).cov) k : ℂ) := by
  have l : r.collision.leaf i = r.L (r.leaf i) := rfl
  simp only [idealCovector, Plane.pullVec, Plane.weights, l, Play.scale, Play.freq,
    Pi.smul_apply, smul_eq_mul, Mat.mv, Mat.tp, Complex.ofReal_mul, Complex.ofReal_sum,
    Int.cast_mul, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem wave (hx : CloseBy r x) (i : Fin N) :
    Close (prec e) 0 (momentum r.cell (r.leafCharge i) x)
      (idealCovector (r.map x) r.collision (r.scale x) i) := by
  have v := h.here hx
  have hp := h.leaf_port i
  refine h.approx (duct_eikonal v h.lf.cap hp (h.freq i)).active (.pi fun k => ?_)
  let d : ℋ (X 4) := (r.cell.tube (r.leafPort i)).cov x -
    r.A.invOmega x • (r.map x).tp.mv (r.L (r.leaf i)).cov
  have b : K.Bd (-0.99) (d k) := ((h.site hx).cov (h.leaf_slot i)).coord k
  have a : K.Bd (-0.99) (I * r.freq i * d k) := by
    dominance only [b, tone_complex (h.freq i)]
  refine a.congr ?_
  evt [duct_momentum v hp (r.freq i)] with g
  rw [Pi.sub_apply, covector_eq, Play.leafCharge, g, ←mul_sub, ←Complex.ofReal_sub]
  rfl

end SetUp

omit [Epoch] [BeamOK] in
theorem Close.divide {p} {z t : ℋ ℂ} {u v : ℋ (Ten ℂ)}
    (hz : K.Mag 0 z) (ht : K.Mag 0 t) (c : Close p 0 z t)
    (d : Close p 0 (z • u) (t • v)) : Close p 0 u v := by
  have a := (c.inv hz ht).smul d
  rw [zero_add] at a
  exact a.congr (hz.lo.ne_zero.mono (fun b => inv_smul_smul₀ b _))
    (ht.lo.ne_zero.mono (fun b => inv_smul_smul₀ b _))

namespace Score
variable (h : Score e r q)
include h

theorem incoming (hx : CloseBy r x) : K.Bd 0 (r.incident x) :=
  .pi fun i => Plane.pullSymℂ_bd
    ((h.site hx).ortho.mat_inv₀ (h.site hx).det.lo) (h.forecast_bd hx i)

theorem composite (hx : CloseBy r x) (hs : Face s) :
    Close (prec e) 0 (momentum r.cell (q s) x)
      (∑ i ∈ s, idealCovector (r.map x) r.collision (r.scale x) i) := by
  obtain ⟨m, b⟩ := h.active hx hs
  have u := (eikonal (h.here hx) h.lf.cap (h.mode hs.ne).kind m).active
  exact (h.approx u b).trans (Close.sum _ fun i _ => h.wave hx i)

theorem plan (x : ℋ (X 4)) (hx : CloseBy r x) : Plan e r q x (r.model x) := by
  have ok := h.reg.ok
  have det := h.invertible hx
  constructor
  · refine (h.base hx).congr (.all rfl) ?_
    evt [ok]
    rw [Play.model, idealStack, sum_empty, Plane.fill_empty ok]
  · intro i
    refine ((h.wave hx i).plane (.refl _ (h.forecast_bd hx i))).congr (.all rfl) ?_
    evt [ok, det]
    rw [Play.model, idealStack, sum_singleton, Plane.fill_singleton ok, Play.incident,
      ← pullSymℂ_mm, Mat.inv_mm_self det, pullSymℂ_one]
  · intro s hs
    have b := Plane.pullSymℂ_bd (h.site hx).ortho
      ((Plane.fill_bd h.reg (h.incoming hx)).coord s)
    refine ⟨?_, _, (h.composite hx hs.toFace).symm.plane (.refl _ b)⟩
    evt [ok, det]
    rw [Play.model, ideal_residual _ _ _ _ det ok, ite_eq_right hs.proper]
  · evt [ok]
    rw [Play.model, idealStack, Plane.fill_full ok, map_zero]
    simp only [plane, smul_zero]
    funext k; cases k <;> rfl

/-- Final forcing comparison on overlap. -/
theorem predicted (hx : CloseBy r x) :
    Close (prec e) 0 (r.sourceTerm q x) (r.flash x) := by
  have b := (h.balance (h.here hx)).det.pow 2
  rw [zero_mul] at b
  have f : K.Mag 0 (((r.map x).det : ℂ)^4) := by
    have g : K.Mag 0 (r.map x).det := (h.site hx).det
    constructor <;> dominance only [g]
  apply Close.divide b f
  · have d : Close (prec e) 0 (low r.f x).det (- ((r.map x).det : ℂ)^2) :=
      (h.base hx).metric.det.congr (.all rfl) (.all (Plane.det_pull_eta _))
    exact (d.mul₀ d).congr (.all (sq _).symm) (by evt []; ring)
  · refine (h.top_comparison h.plan hx).congr (.all rfl) ?_
    evt [h.reg.ok, h.invertible hx] with ok det
    rw [Play.model, ideal_residual _ _ _ _ det ok, ite_eq_left rfl, mul_smul, Play.flash]

end Score

end Ep.Cast.Derivation

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
