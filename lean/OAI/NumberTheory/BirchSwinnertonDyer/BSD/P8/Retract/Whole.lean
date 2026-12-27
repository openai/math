module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.StepDown.StepDown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Ramp.Ramp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Daylight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Restriction.Pin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FoldSector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.WideDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Fence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter


set_option autoImplicit false
noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Retract
open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Lv P3 Vol Paired P4 Fold Spec.SD Filter
open Ramp Tier StepDown

variable {P : Probe} [P.Saturated]

abbrev Ticking {X Y : ℤ → EntCat (Ban ℂ P)} (a b : ℝ) (f : ∀ n, X n ⟶ Y n) :=
  Ticks idx (fun n => ell (idx n)) (fun _ => a) (fun _ => b) (fun n => (f n).mat)

abbrev ball (p : Plan) (i : Tier) (n : ℤ) (X : EntCat (Ban ℂ P)) : Radius X :=
  p.rad i n X.seq.toShape

abbrev side (q : ℤ × ℂ) := |idx q.1| + ell ‖q.2‖

/-- Estimates for a particular path. -/
structure Leap (p : Plan) {X Y : ℤ → EntCat (Ban ℂ P)} (a : ℝ) (t : Tag) (i j : Tier)
    (f : ∀ n, X n ⟶ Y n) : Prop where
  fit (n : ℤ) :
    ∃ l : Label, a ≤ l.a ∧ EBound l (f n).mat ∧ Fits p.exponent (p.rate i n) (p.rate j (t.dst n)) l
  pay : Poly idx (fun n => (p.loss n)⁻¹)
  decay : EDecay idx (fun n => (f n).mat) (fun n => ball p i n (X n))
    (fun n => ball p j (t.dst n) (Y n)) p.loss (fun _ => 0)
  east (ha : a = 5) : PDecay side (fun q => (f q.1).mat.eval q.2)
    (fun q => ball p i q.1 (X q.1)) (fun q => ball p j (t.dst q.1) (Y q.1))
    (fun q => p.loss q.1) (fun q => Course 5 q.2)

variable {p : Plan} {a b : ℝ} {t : Tag} {i j : Tier}

private lemma apply_gap {C : Type*} [Category C] [Preadditive C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {R : Type}
    [AddCommMonoid R] [SemilatticeSup R] {S : WSys.{0} C R} [S.Law]
    {I : Type} {u w : I → ℝ} {X Y : I → DSeq C} {F : ∀ q, Mat (X q) (Y q)}
    {n : I → ℤ} {l : ℤ → Label} {r : I → R}
    (room : ∀ k, Room p i j k (t.dst k) (l k))
    (hK : Poly idx (fun k => (l k).K)) (hp : Poly idx (fun k => (p.loss k)⁻¹))
    (hn : Poly u (fun q => idx (n q)))
    (hX : ∀ q, (X q).toShape.Nonneg) (hY : ∀ q, (Y q).toShape.Nonneg)
    (h : DWt S u (fun q => l (n q)) r w F) :
    DecayWt S u F (fun q => p.rad i (n q) (X q).toShape)
      (fun q => p.rad j (t.dst (n q)) (Y q).toShape) (fun q => p.loss (n q)) r w := by
  refine ⟨h.source, h.target,
    ⟨fun q => p.loss_pos _, (hn.trans (hp.comp n)).moderate⟩, ?_⟩
  have z := (Poly.const u 2).mul (hn.trans (hK.comp n))
  refine h.entries.of_le_add ((Entry.poly u).trans (z.comp Entry.i)) ?_
  intro e
  have g := add_le_add_right ((room (n e.i)).gap _ _ (hX e.i e.x) (hY e.i e.y)) (w e.i)
  exact g.trans (by unfold Plan.rad; linarith)

lemma side_poly : Poly side (fun q => idx q.1) := by unfold side; growth_bound

section
variable {X Y : ℤ → EntCat (Ban ℂ P)} {f : ∀ n, X n ⟶ Y n}

lemma leap (path : Ramp.Path a t i j) (h : Ticking a b f)
    (hX : ∀ n, (X n).toShape.Nonneg) (hY : ∀ n, (Y n).toShape.Nonneg) :
    ∀ᶠ p in choices, Leap p a t i j f := by
  obtain ⟨_,re,he⟩ := h.fold_runs (fun _ => le_rfl)
  obtain ⟨_,rd,hd⟩ := h.daylight
  have kd := rd.budget.poly_ell
  filter_upwards [loss_poly, room path re.delay re.budget, room path (fun n => (rd.a n).ge) kd]
    with p hp e d
  refine ⟨fun n => ⟨_,re.delay n,he.toBound n,(e n).fits⟩, hp,
    apply_gap (n := id) e re.budget hp (.refl _) hX hY he, ?_⟩
  rintro rfl
  refine apply_gap d kd hp side_poly (fun q => hX q.1) (fun q => hY q.1) ?_
  -- as in DRuns.east; b is constant here
  refine hd.of_le_add (Poly.const _ (b^2)) (fun q => ?_)
  exact typeShift_le (h.ab q.1) (fun _ ht => Course.le_of_time ht.1 ht.2 _)

abbrev Stages (X : ℤ → EntCat (Ban ℂ P)) := fun n => stage (X n)

abbrev Narrow (X : ℤ → EntCat (Ban ℂ P)) : Prop :=
  ThinLanes Ban.rank (fun n => (X n).seq.base)

namespace Leap

def move (h : Leap p a t i j f) : ∀ n, stage (X n) ⟶ stage (Y n) :=
  fun n => (Play.exists_of (h.decay.decays n)).choose

lemma play (h : Leap p a t i j f) (n : ℤ) :
    Play (f n) (ball p i n (X n)) (ball p j (t.dst n) (Y n)) (h.move n) :=
  (Play.exists_of (h.decay.decays n)).choose_spec

end Leap
end

section
namespace Leap

variable {X Y : ℤ → EntCat (Ban ℂ P)} {f : ∀ n, X n ⟶ Y (t.dst n)}

lemma rapid (h : Leap p a t i j f) (hy : Narrow Y) :
    LaneEntire (Y := Stages Y) (depthPile hy) (.tag t) h.move :=
  h.decay.laneEntire (.tag t) (Y := fun n => (Y n).seq) hy h.pay (fun n => (h.play n).emits)

lemma value (h : Leap p 5 t i j f) (hy : Narrow Y) :
    LaneStrong (fun z => ell ‖z‖) (Course 5) (depthPile hy) (.tag t)
      (fun q => (Entire.eval q.2).map (h.move q.1)) := by
  refine ((h.east rfl).laneStrong (.tag t) (w := Course 5) (Y := fun n => (Y n).seq.base)
    (u := fun z => ell ‖z‖) hy ?_ (side_poly.trans (h.pay.comp Prod.fst))).congr
    (fun q => ((h.play q.1).emits.eval (h.move q.1).isEntire q.2).emit_eq)
  unfold side idx
  growth_bound

end Leap
end

abbrev Panel (P : Probe) [P.Saturated] := Pair (EntCat (Ban ℂ P)) ℤ

structure Rays (Q : Panel P) : Prop extends Strict Ban.rank Q where
  tick (t : Tag) : ∃ b, Ticking 5 b (δ Q t)

structure Trained (Q : Panel P) (p : Plan) : Prop extends Strict Ban.rank Q where
  leap (t : Tag) (i j : Tier) : Leap p 5 t i j (δ Q t)

variable {Q : Panel P}

lemma train (h : Rays Q) : ∀ᶠ p in choices, Trained Q p := by
  suffices e : ∀ᶠ p in choices, ∀ t i j, Leap p 5 t i j (δ Q t) from
    e.mono fun _ k => ⟨h.toStrict,k⟩
  simp only [Filter.eventually_all]
  intro t i j
  obtain ⟨_,ht⟩ := h.tick t
  exact leap (.inl rfl) ht h.nonneg (fun _ => h.nonneg _)

namespace Trained

variable (h : Trained Q p) (k : Tier)

def blocks : Blocks (Stages Q.R) :=
  Blocks.of (fun t => (h.leap t k k).move) + .basic _

lemma play (t : Tag) (n : ℤ) :
    Play (Q.blocks.get t n) (ball p k n (Q.R n)) (ball p k (t.dst n) (Q.R (t.dst n)))
      ((h.blocks k).get t n) := by
  rw [blocks, Blocks.add_get, Blocks.of_apply]
  have e : Q.blocks.get t n = δ Q t n + (Blocks.basic Q.R).get t n := by rw [δ, Blocks.sub_get, sub_add_cancel]
  rw [e]
  refine ((h.leap t k k).play n).add ?_
  cases t
  · exact Play.zero
  · exact Play.zero
  · exact Play.zero
  · exact Play.id

-- Same argument as Lift.isDiff in P4.Spec.Linear
lemma diff : IsDiff (h.blocks k) where
  aa n := (((h.play k .a n).comp (h.play k .a (n+1))).add
    ((h.play k .b n).comp (h.play k .p (n+1+1)))).eq .zero (Q.isDiff.aa n)
  ab n := (((h.play k .a n).comp (h.play k .b (n+1))).add
    ((h.play k .b n).comp (h.play k .c (n+1+1)))).eq .zero (Q.isDiff.ab n)
  pa n := (((h.play k .p n).comp (h.play k .a n)).add
    ((h.play k .c n).comp (h.play k .p (n+1)))).eq .zero (Q.isDiff.pa n)
  pb n := (((h.play k .p n).comp (h.play k .b n)).add
    ((h.play k .c n).comp (h.play k .c (n+1)))).eq .zero (Q.isDiff.pb n)

abbrev tier : Pair (Entire (Ban ℂ P)) ℤ := ⟨_,_,h.diff k⟩

lemma delta (t : Tag) : δ (h.tier k) t = (h.leap t k k).move := by
  change ((h.blocks k) - .basic _).get t = _
  rw [blocks, add_sub_cancel_right]
  funext n
  rw [Blocks.of_apply]

abbrev pile : DeckPile (baseSeq (Stages Q.R)) := depthPile h.thin

lemma rapid : LaneRapid (h.tier k) h.pile := by
  intro t
  change LaneEntire (Y := Stages Q.R) h.pile (.tag t) (δ (h.tier k) t)
  rw [h.delta]
  exact (h.leap t k k).rapid (Y := Q.R) h.thin

lemma value (t : Tag) :
    LaneStrong (fun z => ell ‖z‖) (Course 5) h.pile (.tag t)
      (fun q => (Entire.eval q.2).map (δ (h.tier k) t q.1)) := by
  rw [h.delta]
  exact (h.leap t k k).value (Y := Q.R) h.thin

lemma bounds : PairBounds (h.tier k) h.pile 5 :=
  ⟨by norm_num,h.rapid k,h.value k⟩

end Trained

abbrev one : Speed := .mk 1 zero_lt_one

lemma ball_unit (k : Tier) (n : ℤ) (X : EntCat (Ban ℂ P)) :
    ball .unit k n X = X.seq.level (Plan.unit.rate k n) := by
  funext x
  simp only [ball, Plan.rad, Plan.exponent, geo_half]

lemma Trained.unit (h : Trained Q .unit) :
    h.tier base = realize Q one := by
  have e : h.blocks base = realizedBlocks Q one := by
    apply Blocks.get_ext
    intro t n
    have g := h.play base t n
    rw [ball_unit, ball_unit] at g
    exact g.eq (h.acts one t n).emits rfl
  exact congrArg (fun u : {x // IsDiff x} => Pair.mk _ _ u.2)
    (show (⟨_,h.diff base⟩ : {x // IsDiff x}) = ⟨_,(realize Q one).isDiff⟩ from Subtype.ext e)

end BSD.P8.Retract


namespace BSD.P8.Retract
open _root_.CategoryTheory CategoryTheory Category Limits Depth Lv P3 Vol Paired P4 Fold Spec.SD Filter
open StepDown Ramp Tier Restriction

variable {P : Probe} [P.Saturated] {Q : Panel P}

/-- Given input, including mask for compatibility with conventions on determinant
series. -/
structure Input (b : Q ⟶ Q) : Prop where
  idem : b ≫ b = b
  op : Ticking 0 0 b.f
  amb : Rays Q
  mask : Rays (Q.mask b idem)

variable {b : Q ⟶ Q}

structure Lens (b : Q ⟶ Q) (p : Plan) : Prop where
  idem : b ≫ b = b
  op : Ticking 0 0 b.f
  amb : Trained Q p
  mask : Trained (Q.mask b idem) p
  project : Leap p 0 .p low base b.f
  rays : Rays Q
  test : Leap p 0 .p base high b.f

lemma lenses (h : Input b) : ∀ᶠ p in choices, Lens b p := by
  have g := h.amb.nonneg
  filter_upwards [train h.amb, train h.mask,
    leap (.inr ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩) h.op g g,
    leap (.inr ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩) h.op g g] with p a m t t'
  exact ⟨h.idem,h.op,a,m,t,h.amb,t'⟩

variable {p : Plan}

lemma lower (n : ℤ) :
    ball p low n (Q.R n) ≤ ball p base n (Q.R n) :=
  fun _ => geo_mono _ (p.lt₁ n).le _

lemma higher (n : ℤ) :
    ball p base n (Q.R n) ≤ ball p high n (Q.R n) :=
  fun _ => geo_mono _ (p.lt₂ n).le _

namespace Lens

variable (h : Lens b p)

abbrev pin : Pin (P := P) where
  Q := Q
  b := b
  idem := h.idem
  still n := (h.op.pinned n).back
  s n := ball p base n _
  t n := ball p high n _
  le n := higher n
  paper n := widen _ (higher n) - h.test.move n
  paper_spec n := Play.sub (emits_widen _) (h.test.play n)
  ambient := h.amb.blocks base
  covered := h.mask.blocks base
  higher := h.amb.blocks high
  ambient_diff := h.amb.diff _
  covered_diff := h.mask.diff _
  ambient_spec := h.amb.play _
  covered_spec := h.mask.play _
  higher_spec := h.amb.play _

abbrev A := h.amb.tier base
abbrev L := h.amb.tier low

/-- Restricted pair at original schedule. -/
abbrev K := h.pin.small

abbrev j : h.K ⟶ h.A := ⟨_, h.pin.inter⟩

abbrev i : h.L ⟶ h.A where
  f n := widen _ (lower (p := p) n)
  comm := by
    refine Paired.Inter.of_get fun t n => ?_
    refine ((show Play (𝟙 (Q.R n)) _ _ _ from emits_widen (lower (p := p) n)).comp
      (h.amb.play base t n)).eq
      ((h.amb.play low t n).comp (show Play (𝟙 (Q.R _)) _ _ _ from emits_widen (lower _))) ?_
    rw [id_comp, comp_id]

lemma lift (n : ℤ) :
    ∃ v, v ≫ h.j.f n = h.project.move n := by
  refine h.pin.lifts _ ?_
  refine ((h.project.play n).comp (h.pin.paper_spec n)).eq .zero ?_
  change b.f n ≫ (𝟙 _ - b.f n) = 0
  rw [Preadditive.comp_sub, comp_id, Q.idem_f _ h.idem, sub_self]

def B : h.L ⟶ h.K where
  f n := (h.lift n).choose
  comm := by
    refine Paired.Inter.of_get fun t n => ?_
    have : Mono (h.j.f (t.dst n)) := by exact inferInstanceAs (Mono (h.pin.incl _))
    rw [← cancel_mono (h.j.f (t.dst n)), assoc, assoc,
        ← h.j.comm.get, ← assoc, (h.lift n).choose_spec, (h.lift _).choose_spec]
    exact ((h.project.play n).comp (h.amb.play base t n)).eq
      ((h.amb.play low t n).comp (h.project.play _)) (b.comm.get t n)

lemma B_j (n : ℤ) : h.B.f n ≫ h.j.f n = h.project.move n :=
  (h.lift n).choose_spec

abbrev down : Down h.i where
  d t := (h.amb.leap t base low).move
  mono n := inferInstanceAs (Mono (widen _ (lower (Q := Q) (p := p) n)))
  high t n := by
    rw [h.amb.delta]
    exact (((h.amb.leap t base low).play n).comp
      (show Play (𝟙 (Q.R _)) _ _ _ from emits_widen (lower _))).eq
      ((h.amb.leap t base base).play n) (comp_id _)

/-- The lifted masked perturbation is in fact δ followed by B. -/
lemma factor (t n) : h.down.d t n ≫ h.B.f _ = h.pin.K t n := by
  rw [← cancel_mono (h.pin.incl _), h.pin.K_incl, assoc]
  rw [show h.pin.incl _ = h.j.f _ from rfl]
  rw [show h.pin.W t n = δ h.pin.masked t n from rfl]
  rw [show δ h.pin.masked t n = δ (h.mask.tier base) t n from rfl]
  rw [B_j, h.mask.delta]
  refine (((h.amb.leap t base low).play n).comp (h.project.play _)).eq
    ((h.mask.leap t base base).play n) ?_
  rw [← δ_comm]
  exact (Q.mask_sub_get ..).symm

lemma core : h.down.Core h.j h.B := by
  intro t n
  rw [factor]
  exact (h.pin.small_delta t n).symm

lemma j_series (n) : (h.j.f n).series = Formal.const (h.pin.fix n).ι := rfl

lemma B_coeff (n : ℤ) (m : ℕ) :
    (h.B.f n).series m ≫ (h.pin.fix n).ι = (h.project.move n).series m := by
  rw [← B_j, Entire.comp_series, j_series, Formal.comp_const_apply]

abbrev gate (n : ℤ) := (h.B.f n).series 0

lemma B_series (n : ℤ) : (h.B.f n).series = Formal.const (h.gate n) := by
  funext m
  cases m with
  | zero => rfl
  | succ m =>
    rw [Formal.const_apply_succ, ← cancel_mono (h.pin.fix n).ι, zero_comp, B_coeff]
    refine ((h.project.play n).emits.coeff (m+1)).unique_of_eq Emits.zero ?_
    rw [← (h.op.pinned n).back]
    rfl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma paid :
    Weight (fun _ => 0) (fun n => -|idx n|) h.gate := by
  have v := (h.project.rapid (Y := Q.R) (show Narrow Q.R from h.amb.thin) 0).weight.reindex
    (fun n => (n,0))
  have w : Weight (fun _ => 0) (fun n => -|idx n|) (fun n => (h.project.move n).series 0) := by
    apply (v.mono (.const _ (ell ((0:ℕ):ℝ)))).of_le
    intro n
    unfold idx
    linarith [abs_nonneg (n:ℝ)]
  refine w.of_ocost_le (fun n t => ?_)
  rw [← h.B_coeff, Vol.Ban.Space.ocost_comp_ι]

/-- Reverse the widening diagonal on a finite prefix. -/
def unscale (X : DSeq (Ban ℂ P)) (r s : X.ι → ℝ) (d : ℝ) : X.tower ⟶ X.tower :=
  ∑ x ∈ X.shortSet d, X.rProj s x ≫ X.rIn r x

lemma undo (X : DSeq (Ban ℂ P)) {r s : X.ι → ℝ} (le : r ≤ s) (d : ℝ) :
    (Mat.id X).emit r s ≫ unscale X r s d ≫ X.tCut d = X.tCut d := by
  have : (Mat.id X).emit r s ≫ unscale X r s d = X.tCut d := by
    rw [unscale, Preadditive.comp_sum]
    simp_rw [(emits_inc le (X := X)).id_proj_assoc, X.proj_rIn]
    rfl
  rw [← assoc, this, X.tCut_comp, min_self]

abbrev rise (n : ℤ) : (h.L.R n).base ⟶ (h.A.R n).base :=
  (Mat.id _).emit (ball p low n (Q.R n)) (ball p base n _)

abbrev turn (n : ℤ) (t : ℝ) : (h.A.R n).base ⟶ (h.L.R n).base :=
  unscale _ (ball p low n (Q.R n)) (ball p base n _) (|t|^4 - |idx n|)

abbrev liftDeck (n : ℤ) : RankDeck (h.K.R n).base where
  cut t := (h.pin.fix n).ι ≫ h.turn n t ≫ (h.amb.pile.deck n).cut t ≫ h.gate n
  zero := by simp

/-- The analogue on the restricted system: truncate by ambient
absolute lane and depth, with reverse rescaling on this finite
prefix to allow projecting back by the gate. These maps need not
be idempotent. -/
def pile : DeckPile (baseSeq h.K.R) where
  deck := h.liftDeck
  light := by
    obtain ⟨r,hr⟩ := h.amb.pile.light
    exact ⟨r,fun n t => (ShrinkRank.comp_right ..).trans
      ((ShrinkRank.comp_right ..).trans ((ShrinkRank.comp_left ..).trans (hr n t)))⟩
  stop n t e := by simp [h.amb.pile.stop _ _ e]

@[reassoc] lemma turn_cut (n : ℤ) (t : ℝ) :
    h.rise n ≫ h.turn n t ≫ (h.amb.pile.deck n).cut t = (h.amb.pile.deck n).cut t :=
  undo _ (lower n) _

lemma pass {σ : Type*} {u w : σ → ℝ} {n m : σ → ℤ}
    {f : ∀ i, (h.A.R (n i)).base ⟶ (h.L.R (m i)).base}
    {g : ∀ i, (h.K.R (n i)).base ⟶ (h.K.R (m i)).base}
    (hf : Strong u w (fun i => h.amb.pile.deck (m i)) f)
    (le : ∀ i, g i ≫ (h.pin.fix _).ι = (h.pin.fix _).ι ≫ f i ≫ h.rise (m i))
    (he : ∀ i, g i = (h.pin.fix _).ι ≫ f i ≫ h.gate (m i)) :
    Strong u w (fun i => h.pile.deck (m i)) g := by
  refine (hf.weight_zero_comp (g := fun i => (h.pin.fix (n i)).ι)
    (.of_ocost_zero (fun i => (h.pin.fix _).ocost_ι))).pass (h.pile.lane_light _)
    (((h.paid.reindex m).mono (.const _ 0)).of_le
      (fun _ => neg_nonpos.mpr (abs_nonneg _))) ?_
  intro i t
  simp only [RankDeck.tail, Preadditive.sub_comp, Preadditive.comp_sub, comp_id, id_comp,
    pile,liftDeck]
  rw [← assoc (g i), le i, he i]
  simp only [assoc, turn_cut_assoc]

lemma rise_series (n : ℤ) : (h.i.f n).series = Formal.const (h.rise n) := rfl

lemma extend (t n) : δ h.K t n ≫ h.j.f _ = h.j.f _ ≫ h.down.d t n ≫ h.i.f _ := by
  rw [h.down.high, δ_comm]

lemma down_rapid (t : Tag) :
    LaneEntire (Y := h.L.R) h.amb.pile (.tag t) (h.down.d t) :=
  (h.amb.leap t base low).rapid (Y := Q.R) h.amb.thin

lemma rapid : LaneRapid h.K h.pile := by
  intro t c
  refine h.pass (n := Prod.fst) (m := fun i => t.dst i.1) (h.down_rapid t c) ?_ ?_
  · intro i
    have e := congrArg (fun f => f.series i.2) (h.extend t i.1)
    beta_reduce at e
    rw [Entire.comp_series, j_series, Formal.comp_const_apply,
      Entire.comp_series, j_series, Formal.const_comp_apply, Entire.comp_series,
      rise_series, Formal.comp_const_apply] at e
    exact e
  · intro i
    change (δ h.K t i.1).series i.2 = _
    rw [← h.core t _, Entire.comp_series, j_series, Formal.const_comp_apply,
      Entire.comp_series, B_series, Formal.comp_const_apply]

lemma j_eval (n : ℤ) (z : ℂ) :
    (Entire.eval z).map (h.j.f n) = (h.pin.fix n).ι := by
  rw [Entire.eval_map, j_series, Formal.eval_const]

lemma i_eval (n : ℤ) (z : ℂ) :
    (Entire.eval z).map (h.i.f n) = h.rise n := by
  rw [Entire.eval_map, rise_series, Formal.eval_const]

lemma B_eval (n : ℤ) (z : ℂ) :
    (Entire.eval z).map (h.B.f n) = h.gate n := by
  rw [Entire.eval_map, B_series, Formal.eval_const]

lemma bounds : PairBounds h.K h.pile 5 := by
  refine ⟨by norm_num,h.rapid,fun t => h.pass (n := Prod.fst) (m := fun i => t.dst i.1)
    ((h.amb.leap t base low).value (Y := Q.R) h.amb.thin) ?_ ?_⟩
  · intro i
    have e := congrArg (Entire.eval i.2).map (h.extend t i.1)
    rw [Functor.map_comp, j_eval, Functor.map_comp, j_eval, Functor.map_comp, i_eval] at e
    exact e
  · intro i
    change (Entire.eval i.2).map (δ h.K t i.1) = _
    rw [← h.core t _, Functor.map_comp, Functor.map_comp, j_eval, B_eval]

lemma cost_eval (t : Tag) (n : ℤ) (z : ℂ) (w : ℝ) :
    ocost ((Entire.eval z).map (δ h.K t n)) w ≤ ocost ((Entire.eval z).map (δ h.A t n)) w :=
  h.pin.cost_eval (δ_comm h.j t n) z w

/-- The pivot value estimates persist directly by restriction. -/
lemma soft :
    Soft (fun q : ℤ × ℂ => ell ‖q.2‖) (fun q => Course 5 q.2 - |(q.1 : ℝ)|)
      (fun q => (Entire.eval q.2).map (h.K.blocks.p q.1) - 𝟙 _) := by
  refine (h.amb.value base .p).soft.of_ocost_le ?_ |>.of_le
    (fun q => by linarith [abs_nonneg (q.1:ℝ)])
  intro q w
  rw [← (Entire.eval q.2).map_id, ← Functor.map_sub]
  exact h.cost_eval .p q.1 q.2 w

open Jensen

/-- Exact log determinants including singular values. -/
lemma ld_mask (n : ℤ) (z : ℂ) :
    ld (h.K.blocks.p n) z = ld ((h.mask.tier base).blocks.p n) z :=
  (h.pin.determinant n z
    (NSeries.pivot_eval ((h.mask.rapid base).lane_nSeries .p n) z)).2

end Lens

namespace Trained
open Jensen

lemma eval_p (h : Trained Q p) (k : Tier) (n : ℤ) (z : ℂ) :
    (Entire.eval z).map ((h.tier k).blocks.p n) =
      𝟙 _ + ((δ Q .p n).mat.eval z).emit (ball p k n _) (ball p k n _) := by
  refine sub_eq_iff_eq_add'.mp ?_
  change _ - 𝟙 ((Entire.eval z).obj ((h.tier k).R n)) = _
  rw [← (Entire.eval z).map_id, ← Functor.map_sub]
  change (Entire.eval z).map (δ (h.tier k) .p n) = _
  rw [h.delta]
  exact (((h.leap .p k k).play n).emits.eval
    ((h.leap .p k k).move n).isEntire z).emit_eq.symm

lemma ld_stable {p' : Plan} (h : Trained Q p) (h' : Trained Q p') (i j : Tier) (n : ℤ) (z : ℂ) :
    ld ((h.tier i).blocks.p n) z = ld ((h'.tier j).blocks.p n) z := by
  rw [ld, ld, eval_p, eval_p]
  exact Spec.Gauge.eq (h.thin.small.reindex (fun _ => n))
    (((h.leap .p i i).decay.decays n).eval z)
    (((h'.leap .p j j).decay.decays n).eval z)

end Trained

end BSD.P8.Retract

/-!
# Folding the lowering factorization

Fold the entire diagram from above. In particular, the restricted fold remains
a homotopy retract of the ambient fold. Thus, on this summand alone, at an acyclic
fiber the central value is relative torsion and there is no atom.
-/

namespace BSD.P8.Retract
open _root_.CategoryTheory CategoryTheory Category Limits Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3 Vol Paired Dyad P4 Fold
open StepDown Ramp Tier

variable {P : Probe} [P.Saturated]

section
variable {X Y : Pair (Entire (Ban ℂ P)) ℤ}
  {DX : DeckPile (baseSeq X.R)} {DY : DeckPile (baseSeq Y.R)}

abbrev Follows (m : X ⟶ Y) (m' : foldPair X ⟶ foldPair Y) :=
  Step (eπ _) (eπ _) .id m.f m'.f

private lemma bring (hx : LaneRapid X DX) (hy : LaneRapid Y DY)
    (m : X ⟶ Y)
    (f : ∀ n, (X.R n).base ⟶ (Y.R n).base)
    (hf : ∀ n, (m.f n).series = Formal.const (f n))
    (hc : CanRoll (X := baseSeq X.R) (Y := baseSeq Y.R) .id f)
    (ht : ∀ i, Tame (roll (X := baseSeq X.R) (Y := baseSeq Y.R) .id f i)) :
    ∃ m', Follows m m' := by
  let g i : (foldPair X).R i ⟶ (foldPair Y).R i := Entire.const (ht i)
  have hg : Step (eπ _) (eπ _) .id m.f g := by
    constructor
    intro n i hi
    apply Entire.ext
    simp only [eπ, Entire.comp_series, g, hf, Entire.const_series, ← Formal.const_comp]
    exact congrArg Formal.const (hc.comm n i hi)
  exact ⟨⟨g,hx.steps.inter hy.steps (joint_eπ _) hg m.comm⟩, hg⟩

lemma bring_easy (hx : LaneRapid X DX) (hy : LaneRapid Y DY)
    (m : X ⟶ Y)
    (f : ∀ n, (X.R n).base ⟶ (Y.R n).base)
    (hf : ∀ n, (m.f n).series = Formal.const (f n))
    (hc : ∀ n, ocost (f n) 0 = 0) :
    ∃ m', Follows m m' :=
  bring hx hy m f hf (canRoll_of_ocost_zero hc)
    (fun _ => .of_ocost_zero (ocost_roll_zero _ hc))

lemma Follows.mono {m : X ⟶ Y} {m' : foldPair X ⟶ foldPair Y}
    (h : Follows m m') (hm : ∀ n, Mono (m.f n)) (i) :
    Mono (m'.f i) := by
  constructor
  intro Z a b e
  apply joint_eπ
  intro n hi
  rw [← cancel_mono (m.f n), assoc, assoc, ← h.comm _ _ hi, ← assoc, ← assoc, e]

end

lemma roll_weight {X Y : ℤ → Ban ℂ P} (f : ∀ n, X n ⟶ Y n)
    (h : Weight (fun _ => 0) (fun n => -|idx n|) f) :
    CanRoll (Y := Y) .id f ∧ ∀ i, Tame (roll (Y := Y) .id f i) := by
  let u : ZMod 2 → ℝ := fun _ => 0
  let F := fleck (Y := Y) .id f
  let G : Grading u Slice :=
    .intEmbed u (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
  have w : Weight G.param (G.decay u) (fun x => F x.1 x.2) := by
    have q := (h.reindex (fun x : Σ i, Slice i => (x.2 : ℤ))).mono (.const G.param 0)
    refine (q.of_le (w' := G.decay u) (fun x => ?_)).of_ocost_le ?_
    · simp [idx,G,u,Grading.decay]
    · intro x t
      unfold F fleck
      rw [ocost_pπ_comp, ocost_comp_pι]
  have a : RollSum (Y := Y) .id f :=
    RollSum.of_summable (Weight.summable G (F := F) w)
  refine ⟨a.canRoll, fun i => ?_⟩
  rw [← (a i).tsum_eq]
  exact (Weight.tsum G (F := F) w).tame i

section
variable {A L K : Pair (Entire (Ban ℂ P)) ℤ}
  {DA : DeckPile (baseSeq A.R)} {DK : DeckPile (baseSeq K.R)}
  {i : L ⟶ A} {B : L ⟶ K} {j : K ⟶ A}
  {i' : foldPair L ⟶ foldPair A} {B' : foldPair L ⟶ foldPair K} {j' : foldPair K ⟶ foldPair A}

lemma stepδ (h : LaneRapid A DA) (t : Tag) :
    Step (eπ _) (eπ _) (.tag t) (δ A t) (δ (foldPair A) t) :=
  (h.steps.sub (.basic _)).get t

structure Supports (DL : DeckPile (baseSeq L.R)) (D : Down i) (D' : Down i') : Prop where
  fits (t : Tag) : Step (eπ _) (eπ _) (.tag t) (D.d t) (D'.d t)
  rapid (t : Tag) (n : ZMod 2) : StrongEntire (DL.folded (t.dst n)) (D'.d t n).series

lemma carry {DL : DeckPile (baseSeq L.R)} (D : Down i)
    (r : ∀ t, LaneEntire (Y := L.R) DL (.tag t) (D.d t)) (ha : LaneRapid A DA)
    (hk : LaneRapid K DK) (hc : D.Core j B)
    (hi : Follows i i') (hj : Follows j j') (hb : Follows B B') :
    ∃ D' : Down i', D'.Core j' B' ∧ Supports DL D D' := by
  choose g hg using fun t => (r t).exists_fold (X := A.R) (Y := L.R) (.tag t)
  let D' : Down i' := {
    d := g
    mono := hi.mono D.mono
    high t := ((hg t).comp hi).transfer (stepδ ha t) (joint_eπ _) (D.high t)
  }
  exact ⟨D',fun t =>
    -- transport the restriction identity
    (Step.comp hj ((hg t).comp hb)).transfer (stepδ hk t) (joint_eπ _) (hc t),
    hg,fun t => (r t).fold_strong (hg t)⟩

end

abbrev Fiber (X : Pair (Entire (Ban ℂ P)) (ZMod 2)) (z : ℂ) :=
  X.map (Entire.eval z)

lemma keep {A L K : Pair (Entire (Ban ℂ P)) (ZMod 2)}
    {i : L ⟶ A} {j : K ⟶ A} {B : L ⟶ K} (D : Down i) (hc : D.Core j B)
    {z : ℂ} (h : Acyclic (Fiber A z)) :
    Acyclic (Fiber K z) := by
  have := entireSums (P := P)
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (D.balances (Entire.eval z ⋙ Ban.forget ℂ P) n hc).isZero (h n).isZero_homology

namespace Lens

variable {Q : Panel P} {b : Q ⟶ Q} {p : Plan} (h : Lens b p)

lemma carries :
    ∃ i' j' B', Follows h.i i' ∧ Follows h.j j' ∧ Follows h.B B' ∧
      ∃ D' : Down i', D'.Core j' B' ∧ Supports h.amb.pile h.down D' := by
  have a : LaneRapid h.A h.amb.pile := h.amb.rapid _
  have l : LaneRapid h.L h.amb.pile := h.amb.rapid _
  obtain ⟨i,hi⟩ := bring_easy l a h.i _ (fun n => widen_series (lower n))
    (fun n => ocost_inc (lower n))
  obtain ⟨j,hj⟩ := bring_easy h.rapid a h.j _ h.j_series (fun n => (h.pin.fix n).ocost_ι)
  obtain ⟨hc,ht⟩ := roll_weight (X := baseSeq h.L.R) (Y := baseSeq h.K.R) h.gate h.paid
  obtain ⟨B,hb⟩ := bring l h.rapid h.B _ h.B_series hc ht
  exact ⟨i,j,B,hi,hj,hb, carry h.down h.down_rapid a h.rapid h.core hi hj hb⟩

lemma coeffPrices (z r : ℂ) (t : Tag) :
    CoeffPrices (fun j => (coeffPert h.K z r j).get t) := by
  apply ((h.amb.bounds base).rapid.lane_prices z r t).of_cost
  intro m n w
  rw [coeffPert_get, coeffPert_get]
  refine h.pin.cost_coeff ?_ m w
  have e := congrArg (Entire.center z r).map (δ_comm h.j t n)
  have g i : (Entire.center z r).map (h.j.f i) = h.pin.incl i := Entire.center_const ..
  rw [Functor.map_comp, Functor.map_comp, g, g] at e
  exact e

private lemma evalTight {X Y : Entire (Ban ℂ P)} (f : X ⟶ Y) (R : ℝ) :
    Tight (fun z : {z : ℂ // ‖z‖ ≤ R} => (Entire.eval z.val).map f) :=
  tight_of_weight_zero ((f.isEntire.eWeight (fun _ => 0)).eval_bounded fun z => z.property)

/-- Finite supports via factorization after folding. -/
lemma wide (R : ℝ) (t : Tag) (n : ZMod 2) :
    WideApprox (fun z : {z : ℂ // ‖z‖ ≤ R} =>
      (Entire.eval z.val).map (δ (foldPair h.K) t n)) := by
  obtain ⟨i,j,B,_,_,_,D,c,k⟩ := h.carries
  simp_rw [← c t, Functor.map_comp]
  exact (((k.rapid t n).wide R).comp_right (evalTight _ R)).comp_left (evalTight _ R)

lemma rapidBounds : RapidBounds h.K :=
  ⟨h.coeffPrices, ⟨5,by norm_num,h.soft⟩, h.rapid.steps_eval, h.wide⟩

abbrev restricted (z : ℂ) := Fiber (foldPair h.K) z

lemma acyclic (z : ℂ) (hz : Acyclic (Fiber (foldPair h.A) z)) :
    Acyclic (h.restricted z) :=
  let ⟨_,_,_,_,_,_,D,hc,_⟩ := h.carries
  keep D hc hz

end Lens
end BSD.P8.Retract

end OAI.NumberTheory.BirchSwinnertonDyer
