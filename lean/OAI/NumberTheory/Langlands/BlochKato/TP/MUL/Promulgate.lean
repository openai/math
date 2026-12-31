module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Entry.Prediction
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Fade

/-!
# Promulgating the writer

Given that our predictions can simultaneously be realized on lifts (a raw,
integer task, remaining), the operators themselves assemble and are
scale-controlled. We test predictions at cuts obtained from two detecting
buoys to give the operator on the full edge slot. Detection also after
reduction by a gauge ball ensures the scale bound.

Result: an anticipated writer; and such a writer yields gears for any
roundings of legible hues.

Here we separate out `Ready` (detection + Dust regularity at chart corners),
so no specifics of Aura or of the detection geometry are needed.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Filter Fabric

section
variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {A : Set T} {r : T} {o : F.Op F A r}

private theorem spots_ball (h : a.OK) (P : Set T → Prop) (sub : ∀ B, P B → A ⊆ B)
    {s : HR} (fog : (a.fog s).Spots A P)
    {t x} (hx : ∀ B p, (F.res (sub B p) t).f x ∈ (h.ball B t).b s) :
    x ∈ (h.ball A t).b s := by
  rw [← h.fade_zero]
  apply fog
  intro B p i
  let j := sub B p
  change ((a.fog s).res j t).f (((h.fade s A).map (add_zero t).le).f x) = 0
  rw [← Op.cut_res_apply]
  have e : (h.fade s A).cut j = _ := h.fade_restrict _
  rw [e]
  exact (h.fade_zero ..).mpr (hx B p)

private theorem spots_maps (h : a.OK) (P : Set T → Prop) (sub : ∀ B, P B → A ⊆ B)
    (raw : F.Spots A P) (fog : ∀ s, (a.fog s).Spots A P)
    {D} (den : Den D) (cut : ∀ B p, Dust.Maps h h D (o.cut (sub B p))) :
    Dust.Maps h h D o := by
  intro t u e
  have hz {B : Set T} (j : A ⊆ B) (t z x) :
      (F.res j t).f ((h.ball A t).hz z x) = (h.ball B t).hz z ((F.res j t).f x) :=
    h.ball_hz_to (F.to_res j t) ..
  refine ⟨den,fun hs _ hx => spots_ball h P sub (fog _) fun B p => ?_, fun z x => ?_⟩
  · rw [← Op.cut_res_apply]
    exact (cut B p e).bound hs (h.ball_to (F.to_res (sub B p) t) hx)
  · refine sub_eq_zero.mp (raw _ _ fun B p i => ?_)
    change (F.res (sub B p) _).f _ = 0
    rw [map_sub, hz, ← Op.cut_res_apply, ← Op.cut_res_apply, hz,
      (cut B p e).comm, sub_self]

/-- To check compatibility between two promoted operators at a union
of cuts, it suffices that the union is equivalent to a good slot
(in both the raw and X fabric). -/
private theorem promotes_agree {B : Set T} {o' : F.Op F B r}
    {g : a.Good A} {g' : a.Good B} {p p' D}
    (h : Dust.Promotes g g D o p) (h' : Dust.Promotes g' g' D o' p')
    {L} (i : A ⊆ L) (j : B ⊆ L) (eqn : o.cut i = o'.cut j)
    {C} (sub : C ⊆ L) (c : a.Good C) (m : F.Covers L C) (m' : a.X.Covers L C) :
    p.cut i = p'.cut j := by
  have e :
      p.restrict ((a.X.covers_subset i).trans m') =
      p'.restrict ((a.X.covers_subset j).trans m') := by
    have raw := congrArg (·.restrict m) eqn
    simp only [Op.cut,Op.restrict_restrict] at raw
    apply (h.restrict c c ((F.covers_subset i).trans m) _).unique
    rw [raw]
    exact h'.restrict c c _ _
  simpa only [Op.restrict_restrict] using congrArg (·.restrict (a.X.covers_subset sub)) e

private theorem promotes_pay {g : a.Good A} {D p}
    (h : Dust.Promotes g g D o p) {s} (k : r ≤ s) :
    Dust.Promotes g g D (o.pay k) (p.pay k) :=
  ⟨h.den, fun e => h.rep ((add_le_add le_rfl k).trans e)⟩

end

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}
variable {a : Dust F} {r : Rates K}

namespace Entry
variable (p : Entry I K)

/-- Slots used for detection. -/
def tests (u : Mesh K) (L : Set (HD I K)) : Prop :=
  ∃ d, p.Aligned d ∧ d.u = u ∧ p.cut d = L

structure Ready (a : Dust F) : Prop where
  good : a.Good {p.wall}
  raw (u) : F.Spots {p.wall} (p.tests u)
  fog (u s) : (a.fog s).Spots {p.wall} (p.tests u)
  corner (d) : p.Aligned d → d.Charts p.edge →
    ∃ L, L ⊆ p.cut d ∧ a.Good L ∧ F.Covers (p.cut d) L ∧ a.X.Covers (p.cut d) L

variable {p} [∀ n, Finite (I n)]
variable {h : 0 ≤ p.fee} {S : Stencil F} {m : Mask a.X}
variable {z : Zrows p.brush.teeth} {o : F.Op F {p.wall} p.fee}

theorem Ready.spots (k : p.Ready a) (v : p.Valid r) (foc : FocusAPI K)
    (h : 0 ≤ p.fee) (S : Stencil F) (z : Zrows p.brush.teeth) :
    F.Spots {p.wall} (p.predictions h S z).seen := by
  obtain ⟨u,t⟩ := (v.eventually_clear foc).exists
  intro _ _ f
  apply k.raw u
  rintro _ ⟨d,hd,hu,rfl⟩
  obtain ⟨w,hw⟩ := (t d hu).fills z
  exact f _ ⟨_,.showPage d hd w hw⟩

theorem Ready.op (k : p.Ready a) (v : p.Valid r) (foc : FocusAPI K)
    (full : (p.predictions h S z).story.Full) :
    ∃ o, p.Predicts h S z o := by
  obtain ⟨o,e⟩ := (p.predictions ..).exists_achieves (k.spots v foc h S z) full
  exact ⟨o,fun d hd w hw => e (.showPage d hd w hw) _⟩

/-- Test the size/scale behavior after cutting — regularity at the
triple cut itself is not required. -/
theorem Predicts.maps (t : p.Predicts h S z o) (k : p.Ready a)
    (v : p.Valid r) (foc : FocusAPI K) (sm : S.Shows m)
    {D y} (g : Round D z y) :
    Dust.Maps k.good.toOK k.good.toOK D o := by
  obtain ⟨u,c⟩ := (v.eventually_clear foc).exists
  have sub : ∀ L, p.tests u L → {p.wall} ⊆ L := by
    rintro _ ⟨d,-,-,rfl⟩; exact p.wall_subset d
  apply spots_maps _ _ sub (k.raw u) (k.fog u) g.den
  rintro _ ⟨d,hd,hu,rfl⟩
  obtain ⟨w,_,hw,s⟩ := (c d hu).round g
  rw [t d hd w hw]
  obtain ⟨_,sel,-⟩ := sm d
  intro _ _ e
  exact Dust.Maps.restrict (sel.maps s) (F.covers_subset (p.cuts_subset d))
    ((add_le_add le_rfl h).trans e)

theorem Predicts.gear (t : p.Predicts h S z o) (k : p.Ready a)
    (v : p.Valid r) (foc : FocusAPI K) (sm : S.Shows m)
    {D : HZ} {y} (hd : Q.intReal ≤ D.intReal) (g : Round D z y)
    {b} (e : Dust.Promotes k.good k.good D o b)
    {f} (hf : p.Exhibits y f) :
    m.Gear f p.x p.y p.edge b := by
  refine ⟨h,(v.eventually_fills foc hd g hf).mono ?_⟩
  intro u fill d hu hx hy chart y' hy' L i j
  obtain ⟨_,sel,em⟩ := sm d
  obtain ⟨_,sub,c,cF,cX⟩ := k.corner d ⟨hx,hy⟩ chart
  obtain ⟨w,wf,r⟩ := fill d hu y' hy'
  have eqn := promotes_agree e (promotes_pay (sel.promotes r) h)
    (p.wall_subset d) (p.cuts_subset d)
    ((t d ⟨hx,hy⟩ w wf).trans (Op.restrict_pay ..).symm) sub c cF cX
  have u : p.cut d ⊆ L := Set.insert_subset (i rfl) j
  rw [em]
  refine (Op.cut_cut b (p.wall_subset d) u).symm.trans ?_
  rw [eqn, Op.cut_cut]
  exact Op.restrict_pay ..

end Entry

/-- The raw task: establishing total predictions by interpolation on
wide taps. -/
def Stencil.Prolific (S : Stencil F) (r : Rates K) : Prop :=
  ∀ p : Entry I K, ∀ v : p.Valid r, ∀ z, (p.predictions v.fee_nonneg S z).story.Full

namespace Writer

/-- Writer characterized by the predictions. -/
def Anticipated (w : Writer F) (r : Rates K) (S : Stencil F) : Prop :=
  ∀ p : Entry I K, ∀ v : p.Valid r, ∀ z, p.Predicts v.fee_nonneg S z (w.op p z)

variable [∀ n, Finite (I n)]
variable (ready : ∀ p : Entry I K, p.Valid r → p.Ready a) (foc : FocusAPI K)
include ready foc

variable {S : Stencil F}

theorem obtain_anticipated (h : S.Prolific r) :
    ∃ w : Writer F, w.Anticipated r S := by
  have ex (p : Entry I K) z : ∃ o, ∀ v : p.Valid r, p.Predicts v.fee_nonneg S z o := by
    by_cases v : p.Valid r
    · obtain ⟨o,e⟩ := (ready p v).op v foc (h p v z)
      exact ⟨o,fun _ => e⟩
    · exact ⟨0,fun h => (v h).elim⟩
  choose o t using ex
  exact ⟨⟨o⟩,fun p v z => t p z v⟩

theorem Anticipated.declares {w : Writer F} {m : Mask a.X} (t : w.Anticipated r S)
    (sm : S.Shows m) : w.Declares r m := by
  intro p v D z y hd g
  have k := ready p v
  have u := t p v z
  have e := k.good.promotes k.good (u.maps k v foc sm g)
  exact ⟨k.good,_,e,fun _ => u.gear k v foc sm hd g e⟩

end Writer
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
