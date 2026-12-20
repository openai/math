module
public import OAI.NumberTheory.HeckeWeil.AR.Scores
public import OAI.NumberTheory.BSD.C02.Boreal.Stable
public import OAI.NumberTheory.BSD.C02.Boreal.Weather
public import OAI.NumberTheory.HeckeWeil.G.Gaussian
import OAI.NumberTheory.BSD.C02.Boreal.Layouts
import OAI.NumberTheory.HeckeWeil.G.GaussianConstruction

/-!
# Gaussian upgrade retaining temperatures and stability

Adapted from `OAI.NumberTheory.HeckeWeil.G.Pareto`, `Tower`, `GaussianConstruction`
(including copying some proof code). The input already has complete
temperature lines, as obtained after transverse rebasing.

* Work in the setting with layouts and layout-preserving arrows
  (extra property + marked temperatures).
* Zorn: extend to maximize all optimizer norms on old queries against
  further such extensions preserving a given finite set of flips. Here
  the index set of each Pareto profile stays in our universe.
* Iterate: maximize, install new flip. Embed this tower in a new layout.
  Now optimizers on old queries must stay at the images of the next-stage
  optimizers (by equality of norms). Thus optimization preserves the
  core, the closure of the union of the levels.
* Finish with the HW ladder theorem yielding the upgrade.

This is before final trimming.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G AR Scene Web
open Filter Topology
open Transcendence.Schanuel.CAT UL

variable {P : Type} {ν : P → ℝ} {F : Frame} {s : Ent.Scale}
variable {p : Stage ν → Prop} {r : Recode (Ent.frame s) F}
variable {S T V : Layout p r}

/-! ## Pareto extension -/

/-- Profiles attainable via extensions keeping temperatures and
preserving n initial flips. -/
def possible (S : Layout p r) (n : ℕ) : Set (Test S.scene → ℝ) :=
  {φ | ∃ T : Layout p r, ∃ a : Arrow S.scene T.scene,
    Keeps S T a ∧ a.Pres n ∧ a.profile = φ}

/-- Maximizing arrow. -/
structure Locked (S T : Layout p r) (a : Arrow S.scene T.scene) (n : ℕ) : Prop where
  keep : Keeps S T a
  pres : a.Pres n
  max : Maximal (· ∈ possible S n) a.profile

namespace Locked

variable {n : ℕ} {a : Arrow S.scene T.scene} {b : Arrow T.scene V.scene}

lemma stable (h : Locked S T a n) (k : Keeps T V b) (hb : b.Pres n) :
    (a.trans b).profile = a.profile :=
  have hle : a.profile ≤ (a.trans b).profile :=
    fun j => b.improves j.c (a.send j.q)
  (h.max.2 ⟨V, _, h.keep.trans k, h.pres.trans hb, rfl⟩ hle).antisymm hle

lemma extend (h : Locked S T a n) (k : Keeps T V b) (hb : b.Pres n) :
    Locked S V (a.trans b) n :=
  ⟨h.keep.trans k, h.pres.trans hb, by rw [h.stable k hb]; exact h.max⟩

lemma lift (h : Locked S T a n) (k : Keeps T V b) (hb : b.Pres n)
    (c : Spec ν) {A : F} (q : Query S.scene A) :
    b.gen.pt (opt c (a.send q)) = opt c ((a.trans b).send q) := by
  apply ((opt_bid ..).send b (center_opt ..)).eq
  rw [b.gen.size_eq (center_opt ..)]
  exact (congrFun (h.stable k hb) ⟨A, c, q⟩).le

end Locked

section

variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

/-- A family of arrows has upper bound at eventual lower bounds.
Take an ultralimit. We whiten the targets first, ensuring the
generic optimizers have tight representatives, hence exist in this
ultralimit. Their bids pass; this forces large enough optimizer norms. -/
lemma upper (stable : BorealStable p) {ι : Type 1} (U : Ultrafilter ι) [Free U]
    {T : ι → Layout p r} (n : ℕ)
    (a : ∀ i, Arrow S.scene (T i).scene) (ka : ∀ i, Keeps S (T i) (a i))
    (ha : ∀ i, (a i).Pres n) :
    ∃ φ ∈ possible S n,
      ∀ j c, (∀ᶠ i in U, c ≤ (a i).profile j) → c ≤ φ j := by
  choose W w kw hw _ _ using fun i => bleach stable (T i)
  let d := fun i => (a i).trans (w i)
  obtain ⟨b, hb⟩ := Ultra.exists_arrow_of_normal (U := U) ⊤ (fun i _ => d i)
    (by
      intro i _ A x hx
      exact (hw i).normal ((a i).gen.center hx))
  let V := limitLayout (S := S) (T := W) hb (fun i _ => (ka i).trans (kw i)) stable
  refine ⟨_, ⟨V, b, fun _ _ => rfl, fun _ h => hb.sync (.of_forall fun i _ =>
    (ha i h).trans ((hw i).sync _)), rfl⟩, ?_⟩
  rintro ⟨A, c, q⟩ r hr
  let z := fun i => opt c ((a i).send q)
  let x := fun i => (w i).gen.pt (z i)
  have xs i : size (x i) = size (z i) := (w i).gen.size_eq (center_opt ..)
  have xn : Near U x 0 :=
    ⟨priceCap c q, .of_forall fun i =>
      (xs i).trans_le ((opt_cap ..).trans_eq ((a i).priceCap_send ..))⟩
  obtain ⟨y, ly, -⟩ := Ultra.exists_normal_of_normal
    (R := fun i => (W i).scene.st) (A := V.scene.r A) xn
    (.of_forall fun i => (hw i).normal (center_opt ..))
  have hy : Bid c (b.send q) y := by
    refine Pareto.bid_limit (q := fun i => (d i).send q) ?_ ?_ ly
      (fun i => (opt_bid ..).send (w i) (center_opt ..))
    · have h := hb.gen q.cg
      rw [Ultra.aGen_top] at h
      exact h
    · intro v
      have h := hb.loc v (q.cz v)
      rw [Ultra.aLoc_top] at h
      exact h
  refine le_trans (ge_of_tendsto ly.size ?_) hy.size_le
  exact hr.mono fun i hi => (xs i).ge.trans' hi

/-- Maximal profile. Chain upper bound by ultralimit. -/
lemma seek (stable : BorealStable p) (S : Layout p r) (n : ℕ) :
    ∃ p, Maximal (· ∈ possible S n) p := by
  refine Exists.imp (fun _ h => h.2) (zorn_le_nonempty₀ (possible S n) ?_
    (Arrow.refl S.scene).profile ⟨S, _, Keeps.refl _, Arrow.pres_refl, rfl⟩)
  intro C hc hchain p hp
  have : Nonempty C := ⟨⟨p, hp⟩⟩
  have : IsDirectedOrder C := by
    constructor
    intro x y
    obtain ⟨z, hz, h, k⟩ := hchain.directedOn _ x.property _ y.property
    exact ⟨⟨z, hz⟩, h, k⟩
  let U : Ultrafilter (C × ℕ) := Ultrafilter.of (atTop ×ˢ atTop)
  have fst : Tendsto Prod.fst (U : Filter (C × ℕ)) atTop :=
    tendsto_fst.mono_left (Ultrafilter.of_le _)
  have : Free U := ⟨⟨_, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩⟩
  choose T a ka ha ea using fun i : C × ℕ => hc i.1.property
  obtain ⟨_, b, h⟩ := upper stable U n a ka ha
  refine ⟨_, b, fun z hz q => h q (z q) ?_⟩
  filter_upwards [fst.eventually (eventually_ge_atTop ⟨z, hz⟩)] with i hi
  rw [ea]
  exact hi q

lemma progress (stable : BorealStable p) (n : ℕ) (S : Layout p r) :
    ∃ (T : Layout p r) (a : Arrow S.scene T.scene),
      Locked S T a n ∧ a.Installs n := by
  obtain ⟨_, ⟨V, a, ka, ha, rfl⟩, h⟩ := seek stable S n
  have l : Locked S V a n := ⟨ka, ha, ⟨V, a, ka, ha, rfl⟩, h⟩
  obtain ⟨T, b, kb, hb, i⟩ := install stable V n
  exact ⟨T, _, l.extend kb hb, i.pre a⟩

end

/-! ## Tower and cocone -/

structure Stack (p : Stage ν → Prop) (r : Recode (Ent.frame s) F) where
  node : ℕ → Layout p r
  jump (n : ℕ) : Arrow (node n).scene (node (n + 1)).scene
  lock (n : ℕ) : Locked (node n) (node (n + 1)) (jump n) n
  installs (n : ℕ) : (jump n).Installs n

namespace Stack

section

variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma build (stable : BorealStable p) (S : Layout p r) :
    ∃ (d : Stack p r) (a : Arrow S.scene (d.node 0).scene), Keeps S (d.node 0) a := by
  choose N j l i using progress (r := r) stable
  let D : ℕ → Layout p r := Nat.rec S N
  exact ⟨⟨D, fun n => j n (D n), fun n => l n (D n), fun n => i n (D n)⟩,
    Arrow.refl S.scene, Keeps.refl S⟩

end

variable (d : Stack p r) {n m : ℕ} {R : Scene ν F} {A : F}

/-- Precompose with the arrows between levels. -/
def back (a : Arrow (d.node m).scene R) (h : n ≤ m) : Arrow (d.node n).scene R :=
  Nat.decreasingInduction (motive := fun n _ => Arrow (d.node n).scene R)
    (fun k _ => (d.jump k).trans) a h

lemma back_self (a : Arrow (d.node m).scene R) : d.back a le_rfl = a :=
  Nat.decreasingInduction_self ..

lemma back_jump (a : Arrow (d.node m).scene R) (h : n + 1 ≤ m) :
    d.back a (show n ≤ m by omega) = (d.jump n).trans (d.back a h) :=
  Nat.decreasingInduction_succ_left ..

lemma back_pres {a : Arrow (d.node m).scene R} (ha : a.Pres m) (h : n ≤ m) :
    (d.back a h).Pres n := by
  induction h using Nat.decreasingInduction with
  | self => rwa [back_self]
  | of_succ k h ih =>
    rw [d.back_jump _ h]
    exact (d.lock k).pres.trans (ih.weaken (Nat.le_succ k))

lemma back_normal {a : Arrow (d.node m).scene R} (ha : a.White) (h : n ≤ m) :
    ∀ ⦃x : (d.node n).scene.st.X ((d.node n).scene.r A)⦄, Center x →
      Normal ((d.back a h).gen.pt x) := by
  induction h using Nat.decreasingInduction with
  | self => rw [back_self]; exact fun _ => ha.normal
  | of_succ k h ih =>
    rw [d.back_jump _ h]
    exact fun _ hx => ih ((d.jump k).gen.center hx)

lemma back_keeps {a : Arrow (d.node m).scene S.scene}
    (ha : Keeps (d.node m) S a) (h : n ≤ m) : Keeps (d.node n) S (d.back a h) := by
  induction h using Nat.decreasingInduction with
  | self => rwa [back_self]
  | of_succ k h ih =>
    rw [d.back_jump _ h]
    exact (d.lock k).keep.trans ih

/-- Cocone (compatibility on centers). -/
structure Cocone (T : Layout p r) where
  leg (n : ℕ) : Arrow (d.node n).scene T.scene
  keep (n : ℕ) : Keeps (d.node n) T (leg n)
  pres (n : ℕ) : (leg n).Pres n
  gen (n : ℕ) {A : F} {x : (d.node n).scene.st.X ((d.node n).scene.r A)} (hx : Center x) :
    (leg (n + 1)).gen.pt ((d.jump n).gen.pt x) = (leg n).gen.pt x
  loc (n : ℕ) (v : P) {A : F} {x : (d.node n).scene.st.Y v ((d.node n).scene.r A)} (hx : Center x) :
    ((leg (n + 1)).loc v).pt (((d.jump n).loc v).pt x) = ((leg n).loc v).pt x

def Cocone.post {d : Stack p r} (b : d.Cocone T) (a : Arrow T.scene V.scene)
    (k : Keeps T V a) (ha : a.White) :
    d.Cocone V where
  leg n := (b.leg n).trans a
  keep n := (b.keep n).trans k
  pres n := (b.pres n).trans (fun _ _ => ha.sync _)
  gen n _ _ hx := congrArg a.gen.pt (b.gen n hx)
  loc n v _ _ hx := congrArg (a.loc v).pt (b.loc n v hx)

variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

/-- Take an ultralimit up the tower, whitening first as before.
Construct legs as limits of compositions. -/
lemma cocone (stable : BorealStable p) : ∃ T, Nonempty (d.Cocone T) := by
  let U := Ultra.standard
  choose W w kw hw _ _ using fun (i : White.I) => bleach stable (d.node i.down)
  let p (n : ℕ) : G.Patch U := ⟨fun i => n ≤ i.down, Ultra.down.eventually
    (eventually_ge_atTop n)⟩
  let a (n : ℕ) (i) (hi : p n i) := d.back (w i) (show n ≤ i.down from hi)
  choose b hb using fun (n : ℕ) => Ultra.exists_arrow_of_normal (p n) (a n) (by
    intro i hi A x hx
    exact d.back_normal (hw i) hi hx)
  have k n i hi : Keeps (d.node n) (W i) (a n i hi) := d.back_keeps (kw i) hi
  refine ⟨limitLayout (hb 0) (k 0) stable,
    ⟨b, fun n => keeps_limit _ _ stable (hb n) (k n), ?_, ?_, ?_⟩⟩
  · exact fun n _ hm => (hb n).sync (.of_forall fun i hi =>
      d.back_pres (a := w i) (fun _ _ => (hw i).sync _) hi hm)
  · intro n A x hx
    refine Region.ext <| ((hb (n + 1)).gen ((d.jump n).gen.center hx)).eq_of_ae
      ((hb n).gen hx) ?_
    filter_upwards [(p (n + 1)).often, (p n).often] with i hi him
    simp only [Ultra.aGen, dite_eq_left hi, dite_eq_left him, a, d.back_jump _ hi]
    rfl
  · intro n v A x hx
    refine ((hb (n + 1)).loc v (((d.jump n).loc v).center hx)).eq_of_ae
      ((hb n).loc v hx) ?_
    filter_upwards [(p (n + 1)).often, (p n).often] with i hi him
    simp only [Ultra.aLoc, dite_eq_left hi, dite_eq_left him, a, d.back_jump _ hi]
    rfl

end Stack

/-! ## Extract upgrade -/

namespace Stack.Cocone

variable {d : Stack p r} {A : F} (b : d.Cocone T)

def g : Ladder (fun n => (d.node n).scene) T.scene
    (fun n => (d.node n).scene.st.X) T.scene.st.X where
  leg n := (b.leg n).gen
  jump n := (d.jump n).gen
  comm := b.gen
  sync h := (b.pres _ h).gen
  installs n := (d.installs n).gen

def l (v) : Ladder (fun n => (d.node n).scene) T.scene
    (fun n => (d.node n).scene.st.Y v) (T.scene.st.Y v) where
  leg n := (b.leg n).loc v
  jump n := (d.jump n).loc v
  comm n := b.loc n v
  sync h := (b.pres _ h).loc v
  installs n := (d.installs n).loc v

lemma cone {x} (hx : x ∈ b.g.set A) (t) : dil t x ∈ b.g.set A := by
  obtain ⟨x, c, h⟩ := b.g.seq hx
  apply b.g.closed.mem_of_tendsto (tendsto_const_nhds.dil h)
  filter_upwards with n
  rw [← (b.g.leg n).dil_pt (c n)]
  exact b.g.hit ((c n).dil _)

lemma solar (v) {x} (hx : x ∈ b.g.set A) : T.scene.st.R v x ∈ (b.l v).set A := by
  obtain ⟨x, c, h⟩ := b.g.seq hx
  apply (b.l v).closed.mem_of_tendsto (((T.scene.st.solar v).continuous.tendsto _).comp h)
  filter_upwards with n
  change T.scene.st.R v ((b.leg n).gen.pt (x n)) ∈ _
  exact (b.leg n).solar v (c n) ▸
    ((b.l v).hit (((d.node n).scene.st.center_R v _).mpr (c n)))

/-- The optimizer for a query from level n already lies on level n + 1. -/
lemma opt_level (c : Spec ν) (n) (q : Query (d.node n).scene A) :
    opt c ((b.leg n).send q) ∈ b.g.set A := by
  have e : opt c (((d.jump n).trans (b.leg (n + 1))).send q) =
      opt c ((b.leg n).send q) := by
    unfold opt
    congr 2
    · funext v
      exact b.loc n v (q.cz v)
    · exact b.gen n q.cg
  rw [← e, ← (d.lock n).lift (b.keep _) ((b.pres (n + 1)).weaken (Nat.le_succ n)) c q]
  exact b.g.hit (n := n + 1) (center_opt ..)

lemma optimal (c : Spec ν) (r : Query T.scene A)
    (hg : r.g ∈ b.g.set A) (hz : ∀ v, r.z v ∈ (b.l v).set A) :
    opt c r ∈ b.g.set A := by
  obtain ⟨p, hp, lp⟩ := b.g.seq hg
  choose z cz lz using fun v => (b.l v).seq (hz v)
  let q (n) : Query (d.node n).scene A := ⟨p n, fun v => z v n, hp n, fun v => cz v n⟩
  exact b.g.closed.mem_of_tendsto (opt_tends c (fun n => (b.leg n).send (q n)) r lp lz)
    (.of_forall fun _ => b.opt_level c _ _)

lemma post_image (a : Arrow T.scene V.scene) (k : Keeps T V a) (ha : a.White) :
    (b.post a k ha).g.set A ⊆ a.gen.ran A :=
  (a.gen.closed_ran A).closure_subset_iff.mpr (Set.iUnion_subset fun n => by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (b.leg n).gen.center hx, rfl⟩)

end Stack.Cocone

public section

variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

/-- Gaussian upgrade of a stage with complete temperature lines.
Carries along the extra property `p`, retains the climate (including
quantitative control), and ensures witnessed height. -/
theorem grow (stable : BorealStable p)
    {S : Stage ν} {r : Recode (Ent.frame s) S.F} {L : Temps r S.X}
    (ok : p S) (w : Weather S r L) :
    ∃ U : Upgrade S, p U.T ∧ Witnessed U.T.tests U.T.h ∧
      Weather U.T (r.trans U.step.r) (fun A t => U.step.gen.pt (L A t)) := by
  let base : Layout p r := ⟨start S, ok, L, w.along r.trans_refl.symm HEq.rfl⟩
  obtain ⟨d, η, k⟩ := Stack.build stable base
  obtain ⟨V, ⟨c⟩⟩ := d.cocone stable
  obtain ⟨T, a, ka, ha, -, wit⟩ := bleach stable V
  let b := c.post a ka ha
  let e : Step S T.scene.st := Arrow.step (η.trans (b.leg 0))
  have h : Weather T.scene.st (r.trans e.r) (fun A t => e.gen.pt (L A t)) :=
    T.weather.along rfl (heq_of_eq (funext fun _ => funext fun _ =>
      (k.trans (b.keep _) _ _).symm))
  exact ⟨{
    T := T.scene.st
    robust := ha.robust
    step := e
    flips := T.scene.f
    X := b.g.core e.gen (fun hx => ⟨_, η.gen.center hx, rfl⟩)
    Y := fun v => (b.l v).core (e.loc v) (fun hx => ⟨_, (η.loc v).center hx, rfl⟩)
    cone := b.cone
    solar := b.solar
    optim := fun A μ hμ le s z hz x hx => b.optimal ⟨μ, hμ, le, s⟩
      ⟨x, z, b.g.center hx, fun v => (b.l v).center (hz v)⟩ hx hz
    normal := by
      intro A x hx
      obtain ⟨_, h, rfl⟩ := c.post_image a ka ha hx
      exact ha.normal h
    refine_all := fun A n hn => by
      obtain ⟨B, f, h⟩ := ha.root A n hn
      refine ⟨B, f, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := c.post_image a ka ha hx
      exact h y hy
  }, T.ok, wit, h⟩

end
end OAI.NumberTheory.BSD.C02.Boreal
