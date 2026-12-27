module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SoftVac
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Vesper.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portrait
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Drive

/-!
# Bass

Negative terms and calibration.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 P4.Snake Perf Dawn Epoch Motion Cabinet

lemma Grid.measure (R : Lens) :
    Grid.spend.Change (R.fuel false) (Grid.here R) :=
  ⟨Bgt.change_basic _ (Grid.here_lin R),Grid.pass R⟩

namespace Era

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}
  (E : Era e T q)

/-! ## Both endpoint corrections, at the chamber -/

abbrev swell (L : Lens) := E.d (visit L)

section
variable {s : Finset ℝ} {R : Ray e.R.W.arch} (h : e.Covers R.G s)
  (Y : PCat (e.region s).stage)

@[instance_reducible]
def slide (_h : e.Covers R.G s) (Y : PCat (e.region s).stage) :=
  (PCat.reindex (R.fundChange.can e s)).obj Y

@[instance_reducible]
def peakMeter : h.meterBase.Cat :=
  h.dim.obj ((slide h Y).cut ((E.swell R.toLens).cab R.t))

/-- Project to nominal depth. -/
def drain : E.peakMeter h Y ⟶ Cabinet.cap h Y :=
  ((R.fuel false).atZone e s).hardπ (slide h Y) ((E.swell R.toLens).cab R.t) (R.charge 1)

instance : IsIso (E.drain h Y) :=
  ((R.fuel false).atZone e s).hardπ_iso _ (d := (E.swell R.toLens).cab R.t) (e := R.charge 1)
    ⟨E.z,fun _ i => max_le le_rfl (Nat.cast_le.mp i.le)⟩
    (Precision.ahead _ fun _ => le_max_left ..)

lemma drain_aft :
    feed h (loEntry h Y) (E.drain h Y) = (spy h).map (E.aft _ Y) := by
  erw [feed, loEntry, Iso.refl_hom,Category.comp_id]
  have x := ((Grid.measure R.toLens).prec e s).re_π ((Grid.point (e.region s)).obj Y)
    E.far Grid.low
  exact x.symm

lemma drain_front :
    feed h (hiEntry h Y) (E.drain h Y) = (spy h).map (E.front _ Y) := by
  erw [feed, hiEntry, Iso.refl_hom,Category.comp_id]
  have x := ((Grid.measure R.toLens).prec e s).re_π ((Grid.point (e.region s)).obj Y)
    E.deep Grid.high
  exact x.symm

end


/-! ## Negative grade -/

variable (a : ↥T.A)

@[instance_reducible] def hush := E.X.vesper e a
@[instance_reducible] def part : PCat (e.region T.A).stage :=
  (E.hush a).hall.ports

lemma thin (i) : ((E.part a).l i).Thin := (E.hush a).hall.thin i

lemma deep_neg : (E.hush a).Gate E.far :=
  E.vesper_gate Grid.rhythm Grid.scale a (E.zn _)

lemma mark_neg :
    E.X.height (.a a.prop) (T.eve a) = (E.hush a).hat E.far :=
  E.night _ _ a (fun _ => rfl)

/-- The seal at restored pitch with deep cut. -/
@[instance_reducible]
def deepSeal : Seal ((E.hush a).scrim Grid.rail)
    (E.X.height (.a a.prop) (T.eve a))
    ((E.hush a).softTarget Grid.rail E.far) :=
  ⟨(E.hush a).softAt Grid.rail (E.deep_neg a) (E.mark_neg a),
    by rw [E.mark_neg]; exact (E.hush a).conc_soft Grid.rail (E.deep_neg a)⟩

@[instance_reducible]
def negativeSeal :
    E.bank.orchestra.ResetSeal a.prop (Grid.lower _ (E.part a)) :=
  let i := asIso (E.aft _ (E.part a))
  (E.deepSeal a).post i

attribute [local irreducible] LegTwist.instPartialOrder
set_option maxHeartbeats 30000 in
lemma negative_turn (r : Beat.Turn) :
    E.NegativeAdvance r (E.part a) a.prop (E.negativeSeal a) := by
  intro hx m
  apply Txn.Keeps.post
  have l := E.pitch_turn r .a (.a a.prop) (T.eve a)
  have step := (E.hush a).softAt_step r.change.pass (E.deep_neg a) (E.deep_neg a)
    (E.mark_neg a) (E.mark_neg a) l (E.far_turn r)
  have eq :
      (r.stride hx m).repMap (E.deepSeal a).rep (E.deepSeal a).rep l =
        (Grid.prec (e.region T.A)).π ((Grid.point _).obj (E.part a)) (r.shift E.far) E.far :=
    step
  refine ⟨l, ?_⟩
  erw [eq]
  exact (E.aft_turn r _ (E.part a)).symm

section

variable {R : Ray e.R.W.arch} (h : e.Covers R.G T.A)

/-- Chamber twist. -/
@[instance_reducible]
private def twist :=
  (traceTo h).tm (E.X.height (.a a.prop) (T.eve a))

private lemma nominal :
    h.tm lamp ((E.tour R.toLens).noteHeight (.a a.prop) (T.eve a)) = twist E a h :=
  ((E.tour R.toLens).pitch_eq ..).symm.trans
    ((E.equalTour R.toLens).pitch .a (.a a.prop) (T.eve a)).symm

private abbrev lull (R : Lens) :=
  (E.hush a).pull (Grid.here R) (Grid.here_lin R)

private abbrev extent (R : Lens) :=
  E.far.pull (Grid.here R) (Grid.here_lin R)

private lemma marked :
    twist E a h = (lull E a R.toLens).hat (extent E R.toLens) := by
  rw [twist,E.mark_neg]
  exact (E.hush a).hat_pull (Grid.here_lin R.toLens) _

private lemma asleep (R : Lens) :
    (lull E a R).Gate (extent E R) :=
  (E.deep_neg a).pull _

private def dream :
    Seal (shelf h (lull E a R.toLens).tray) (twist E a h)
      ((lull E a R.toLens).target (extent E R.toLens)) :=
  ⟨(lull E a R.toLens).atBadge (asleep E a _) (marked E a h),
    by rw [marked]; exact (lull E a R.toLens).conc_film (asleep E a _)⟩

private lemma replay
    (hx : (E.hush a).tray.Blank) (hy : (lull E a R.toLens).tray.Blank) (m) :
    (tracked h hx hy m).Preview (E.deepSeal a) (E.aft _ (E.part a)) le_rfl
      (wash h (dream E a h))
      (feed h (loEntry h (E.part a)) (E.drain h (E.part a))) := by
  refine Txn.preview ?_ ?_
  · have step := (E.hush a).softAt_step (Grid.pass R.toLens)
      (E.deep_neg a) (asleep E a _) (E.mark_neg a) (marked E a h) le_rfl le_rfl
    erw [PCat.cutπ_self, CategoryTheory.Functor.map_id] at step
    exact step
  · have := E.drain_aft h (E.part a)
    exact this

private lemma dream_up (f : h.meter.Hom (E.peakMeter h (E.part a)) (E.peakMeter h (E.part a))) :
    ∃ b, h.meter.Equivar (E.drain h (E.part a)) f (buzz h (E.part a) b) :=
  ⟨_, h.meter.equivar_transport_hom f (asIso (E.drain h (E.part a)))⟩

lemma negative_rich :
    ∃ b, E.NegativeRich h (E.part a) a.prop (E.negativeSeal a) b := by
  obtain ⟨b,p⟩ := dream_up E a h (ringOut h (dream E a h) (nominal E a h))
  refine ⟨b, _,nominal E a h,rfl, _,dream E a h,E.drain h (E.part a),p,?_⟩
  intro _ _ _
  have z := (replay E a h (E.hush a).blank (lull E a R.toLens).blank
    ((E.hush a).matchTray (Grid.here_lin R.toLens))).post
      (asIso (E.aft _ (E.part a)))
  exact z

end

/-! ## All degrees -/

private lemma unique {n : ℤ} {a b : ℝ} (ha : a ∈ T.A) (hb : b ∈ T.A)
    (i : note T 1 a = n) (j : note T 1 b = n) : a = b := by
  apply (idx_eq_iff ha hb).mp
  unfold note at i j; omega


private lemma stages (n) :
    ∃ Y : PCat (e.region T.A).stage,
      (∀ i, (Y.l i).Thin) ∧
      ((∀ a ∈ T.A, note T 1 a ≠ n) → ∀ i, IsEmpty (Y.l i)) ∧
      ∀ a : ↥T.A, note T 1 a = n → Y = E.part a := by
  by_cases s : Sounds T n
  · obtain ⟨a,ha,i⟩ := s
    refine ⟨E.part ⟨a,ha⟩, E.thin _, fun h => (h a ha i).elim, ?_⟩
    rintro ⟨b,hb⟩ j
    cases unique ha hb i j
    rfl
  · let z := FCat.sum (fun i : Empty => (i.elim : FCat (e.region T.A).stage))
    exact ⟨z.obj.obj, fun _ => Gear.sigma_thin (fun i => i.elim),
      fun _ _ => ⟨fun j => j.1.elim⟩, fun a j => (s ⟨a,a.prop,j⟩).elim⟩

structure LowNote {a : ℝ} (ha : a ∈ T.A) (Y : PCat (e.region T.A).stage) where
  sealAt : E.bank.orchestra.ResetSeal ha (Grid.lower _ Y)
  turn (r) : E.NegativeAdvance r Y ha sealAt
  rich {R : Ray e.R.W.arch} (h : e.Covers R.G T.A) : ∃ b, E.NegativeRich h Y ha sealAt b

/-- Negative calibration. -/
structure Octave where
  N : Bass (e.region T.A) T
  low {n a} (ha : a ∈ T.A) (eq : note T 1 a = n) : E.LowNote ha (N.term n)

lemma octave : Nonempty E.Octave := by
  choose Y p q u using stages E
  refine ⟨⟨⟨Y,p,q⟩, ?_⟩⟩
  intro n a ha i
  change E.LowNote ha (Y n)
  rw [u n ⟨a,ha⟩ i]
  exact ⟨E.negativeSeal ⟨a,ha⟩, E.negative_turn _, E.negative_rich _⟩


lemma Octave.ready {E : Era e T q} (l : E.Octave) {R : Ray e.R.W.arch}
    (h : e.Covers R.G T.A) :
    ∃ y : ∀ n, Sounds T n → R.On _ (l.N.term n),
      ∀ {n a} (ha : a ∈ T.A) (eq : note T 1 a = n),
        E.NegativeRich h (l.N.term n) ha (l.low ha eq).sealAt (y n ⟨a,ha,eq⟩) := by
  suffices ∀ n, Sounds T n →
      ∃ b, ∀ (a) (ha : a ∈ T.A) (i : note T 1 a = n),
        E.NegativeRich h (l.N.term n) ha (l.low ha i).sealAt b by
    choose y r using this
    exact ⟨y, fun ha i => r _ _ _ ha i⟩
  rintro n ⟨a,ha,i⟩
  obtain ⟨b,p⟩ := (l.low ha i).rich h
  refine ⟨b, fun a' ha' i' => ?_⟩
  cases unique ha ha' i i'
  exact p

end Era
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
