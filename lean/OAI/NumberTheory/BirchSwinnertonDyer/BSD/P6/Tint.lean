module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portrait
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Precision.Early

/-!
# Tint at lit corners and glint at lit prefixes
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6
open Motion

namespace Cable.Twine
open Bimod

variable {C : Type*} [Category* C] [Preadditive C]
variable {A B D E : C} {f : A ⟶ D} {g : B ⟶ D} {π : D ⟶ E} (t : Twine f g π)
variable {R : Bimod C}

def desc_edge (a : R.Hom D D) : R.Hom E E := R.transfer a t.split.s π

lemma desc_edge_eq {a : R.Hom A A} {b : R.Hom B B} {d : R.Hom D D}
    (hf : R.Equivar f a d) (hg : R.Equivar g b d) :
    R.Equivar π d (t.desc_edge d) := by
  rw [desc_edge,transfer,Equivar,Square,← comp_pre]
  have e := congrArg (fun k => R.pre k (R.post d π)) t.split.total
  rw [id_pre,add_pre,add_pre,comp_pre,comp_pre,← hf.post,← hg.post,t.left,t.right,
      post_zero,post_zero,pre_zero,pre_zero,zero_add,zero_add] at e
  exact e.symm

end Cable.Twine


namespace Epoch.Portrait
open Roster

variable {e : Epoch} {s : Finset ℝ} {R : Ray e.R.W.arch} {h : e.Covers R.G s}
variable (X Y : e.Portrait R h)
variable {d t d' t' : Rise lamp} {m m' : Finset Bool}

abbrev tint (g : X.Lit d t) (hm : m.Nonempty) :
    (h.edge lamp).Hom (X.scene.E g hm) (X.scene.E g hm) :=
  (h.theta lamp X.scene.w X.scene.ps).actAt (X.tm_hat d t m) (X.scene.badge g hm)

abbrev rim (d : Rise lamp) := X.scene.y.cut (d.cab R.t)

def glint (g : X.Lit d t) : (h.edge lamp).Hom (X.rim d) (X.rim d) :=
  (X.scene.ready.twine g).desc_edge (X.tint g Finset.univ_nonempty)


lemma tint_inc (g : X.Lit d t) (g' : X.Lit d' t') (hd : d' ≤ d) (ht : t ≤ t')
    (hm : m.Nonempty) (hm' : m'.Nonempty) (hsub : m ⊆ m') :
    (h.edge lamp).Equivar
      (X.scene.ready.inc (g.pole hm) (g'.pole hm') (by
        have v := X.scene.hat_le.mp
          (X.scene.hat_mono (Rise.cab_le _ hd) (Rise.cab_le _ ht) hsub)
        exact v))
      (X.tint g hm) (X.tint g' hm') := by
  erw [← X.scene.badge_inc g g' hm hm'
    (X.scene.hat_mono (Rise.cab_le _ hd) (Rise.cab_le _ ht) hsub)]
  exact Theta.actAt_le _ _ _ _ _ (e.emblem_mono _ hd ht hsub) _

lemma glint_pin (g : X.Lit d t) :
    (h.edge lamp).Equivar (X.scene.pin g) (X.tint g Finset.univ_nonempty) (X.glint g) :=
  (X.scene.ready.twine g).desc_edge_eq
    (X.tint_inc g g le_rfl le_rfl (Finset.singleton_nonempty false)
      Finset.univ_nonempty (Finset.subset_univ _))
    (X.tint_inc g g le_rfl le_rfl (Finset.singleton_nonempty true)
      Finset.univ_nonempty (Finset.subset_univ _))


lemma glint_mono (g : X.Lit d t) (g' : X.Lit d' t') (hd : d' ≤ d) (ht : t ≤ t') :
    (h.edge lamp).Equivar (X.scene.y.cutπ (d.cab R.t) (d'.cab R.t)) (X.glint g) (X.glint g') := by
  apply (X.glint_pin g).cancel_left.mp
  erw [X.scene.ready.pin_shift g g' (Rise.cab_le _ hd) (Rise.cab_le _ ht)]
  exact (X.tint_inc g g' hd ht Finset.univ_nonempty Finset.univ_nonempty le_rfl).comp
    (X.glint_pin g')

lemma glint_same (g : X.Lit d t) (g' : X.Lit d t') (ht : t ≤ t') :
    X.glint g = X.glint g' := by
  have w := X.glint_mono g g' le_rfl ht
  simpa [Bimod.Equivar,Bimod.Square,PCat.cutπ_self] using w

lemma glint_π (g : X.Lit d t) (g' : X.Lit d' t') (hd : d' ≤ d) :
    (h.edge lamp).Equivar (X.scene.y.cutπ (d.cab R.t) (d'.cab R.t)) (X.glint g) (X.glint g') := by
  rw [X.glint_same g' (g'.monoHigh (le_sup_right (a := t))) le_sup_right]
  exact X.glint_mono _ _ hd le_sup_left

lemma glint_spell (g : X.Lit d t) (g' : Y.Lit d' t')
    {z} {f : Sat X.scene.film Y.scene.film z}
    {a} (spell : InkSpell g g' f a)
    {z₀ : NT lamp s} (plays : h.Plays z₀ f)
    (le : X.crest d t Finset.univ + z₀ ≤ Y.crest d' t' Finset.univ) :
    (h.edge lamp).Equivar a (X.glint g) (Y.glint g') := by
  apply (X.glint_pin g).cancel_left.mp
  rw [spell.square]
  exact (plays.actAt (X.tm_hat ..) (Y.tm_hat ..) _ _ le _).comp (Y.glint_pin g')

abbrev dimGlint (g : X.Lit d t) := h.fade.edge (X.glint g)

variable (bi : Bool)

abbrev flare (g : X.Lit d t) : (h.jet bi).Hom (X.scene.hem (R.fuel bi) (d.cab R.t))
    (X.scene.hem (R.fuel bi) (d.cab R.t)) :=
  (h.fiber bi).edge (X.glint g)

abbrev mark (g : X.Lit d t) (hm : m.Nonempty) :=
  (h.flame bi X.scene.w X.scene.ps).actAt (X.tm_hat d t m)
    (X.scene.softBadge (R.shaft bi) g hm)

lemma mark_eq (g : X.Lit d t) (hm : m.Nonempty) :
    X.mark bi g hm = (h.fiber bi).edge (X.tint g hm) :=
  h.flame_act bi _ _

lemma flare_pin (g : X.Lit d t) :
    (h.jet bi).Equivar (X.scene.softPin (R.fuel bi) g)
      (X.mark bi g Finset.univ_nonempty) (X.flare bi g) := by
  rw [X.mark_eq]
  exact (h.fiber bi).square (X.glint_pin g)


lemma flare_spell (g : X.Lit d t) (g' : Y.Lit d' t')
    {z} {f : X.scene.Op Y.scene (R.fuel bi) z}
    {a} (spell : Spell (R.fuel bi) g g' f a)
    {z₀ : NT lamp s} (plays : h.Fire bi z₀ f)
    (le : X.crest d t Finset.univ + z₀ ≤ Y.crest d' t' Finset.univ) :
    (h.jet bi).Equivar a (X.flare bi g) (Y.flare bi g') := by
  apply (X.flare_pin bi g).cancel_left.mp
  rw [spell.square]
  exact (plays.actAt (X.tm_hat ..) (Y.tm_hat ..) _ _ le _).comp (Y.flare_pin bi g')


/-! ### Region sampling -/

abbrev gauge (_X : e.Portrait R h) (bi : Bool) := (R.fuel bi).atZone e s

abbrev dimmer (d : Rise lamp) := h.dim.obj (X.rim d)

abbrev dimπ (d d' : Rise lamp) : X.dimmer d ⟶ X.dimmer d' :=
  (X.gauge false).hardπ X.scene.y (d.cab R.t) (d'.cab R.t)

lemma dimGlint_π (g : X.Lit d t) (g' : X.Lit d' t') (hd : d' ≤ d) :
    h.meter.Equivar (X.dimπ d d') (X.dimGlint g) (X.dimGlint g') :=
  h.fade.square (X.glint_π g g' hd)

abbrev reach (n : ℕ+) := R.stride n ⊔ X.thresh

lemma range (n : ℕ+) : X.Lit (X.reach n) (X.high (X.reach n)) :=
  X.lit le_sup_right le_rfl

lemma ahead_reach (n : ℕ+) :
    (X.gauge bi).Ahead ((X.reach n).cab R.t) (R.charge n) := by
  refine ⟨X.threshold, fun i hi => max_le le_rfl ?_⟩
  exact le_trans (Nat.cast_le (α := ℝ) |>.mp hi.le : X.threshold ≤ R.depth i.1)
    (R.charge_mono (one_le : 1 ≤ n) i)


local instance (n : ℕ+) : IsIso (X.dimπ (X.reach n) (R.stride n)) :=
  (X.gauge false).hardπ_iso _ (X.ahead_reach false n)
    ((X.gauge false).ahead (Rise.cab_le _ le_sup_left))

def low (n : ℕ+) : h.meter.Hom (X.dimmer (R.stride n)) (X.dimmer (R.stride n)) :=
  h.meter.transport (X.dimGlint (X.range n)) (asIso (X.dimπ (X.reach n) (R.stride n)))

lemma low_spec (n : ℕ+) :
    h.meter.Equivar (X.dimπ (X.reach n) (R.stride n))
      (X.dimGlint (X.range n)) (X.low n) :=
  h.meter.equivar_transport_hom _ (asIso (X.dimπ (X.reach n) (R.stride n)))

lemma dimπ_comp (d : Rise lamp) {d' d''} (hd : d'' ≤ d') :
    X.dimπ d d' ≫ X.dimπ d' d'' = X.dimπ d d'' :=
  (X.gauge false).hardπ_comp _ (.inr ((X.gauge false).ahead (Rise.cab_le _ hd)))

lemma dimπ_split (hd : d' ≤ d) : IsSplitEpi (X.dimπ d d') :=
  ⟨⟨X.dimπ d' d, (X.gauge false).hardπ_split _ ((X.gauge false).ahead (Rise.cab_le _ hd))⟩⟩

lemma low_glint (g : X.Lit d t) {n} (hd : R.stride n ≤ d) :
    h.meter.Equivar (X.dimπ d (R.stride n)) (X.dimGlint g) (X.low n) := by
  let v := d ⊔ X.reach n
  have l : X.Lit v (X.high v) := X.lit (le_sup_of_le_right le_sup_right) le_rfl
  have := X.dimπ_split (le_sup_left : d ≤ v)
  apply (X.dimGlint_π l g le_sup_left).cancel_left.mp
  rw [X.dimπ_comp _ hd]

  rw [← X.dimπ_comp _ (le_sup_left : R.stride n ≤ X.reach n)]
  exact (X.dimGlint_π l _ le_sup_right).comp (X.low_spec n)

lemma low_π {m n : ℕ+} (hm : n ≤ m) :
    h.meter.Equivar (X.dimπ (R.stride m) (R.stride n)) (X.low m) (X.low n) := by
  apply (X.low_spec m).cancel_left.mp
  rw [X.dimπ_comp _ (R.stride_mono hm)]
  exact X.low_glint _ ((R.stride_mono hm).trans le_sup_left)

lemma hardSample_plainπ (m n) :
    h.hardSample.map ((e.region s).plainπ X.home.y m n) =
      X.dimπ (R.stride m) (R.stride n) := rfl

/-- Pulse implementation, reading low on strided depth. -/
def image : R.Beam (e.region s) X.home.y where
  atDepth := X.low
  compat hnm := (h.meter_square_iff ..).mp (X.low_π hnm)

end Epoch.Portrait
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
