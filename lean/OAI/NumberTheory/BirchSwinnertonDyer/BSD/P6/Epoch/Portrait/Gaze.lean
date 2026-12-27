module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessPulse

/-!
# Badge criteria for stellar pulse action

* `pulse_pin` (`pulse_softPin`): at an arbitrary lit nominal
  square, compute hard-meter (`jet`) chamber sample of depth n
  action on the crown-pin projection.
* `inter`: pro-equivariance tested at arbitrary lit depths.

See also `Tint` for general (Spells).
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6
open Motion

namespace Epoch.Portrait
open Roster

variable {e : Epoch} {s : Finset ℝ} {R : Ray e.R.W.arch} {h : e.Covers R.G s}
variable (X Y : e.Portrait R h)
variable {d t d' t' : Rise lamp} {m m' : Finset Bool}

abbrev pulse : R.Beam (e.region s) X.home.y :=
  e.pulse R h X.q X.A

abbrev gaze (n : ℕ+) : h.meter.Hom (X.dimmer (R.stride n)) (X.dimmer (R.stride n)) :=
  h.meterSample.edge (X.pulse.atDepth n)

lemma gaze_eq (n : ℕ+) : X.gaze n = X.low n := by
  unfold gaze pulse
  rw [pulse_eq]
  rfl

variable {n : ℕ+}

/-- Any lit square of nominal depth at least n strides computes the pulse.
See also `glint_pin`. -/
lemma pulse_π (g : X.Lit d t) (hd : R.stride n ≤ d) :
    h.meter.Equivar (X.dimπ d (R.stride n))
      (h.fade.edge (X.glint g))
      (X.gaze n) := by
  rw [X.gaze_eq]
  exact X.low_glint g hd

lemma pulse_pin (g : X.Lit d t) (hd : R.stride n ≤ d) :
    h.meter.Equivar
      (h.dim.map (X.scene.pin g) ≫ X.dimπ d (R.stride n))
      (h.fade.edge (X.tint g Finset.univ_nonempty))
      (X.gaze n) :=
  (h.fade.square (X.glint_pin g)).comp (X.pulse_π g hd)

variable (bi : Bool)

abbrev sky (d : Rise lamp) := X.scene.hem (R.fuel bi) (d.cab R.t)

abbrev skyπ (d d' : Rise lamp) : X.sky bi d ⟶ X.sky bi d' :=
  (X.gauge bi).π X.scene.y (d.cab R.t) (d'.cab R.t)

abbrev look (n : ℕ+) : (h.jet bi).Hom (X.sky bi (R.stride n)) (X.sky bi (R.stride n)) :=
  (h.fire bi).edge (X.gaze n)

lemma skyπ_eq (d d') :
    X.skyπ bi d d' = (X.gauge bi).base.static.functor.map (X.dimπ d d') := rfl

lemma flare_eq (g : X.Lit d t) :
    X.flare bi g = (h.fire bi).edge (h.fade.edge (X.glint g)) :=
  h.fiber_fade bi _

lemma pulse_flare (g : X.Lit d t) (hd : R.stride n ≤ d) :
    (h.jet bi).Equivar (X.skyπ bi d (R.stride n)) (X.flare bi g) (X.look bi n) := by
  rw [skyπ_eq,flare_eq]
  exact (h.fire bi).square (X.pulse_π g hd)

lemma pulse_softPin (g : X.Lit d t) (hd : R.stride n ≤ d) :
    (h.jet bi).Equivar
      (X.scene.softPin (R.fuel bi) g ≫ X.skyπ bi d (R.stride n))
      (X.mark bi g Finset.univ_nonempty) (X.look bi n) :=
  (X.flare_pin bi g).comp (X.pulse_flare bi g hd)

/-! ### Pro-equivariance tested at lit prefixes -/

abbrev seat (f : X.home.y ⟶ Y.home.y) : X.scene.y ⟶ Y.scene.y :=
  (PCat.reindex (R.fundChange.can e s)).map f

variable (f : X.home.y ⟶ Y.home.y)


abbrev peek (d d' : Rise lamp) : X.sky true d ⟶ Y.sky true d' :=
  (X.gauge true).cut (d.cab R.t) (d'.cab R.t) (X.seat Y f)
    ((X.gauge true).ok_of_bi rfl _)

lemma peek_pCut (m n : ℕ+) :
    X.peek Y f (R.stride m) (R.stride n) = (h.softSample true).map (f.pCut m n) := rfl

lemma look_test (m n : ℕ+) :
    R.Test (e.region s) true (X.pulse.atDepth m) (Y.pulse.atDepth n) (f.pCut m n) ↔
    (h.jet true).Equivar (X.peek Y f (R.stride m) (R.stride n))
      (X.look true m) (Y.look true n) := by
  rw [peek_pCut]
  exact (h.fire_test_iff true ..).symm

lemma seat_stable (n : ℕ+) :
    ∃ m, (X.gauge true).Stable (R.charge m) (R.charge n) (X.seat Y f) := by
  obtain ⟨a,ha⟩ := SharedCat.exists_del (X.seat Y f)
  obtain ⟨k,hk⟩ := exists_nat_ge (Real.exp (-a) * (n : ℕ))
  refine ⟨⟨k+1,by omega⟩, Precision.Clear.stable ⟨1,zero_lt_one,fun i => ?_⟩
    ((X.gauge true).ok_of_bi rfl _) ha⟩
  change _ * ((R.stride n i.1 : ℕ) : ℝ) + 1 * R.depth i.1 * 1 ≤ (R.stride _ i.1 : ℕ)
  rw [R.stride_apply, R.stride_apply,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul, one_mul,mul_one,← mul_assoc,← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using hk


lemma skyπ_split (hd : d' ≤ d) : IsSplitEpi (X.skyπ bi d d') :=
  ⟨⟨X.skyπ bi d' d, (X.gauge bi).π_split _ (Rise.cab_le _ hd)⟩⟩

lemma peek_square {v w : Rise lamp} (hw : w ≤ d')
    (hs : (X.gauge true).Stable (v.cab R.t) (w.cab R.t) (X.seat Y f)) :
    X.skyπ true d v ≫ X.peek Y f v w =
    X.peek Y f d d' ≫ Y.skyπ true d' w :=
  (hs.stable _).trans ((X.gauge true).cut_π hs.ok (Rise.cab_le _ hw)).symm

/-- Pro-equivariance at cofinal lit depths. -/
lemma inter
    (p : ∀ v, ∃ d t d' t', ∃ g : X.Lit d t, ∃ g' : Y.Lit d' t',
      v ≤ d ∧ v ≤ d' ∧
      (h.jet true).Equivar (X.peek Y f d d') (X.flare true g) (Y.flare true g')) :
    X.pulse.Inter Y.pulse f := by
  apply Ray.Beam.inter_of_cofinal
  intro m n
  obtain ⟨k,hk⟩ := X.seat_stable Y f n
  refine ⟨m ⊔ k,le_sup_left,n,le_rfl,(X.look_test Y f ..).mpr ?_⟩
  obtain ⟨d,t,d',t',g,g',hd,hd',p⟩ := p (R.stride (m ⊔ k) ⊔ R.stride n)
  replace hd := le_sup_left.trans hd
  replace hd' := le_sup_right.trans hd'
  have := X.skyπ_split true hd
  apply (X.pulse_flare true g hd).cancel_left.mp

  rw [X.peek_square Y f hd' (hk.mono (R.charge_mono le_sup_right) le_rfl)]
  exact p.comp (Y.pulse_flare true g' hd')

lemma peek_spell (g : X.Lit d t) (g' : Y.Lit d' t')
    {z} {a : X.scene.Op Y.scene (R.fuel true) z}
    (spell : Spell (R.fuel true) g g' a (X.peek Y f d d'))
    {z₀ : NT lamp s} (plays : h.Fire true z₀ a)
    (le : X.crest d t Finset.univ + z₀ ≤ Y.crest d' t' Finset.univ) :
    (h.jet true).Equivar (X.peek Y f d d') (X.flare true g) (Y.flare true g') :=
  X.flare_spell Y true g g' spell plays le

end Epoch.Portrait
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
