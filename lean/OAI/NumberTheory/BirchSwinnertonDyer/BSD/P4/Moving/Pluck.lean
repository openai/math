module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Harp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Chord.Loud
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Sight.Sight

/-!
# Vertical arrows on Bead slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Moving

open P2 P3 SharedCat Log _root_.CategoryTheory CategoryTheory
open Mask.Test Bead Active

section
variable {R : Realization} [R.World] {p : Nat.Primes}
  {U : R.sat.C} {A : Finset ℝ} {t : Mask.Test R A U}
  {S : Sense R p Unit} (l : Ready A S)
  {s s' : Spec} (fits : Fits t.band.slope s s')
  {L : Letter} {c d : ℝ} (hs : After s c) (ht : After s' d)
  (m : t.WMatch (icon L c) (icon L d))
include fits hs ht

private lemma row_pass {ps qs} (ep : ps = cuts p () s) (eq : qs = cuts p () s')
    (ms : t.WMatch (1 : Wrd Unit) 1)
    (pf : (t.signal S l ms).Passes ps qs) (pg : (t.signal S l m).Passes ps qs)
    (k : S.Moored ps ()) (k' : S.Moored qs ())
    {u u' : L.ι → Brume p} {key}
    (hu : Chimes s (L.rotation p S.n c) key (wisps S.n u))
    (hu' : Chimes s' (L.rotation p S.n d) key (wisps S.n u'))
    {x} (h : t.OMatch S x x) :
    (Fr U S).map ((Γmap (keyRow S k L c u)).app x) ≫ pf.slot.Γ.app x x h =
      pg.slot.Γ.app x x h ≫ (Fr U S).map ((Γmap (keyRow S k' L d u')).app x) := by
  subst ps qs
  exact Sight.row_signal l m fits hs ht ms pf pg hu hu' h

end

variable {C : Context} {i : C.model.axes}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  {s s' : Spec}
  (a : Beam t (hub C) i)

def enter (i : C.model.axes) (U : C.R.sat.C) (s : Spec) :
    (reps _).obj ((C.R.Wmod 0).over U) ⟶ seat i U 1 s :=
  (unitCap (hub C) U i).hom ≫
    (Active.Filter (hub C) U i).map
      ((Γmap (QSlot.π ((hub C).station.X 1) (list C s))).app (root C))

def Normal (t : Mask.Test C.R A U) (f : seat i U 1 s ⟶ seat i U 1 s') : Prop :=
  enter i U s ≫ f = (reps _).map t.nom ≫ enter i U s'

variable (fits : Fits t.band.slope s s')

include fits

variable {L : Letter} {c d : ℝ}
  (m : t.WMatch (icon L c) (icon L d)) (hs : After s c) (ht : After s' d)
include hs ht

include a m

open Chord in
private lemma pluck :
    ∃ (f : seat i U 1 s ⟶ seat i U 1 s')
      (g : seat i U (icon L c) s ⟶ seat i U (icon L d) s'),
    Normal t f ∧ ∀ b : Power, ∀ {u u' : L.ι → Brume b.p} {key},
      Chimes s (L.rotation b.p b.n c) key (wisps b.n u) →
      Chimes s' (L.rotation b.p b.n d) key (wisps b.n u') →
      strike i U b s L c u ≫ tap b f = tap b g ≫ strike i U b s' L d u' := by
  -- Widen simultaneously on both sides for scalar and letter.
  obtain ⟨w,x,y,x',y'⟩ := ((loud C s 1).and ((loud C s' 1).and
    ((loud C s (icon L c)).and (loud C s' (icon L d))))).exists
  obtain ⟨F,h⟩ := Chord.heard a WW.Matched.one
  obtain ⟨f,n,r⟩ := sing fits h x y
  obtain ⟨G,k⟩ := Chord.heard a m
  obtain ⟨g,-,r'⟩ := sing fits k x' y'
  refine ⟨f,g,?_,fun b _ _ _ hu hu' => ?_⟩
  · change a.Tuned _ _ (paired_one ..) F at h
    unfold Normal enter
    erw [Category.assoc,n,← Category.assoc,h.normal,Category.assoc]
  · rw [show tap b f = _ from (Link.reads ..).unique (r b),
        show tap b g = _ from (Link.reads ..).unique (r' b)]
    exact row_pass (a.lit _) fits hs ht m (keys_eq ..) (keys_eq ..) _ _ _ _ _ hu hu' _

omit hs ht m

variable (V : Primary)

theorem pluckD {d : ℝ} (md : (Letter.plus V).Matched t.band.slope s.hi d) (hd : Wing s' d) :
    ∃ (f : seat i U 1 s ⟶ seat i U 1 s')
      (g : seat i U (icon (.plus V) s.hi) s ⟶ seat i U (icon (.plus V) s'.hi) s'),
    Normal t f ∧ ∀ b : Power, ∀ {l : Module.Dual ℚ_[b.p] (V.dR b.p)} {u u'},
      Vapor.RepRow V s.lo s.hi 1 s.hi l u →
      Vapor.RepRow V s'.lo s'.hi 1 s'.hi l u' →
      strike i U b s (.plus V) s.hi u ≫ tap b f =
        tap b g ≫ strike i U b s' (.plus V) s'.hi u' := by
  have hs : After s s.hi := ⟨le_rfl,s.short⟩
  obtain ⟨f,g,n,r⟩ := pluck a fits (.ins md) hs hd.after
  obtain ⟨g',k⟩ := hd.lower g
  refine ⟨f,g',n,fun b _ _ _ hu hu' => (r b (chimes_row hu hs) (chimes_row hu' hd.after)).trans ?_⟩
  exact (k b hu').symm

theorem pluckN (mn : (Letter.minus V).Matched t.band.slope s.hi s'.hi) :
    ∃ (f : seat i U 1 s ⟶ seat i U 1 s')
      (g : seat i U (icon (.minus V) s.hi) s ⟶ seat i U (icon (.minus V) s'.hi) s'),
    Normal t f ∧ ∀ b : Power, ∀ {v : V.dR b.p} {u u'},
      Vapor.RepCol V s.lo s.hi 1 s.hi v u →
      Vapor.RepCol V s'.lo s'.hi 1 s'.hi v u' →
      strike i U b s (.minus V) s.hi u ≫ tap b f =
        tap b g ≫ strike i U b s' (.minus V) s'.hi u' := by
  have hs : After s s.hi := ⟨le_rfl,s.short⟩
  have ht : After s' s'.hi := ⟨le_rfl,s'.short⟩
  obtain ⟨f,g,n,r⟩ := pluck a fits (.ins mn) hs ht
  exact ⟨f,g,n,fun b _ _ _ hu hu' => r b (chimes_col hu hs) (chimes_col hu' ht)⟩

end BSD.P4.Moving

namespace BSD.P4.Moving
open Bead P3 Real

lemma Fits.wing {J : Slope} {s s' : Spec} (h : Fits J s s') :
    Wing s' (s.hi + log J.hi) where
  lt := h.2.trans_le (add_le_add le_rfl (log_le_log J.pos J.le))
  octave := by linarith [s.short,h.1]

end BSD.P4.Moving

end OAI.NumberTheory.BirchSwinnertonDyer
