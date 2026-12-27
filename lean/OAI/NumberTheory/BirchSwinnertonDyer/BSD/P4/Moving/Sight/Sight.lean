module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passes

/-!
# The matrix comparison on finite windows before quotient to the leg

Put matched window cuts on both sides with pins redundant on
the legs. We use the exact formulas from completion, reading
them at these windows. Then on ringing target days we have

```
  window vertical on letter, then lifted row =
  lifted row, then window vertical on scalar.
```

And the map to the leg can't see non-ringing days.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
open _root_.CategoryTheory CategoryTheory Limits P2 P3 Probe SharedCat Patch Across Rigid
open Mask.Test
open Bead (Spec)
open scoped SharedCat.Cut


namespace Sight

variable {R : Realization} [R.World] {p : Nat.Primes}
  {I : Type} [Finite I] [LinearOrder I]
  {S : Sense R p I} {i : I} {s s' : Spec}

structure Pane (S : Sense R p I) (i : I) (s : Spec) (q : Cut (STw p I)) : Prop where
  live (x) : QSlot.Live (S.X x) [S.net.c i] [q]
  restrict : S.Restr [q] (cuts p i s)

section

variable {q : Cut (STw p I)} (P : Pane S i s q)
  (r : Obj S.P ⥤ AddCommGrpCat.{0})
  [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]

abbrev down (x : Wrd I) := testNat (S.res x P.restrict) r

abbrev out (x : Wrd I) := winπ (S.X x) r (P.live x)

variable (S q) in
abbrev topπ (x : Wrd I) := testNat (QSlot.π (S.X x) [q]) r

omit [PreservesFiniteColimits r] [r.Additive] in
lemma down_out (x z) : down P r x (out P r x z) = pipe S i s r x z :=
  res_winπ ..

omit [PreservesFiniteColimits r] [r.Additive] in
lemma down_topπ (x z) : down P r x (topπ S q r x z) = drain S i s r x z :=
  calc
    _ = down P r x (out P r x (pump S i r x z)) :=
      congrArg _ (winπ_toComp ..).symm
    _ = _ := by rw [down_out,drain_pipe]

/-- Phase scalar action at the scalar window. -/
abbrev gauge (y : CA p S.n) :=
  testNat (TowerEnd.slot [q] (P.live 1) ((S.sky 1).sheen i y)) r

lemma gauge_out (y z) :
    gauge P r y (out P r 1 z) = out P r 1 (motor S i r y z) :=
  (winπ_testTower _ r (P.live 1) ((S.sky 1).sheen i y) z).symm

/-- Descent of equality from ringing days through this window. -/
lemma down_day {c : ℝ} {x y}
    (e : ∀ D : Day p, Clear D s → D.Clear c → D.Ringing s.lo s.hi →
      gauge P r (D.light S.n) x = gauge P r (D.light S.n) y) :
    down P r 1 x = down P r 1 y := by
  have lift (v) : ∃ z, out P r 1 z = v := by
    obtain ⟨z,rfl⟩ := surjective_testNat (QSlot.π (S.X 1) [q]) r v
    exact ⟨_,winπ_toComp ..⟩
  obtain ⟨z,rfl⟩ := lift x
  obtain ⟨w,rfl⟩ := lift y
  obtain ⟨K,k,g⟩ := Fits.calendars p s c
  have f (v) : ∑ j, motor S i r ((K.day j).light S.n) v = v := by
    simpa only [Finset.sum_apply] using!
      congrFun (K.total (motor S i r) (fun _ : Unit => v)) ()
  rw [← f z,← f w,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a : (K.day j).Ringing s.lo s.hi
  · rw [← gauge_out,← gauge_out,e _ (k j) (g j) a]
  · rw [down_out,down_out]
    have b (v) := (pipe_zero S i s r _).mpr (Near.of_dvd (light_quiet (k j) a) v)
    rw [b,b]

variable (L : Letter) (c : ℝ) (key : L.ι → Common.Hodge.AInf p)

local notation "w" => Wrd.ins L i c

/-- Frame coordinates at the letter window, unnormalized and normalized. -/
abbrev white (j) :=
  testNat ((((facet S i L c).parts _ (P.live 1) (P.live w))).π j) r

def norm (v) (j) :=
  ∑ k, gauge P r ((L.rotation p S.n c).twist.inv j k) (white P r L c k v)

/-- Lifted jet row in the window. -/
def listen (v) :=
  ∑ j, gauge P r (echo S.n s (key j)) (norm P r L c v j)

omit [r.Additive] in
lemma white_topπ (z j) :
    white P r L c j (topπ S q r w z) = out P r 1 (dab S i L c r z j) := by
  have h := (facet S i L c).winπ_π r (P.live 1) (P.live w) j (pump S i r w z)
  rw [pump,winπ_toComp] at h
  exact h.symm

lemma norm_topπ (z j) :
    norm P r L c (topπ S q r w z) j = out P r 1 (swish S i L c r z j) := by
  rw [norm,swish,tuned,drive_apply,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [white_topπ,gauge_out]

lemma listen_topπ (z) :
    listen P r L c key (topπ S q r w z) =
      out P r 1 (struck S i L c s r key z) := by
  rw [listen,struck,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_topπ,gauge_out]

variable {L c key}

lemma heard {u} (hu : Chimes s (L.rotation p S.n c) key (wisps S.n u)) (v) :
    testNat (waft S i L c s u) r (down P r w v) = down P r 1 (listen P r L c key v) := by
  have e : Function.Surjective (topπ S q r w) := surjective_testNat _ _
  obtain ⟨z,rfl⟩ := e v
  rw [down_topπ,drain_waft _ _ _ _ _ _ hu,listen_topπ,down_out]

end

variable {A : Finset ℝ} {U : R.sat.C} {t : Mask.Test R A U}
  {x y : STw p I}

abbrev View (t : Mask.Test R A U) (S : Sense R p I) (i : I) (x y : STw p I) :=
  Panorama (t.OMatch S) (S.net.c i) x y

open Filter in
/-- Choose windows. The pins are matched with the needed duration inequality
and redundant on leg quotients. -/
lemma choose (i : I) (s s' : Spec) (h : t.OMatch S x y) :
    ∃ v : View t S i x y, Pane S i s v.src ∧ Pane S i s' v.tgt ∧
      ∃ d e : ℕ, (e : ℝ) ≤ t.band.slope.lo * d ∧
        v.src = curtain p i d ∧ v.tgt = curtain p i e := by
  obtain ⟨e,h₁,h₂⟩ := ((S.moored_leg i (band s)).eventually.and
    (S.moored_leg i (band s')).eventually).exists
  obtain ⟨a,b,k,rfl,rfl⟩ := t.omatch_elim S h
  obtain ⟨d,le,ratio,c⟩ := t.exists_wcorner S i e k
  let v := t.scene S c
  refine ⟨v, ⟨fun z => v.liveSrc _, ?_⟩, ⟨fun z => v.liveTgt _, ?_⟩, d,e,ratio,rfl,rfl⟩
  · exact (S.restr_cons).mpr ⟨(h₁.mono le).net.mono (curtain_ge ..),S.restr_nil _⟩
  · exact (S.restr_cons).mpr ⟨h₂.net.mono (curtain_ge ..),S.restr_nil _⟩

variable (lit : Ready A S) [Subsingleton I] {L : Letter} {c d : ℝ}
  (m : t.WMatch (Wrd.ins L i c) (Wrd.ins L i d))
  (fits : Fits t.band.slope s s') (hs : After s c) (ht : After s' d)

local notation "src" => Wrd.ins L i c
local notation "tgt" => Wrd.ins L i d

section

variable (r : Obj (Probe.SliceR U) ⥤ AddCommGrpCat.{0})
  [PreservesFiniteLimits (Fr U S ⋙ r)]
  [PreservesFiniteColimits (Fr U S ⋙ r)] [(Fr U S ⋙ r).Additive]
  (j : Chart I) (v : View t S i x y)
  (P : Pane S i s v.src) (Q : Pane S i s' v.tgt)

local notation "filt" => Fr U S ⋙ r

abbrev ray := ((t.sun S lit).qslot _ _).peak r j v.sides
abbrev flicker := ((t.signal S lit m).qslot _ _).peak r j v.sides

include fits hs ht

/-- The top-window comparison on ringing target days. The pins can
be at any matched widths with these redundancy conditions; here
we read total-space actions with the peaks selecting components. -/
lemma window_day (key z) (D : Day p) (ok : Clear D s') (ok' : D.Clear d)
    (rr : D.Ringing s'.lo s'.hi) :
    gauge Q (filt) (D.light S.n) (ray lit r j v (listen P (filt) L c key z)) =
    gauge Q (filt) (D.light S.n) (listen Q (filt) L d key (flicker lit m r j v z)) := by
  have e : Function.Surjective (topπ S v.src (filt) src) := surjective_testNat _ _
  obtain ⟨z,rfl⟩ := e z
  have move : flicker lit m r j v (topπ S v.src (filt) src z) =
      topπ S v.tgt (filt) tgt ((t.signal S lit m).peak r j v.sides.top z) :=
    (t.signal S lit m).peak_testNat r j v.sides.top _ v.sides _ _
      ((t.signal S lit m).π_qslot _ _ _ _ _) z
  rw [move,listen_topπ,listen_topπ]
  have top w : ray lit r j v (out P (filt) 1 w) =
      out Q (filt) 1 ((t.sun S lit).summit r j v.sides.top ((t.sunrise S lit).tall i) w) :=
    ((t.sun S lit).summit_window ..).symm
  rw [top,gauge_out,gauge_out]
  exact congrArg _ (struck_peak lit m r j v.sides.top fits hs ht z key ok ok' rr)

omit fits hs ht
include P Q

omit [Subsingleton I] [PreservesFiniteLimits (Fr U S ⋙ r)]
  [PreservesFiniteColimits (Fr U S ⋙ r)] [(Fr U S ⋙ r).Additive] in
lemma through {w w'} {f : t.Signal S w w'} (pf : f.Passes (cuts p i s) (cuts p i s')) (z) :
    pf.slot.peak r j v.sides.top (down P (filt) w z) =
      down Q (filt) w' ((f.qslot _ _).peak r j v.sides z) :=
  (f.qslot ..).peak_testNat r j v.sides _ _ _ _
    (pf.window_res _ _ _ _ x y v.sides) z

include fits hs ht

/-- Window comparison gives the row square on legs. -/
lemma listen_square
    (pf : (t.sun S lit).Passes (cuts p i s) (cuts p i s'))
    (pg : (t.signal S lit m).Passes (cuts p i s) (cuts p i s'))
    {u u' : L.ι → Brume p} {key}
    (hu : Chimes s (L.rotation p S.n c) key (wisps S.n u))
    (hu' : Chimes s' (L.rotation p S.n d) key (wisps S.n u')) (z) :
    testNat (waft S i L d s' u') (filt) (pg.slot.peak r j v.sides.top z) =
      pf.slot.peak r j v.sides.top (testNat (waft S i L c s u) (filt) z) := by
  have e : Function.Surjective (down P (filt) src) := surjective_testNat _ _
  obtain ⟨z,rfl⟩ := e z
  rw [through r j v P Q, heard _ _ hu, heard _ _ hu', through r j v P Q]
  symm
  exact down_day Q (filt) (window_day lit m fits hs ht r j v P Q key z)

end

local instance lim (a : TestAb (Probe.SliceR U)) :
    PreservesFiniteLimits (Fr U S ⋙ Obj.eval a) := ⟨fun _ => inferInstance⟩
local instance colim (a : TestAb (Probe.SliceR U)) :
    PreservesFiniteColimits (Fr U S ⋙ Obj.eval a) := ⟨fun _ => inferInstance⟩

include fits hs ht

/-- The square on sections with the jet rows. -/
lemma row_signal
    (ms : t.WMatch (1 : Wrd I) 1)
    (pf : (t.signal S lit ms).Passes (cuts p i s) (cuts p i s'))
    (pg : (t.signal S lit m).Passes (cuts p i s) (cuts p i s'))
    {u u' : L.ι → Brume p} {key}
    (hu : Chimes s (L.rotation p S.n c) key (wisps S.n u))
    (hu' : Chimes s' (L.rotation p S.n d) key (wisps S.n u'))
    (h : t.OMatch S x y) :
    (Fr U S).map ((Γmap (waft S i L c s u)).app x) ≫ pf.slot.Γ.app x y h =
    pg.slot.Γ.app x y h ≫ (Fr U S).map ((Γmap (waft S i L d s' u')).app y) := by
  obtain ⟨v,P,Q,_⟩ := choose i s s' h
  revert pf
  rw [signal_one]
  intro pf
  refine onSections_square (Fr U S) (Fr U S) _ _ _ _ ?_
  exact peak_square (waft S i L c s u) (waft S i L d s' u') h
    (fun j a => listen_square lit m fits hs ht (Obj.eval a) j v P Q pf pg hu hu')

end Sight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
