import OAI.Geometry.Skein.SignedDisk.MovieMap.DiagramComparison

/-!
Transport along paths of tangles with moving ends respects the unit and gluing comparisons.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable (τ : WebSector.Base)
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

structure Juxtaposed (u : Tangle A B) (p : Tangle C D) (z : Tangle L R) : Prop where
  gap : u.lower p
  conormalField : z.field = u.field + p.field

variable {p q : Tangle C D} {z₁ z₂ : Tangle L R}

lemma Tangle.docks (u : Tangle A B) (p : Tangle C D) (e : u.field = p.field) :
    A = C ∧ B = D :=
  ⟨u.west.unique (by rw [e]; exact p.west), u.east.unique (by rw [e]; exact p.east)⟩

namespace Juxtaposed

lemma pair (d : u.lower p) : Juxtaposed u p (u.pair p d) := ⟨d, rfl⟩

lemma docks (h : Juxtaposed u p z₁) : L = both A C ∧ R = both B D :=
  z₁.docks (u.pair p h.gap) h.conormalField

lemma left (h : Juxtaposed u p z₁) : boundaryDegree L = boundaryDegree A + boundaryDegree C := by
  rw [h.docks.1]; exact gd

lemma right (h : Juxtaposed u p z₁) : boundaryDegree R = boundaryDegree B + boundaryDegree D := by
  rw [h.docks.2]; exact gd

lemma unique (h : Juxtaposed u p z₁) (k : Juxtaposed u p z₂) : z₁ = z₂ :=
  Tangle.ext (h.conormalField.trans k.conormalField.symm)

lemma west (h : Juxtaposed u p z₁) : z₁.leftEnd = u.leftEnd + p.leftEnd :=
  congrArg (fun s => restrict s (-1)) h.conormalField

lemma east (h : Juxtaposed u p z₁) : z₁.rightEnd = u.rightEnd + p.rightEnd :=
  congrArg (fun s => restrict s 1) h.conormalField

universe w
def reduce
    (motive : ∀ {L R} {z : Tangle L R}, Juxtaposed u p z → Sort w)
    (step : ∀ d, motive (pair d)) (h : Juxtaposed u p z₁) :
    motive h := by
  clear z₂
  have a := h.docks.1
  have b := h.docks.2
  subst L R
  have d := h.gap
  have e := h.unique (.pair d)
  subst z₁
  exact step _

def baseChange (h : Juxtaposed u p z₁) :
    HomologyIso (juxtapose h.left h.right (u.value τ) (p.value τ)) (z₁.value τ) :=
  Juxtaposed.reduce (fun {_ _ z} s =>
    HomologyIso (juxtapose s.left s.right (u.value τ) (p.value τ)) (z.value τ))
    (BaseChange.pair τ u p) h

def sharpening (h : Juxtaposed u p z₁) {i : Sharpening u} {j : Sharpening p}
    (d : Sharpening.Gap i j) : Sharpening z₁ :=
  Juxtaposed.reduce (fun {_ _ z} _ => Sharpening z) (fun _ => i.pair j d) h

section
variable (h : Juxtaposed u p z₁) {i : Sharpening u} {j : Sharpening p}

lemma step (d : Sharpening.Gap i j) (t) :
    Juxtaposed (i.step t) (j.step t) ((h.sharpening d).step t) := by
  induction h using Juxtaposed.reduce
  change Juxtaposed _ _ ((i.pair j d).step t)
  rw [Sharpening.step_pair]
  exact .pair _

lemma cert (d : Sharpening.Gap i j) (f) :
    LiftsToMarkedLayout ((i.label τ f).side h.left h.right (j.label τ f))
      ((h.sharpening d).label τ f) (h.baseChange τ) := by
  induction h using Juxtaposed.reduce
  exact i.baseChange_pair τ j d f

end

lemma mapAtBase (h : Juxtaposed u p z₁) (k : Juxtaposed v q z₂)
    (m : Movie u v) (n : Movie p q) (r : Movie z₁ z₂)
    (d : SeparatedAtEachTime m n) (e : r.field = m.field + n.field) :
    Square (h.baseChange τ) (k.baseChange τ)
      (sideMaps h.left h.right (m.mapAtBase τ) (n.mapAtBase τ)) (r.mapAtBase τ) := by
  have a := h.docks.1; have b := h.docks.2
  subst L R
  have a := h.unique (.pair d.bot); have b := k.unique (.pair d.top)
  subst z₁ z₂
  have e : r = m.with n d := Movie.ext e
  subst r
  exact m.mapAtBase_with τ n d

lemma familyTransport {u : J → Tangle A B} {p : J → Tangle C D} {z : J → Tangle L R}
    (i : Tangle.IsFamily u) (j : Tangle.IsFamily p) (k : Tangle.IsFamily z)
    (h : ∀ t, Juxtaposed (u t) (p t) (z t)) (r s : J) :
    Commutes ((h r).baseChange τ) ((h s).baseChange τ)
      (sideIsos (h r).left (h r).right (i.familyTransport τ r s) (j.familyTransport τ r s))
        (k.familyTransport τ r s) := by
  have a := (h r).docks.1; have b := (h r).docks.2
  subst L R
  have d := fun t => (h t).gap
  have e : z = fun t => (u t).pair (p t) (d t) :=
    funext fun t => (h t).unique (.pair _)
  subst z
  exact i.familyTransport_pair τ j d r s

end Juxtaposed

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! Fit/place coherences, including compatibilities with x stack. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable (τ : WebSector.Base)
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

lemma Subinterval.at_comp (a b : Subinterval) (x) :
    (a.comp b).atX x = a.atX (b.atX x) :=
  a.comp_at _ _

def AdjacentIntervals.outer (a : AdjacentIntervals) (b : Subinterval) : AdjacentIntervals where
  left := b.comp a.left
  right := b.comp a.right
  gap := by
    unfold Scale.hi Scale.lo
    rw [Subinterval.at_comp, Subinterval.at_comp]
    exact b.mono.monotone a.gap

namespace Tangle

lemma fit_place (u : Tangle A B) (a b) :
    (u.fit a).place b = (u.place b).fit a := rfl

variable (u : Tangle A B) (p : Tangle B C) (e : u.rightEnd = p.leftEnd)

lemma match_place (e : u.rightEnd = p.leftEnd) (a) :
    (u.place a).rightEnd = (p.place a).leftEnd :=
  congrArg a.dot e

lemma stack_place (a b) :
    (u.stack p e a).place b =
      (u.place b).stack (p.place b) (u.match_place p e b) a := rfl

end Tangle

namespace BaseChange

variable (u : Tangle A B)

lemma fit_one :
    (BaseChange.fit τ u .one).trans (align τ (u.fit_one)) = identityIso _ := by
  obtain ⟨i⟩ := Sharpening.some u
  have h := i.baseChange_fit τ .one i.eventLabels
  rw [Subinterval.pull_one] at h
  exact Sharpening.compare _ i _ (by intro; rw [Sharpening.step_fit, Tangle.fit_one]) h (.identityIso _)

lemma place_one :
    (place τ u .one).trans (align τ (u.place_one)) = identityIso _ := by
  obtain ⟨i⟩ := Sharpening.some u
  exact Sharpening.compare (i.place .one) i _ (by intro; rw [Sharpening.step_place, Tangle.place_one])
    (i.baseChange_place τ ..) (.identityIso _)

lemma place_place (a b) :
    ((place τ u b).trans (place τ (u.place b) a)).trans
      (align τ (u.place_place a b)) = place τ u (a.comp b) := by
  obtain ⟨i⟩ := Sharpening.some u
  exact Sharpening.compare ((i.place b).place a) (i.place (a.comp b)) _
    (by intro; simp only [Sharpening.step_place, Tangle.place_place])
    ((i.baseChange_place τ _ _).trans ((i.place b).baseChange_place τ _ _)) (i.baseChange_place τ _ _)

variable (p : Tangle B C) (e : u.rightEnd = p.leftEnd)

lemma stack_place (a b) :
    ((BaseChange.stack τ u p e a).trans (place τ _ b)).trans
      (align τ (u.stack_place p e a b)) =
    (stackIsos (place τ u b) (place τ p b)).trans (BaseChange.stack τ _ _
        (u.match_place p e b) a) := by
  obtain ⟨i⟩ := Sharpening.some u
  obtain ⟨j⟩ := Sharpening.some p
  exact Sharpening.compare ((i.stack j e a).place b)
    ((i.place b).stack (j.place b) (u.match_place p e b) a) _
    (by intro; simp only [Sharpening.step_stack, Sharpening.step_place]; exact Tangle.stack_place ..)
    ((i.baseChange_stack τ j _ _ _).trans ((i.stack j e a).baseChange_place τ _ _))
    (((i.baseChange_place τ _ _).stack (j.baseChange_place τ _ _)).trans
      ((i.place b).baseChange_stack τ _ _ _ _))

end BaseChange

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! Associativity, unitors, wires. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable (τ : WebSector.Base)
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

section
variable (u : Tangle A B) (p : Tangle B C) (r : Tangle C D)
    (e : u.rightEnd = p.leftEnd) (d : p.rightEnd = r.leftEnd)

lemma Tangle.match_stack_l (e : u.rightEnd = p.leftEnd) (d : p.rightEnd = r.leftEnd)
    (a : AdjacentIntervals) :
    (u.stack p e a).rightEnd = r.leftEnd :=
  (Tangle.stack_e ..).trans d

lemma Tangle.match_stack_r (e : u.rightEnd = p.leftEnd) (d : p.rightEnd = r.leftEnd)
    (a : AdjacentIntervals) :
    u.rightEnd = (p.stack r d a).leftEnd :=
  e.trans (Tangle.stack_w ..).symm

lemma Tangle.stack_assoc (e : u.rightEnd = p.leftEnd) (d : p.rightEnd = r.leftEnd)
    {a b c g} (h : AdjacentIntervals.Aligned a b c g) :
    (u.stack p e a).stack r (u.match_stack_l p r e d a) b =
    u.stack (p.stack r d g) (u.match_stack_r p r e d g) c :=
  Tangle.ext (h.eq (tangle_mate _ _ e) _)

namespace BaseChange

lemma stack_assoc {a b c g} (h : AdjacentIntervals.Aligned a b c g) :
    ((stackIsos (BaseChange.stack τ u p e a) (identityIso _)).trans
      (BaseChange.stack τ _ r (u.match_stack_l p r e d a) b)).trans
      (align τ (u.stack_assoc p r e d h)) =
    (stackAssocIso _ _ _).trans
      ((stackIsos (identityIso _) (BaseChange.stack τ p r d g)).trans
        (BaseChange.stack τ u _ (u.match_stack_r p r e d g) c)) := by
  obtain ⟨i⟩ := Sharpening.some u
  obtain ⟨j⟩ := Sharpening.some p
  obtain ⟨k⟩ := Sharpening.some r

  let f := (i.stack (j.stack k d g) (u.match_stack_r p r e d g) c).eventLabels
  have lhs := ((i.baseChange_stack τ j e a (b.left.pull f)).stack
    (.identityIso (k.label τ (b.right.pull f)))).trans
      ((i.stack j e a).baseChange_stack τ k (u.match_stack_l p r e d a) b f)
  have rhs := (LiftsToMarkedLayout.identityIso (i.label τ (c.left.pull f)) |>.stack
    (j.baseChange_stack τ k d g (c.right.pull f))).trans
      (i.baseChange_stack τ _ (u.match_stack_r p r e d g) c f)
  rw [← Subinterval.pull_comp,h.first,← Subinterval.pull_comp,h.middle,h.last,
    Subinterval.pull_comp, Subinterval.pull_comp] at lhs
  exact Sharpening.compare _ _ _
    (by
      intro
      simp only [Sharpening.step_stack]
      exact Tangle.stack_assoc _ _ _ (i.meets j _ e) (j.meets k _ d) h)
    lhs ((LiftsToMarkedLayout.xAssoc _ _ _).trans rhs)

end BaseChange
end

section

lemma Tangle.strand_stack (u : Tangle A B) (p : Ends A) (e : p.field = u.leftEnd)
    (a : AdjacentIntervals) :
    p.strand.stack u e a = u.fit a.right :=
  Tangle.ext (a.join_productRegion_l _ _)

lemma Tangle.stack_strand (u : Tangle A B) (q : Ends B) (e : u.rightEnd = q.field)
    (a : AdjacentIntervals) :
    u.stack q.strand e a = u.fit a.left := by
  apply Tangle.ext
  change a.join _ (productRegion q.field) = _
  rw [←e]
  exact a.join_productRegion_r _

namespace BaseChange

set_option backward.isDefEq.respectTransparency false in
lemma strand_stack (u : Tangle A B) (p : Ends A) (e : p.field = u.leftEnd) (a : AdjacentIntervals) :
    ((stackIsos (strand τ p) (identityIso _)).trans (BaseChange.stack τ p.strand u e a)).trans
      (align τ (u.strand_stack p e a)) =
    (stackLeftUnitIso _).trans (BaseChange.fit τ u a.right) := by
  obtain ⟨i⟩ := Sharpening.some u
  exact Sharpening.compare ((Sharpening.wire p.strand p.edge.via).stack i e a) (i.fit a.right) _
    (by intro; simp only [Sharpening.step_stack,Sharpening.step_wire,Sharpening.step_fit]
        exact Tangle.strand_stack ..)
    (((Sharpening.baseChange_wire τ p.strand p.edge.via _).stack (.identityIso _)).trans
      (Sharpening.baseChange_stack τ _ _ _ _ _))
    ((LiftsToMarkedLayout.xLeft _).trans (i.baseChange_fit τ _ _))

set_option backward.isDefEq.respectTransparency false in
lemma stack_strand (u : Tangle A B) (q : Ends B) (e : u.rightEnd = q.field)
    (a : AdjacentIntervals) :
    ((stackIsos (identityIso _) (strand τ q)).trans (BaseChange.stack τ u q.strand e a)).trans
      (align τ (u.stack_strand q e a)) =
    (stackRightUnitIso _).trans (BaseChange.fit τ u a.left) := by
  obtain ⟨i⟩ := Sharpening.some u
  exact Sharpening.compare (i.stack (Sharpening.wire q.strand q.edge.via) e a) (i.fit a.left) _
    (by intro; simp only [Sharpening.step_stack,Sharpening.step_wire,Sharpening.step_fit]
        exact Tangle.stack_strand ..)
    (((LiftsToMarkedLayout.identityIso _).stack (Sharpening.baseChange_wire τ q.strand q.edge.via _)).trans
      (Sharpening.baseChange_stack τ _ _ _ _ _))
    ((LiftsToMarkedLayout.xRight _).trans (i.baseChange_fit τ _ _))

end BaseChange

end

lemma Sharpening.compare_end {τ : WebSector.Base} {p : WebComplexes τ (boundaryDegree A)
      (boundaryDegree B)} {top : MarkedComplex p}
    {x y : HomologyIso p (u.value τ)} (i j : Sharpening u)
    (d : ∀ t, i.step t = j.step t)
    (h : LiftsToMarkedLayout top (i.label τ j.eventLabels) x)
    (k : LiftsToMarkedLayout top (j.label τ j.eventLabels) y) :
    x = y := by
  cases i.unique j d
  exact h.unique k (i.label_distinctLabels τ)

namespace BaseChange

lemma wire_align {u v : Tangle A A} (e : u = v) (h k) :
    (wire τ u h).trans (align τ e) = wire τ v k := by
  subst e; exact trans_refl _

lemma wire_place (u : Tangle A A) (h a) :
    (wire τ u h).trans (place τ u a) = wire τ (u.place a) (a.via_strand h) :=
  Sharpening.compare_end ((Sharpening.wire u h).place a) (Sharpening.wire _ (a.via_strand h))
    (by intro; set_option backward.isDefEq.respectTransparency false in rw [Sharpening.step_place, Sharpening.step_wire, Sharpening.step_wire])
    ((Sharpening.baseChange_wire τ u h _).trans ((Sharpening.wire u h).baseChange_place τ a _))
    (Sharpening.baseChange_wire ..)

lemma wire_stack (u p : Tangle A A) (h k e a) :
    (stackIsos (wire τ u h) (wire τ p k)).trans (BaseChange.stack τ u p e a) =
    (stackLeftUnitIso _).trans (wire τ (u.stack p e a) (h.join k (tangle_mate _ _ e) a)) :=
  Sharpening.compare_end ((Sharpening.wire u h).stack (Sharpening.wire p k) e a)
    (Sharpening.wire _ (h.join k (tangle_mate _ _ e) a))
    (by intro; set_option backward.isDefEq.respectTransparency false in simp only [Sharpening.step_stack, Sharpening.step_wire])
    (((Sharpening.baseChange_wire τ u h _).stack (Sharpening.baseChange_wire τ p k _)).trans
      (Sharpening.baseChange_stack τ _ _ _ _ _))
    ((LiftsToMarkedLayout.xLeft _).trans (Sharpening.baseChange_wire ..))

end BaseChange

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Lee.Diagram (OrientedBoundary)

open ResolutionCube MovieMap OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D L R : OrientedBoundary} {τ : WebSector.Base}

abbrev TransportIso (τ : WebSector.Base) (x y : Tangle A B) := HomologyIso (x.value τ) (y.value τ)

inductive RealizesTransport (x : ℝ → Tangle A B) : {a b : Tangle A B} → TransportIso τ a b → Prop
  | familyTransport (h : Tangle.IsFamily x) : RealizesTransport x (h.familyTransport τ (-1) 1)

namespace RealizesTransport

variable {x : ℝ → Tangle A B} {a b : Tangle A B} {f : TransportIso τ a b}

lemma rate (h : Tangle.IsFamily x) {f : TransportIso τ (x (-1)) (x 1)} (t : RealizesTransport x f) :
    f = h.familyTransport τ (-1) 1 := by
  cases t; rfl

lemma unique {g : TransportIso τ a b} (t : RealizesTransport x f) (u : RealizesTransport x g) :
    f = g := by
  cases t with
  | familyTransport h => exact (rate h u).symm

lemma const (τ : WebSector.Base) (a : Tangle A B) :
    RealizesTransport (fun _ => a) (identityIso (a.value τ)) := by
  rw [← Tangle.IsFamily.familyTransport_const τ a (-1 : ℝ) 1]
  exact .familyTransport _

lemma shift {a' b' : Tangle A B} {f' : TransportIso τ a' b'}
    {l : a = a'} {r : b = b'}
    (t : RealizesTransport x f)
    (h : Commutes (align τ l) (align τ r) f f') : RealizesTransport x f' := by
  subst a' b'
  exact h.unique (.refl f') ▸ t

lemma of_transportAtBase (τ : WebSector.Base) (m : MovieMap.Isotopy a b) :
    RealizesTransport m.step (m.transportAtBase τ) :=
  RealizesTransport.shift (.familyTransport m.steps) (m.transportAtBase_steps τ)

lemma exists_transportIso (τ : WebSector.Base) (h : Tangle.IsFamily x) (l : x (-1) = a)
    (r : x 1 = b) :
    ∃ f : TransportIso τ a b, RealizesTransport x f := by
  subst a b
  exact ⟨_, .familyTransport h⟩

lemma fit (t : RealizesTransport x f)
    {q : ℝ → Subinterval} (d : Subinterval.plot q)
    {l r : Subinterval} (e : q (-1) = l) (h : q 1 = r)
    {g : TransportIso τ (a.fit l) (b.fit r)}
    (u : RealizesTransport (fun s => (x s).fit (q s)) g) :
    Commutes (BaseChange.fit τ a l) (BaseChange.fit τ b r) f g := by
  subst l r
  cases t with
  | familyTransport h =>
    rw [rate (h.fit d) u]
    exact h.familyTransport_fit τ d _ _

lemma place (t : RealizesTransport x f)
    {q : ℝ → PlanarRescaling} (d : PlanarRescaling.plot q)
    {l r : PlanarRescaling} (e : q (-1) = l) (h : q 1 = r)
    {g : TransportIso τ (a.place l) (b.place r)}
    (u : RealizesTransport (fun s => (x s).place (q s)) g) :
    Commutes (BaseChange.place τ a l) (BaseChange.place τ b r) f g := by
  subst l r
  cases t with
  | familyTransport h =>
    rw [rate (h.place d) u]
    exact h.familyTransport_place τ d _ _

lemma stack {y : ℝ → Tangle B C} {a' b' : Tangle B C} {f' : TransportIso τ a' b'}
    (t : RealizesTransport x f) (u : RealizesTransport y f')
    {q : ℝ → AdjacentIntervals} (d : AdjacentIntervals.plot q)
    {l r : AdjacentIntervals} (e : q (-1) = l) (h : q 1 = r)
    (m : ∀ s, (x s).rightEnd = (y s).leftEnd)
    {ma : a.rightEnd = a'.leftEnd} {mb : b.rightEnd = b'.leftEnd}
    {g : TransportIso τ (a.stack a' ma l) (b.stack b' mb r)}
    (v : RealizesTransport (fun s => (x s).stack (y s) (m s) (q s)) g) :
    Commutes (BaseChange.stack τ a a' ma l) (BaseChange.stack τ b b' mb r)
      (stackIsos f f') g := by
  subst l r
  cases t with | familyTransport h =>
  cases u with | familyTransport k =>
  rw [rate (h.stack k m d) v]
  exact h.familyTransport_stack τ k m d _ _

lemma split {y : ℝ → Tangle C D} {a' b' : Tangle C D} {f' : TransportIso τ a' b'}
    {z : ℝ → Tangle L R} {c d : Tangle L R} {g : TransportIso τ c d}
    (t : RealizesTransport x f) (u : RealizesTransport y f') (v : RealizesTransport z g)
    (h : ∀ s, Juxtaposed (x s) (y s) (z s))
    {l : Juxtaposed a a' c} {r : Juxtaposed b b' d} :
    Commutes (l.baseChange τ) (r.baseChange τ) (sideIsos l.left l.right f f') g := by
  cases t with | familyTransport i =>
  cases u with | familyTransport j =>
  cases v with | familyTransport k =>
  exact Juxtaposed.familyTransport τ i j k h (-1) 1

end RealizesTransport

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
