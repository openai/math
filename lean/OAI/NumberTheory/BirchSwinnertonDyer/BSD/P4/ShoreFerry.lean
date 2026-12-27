module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame

/-! # Arbitrary change of rooted ribbon as meromorphic morphism -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open Wide P3.Stars Depth Shore

namespace Ribbon

variable {C : Context} {X Y Z : Ribbon} {A B : Primary} {q r : ℝ}


/-- Change of rooted ribbon. -/
structure Via (X Y : Ribbon) : Prop where
  star : X.star ≤ Y.star
  base : X.base ≤ Y.base

lemma Via.refl (X : Ribbon) : X.Via X := ⟨le_rfl,le_rfl⟩

lemma Via.trans (h : X.Via Y) (k : Y.Via Z) : X.Via Z :=
  ⟨h.star.trans k.star,h.base.trans k.base⟩

lemma Steer.via (h : X.Steer Y) : X.Via Y := ⟨h.star,h.base⟩

/-- Cutoff condition. -/
abbrev Sail (X Y : Ribbon) (A : Primary) (q r : ℝ) :=
  X.star.CanSwitch Y.star q r ∨ A.obj.KTrivial

namespace Valid

variable (hx : X.Valid C) (hy : Y.Valid C) (h : X.Via Y)

/-- Smooth representative -/
abbrev passage (A : Primary) (q r : ℝ) :
    (hx.shore A).X q ⟶ (hy.shore A).X r :=
  res C (X.prim A q) (Y.prim A r)

include h

lemma fits_passage (s : X.Sail Y A q r) :
    (hx.passage hy A q r).Fits (X.star.primaryFee Y.star A) :=
  s.elim (fun w => primary_fits hx hy h.star h.base w A)
         (fun w => ktrivial_switch_fits hx hy h.star h.base w q r)

include hx hy in
lemma link_passage (s : X.Sail Y A q r) :
    Link C (X.prim A q) (Y.prim A r) :=
  s.elim (fun w => primary_link hx hy h.star h.base w A)
         (fun w => ktrivial_switch hx hy h.star h.base w q r)

end Valid

lemma Ctrl.tame_passage {I : Type} {u : I → ℝ} {X Y : I → Ribbon}
    (hx : Ctrl C u X) (hy : Ctrl C u Y)
    (h : ∀ i, (X i).Via (Y i))
    {q r} (mq : Lin u q) (mr : Lin u r)
    (s : ∀ i, (X i).Sail (Y i) A (q i) (r i)) :
    MapTame C.tame Place.sizeR u
      (fun i => (hx.valid i).passage (hy.valid i) A (q i) (r i)) := by
  by_cases e : A.obj.KTrivial
  · exact hx.ktrivial_switch_tame hy (fun i => (h i).star) (fun i => (h i).base) e mq mr
  · exact hx.primary_tame hy (fun i => (h i).star) (fun i => (h i).base) mq mr
      (fun i => (s i).resolve_right e) A

end Ribbon

lemma Spoke.primaryFee_le (w : Spoke) (A : Primary) (v : Place ℚ) (x : ℝ) :
    w.primaryFee A v x ≤
      max (Real.exp w.lo * x) (Real.exp w.hi * x) + (w.overhead v + w.cost A v) := by
  rw [Spoke.primaryFee_apply,← add_assoc]
  exact add_le_add (Spoke.shiftFee_le ..) le_rfl

namespace Ribbon.Valid

variable {C : Context} {X Y Z : Ribbon} {A B : Primary} {q r t : ℝ}
variable (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C)
variable (h : X.Via Y)


include h in
lemma wet_passage (s : X.Sail Y A q r) :
    Wet (hx.passage hy A q r) := by
  change Atlantic.Lifts ((hx.shore A).sea q) ((hy.shore A).sea r) _
  refine .of_fee ((Ctrl.const _ hx).tame_passage (Ctrl.const _ hy) (fun _ => h)
    (.const ..) (.const ..) (fun _ => s)) (hx.fits_passage hy h s) (fun v =>
      ⟨_,_,_, (hy.arithmetic.connector h.star).lo_le_hi,
        Spoke.primaryFee_le _ A v⟩)

abbrev cross (h : X.Via Y) (s : X.Sail Y A q r) :
    (hx.shore A).sea q ⟶ (hy.shore A).sea r :=
  smooth _ (hx.wet_passage hy h s)

/-- The Betti space is the archimedean local space at a fixed
template ribbon. -/
abbrev glass (A : Primary) : Sea C.R :=
  (hx.shore (.template A.obj)).sea 0

abbrev glassMap (h : X.Via Y) (A : Primary) :
    hx.glass A ⟶ hy.glass A :=
  hx.cross hy h (.inr A.obj.kTrivial_template)

theorem glass_B (A : Primary) :
    (hx.shore A).B = (hx.glass A).LA Shore.arch := rfl

abbrev sight (h : X.Via Y) (A : Primary) :
    (hx.shore A).B ⟶ (hy.shore A).B :=
  (hx.glassMap hy h A).localMap Shore.arch

/-- Betti band reading of the transition. -/
abbrev spy (A : Primary) :
    (hx.shore A).port.B ⟶ (hy.shore A).port.B :=
  (res C (X.betti A.obj) (Y.betti A.obj)).localMap Shore.arch

abbrev spyLA (A : Primary) :
    (hx.shore A).port.B.LA ⟶ (hy.shore A).port.B.LA :=
  (hx.spy hy A).laurent (hx.shore A).basis.coords (hy.shore A).basis.coords

lemma sight_mat (A : Primary) :
    (hx.sight hy h A).mat = (hx.spyLA hy A).mat := rfl

lemma links (s : X.Sail Y A q r) :
    Links (hx.sight hy h A) (hx.cross hy h s) := by
  have e :
      (hx.shore A).betaLA q ≫ hx.spyLA hy A =
      wet (hx.passage hy A q r) Shore.arch ≫ (hy.shore A).betaLA r := by
    rw [XTide.betaLA,XTide.betaLA,spyLA,wet,Band.Hom.laurent_comp,
      Band.Hom.laurent_comp]
    exact congrArg (Band.Hom.laurent · _ _) (bettiOut_naturality
      (hx.link_passage hy h s) (betti_link hx hy h.star h.base A.obj)).symm
  exact byLiteral e

/-- Arbitrary change of ribbon, as meromorphic morphism. -/
def ferry (h : X.Via Y) (A : Primary) : hx.shore A ⟶ hy.shore A where
  betti := hx.sight hy h A
  lift q := by
    obtain ⟨_,s⟩ := (hy.arithmetic.switch_eventually h.star q).exists
    exact ⟨_,_,hx.links hy h (.inl s)⟩


lemma ferry_betti (A : Primary) :
    (hx.ferry hy h A).betti = hx.sight hy h A := rfl

lemma rep_ferry (s : X.Sail Y A q r) :
    (hx.ferry hy h A).Rep (hx.cross hy h s) :=
  hx.links hy h s

lemma reaches_ferry (s : X.Sail Y A q r) :
    (hx.ferry hy h A).Reaches q r :=
  (hx.rep_ferry hy h s).reaches

lemma ferry_steer (g : X.Steer Y) (A : Primary) :
    hx.ferry hy g.via A = (hx.steer hy g A).carry :=
  (hx.rep_ferry hy g.via (.inl (g.can 0))).ext ((hx.steer hy g A).rep 0)

@[simp] lemma ferry_refl (A : Primary) : hx.ferry hx (.refl X) A = 𝟙 _ := by
  simpa using hx.ferry_steer hx (.refl X) A

end Ribbon.Valid

namespace Shore

variable {R : P2.Realization} {X Y Z : Shore R} {q r t : ℝ}

namespace Hom

/-- Smooth representative at given cutoffs. -/
structure Dry (f : X ⟶ Y) (s : X.X q ⟶ Y.X r) : Prop where
  wet : Wet s
  rep : f.Rep (smooth s wet)

variable {f g : X ⟶ Y} {s s' : X.X q ⟶ Y.X r}

lemma Dry.ext (h : f.Dry s) (k : g.Dry s') (e : s = s') : f = g := by
  subst e
  exact h.rep.ext k.rep


lemma Dry.comp {g : Y ⟶ Z} {s' : Y.X r ⟶ Z.X t}
    (h : f.Dry s) (k : g.Dry s') :
    (f ≫ g).Dry (s ≫ s') where
  wet := h.wet.lifts.comp k.wet.lifts
  rep := by
    have e := h.rep.comp k.rep
    rwa [smooth,smooth,Atlantic.ofSmooth_comp] at e

lemma Dry.allows (h : f.Dry s) {p : Nat.Primes} {i j : ℝ} :
    f.Allows p i j ↔ (s.localMap (.finite p)).Allows i j :=
  h.rep.allows

end Hom
end Shore

lemma Calm.Hom.dry {R : P2.Realization} {X Y : Calm R} (f : X ⟶ Y) (q) :
    f.carry.Dry (f.app q) :=
  ⟨f.wet q, f.rep q⟩

namespace Ribbon.Valid

variable {C : Context} {X Y Z : Ribbon} {A B : Primary} {q r : ℝ}
variable (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C)
variable (h : X.Via Y)

lemma dry_ferry (s : X.Sail Y A q r) :
    (hx.ferry hy h A).Dry (hx.passage hy A q r) :=
  ⟨hx.wet_passage hy h s, hx.rep_ferry hy h s⟩


@[reassoc]
lemma ferry_ferry (k : Y.Via Z) (A : Primary) :
    hx.ferry hy h A ≫ hy.ferry hz k A = hx.ferry hz (h.trans k) A := by
  obtain ⟨r,a⟩ := (hy.arithmetic.switch_eventually h.star 0).exists
  obtain ⟨t,b,c⟩ := ((hz.arithmetic.switch_eventually k.star r).and
    (hz.arithmetic.switch_eventually (h.trans k).star 0)).exists
  exact ((hx.dry_ferry hy h (.inl a)).comp (hy.dry_ferry hz k (.inl b))).ext
    (hx.dry_ferry hz (h.trans k) (.inl c))
    ((hx.link_passage hy h (.inl a)).comp (hy.link_passage hz k (.inl b)))

@[reassoc]
lemma ferry_coeff (f : A ⟶ B) :
    hx.ferry hy h A ≫ (hy.coeff f).carry =
      (hx.coeff f).carry ≫ hx.ferry hy h B := by
  obtain ⟨r,a⟩ := (hy.arithmetic.switch_eventually h.star 0).exists
  exact ((hx.dry_ferry hy h (.inl a)).comp ((hy.coeff f).dry r)).ext
    (((hx.coeff f).dry 0).comp (hx.dry_ferry hy h (.inl a)))
    ((hx.link_passage hy h (.inl a)).naturality (hx.link_passage hy h (.inl a))
      (primary_has hx f.hom _) (primary_has hy f.hom _) .rfl)


lemma allows_ferry (A : Primary) (p : Nat.Primes) (i : ℝ) :
    (hx.ferry hy h A).Allows p i
      ((X.star.primaryFee Y.star A (.finite p)).edge i) := by
  obtain ⟨_,a⟩ := (hy.arithmetic.switch_eventually h.star 0).exists
  exact (hx.dry_ferry hy h (.inl a)).allows.mpr (hx.fits_passage hy h (.inl a) _ i)

lemma spends_ferry (A : Primary) (a : Caps) :
    (hx.ferry hy h A).Spends a ((X.star.primaryFee Y.star A).pay a) := by
  intro p
  simpa [Toll.edge] using hx.allows_ferry hy h A p (-a (.finite p))

lemma in_ferry (A : Primary) {S : Set Nat.Primes}
    (e : ∀ p ∉ S, (X.star.connector Y.star).cost A (.finite p) = 0) :
    (hx.ferry hy h A).In S := by
  intro p hp
  simpa [Toll.edge,Aster.primaryFee,e p hp] using hx.allows_ferry hy h A p 0

end Ribbon.Valid


/-- Primary arrow on templates. -/
abbrev glassCoeff {A B : Primary} (f : A ⟶ B) :
    Primary.template A.obj ⟶ Primary.template B.obj :=
  ⟨f.hom.template⟩

lemma Ribbon.Valid.carry_coeff_betti {C : Context} {X : Ribbon} (hx : X.Valid C)
    {A B : Primary} (f : A ⟶ B) :
    (hx.coeff f).carry.betti =
      ((hx.coeff (glassCoeff f)).sea 0).localMap Shore.arch :=
  byLiteral (congrArg (Band.Hom.laurent · ((hx.shore A).basis.coords)
    ((hx.shore B).basis.coords)) (hx.coeff_betti f))

namespace Branch
variable {C : Context} {X Y Z W : Ribbon} {b : Branch}

lemma Run.carry_prune_betti (h : b.Run C X Y) (A : Primary) :
    (h.prune A).carry.betti =
      ((h.prune (.template A.obj)).sea 0).localMap Shore.arch :=
  byLiteral (congrArg (Band.Hom.laurent · ((h.src.shore A).basis.coords)
    ((h.tgt.shore A).basis.coords)) (h.prune_betti A))


@[reassoc]
lemma Ride.prune_ferry (h : b.Ride C X Y Z W)
    (xz : X.Via Z) (yw : Y.Via W) (A : Primary) :
    (h.first.prune A).carry ≫ h.first.tgt.ferry h.last.tgt yw A =
      h.first.src.ferry h.last.src xz A ≫ (h.last.prune A).carry := by
  obtain ⟨r,a⟩ := (h.last.tgt.arithmetic.switch_eventually yw.star 0).exists
  have s := (h.canSwitch yw.star ..).mpr a
  exact (((h.first.prune A).dry 0).comp
    (h.first.tgt.dry_ferry h.last.tgt yw (.inl a))).ext
    ((h.first.src.dry_ferry h.last.src xz (.inl s)).comp ((h.last.prune A).dry r))
    (h.primary xz.star yw.star yw.base a A)

end Branch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
