module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Chord.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zest.Atrium.Atrium
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
open _root_.CategoryTheory CategoryTheory Limits P2 P3 Probe SharedCat Log
open SliceR Mask.Test Bead Active
open scoped SharedCat.Cut

namespace Chord
open Zest.Atrium _root_.Filter Across
open scoped NNReal

variable {C : Context} {i : C.model.axes}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  {s s' : Spec} {x y : Wrd Unit} {d : (hub C).T}

section

variable (i U s x)

abbrev domain (d : (hub C).T) := panel (hub C) i U (word C x) d

/-- Leg multiplication. -/
abbrev μ (d) : domain i U (ante s x) d ⟶ domain i U x d :=
  (Active.Filter (hub C) U i).map ((rel C s x).Γ.app d d
    (le_of_eq_of_le (sub_eq_add_neg ..).symm (sub_le_self _ (hubCut C s).property)))

abbrev project (d) : domain i U x d ⟶ deck i U (word C x) (list C s) d :=
  (Active.Filter (hub C) U i).map
    ((Γmap (QSlot.π ((hub C).station.X (word C x)) (list C s))).app d)

end

abbrev High (x : Wrd Unit) (d : (hub C).T) :=
  Concentrated ((hub C).station.X (word C x)) d

/-- Wide presentation at the given twist. -/
structure Loud (s : Spec) (x : Wrd Unit) (d : (hub C).T) : Prop where
  ante : High (Chord.ante s x) d
  top : High x d

abbrev amp (C : Context) (w : ℝ≥0) := expand C w (root C)

lemma loud (C : Context) (s : Spec) (x : Wrd Unit) :
    ∀ᶠ w in atTop, Loud s x (amp C w) :=
  ((wide C (ante s x) _).and (wide C x _)).mono fun _ k => ⟨k.1,k.2⟩

lemma full (h : High x d) : Full (word C x) d :=
  (pm (hub_valid C x)).repr h

section
variable (i U)

lemma ses (h : Loud s x d) : IsSES (μ i U s x d) (project i U s x d) :=
  ((wraps C s x).sesΓ (slot C x s).reg.head d h.ante).map (Active.Filter (hub C) U i)

variable (s x) (b : Power)

abbrev listens (d : (hub C).T) := aerial i U b (hub_valid C x) d

private lemma reads_μ (d) :
    (listens i U (ante s x) b d).Reads (listens i U x b d) (μ i U s x d)
      ((Fr U (watch i b)).map (((flash i s x b).relax (free ..)).Γ.now _)) :=
  (exchange C s x).works.horizontal b.p |>.reads U b _

end

variable (a : Beam t (hub C) i)
  (h : Fits t.band.slope s s') (m : t.WMatch x y)

abbrev Term (t : Mask.Test C.R A U) (i : C.model.axes) (x y : Wrd Unit) :=
  Operation t (hub C) i (word C x) (word C y)

abbrev Carries (f : Term t i x y) :=
  a.Tuned (hub_valid C x) (hub_valid C y) m f

lemma heard : ∃ f, Carries a m f :=
  a.heard_of_spot _ _ _ (a.active.pulse.heard _)

variable {a h m} {f : Term t i x y} {g : Term t i (ante s x) (ante s' y)}

/-- The two vertical arrows intertwine leg multiplication. -/
lemma square_high (hf : Carries a m f) (hg : Carries a (mate h m) g)
    (hx : Loud s x d) (hy : Loud s' y d)
    (l : Match t (hub C) i d d) :
    μ i U s x d ≫ f.Γ.app d d l = g.Γ.app d d l ≫ μ i U s' y d := by
  apply drop_ext default (full hx.ante) (full hy.top)
  intro n
  let b : Power := ⟨default,n⟩
  refine ((reads_μ i U s x b d).comp (hf _ _ l b)).detects ?_
  erw [onSections_square _ _ _ _ _ _ (square a h m b (l.small b))]
  exact (hg _ _ l b).comp (reads_μ i U s' y b d)

variable (i U s x) in
abbrev pinlink (b : Power) := antenna i U b (slot C x s)

variable (a h m) in
abbrev Reads (l : Match t (hub C) i d d)
    (r : deck i U (word C x) (list C s) d ⟶ deck i U (word C y) (list C s') d) :=
  ∀ b : Power, (pinlink i U s x b d).Reads
    (pinlink i U s' y b d) r
    ((passes a h m b).slot.Γ.app _ _ (l.small b))

variable (h)

variable (i U s x) in
private lemma reads_project (b : Power) (d) :
    (listens i U x b d).Reads (pinlink i U s x b d) (project i U s x d)
      ((Fr U (watch i b)).map ((Γmap (QSlot.π _ (keys i b s))).app _)) :=
  (radio (hub C) i U b).atSec_nat _ _ (((hub C).station.scan (hub_valid C x)).natRel_π
    (slot C x s).reg (slot C x s).regSense _) d

/-- Take wide cokernels and track reduction. -/
lemma descend (hf : Carries a m f)
    (hx : Loud s x d) (hy : Loud s' y d)
    (l : Match t (hub C) i d d) :
    ∃ r, project i U s x d ≫ r = f.Γ.app d d l ≫ project i U s' y d ∧ Reads a h m l r := by
  obtain ⟨g,hg⟩ := heard a (mate h m)
  have z : μ i U s x d ≫ f.Γ.app d d l ≫ project i U s' y d = 0 := by
    rw [← Category.assoc,square_high (h := h) hf hg hx hy,Category.assoc,(ses i U hy).zero,comp_zero]
  have r := (ses i U hx).g_desc _ z
  refine ⟨_,r,fun b => (reads_project i U s x b d).of_epi ?_ ?_⟩
  · erw [r,Passes.π_slot_Γ]
    exact (hf _ _ l b).comp (reads_project i U s' y b d)
  · have := (ses i U hx).epi
    exact Functor.map_epi (drop U b) (project i U s x d)

section

variable (i t) in
lemma level (w : ℝ≥0) : Match t (hub C) i (amp C w) (amp C w) :=
  (match_base ..).plus (Zest.Atrium.fee C w).property rfl

variable (i U s x) (w : ℝ≥0)

abbrev raise : domain i U x (root C) ⟶ domain i U x (amp C w) :=
  (Active.Filter (hub C) U i).map
    ((Γ ((hub C).station.X (word C x))).map (go C w (root C)))

abbrev ring : deck i U (word C x) (list C s) (root C) ⟶ deck i U (word C x) (list C s) (amp C w) :=
  (Active.Filter (hub C) U i).map
    ((Γ ((hub C).station.slot (word C x) (list C s))).map (go C w (root C)))

local instance ringing : IsIso (ring i U s x w) := by
  have := pin C s w x (root C)
  exact (Active.Filter (hub C) U i).map_isIso ((Γ (bead C s x)).map (go C w (root C)))

@[reassoc]
lemma raise_project :
    raise i U x w ≫ project i U s x (amp C w) =
    project i U s x (root C) ≫ ring i U s x w := by
  unfold raise ring project
  rw [← Functor.map_comp, ← Functor.map_comp,NatTrans.naturality]

variable (b : Power)

abbrev wave := (Fr U (watch i b)).map
  ((Γ ((watch i b).slot x (keys i b s))).map ((tw (hub C) i b).functor.map (go C w (root C))))

lemma reads_ring :
    (pinlink i U s x b (root C)).Reads
      (pinlink i U s x b (amp C w))
      (ring i U s x w) (wave i U s x w b) :=
  (radio (hub C) i U b).atSec_inc _ _

end

attribute [local instance] ringing

private lemma cancel_iso {E : Type*} [Category* E] {X Y Z : E} (g : Y ⟶ Z) [IsIso g]
    {a b : X ⟶ Y} (e : a ≫ g = b ≫ g) : a = b := (cancel_mono _).mp e

private lemma of_iso {E H : Type*} [Category* E] [Category* H] {L : E ⥤ H}
    {X Y Z : E} {A B D : H} {x : Link L X A} {y : Link L Y B} {z : Link L Z D}
    {f : X ⟶ Y} {g : A ⟶ B} {f' : Y ⟶ Z} {g' : B ⟶ D}
    (h : y.Reads z f' g') (h' : x.Reads z (f ≫ f') (g ≫ g')) (e : IsIso f') :
    x.Reads y f g := h.of_mono h' (by rw [← Iso.inv_hom_id_assoc y.iso g', ← h.comm]; infer_instance)

/-- Vertical arrow on legs. -/
theorem sing (hf : Carries a m f)
    {w : ℝ≥0} (hx : Loud s x (amp C w)) (hy : Loud s' y (amp C w)) :
    ∃ r, project i U s x (root C) ≫ r = f.Γ.app _ _ (match_base ..) ≫
      project i U s' y (root C) ∧ Reads a h m (match_base ..) r := by
  obtain ⟨R,z,k⟩ := descend h hf hx hy (level i t w)
  obtain ⟨r,e⟩ : ∃ r, r ≫ ring i U s' y w = ring i U s x w ≫ R :=
    ⟨(ring i U s x w ≫ R) ≫ inv (ring i U s' y w), by simp⟩
  refine ⟨r, ?_, fun b => of_iso (reads_ring i U s' y w b) ?_ (by infer_instance)⟩
  · have n : raise i U x w ≫ f.Γ.app _ _ (level i t w) =
        f.Γ.app _ _ (match_base ..) ≫ raise i U y w :=
      f.Γ.naturality ..
    apply cancel_iso (ring i U s' y w)
    rw [Category.assoc, e, ← raise_project_assoc,
      z, ← Category.assoc,n,Category.assoc,raise_project,Category.assoc]
  · rw [e]
    erw [← (passes a h m b).slot.Γ.naturality _ _ _ ((level i t w).small b)]
    exact (reads_ring i U s x w b).comp (k b)

end Chord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
