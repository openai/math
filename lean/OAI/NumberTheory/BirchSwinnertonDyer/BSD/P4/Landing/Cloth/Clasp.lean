module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cloth.Cloth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Concat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cloth.Stair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Tremolo

import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Grade

/-!
# The lattice common to compact column increments and residue increments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cloth

open _root_.CategoryTheory CategoryTheory Limits Category Subobject
open P2 Rec Depth SharedCat

variable {R : Realization} (p : Nat.Primes) {r : Radii} {s t : ℝ}

lemma frame_potent {x y z : Hall R} {u : SumFrame x y z} (h : IntFrame u) :
    u.Potent :=
  ⟨h.wfst.potent, h.wsnd.potent, h.winl.potent, h.winr.potent⟩

section

variable {X : ℤ → Shore R} {L : Loom r X} {u : Profile} {E : Envelope L u}

variable (c : E.Good) (a : r.ν ≤ s) (h : s ≤ t) (i : ℤ)

abbrev edge := ((E.step h).coat.raiseStrong ((c.step h).core.potent _)).term i

def clasp : SumFrame ((cloth c a).term i) (edge c h i) ((cloth c (a.trans h)).term i) :=
  ((E.up a h).seat i).raiseStrong (frame_potent (c.int_up_seat a h i))

def crop : ((ridge L).slot t).term i ⟶ edge c h i :=
  (drape c _ i).inv ≫ (clasp c a h i).snd

lemma forget_crop :
    (weakens R).map (crop c a h i) =
      L.take s t i ≫ ((E.step h).termIso i).inv := by
  change ((E.trim (a.trans h)).termIso i).inv ≫ ((E.up a h).seat i).snd = _
  rw [← cancel_mono ((E.step h).termIso i).hom, assoc, E.up_seat_snd]
  simp

lemma step :
    Stair ((rack p L).slide s t i) ((keel R p).rev.map (crop c a h i))
      (plate (ref p c) s i) (plate (ref p c) t i) ((keel R p).wt _) := by
  have sober : (keel R p).Sober (clasp c a h i) := (obeys R p).sober (c.int_up_seat a h i)
  have e : (drape c a i).hom ≫ (ridge L).slide s t i =
      (clasp c a h i).inl ≫ (drape c (a.trans h) i).hom :=
    viaForget (E.up_seat_inl a h i).symm
  unfold rack
  rw [plate_eq p c a, plate_eq p c (a.trans h), ← Stack.map_slide, crop, Functor.map_comp]
  exact (Stair.sober sober).iso
    ((keel R p).rev.mapIso (drape c a i)) ((keel R p).rev.mapIso (drape c (a.trans h) i))
    (by rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, e, Functor.map_comp])

end

open Shore Sound P3.Paired Soundings

section

variable (X : Pair (Shore R) ℤ) (u : Profile)
  {L : Loom r X.R} {E : Envelope L u} (c : E.Good)
  (h : s ≤ t) (i : ℤ)

abbrev leaf (s : ℝ) (i : ℤ) := (pages p X s u).term i

def grow : (leaf p X u s i).A ⟶ (leaf p X u t i).A :=
  (pages p X s u).A.dia (pages p X t u).A
    (fun n => (surfaced R p).map ((X.R n).raise h (.refl (u n)))) i

lemma grow_lash :
    (leaf p X u s i).Lash (leaf p X u t i)
      (accrue X.R h (.refl u) i) (grow p X u h i) :=
  (pages p X s u).dia (pages p X t u) (fun n => coral_map p ((X.R n).raise h (.refl _))) i

def clip :
    SumFrame (leaf p X u s i).X (edge c h i) (leaf p X u t i).X :=
  ((E.rig h).seat i).raiseStrong (frame_potent (c.int_rig_seat h i))

lemma clipping :
    Stair (grow p X u h i)
      ((leaf p X u t i).i ≫ (keel R p).rev.map (clip p X u c h i).snd)
      ⊤ ⊤ ((keel R p).wt _) := by
  have tie b : (keel R p).Tie (leaf p X u b i).i := reefSlots_tie ..
  have sober : (keel R p).Sober (clip p X u c h i) :=
    (obeys R p).sober (c.int_rig_seat h i)
  have := (tie t).mono
  exact (Stair.sober sober).real_step (tie s).wt_eq (tie t).wt_eq
    ((grow_lash ..).square rfl).symm

variable {p X u} (x : Raft X p) (ok : ∀ n, u n (.finite p) ≤ -x.l n)

abbrev stepIn (x : Raft X p) (h : s ≤ t) (i : ℤ) :=
  ofLE _ _ ((x.slot.term i).mono h 0)

lemma grow_cord :
    grow p X u h i ≫ x.cord ok t i = x.cord ok s i ≫ stepIn x h i := by
  rw [← cancel_mono ((x.slot.term i).U t 0).arrow, stepIn, assoc, assoc, ofLE_arrow,
    cord_arrow, cord_arrow, grow, Slots.dia_dia]
  exact Slots.dia_congr fun n => (X.R n).raise_flare ..

variable (m : Motif L X.blocks) (hs : r.a ≤ s)

lemma ν_le (hs : r.a ≤ s) : r.ν ≤ s := by radii r

abbrev ridgeLeaf (p : Nat.Primes) (L : Loom r X.R) (s : ℝ) (i : ℤ) :=
  (keel R p).top (((ridge L).slot s).term i)

lemma high_clip {g : (leaf p X u t i).A ⟶ (ridgeLeaf p L t i).A}
    (e : (leaf p X u t i).Lash (ridgeLeaf p L t i) (m.F t u t i) g) :
    g ≫ (keel R p).rev.map (crop c (ν_le hs) h i) =
      (leaf p X u t i).i ≫ (keel R p).rev.map (clip p X u c h i).snd := by
  symm
  refine ((e.comp ((keel R p).top_map _)).square ?_).trans (comp_id _)
  rw [forget_crop, m.high_assoc t u hs h i]
  exact E.rig_seat_snd h i

lemma high {φ : ((x.slot.term i).U s 0 : R.sat.RAb) ⟶ ((rack p L).slot s).term i}
    {ψ : ((x.slot.term i).U t 0 : R.sat.RAb) ⟶ ((rack p L).slot t).term i}
    (dense : imageSubobject (x.cord ok t i) ⊔ imageSubobject (stepIn x h i) = ⊤)
    (square : stepIn x h i ≫ ψ = φ ≫ (rack p L).slide s t i)
    (lash : (leaf p X u t i).Lash (ridgeLeaf p L t i) (m.F t u t i) (x.cord ok t i ≫ ψ)) :
    Stair (stepIn x h i) (ψ ≫ (keel R p).rev.map (crop c (ν_le hs) h i))
      ⊤ ⊤ ((keel R p).wt _) := by
  refine (clipping p X u c h i).dense (grow_cord h i x ok) dense ?_ ?_
  · rw [← assoc]
    exact high_clip c h i m hs lash
  · rw [← assoc, square, assoc]
    have ker := (step p c (ν_le hs) h i).ker.ge
    rw [image_le_kernel_iff.mp ker, comp_zero]

end

lemma dense {p} {w : Soundings} {S Ω : Finset Nat.Primes}
    {Y : Pair (Restrict R Ω) ℤ} {x : Raft (unfurl Y) p}
    (d : w.Drift S Y x) (h : s ≤ t) (i : ℤ) :
    imageSubobject (x.cord d.ok t i) ⊔ imageSubobject (stepIn x h i) = ⊤ := by
  rw [← d.pair_loc, stepIn, image_ofLE]
  exact (d.pair i).dense_loc _ _ _ ((x.slot.term i).mono h _)

section
variable {p} {w : Soundings} {S Ω : Finset Nat.Primes}
  {Y : Pair (Restrict R Ω) ℤ} {x : Raft (unfurl Y) p}
  (d : w.Drift S Y x)
  {L : Loom r (unfurl Y).R} (m : Motif L (unfurl Y).blocks)
  {E : Envelope L (w.pin S)} (c : E.Good)
  (b : Bugle (basin (unfurl Y) p p).complex x.slot.term
    ((m.reactor.raiseStrong m.potent).image (keel R p).rev))
  (stage : ∀ (s) (_ : r.a ≤ s) (i),
    b.read s s i ≫ (rack p L).enter s i = b.set s i ≫ b.readout.f i)
  (lash : ∀ (s) (_ : r.a ≤ s) (i),
    ((pages p (unfurl Y) s (w.pin S)).term i).Lash ((keel R p).top _)
      (m.F s (w.pin S) s i) (x.cord d.ok s i ≫ b.read s s i))

include stage lash in
lemma high_read (hs : r.a ≤ s) (h : s ≤ t) (i : ℤ) :
    Stair (stepIn x h i) (b.read t t i ≫ (keel R p).rev.map (crop c (ν_le hs) h i))
      ⊤ ⊤ ((keel R p).wt _) := by
  have ht := hs.trans h
  refine high c h i x d.ok m hs (φ := b.read s s i) (dense d h i) ?_ (lash _ ht i)
  rw [← cancel_mono ((rack p L).enter t i), assoc, stage _ ht, assoc,
    (rack p L).slide_enter i h, stage _ hs, stepIn, b.inc_set_assoc h]

/-- Install the reference lattice on a wharf. -/
@[instance_reducible]
def wharf :
    Wharf (basin (unfurl Y) p p).complex x.slot.term
      ((m.reactor.raiseStrong m.potent).image (keel R p).rev) r.a r.ell where
  toBugle := b
  base := show r.ν ≤ r.a by radii r
  gain := show r.a + 7*r.T ≤ r.ell by radii r
  ref := ref p c
  stage := stage _
  ref_pull hs h i := (step p c (ν_le hs) h i).pull.symm
  detect hs h i :=
    (step p c (ν_le hs) h i).detect (high_read d m c b stage lash hs h i)
  high hs h i :=
    (step p c (ν_le hs) h i).spill (high_read d m c b stage lash hs h i)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cloth
