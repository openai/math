module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Stage

/-!
# Concatenating integral layers
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rect Shore Log
variable {R : P2.Realization} {r : Radii} {X : ℤ → Shore R}

namespace Ladder
variable {C : Type*} [Category C] [Preadditive C]
variable {x y z a b d : C}

/-- Factor through the second projection. -/
lemma through (s : SumFrame x a y) {f : y ⟶ z} (e : s.inl ≫ f = 0) :
    s.snd ≫ s.inr ≫ f = f :=
  s.hom_ext' (by simp [e]) (by simp)

variable (s : SumFrame x a y) (t : SumFrame x b z) (u : SumFrame y d z)
variable (e : s.inl ≫ u.inl = t.inl)
include e

lemma fst : t.snd ≫ t.inr ≫ u.fst ≫ s.snd = u.fst ≫ s.snd :=
  through t (by rw [← e,assoc,SumFrame.inl_fst_assoc,SumFrame.inl_snd])

lemma snd : t.snd ≫ t.inr ≫ u.snd = u.snd :=
  through t (by rw [← e,assoc,SumFrame.inl_snd,comp_zero])

lemma inl : s.snd ≫ s.inr ≫ u.inl ≫ t.snd = u.inl ≫ t.snd :=
  through s (by rw [← assoc,e,SumFrame.inl_snd])

/-- The three subquotients in an inclusion tower. -/
@[simps -isSimp]
def frame : SumFrame a d b where
  inl := s.inr ≫ u.inl ≫ t.snd
  snd := t.inr ≫ u.snd
  fst := t.inr ≫ u.fst ≫ s.snd
  inr := u.inr ≫ t.snd
  inl_fst := by rw [assoc,assoc,fst s t u e]; simp
  inl_snd := by rw [assoc,assoc,snd s t u e]; simp
  inr_fst := by rw [assoc,fst s t u e]; simp
  inr_snd := by rw [assoc,snd s t u e]; simp
  total := by
    simp only [assoc,inl s t u e]
    rw [← comp_add, ← assoc u.fst, ← assoc u.snd, ← add_comp, SumFrame.total,id_comp,SumFrame.inr_snd]

end Ladder

namespace Envelope

variable {L : Loom r X} {p : Profile} (E : Envelope L p) {s t u : ℝ}
section
variable (a : s ≤ t) (b : t ≤ u)

lemma rig_rig (n) :
    ((E.rig a).lane n).inl ≫ ((E.rig b).lane n).inl = ((E.rig (a.trans b)).lane n).inl := by
  rw [rig_inl,rig_inl,rig_inl,L.rig_lane,L.rig_lane,L.rig_lane]
  simp only [Chart.stage_inl, ← Functor.map_comp]
  rw [raise_raise]

/-- Concatenate two intervals. -/
def concat : Layers (E.step a).coat (E.step b).coat (E.step (a.trans b)).coat where
  lane n := Ladder.frame _ _ _ (E.rig_rig a b n)

lemma rig_concat_inl (n) :
    ((E.rig a).lane n).snd ≫ ((E.concat a b).lane n).inl =
      ((E.rig b).lane n).inl ≫ ((E.rig (a.trans b)).lane n).snd :=
  Ladder.inl _ _ _ (E.rig_rig a b n)

lemma rig_concat_snd (n) :
    ((E.rig (a.trans b)).lane n).snd ≫ ((E.concat a b).lane n).snd =
      ((E.rig b).lane n).snd :=
  Ladder.snd _ _ _ (E.rig_rig a b n)

end

namespace Good

variable {E} (c : E.Good)
include c

lemma int_concat (a : s ≤ t) (b : t ≤ u) (n) : IntFrame ((E.concat a b).lane n) :=
  let f := c.int_rig a n
  let g := c.int_rig (a.trans b) n
  let h := c.int_rig b n
  .mk'
    (g.winr.comp (h.wfst.comp f.wsnd))
    (g.winr.comp h.wsnd)
    (f.winr.comp (h.winl.comp g.wsnd))
    (h.winr.comp g.wsnd)

lemma easy_concat (hx : Weather X) (hp : Profile.Tidy p) (a : s ≤ t) (b : t ≤ u) :
    EasyFrame (E.concat a b).lane :=
  let f := c.easy_rig hx hp a
  let g := c.easy_rig hx hp (a.trans b)
  let h := c.easy_rig hx hp b
  ⟨g.inr.then0 (h.fst.then0 f.snd),
    g.inr.then0 h.snd,
    f.inr.then0 (h.inl.then0 g.snd),
    h.inr.then0 g.snd⟩

end Good
end Envelope

/-! ## Identify the integral legs -/

section
variable {Y : Shore R} (q : Y.QPilot) {s t u : ℝ}

lemma glance_right (a : s ≤ t) (u) (k) :
    glance q ⟨s,u⟩ u k ≫ (sheet q).move ⟨s,u⟩ ⟨t,u⟩ = glance q ⟨t,u⟩ u k := by
  rw [Panel.move_down _ (show (⟨s,u⟩ : Slab) ≤ ⟨t,u⟩ from ⟨a,le_rfl⟩), glance_proj]

lemma glance_left (a : s ≤ t) (b : t ≤ u) (k) :
    glance q ⟨s,t⟩ t k ≫ (sheet q).move ⟨s,t⟩ ⟨s,u⟩ =
      (fog R).map (Y.raise b (.refl k)) ≫ glance q ⟨s,u⟩ u k := by
  rw [raise_glance]
  symm
  rw [← comp_id (glance _ _ _ _),← (sheet q).span a b, comp_add,
    Panel.move_down _ (show (⟨s,u⟩ : Slab) ≤ ⟨s,t⟩ from ⟨le_rfl,b⟩),
    Panel.move_down _ (show (⟨s,u⟩ : Slab) ≤ ⟨t,u⟩ from ⟨a,le_rfl⟩),
    glance_proj_assoc,glance_proj_assoc,glance_low q (show t ≤ (⟨t,u⟩ : Slab).lo from le_rfl),
    zero_comp,add_zero]

end

namespace Envelope
variable {L : Loom r X} {p : Profile} (E : Envelope L p) {s t u : ℝ}
variable (a : s ≤ t) (b : t ≤ u)

@[reassoc]
lemma rig_glance (n) :
    ((E.rig a).lane n).snd ≫ ((E.step a).laneIso n).hom =
      glance (L.pilot n) ⟨s,t⟩ t (p n) := by
  rw [rig_snd, assoc,Iso.inv_hom_id,comp_id,L.rig_lane,Chart.stage_snd,
    glance_eq _ (i := ⟨s,t⟩) a]

@[reassoc] lemma concat_inl (n) :
    ((E.concat a b).lane n).inl ≫ ((E.step (a.trans b)).laneIso n).hom =
      ((E.step a).laneIso n).hom ≫ (L.cuff.band n).move ⟨s,t⟩ ⟨s,u⟩ := by
  rw [← cancel_epi ((E.rig a).lane n).snd,← assoc,rig_concat_inl,assoc,rig_glance,
      rig_glance_assoc]
  exact (glance_left _ a b _).symm

@[reassoc] lemma concat_snd (n) :
    ((E.concat a b).lane n).snd ≫ ((E.step b).laneIso n).hom =
      ((E.step (a.trans b)).laneIso n).hom ≫ (L.cuff.band n).move ⟨s,u⟩ ⟨t,u⟩ := by
  rw [← cancel_epi ((E.rig (a.trans b)).lane n).snd,← assoc,rig_concat_snd,rig_glance,
      rig_glance_assoc]
  exact (glance_right _ a _ _).symm

end Envelope

/-! ## Raise on the whole stage -/

namespace Ladder
variable {C : Type*} [Category C] [Preadditive C] {j x y z a b : C}
    (s : SumFrame j a x) (t : SumFrame j b y) (u : SumFrame a z b)

/-- Add a fixed left summand. -/
@[simps -isSimp]
def pad : SumFrame x z y where
  fst := t.bin.map s.bin (𝟙 _) u.fst
  snd := t.snd ≫ u.snd
  inl := s.bin.map t.bin (𝟙 _) u.inl
  inr := u.inr ≫ t.inr
  inl_fst := by simp [BinSum.map_map]
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := by
    rw [BinSum.map_map]
    apply t.hom_ext' <;> simp
    rw [← assoc,← assoc u.snd,← add_comp,SumFrame.total,id_comp]

end Ladder

namespace Envelope
variable {L : Loom r X} {p : Profile} {s t : ℝ} (E : Envelope L p)

/-- Integral splitting of compact residue-stage increase. -/
def up (a : r.ν ≤ s) (b : s ≤ t) :
    Layers (E.trim a).coat (E.step b).coat (E.trim (a.trans b)).coat where
  lane n := Ladder.pad (E.hem a n) (E.hem (a.trans b) n) ((E.concat a b).lane n)

namespace Good

variable {E} (c : E.Good)
include c

lemma int_up (a : r.ν ≤ s) (b : s ≤ t) (n) : IntFrame ((E.up a b).lane n) :=
  let f := c.int_hem a n
  let g := c.int_hem (a.trans b) n
  let h := c.int_concat a b n
  .mk'
    (g.map f (.id f.left) h.wfst)
    (g.wsnd.comp h.wsnd)
    (f.map g (.id f.left) h.winl)
    (h.winr.comp g.winr)

lemma int_up_seat (a : r.ν ≤ s) (b : s ≤ t) (i) : IntFrame ((E.up a b).seat i) :=
  (c.trim a).int.seat (c.step b).int (c.trim _).int _ (c.int_up a b) i

lemma easy_up (hx : Weather X) (hp : Profile.Tidy p) (a : r.ν ≤ s) (b : s ≤ t) :
    EasyFrame (E.up a b).lane :=
  let f := c.easy_hem a
  let g := c.easy_hem (a.trans b)
  let h := c.easy_concat hx hp a b
  ⟨g.map f (.id f.left) h.fst,
    g.snd.then0 h.snd,
    f.map g (.id f.left) h.inl,
    h.inr.then0 g.inr⟩

lemma easy_up_seat (hx : Weather X) (hp : Profile.Tidy p) (a : r.ν ≤ s) (b : s ≤ t) :
    EasyFrame (E.up a b).seat :=
  (c.trim a).easy.seat (c.step b).easy (c.trim _).easy _ (c.easy_up hx hp a b)

end Good

variable (a : r.ν ≤ s) (b : s ≤ t)

@[reassoc] lemma up_inl (n) :
    ((E.up a b).lane n).inl ≫ ((E.trim (a.trans b)).laneIso n).hom =
      ((E.trim a).laneIso n).hom ≫ L.stack.move s t n := by
  change ((E.hem a n).bin.map (E.hem (a.trans b) n).bin (𝟙 _) ((E.concat a b).lane n).inl) ≫ _ = _
  apply (E.hem a n).hom_ext'
  · rw [SumFrame.inl_map_assoc,id_comp]
    change (E.hem (a.trans b) n).inl ≫ _ = _
    rw [hem_inl,hem_inl]
    simp [L.cuff.inl]
  · rw [SumFrame.inr_map_assoc]
    change _ ≫ (E.hem (a.trans b) n).inr ≫ _ = _
    rw [hem_inr,hem_inr]
    simp [L.cuff.inr,concat_inl_assoc]
    rfl

@[reassoc] lemma up_snd (n) :
    ((E.up a b).lane n).snd ≫ ((E.step b).laneIso n).hom =
      ((E.trim (a.trans b)).laneIso n).hom ≫ L.cut s t n := by
  change ((E.hem (a.trans b) n).snd ≫ ((E.concat a b).lane n).snd) ≫ _ = _
  rw [assoc,concat_snd,hem_snd,assoc,assoc,Iso.inv_hom_id_assoc]
  rfl

@[reassoc] lemma up_seat_inl (i) :
    ((E.up a b).seat i).inl ≫ ((E.trim (a.trans b)).termIso i).hom =
      ((E.trim a).termIso i).hom ≫ L.stack.slide s t i := by
  rw [Layers.seat_inl,Jacket.termIso_hom,Jacket.termIso_hom,Stack.slide,Slots.dia_dia,Slots.dia_dia]
  exact Slots.dia_congr (E.up_inl a b)

@[reassoc] lemma up_seat_snd (i) :
    ((E.up a b).seat i).snd ≫ ((E.step b).termIso i).hom =
      ((E.trim (a.trans b)).termIso i).hom ≫ L.take s t i := by
  rw [Layers.seat_snd,Jacket.termIso_hom,Jacket.termIso_hom,Loom.take,Slots.dia_dia,Slots.dia_dia]
  exact Slots.dia_congr (E.up_snd a b)

end Envelope
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec
