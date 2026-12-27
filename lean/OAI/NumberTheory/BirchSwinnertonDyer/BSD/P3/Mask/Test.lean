module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.P2 _root_.CategoryTheory CategoryTheory Probe

variable (R : Realization)

/-- Union of active rectangle subobjects. -/
def Area (A : Finset ℝ) (X : R.Rect) : Subobject (R.q.up.W ℤ) :=
  ⨆ D : {D // On A X D}, R.labels D ℤ

theorem le_area {A : Finset ℝ} {X D : R.Rect} (h : On A X D) :
    R.labels D ℤ ≤ Area R A X :=
  le_iSup (fun D : {D // On A X D} => R.labels D ℤ) ⟨D,h⟩

/-- Ambient operator. For tests both backgrounds X,Y are base. -/
abbrev Op (A : Finset ℝ) (U : R.sat.C) (X Y : R.Rect) :=
  SliceHom U (Area R A X) (Area R A Y)

/-- Slice operator at a fixed pair. -/
abbrev Move (U : R.sat.C) (D E : R.Rect) :=
  SliceHom U (R.labels D ℤ) (R.labels E ℤ)

/-- Required depth inequality at each slope, for a center depth z. -/
def Reaches (J : Slope) (z d e : ℝ) : Prop :=
  ∀ a ∈ J, e ≤ a*d + (1-a)*z

variable {R} {A : Finset ℝ} {U V : R.sat.C} {X Y : R.Rect}

def Carries (B : Band) (f : Op R A U X Y) : Prop :=
  ∀ ⦃D E⦄, B.Match A X Y D E → Sends f (R.labels D ℤ) (R.labels E ℤ)

namespace Band

/-- All intervals shrink (weakly). -/
structure Sub (B C : Band) : Prop where
  slope : B.slope ≤ C.slope
  center : B.center ≤ C.center

@[refl] theorem Sub.refl (B : Band) : B.Sub B := ⟨le_rfl,le_rfl⟩

theorem Sub.trans {B C D : Band} (h : B.Sub C) (k : C.Sub D) : B.Sub D :=
  ⟨h.slope.trans k.slope, h.center.trans k.center⟩

theorem Match.sub {D E} {B C : Band} (h : C.Match A X Y D E) (k : B.Sub C) :
    B.Match A X Y D E := by
  refine ⟨h.src,h.tgt,fun i hi a ha => le_trans ?_ ((h.matchesAxis i hi).mono k.slope a ha)⟩
  have eq (x y : Pole) : y + a • (x-y) = (1-a) • y + a • x := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [eq,eq]
  gcongr
  · exact sub_nonneg.mpr (B.le_one ha)
  · exact Arc.pole_mono (k.center i) R.b_pos.le

end Band

/-- Required conditions on a refinement piece. -/
structure Piece (B : Band) (δ : ℝ) (B' : Band) : Prop where
  refines : B'.Refines B
  short : B'.slope.length ≤ δ

/-- Coinduction step. -/
structure Step (p : Band → Op R A U X Y → Prop) (B : Band) (f : Op R A U X Y) :
    Prop where
  carries : Carries B f
  refine : ∀ ⦃δ : ℝ⦄, 0 < δ →
    ∃ (ι : Type) (_ : Fintype ι) (B' : ι → Band) (g : ι → Op R A U X Y),
      f = ∑ i, g i ∧ ∀ i, p (B' i) (g i) ∧ (B' i).Sub B ∧ (B' i).Thin δ

/-- Refinable operator. -/
def Good (B : Band) (f : Op R A U X Y) : Prop :=
  ∃ p : Band → Op R A U X Y → Prop, (∀ B f, p B f → Step p B f) ∧ p B f

variable {B : Band} {f : Op R A U X Y}

theorem Good.step (h : Good B f) : Step Good B f := by
  obtain ⟨p,hp,hf⟩ := h
  have s := hp B f hf
  refine ⟨s.carries, fun δ hδ => ?_⟩
  obtain ⟨ι,fin,B',g,e,q⟩ := s.refine hδ
  exact ⟨ι,fin,B',g,e, fun i => ⟨⟨p,hp,(q i).1⟩,(q i).2⟩⟩

theorem Good.carries (h : Good B f) : Carries B f := h.step.carries

theorem Carries.res (h : Carries B f) (a : V ⟶ U) :
    Carries B ((overMap a).map f) :=
  fun _ _ m => (h m).overMap _

theorem Good.res (h : Good B f) (a : V ⟶ U) :
    Good B ((overMap a).map f) := by
  refine ⟨fun B g => ∃ f, Good B f ∧ g = (overMap a).map f, ?_, f, h, rfl⟩
  rintro B g ⟨f,h,rfl⟩
  refine ⟨h.carries.res a, fun δ hδ => ?_⟩
  obtain ⟨ι,fin,C,r,e,q⟩ := h.step.refine hδ
  refine ⟨ι,fin,C, fun i => (overMap a).map (r i), ?_,
    fun i => ⟨⟨_,(q i).1,rfl⟩,(q i).2⟩⟩
  rw [e,Functor.map_sum]

/-- Action restricted to a matched pair. -/
def Carries.move (h : Carries B f)
    {D E} (m : B.Match A X Y D E) :
    Move R U D E :=
  copy f (le_area R m.src) (h m)

theorem Carries.run_move (h : Carries B f)
    {D E} (m : B.Match A X Y D E) (a : V ⟶ U)
    {x} (hx : (R.labels D ℤ).part x) :
    run (h.move m) a x = run f a x :=
  run_copy _ _ _ _ hx

theorem Good.grow (h : Good B f) {C} (k : B.Sub C) : Good C f := by
  refine ⟨fun C f => ∃ B, Good B f ∧ B.Sub C, ?_, B, h, k⟩
  rintro C f ⟨B,h,k⟩
  refine ⟨fun _ _ m => h.carries (m.sub k), fun δ hδ => ?_⟩
  obtain ⟨ι,fin,B',g,e,q⟩ := h.step.refine hδ
  exact ⟨ι,fin,B',g,e, fun i => ⟨⟨_,(q i).1,.refl _⟩, (q i).2.1.trans k,(q i).2.2⟩⟩

/-- Active axes: at least two different from axis 0, padding only if needed. -/
def pad (A : Finset ℝ) : Finset ℝ :=
  if 2 ≤ (A.erase 0).card then A else insert 1 (insert 2 A)

theorem pad_inc : A ⊆ pad A := by
  rw [pad]
  split
  · exact le_rfl
  · exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)

theorem pad_many : 2 ≤ ((pad A).erase 0).card := by
  rw [pad]
  split
  · assumption
  · have h : ({1,2} : Finset ℝ) ⊆ (insert 1 (insert 2 A)).erase 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> norm_num
    simpa using Finset.card_le_card h

/-- A mask test. -/
@[ext]
structure Test (R : Realization) (A : Finset ℝ) (U : R.sat.C) where
  band : Band
  narrow : band.Narrow
  op : Op R (pad A) U .base .base
  good : Good band op

namespace Test

variable (t : Test R A U)

theorem carries : Carries t.band t.op := t.good.carries

theorem refine {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → Test R A U),
      t.op = ∑ i, (s i).op ∧ ∀ i, Piece t.band δ (s i).band := by
  obtain ⟨ι,fin,B,g,e,h⟩ := t.good.step.refine hδ
  let C (i) : Band := { B i with center := t.band.center }
  have k (i) : (B i).Sub (C i) := ⟨le_rfl,(h i).2.1.center⟩
  have r (i) : (C i).Refines t.band := ⟨(h i).2.1.slope,rfl⟩
  exact ⟨ι,fin,
    fun i => ⟨C i,t.narrow.refine (r i),g i,(h i).1.grow (k i)⟩,
    e, fun i => ⟨r i,(h i).2.2.1⟩⟩

/-- Restrict to another probe. -/
def res (a : V ⟶ U) : Test R A V :=
  ⟨_, t.narrow, (overMap a).map t.op, t.good.res a⟩

@[simp] theorem res_band (a : V ⟶ U) : (t.res a).band = t.band := rfl
@[simp] theorem res_op (a : V ⟶ U) :
    (t.res a).op = (overMap a).map t.op := rfl

@[simp] theorem res_id : t.res (𝟙 U) = t :=
  Test.ext rfl (by
    simp only [res_op]
    exact run_ext (fun _ _ _ => by simp))

theorem res_comp {W} (a : W ⟶ V) (b : V ⟶ U) :
    t.res (a ≫ b) = (t.res b).res a :=
  Test.ext rfl (by
    simp only [res_op]
    exact run_ext (fun _ _ _ => by simp))

abbrev Matches (D E : R.Rect) : Prop := t.band.Match (pad A) .base .base D E

variable {D E : R.Rect}

/-- Matched pair restriction. -/
def move (m : t.Matches D E) : Move R U D E :=
  t.carries.move m

theorem run_move (m : t.Matches D E) (a : V ⟶ U)
    {x} (hx : (R.labels D ℤ).part x) :
    run (t.move m) a x = run t.op a x :=
  t.carries.run_move m a hx

@[simp] theorem res_move (m : t.Matches D E) (a : V ⟶ U) :
    (t.res a).move m = (overMap a).map (t.move m) :=
  run_ext (fun b x hx => by rw [run_overMap,t.run_move m _ hx,
    run_move _ _ _ hx,res_op,run_overMap])

theorem move_sum {ι : Type*} [Fintype ι] (s : ι → Test R A U)
    (e : t.op = ∑ i, (s i).op)
    (m : t.Matches D E) (h : ∀ i, (s i).Matches D E) :
    t.move m = ∑ i, (s i).move (h i) := by
  refine run_ext fun a x hx => ?_
  rw [t.run_move m a hx,e]
  simp only [run_sum,run_move _ _ _ hx]

theorem move_inc {D' E'} (m : t.Matches D E) (m' : t.Matches D' E')
    (d : D ≤ D') (e : E ≤ E') :
    t.move m ≫ emb U (R.labels_mono e) =
      emb U (R.labels_mono d) ≫ t.move m' := by
  refine run_ext fun a x hx => ?_
  rw [run_comp,run_comp,run_emb _ _ hx,run_emb _ _ (part_run ..),
    t.run_move _ _ hx,t.run_move _ _ (Subobject.part_mono (R.labels_mono d) hx)]

theorem matches_base : t.Matches .base .base :=
  t.band.match_base (pad A) R.b_pos.le

/-- Action at the nominal reference Λ. -/
def nom : Move R U .base .base := t.move t.matches_base

theorem run_nom (a : V ⟶ U) {x} (hx : (R.labels .base ℤ).part x) :
    run t.nom a x = run t.op a x :=
  t.run_move _ a hx

@[simp] theorem res_nom (a : V ⟶ U) :
    (t.res a).nom = (overMap a).map t.nom :=
  t.res_move _ a

theorem nom_sum {ι : Type*} [Fintype ι] (s : ι → Test R A U)
    (e : t.op = ∑ i, (s i).op) :
    t.nom = ∑ i, (s i).nom :=
  t.move_sum s e _ _

end Test
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
