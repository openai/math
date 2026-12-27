module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.House.House
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.VecTiles

/-! # Reindexing on visible categories -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open P2 Log SharedCat

variable {α β γ I J K : Type}
variable {R : Realization} [R.World] {b : Budget α} {c : Budget β} {d : Budget γ}
variable {B : α → AxBlock ℝ I}

/-- Sensor of the source. No relation on budgets or blocks needed. -/
abbrev Sonde.over {C : β → AxBlock ℝ J} (s : Sonde R c C)
    (b : Budget α) (B : α → AxBlock ℝ I) (r : β → α) :
    Sonde R b B :=
  s.atIndex (r s.i)

/-- Reindex at unchanged support. Strictly functorial (on both objects and maps). -/
@[instance_reducible]
def Seen.pull (c : Budget β) (r : β → α) :
    Seen R b B ⥤ Seen R c (fun i => B (r i)) :=
  without_expected_type Pi.comap (fun s : Sonde R b B => Obj s.sense.P)
    (fun s : Sonde R c (fun i => B (r i)) => s.over b B r)

namespace Seen

variable (R b B c) (r : β → α)
instance : (pull (R := R) (b := b) (B := B) c r).Additive := by
  unfold pull; infer_instance

instance : PreservesLimitsOfSize (pull (R := R) (b := b) (B := B) c r) := by
  unfold pull; infer_instance

instance : PreservesColimitsOfSize (pull (R := R) (b := b) (B := B) c r) := by
  unfold pull; infer_instance

lemma pull_id : pull (R := R) (b := b) (B := B) b id = 𝟭 _ := rfl

lemma pull_comp (d : Budget γ) (q : γ → β) :
    pull (R := R) (b := b) (B := B) d (r ∘ q) = pull c r ⋙ pull d q := rfl

variable {R b B c}

lemma pull_obj (X : Seen R b B) (s : Sonde R c (fun i => B (r i))) :
    (pull c r).obj X s = X (s.over b B r) := rfl

lemma pull_map {X Y : Seen R b B} (f : X ⟶ Y) (s : Sonde R c (fun i => B (r i))) :
    (pull c r).map f s = f (s.over b B r) := rfl

end Seen

namespace Rig

variable {X Y : Seen R b B} (u : Rig (saw R b B) X)
variable (r : β → α) (le : (b.comp r).Le c)

/-- Strict pull on rigs. -/
@[instance_reducible]
def pull : Rig (saw R c (fun i => B (r i))) ((Seen.pull c r).obj X) where
  rep := (Obj.change (House.pull B r le)).obj u.rep
  iso := (Seen.pull c r).mapIso u.iso

lemma pull_id : u.pull id (.refl b) = u := rfl

lemma pull_comp (q : γ → β) (le' : (c.comp q).Le d) (h : (b.comp (r ∘ q)).Le d) :
    u.pull (r ∘ q) h = (u.pull r le).pull q le' := rfl

variable {u} {v : Rig (saw R b B) Y}

lemma ap_pull (x : u.rep ⟶ v.rep) :
    (u.pull r le).ap (v.pull r le) ((Obj.change (House.pull B r le)).map x) =
      (Seen.pull c r).map (u.ap v x) := rfl

lemma Represented.pull (h : u.Represented) : (u.pull r le).Represented := by
  obtain ⟨x, ⟨e⟩⟩ := h
  exact ⟨(House.pull B r le).obj x, ⟨(Obj.change (House.pull B r le)).mapIso e⟩⟩

variable {f : X ⟶ Y}

lemma Lift.pull (h : u.Lift v f) :
    (u.pull r le).Lift (v.pull r le) ((Seen.pull c r).map f) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_, ap_pull r le x⟩

lemma LIso.pull {e} (h : u.LIso v e) :
    (u.pull r le).LIso (v.pull r le) ((Seen.pull c r).mapIso e) := by
  exact ⟨h.hom.pull r le, h.inv.pull r le⟩

lemma LSM.pull (h : u.LSM v f) :
    (u.pull r le).LSM (v.pull r le) ((Seen.pull c r).map f) := by
  obtain ⟨_, hg, e⟩ := h.exists_ret
  exact ⟨h.lift.pull r le, _, hg.pull r le, by rw [← Functor.map_comp, e, CategoryTheory.Functor.map_id]⟩

lemma LSE.pull (h : u.LSE v f) :
    (u.pull r le).LSE (v.pull r le) ((Seen.pull c r).map f) := by
  obtain ⟨_, hg, e⟩ := h.exists_sec
  exact ⟨h.lift.pull r le, _, hg.pull r le, by rw [← Functor.map_comp, e, CategoryTheory.Functor.map_id]⟩

end Rig

variable {C : β → AxBlock ℝ J}

/-- Support enlargement at a sensor. -/
abbrev Sonde.grow (s : Sonde R c C) (b : Budget α) (r : β → α)
    (hs : ∀ i, (B (r i)).s ⊆ (C i).s) :
    (s.over b B r).sense.P ⥤ s.sense.P :=
  RawOver.enlarge (((R.refine s.p).palettePlus s.n).mono (Set.image_mono (hs s.i)))

/-- Grow supports and reindex simultaneously. -/
@[instance_reducible]
def Seen.grow (r : β → α) (hs : ∀ i, (B (r i)).s ⊆ (C i).s) :
    Seen R b B ⥤ Seen R c C :=
  Functor.pi' fun s => Pi.eval _ (s.over b B r) ⋙ Obj.change (s.grow b r hs)

section matrix

variable {A D : Type*} [Ring A] [Ring D] {L : Plot A}
variable {S : α → Subring A} {T : β → Subring A}
variable {U V : Subring D}
variable (r : β → α) (le : (b.comp r).Le c) (hs : ∀ i, S (r i) ≤ T i)
    (sub : U ≤ V) (i : β) (f : A →+* D)
    (h : ∀ x ∈ S (r i), f x ∈ U) (k : ∀ x ∈ T i, f x ∈ V)

attribute [local instance] Vec.pushComp

/-- Generic matrix form. -/
def growMatrixSquare :
    VecSquare (VP.pull (L := L) r le hs) (RawOver.enlarge sub)
      (VP.evalOver (r i) ⋙ RawOver.baseChange f h)
      (VP.evalOver i ⋙ RawOver.baseChange f k) where
  iso := Iso.refl _
  unit := by
    exact Vec.ap_id _

end matrix

variable (r : β → α) (le : (b.comp r).Le c) (hs : ∀ i, (B (r i)).s ⊆ (C i).s)

/-- Growth compatibility at a sensor. -/
def Sonde.growSquare (s : Sonde R c C) :
    VecSquare (House.grow r le hs) (s.grow b r hs) (s.over b B r).change s.change :=
  growMatrixSquare (S := fun i => R.live (B i).s) (T := fun i => R.live (C i).s)
    r le (fun i => R.live.mono (hs i))
    (((R.refine s.p).palettePlus s.n).mono (Set.image_mono (hs s.i))) s.i _
    ((R.refine s.p).reduce_mem ((B (r s.i)).map phy) s.n)
    ((R.refine s.p).reduce_mem ((C s.i).map phy) s.n)

/-- Use with `Rig.push`. Growth is managed via this comparison iso,
not relying on (potentially expensive) definal comparisons through
different growth paths. -/
def growSquare :
    Obj.change (House.grow r le hs) ⋙ saw R c C ≅ saw R b B ⋙ Seen.grow r hs :=
  NatIso.pi' fun s => (s.growSquare r le hs).change.iso

section

universe h
variable {P Q T : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} T]
    [Preadditive P] [Preadditive Q] [Preadditive T]
    [HasVectors P] [HasVectors Q] [HasVectors T]

private lemma push_one (H : P ⥤ T) [H.Additive] [Vec.Push H] :
    Vec.push (Obj.change H) Vec.one = Vec.push (reps _) (Vec.push H Vec.one) := by
  have one : Vec.push (reps P) Vec.one = Vec.one := Vec.ext ((reps _).map_id _)
  exact (congrArg _ one.symm).trans (Obj.vec_change_reps H _)

private lemma push_push_one (F : P ⥤ Q) (G : Q ⥤ T) [Vec.Push F] [Vec.Push G]
    [F.Additive] [G.Additive] :
    Vec.push (Obj.change G) (Vec.push (Obj.change F) Vec.one) =
      Vec.push (reps _) (Vec.push G (Vec.push F Vec.one)) :=
  (congrArg _ (push_one F)).trans (Obj.vec_change_reps G _)

end

lemma Sonde.vec_pull_one (s : Sonde R c (fun i => B (r i))) :
    Vec.push (Obj.change s.change)
      (Vec.push (Obj.change (House.pull B r le)) Vec.one) =
    Vec.push (Obj.change (s.over b B r).change) Vec.one :=
  (push_push_one (House.pull B r le) s.change).trans
    (push_one (s.over b B r).change).symm

attribute [local instance] Vec.pushId in
/-- Reindexing at a sensor is strictly compatible. -/
abbrev Sonde.pullSquare (s : Sonde R c (fun i => B (r i))) :
    VecSquare (Obj.change (House.pull B r le)) (𝟭 _)
      (Obj.change (s.over b B r).change) (Obj.change s.change) where
  iso := without_expected_type (Obj.changeComp (House.pull B r le) s.change).symm
  unit := without_expected_type (Vec.ap_id _).trans (s.vec_pull_one r le)

instance : (Seen.grow (R := R) (b := b) (c := c) r hs).Additive := by
  unfold Seen.grow; infer_instance

instance : PreservesFiniteLimits (Seen.grow (R := R) (b := b) (c := c) r hs) := by
  unfold Seen.grow; infer_instance

instance : PreservesFiniteColimits (Seen.grow (R := R) (b := b) (c := c) r hs) := by
  unfold Seen.grow; infer_instance

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
