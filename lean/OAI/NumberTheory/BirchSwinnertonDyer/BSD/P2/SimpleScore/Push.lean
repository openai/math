module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Distance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
Maps, pushforwards and pullbacks of simple scores in an abelian category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology _root_.CategoryTheory CategoryTheory CategoryTheory.Limits BSD.SharedCat MeasureTheory

variable {C : Type*} [Category* C] [Abelian C] {W X Y Z : C}
variable {f f' : SimpleScore (Subobject X)} {g g' : SimpleScore (Subobject Y)}
variable {k : SimpleScore (Subobject Z)} {p p' : X ⟶ Y}

def Maps (f : SimpleScore (Subobject X)) (p : X ⟶ Y) (g : SimpleScore (Subobject Y)) : Prop :=
  ∀ t, (f.level t).push p ≤ g.level t

theorem maps_iff : f.Maps p g ↔ ∀ t, f.level t ≤ (g.level t).pull p :=
  forall_congr' fun _ => Subobject.push_le_iff_le_pull

@[simp] theorem maps_id : f.Maps (𝟙 X) f' ↔ f ≤ f' :=
  forall_congr' fun _ => by rw [Subobject.push_id]

theorem Maps.mono (h : f.Maps p g) (hf : f' ≤ f) (hg : g ≤ g') : f'.Maps p g' :=
  fun t => (Subobject.push_mono p (hf t)).trans ((h t).trans (hg t))

theorem Maps.comp {q : Y ⟶ Z} (h : f.Maps p g) (h' : g.Maps q k) :
    f.Maps (p ≫ q) k := by
  intro t
  rw [Subobject.push_comp]
  exact (Subobject.push_mono q (h t)).trans (h' t)

theorem Maps.strict (h : f.Maps p g) (t) : (f.strict t).push p ≤ g.strict t := by
  obtain ⟨s,hf,hg⟩ := ((f.right t).and (g.right t)).exists
  rw [← hf,← hg]
  exact h s

@[simp] theorem maps_zero : f.Maps 0 g := fun _ => by simp

theorem Maps.plus (h : f.Maps p g) (h' : f.Maps p' g) : f.Maps (p + p') g :=
  fun t => (Subobject.push_add_le ..).trans (sup_le (h t) (h' t))

@[simp] theorem maps_neg : f.Maps (-p) g ↔ f.Maps p g := by simp [Maps]

theorem Maps.minus (h : f.Maps p g) (h' : f.Maps p' g) : f.Maps (p - p') g := by
  rw [sub_eq_add_neg]
  exact h.plus (maps_neg.mpr h')

@[simp] theorem maps_sup : (f ⊔ f').Maps p g ↔ f.Maps p g ∧ f'.Maps p g := by
  simp [Maps,Subobject.push_sup,forall_and]

@[simp] theorem maps_inf : f.Maps p (g ⊓ g') ↔ f.Maps p g ∧ f.Maps p g' := by
  simp [Maps,forall_and]

theorem Maps.sup (h : f.Maps p g) (h' : f'.Maps p g') : (f ⊔ f').Maps p (g ⊔ g') :=
  maps_sup.mpr ⟨h.mono le_rfl le_sup_left,h'.mono le_rfl le_sup_right⟩

theorem Maps.inf (h : f.Maps p g) (h' : f'.Maps p g') : (f ⊓ f').Maps p (g ⊓ g') :=
  maps_inf.mpr ⟨h.mono inf_le_left le_rfl,h'.mono inf_le_right le_rfl⟩

theorem Maps.add (h : f.Maps p g) (h' : f'.Maps p g') : (f + f').Maps p (g + g') := by
  refine maps_iff.mpr fun t => level_add_le_iff.mpr fun a b hab =>
    Subobject.push_le_iff_le_pull.mp ?_
  exact le_trans (le_inf ((Subobject.push_mono p inf_le_left).trans (h a))
      ((Subobject.push_mono p inf_le_right).trans (h' b))) (inf_le_level_add hab)

theorem maps_const (r) : (const r).Maps p (const r) := by
  intro t
  rw [level_const,level_const]
  split <;> simp

theorem Maps.shift (h : f.Maps p g) (r) : (f.shift r).Maps p (g.shift r) := fun _ => h _

theorem Maps.scale (h : f.Maps p g) (r) : (f.scale r).Maps p (g.scale r) := by
  unfold SimpleScore.scale
  split
  · exact fun _ => h _
  · exact maps_const _

section
variable (f f') (p : X ⟶ Y) [Epi p]

theorem isMap_push : IsMap (Subobject.push p) :=
  ⟨fun _ _ => Subobject.push_mono p, by simp,
    (Subobject.push_top p).trans (Subobject.image_eq_top_iff.mpr inferInstance)⟩

def push : SimpleScore (Subobject Y) := f.map _ (isMap_push p)

@[simp] theorem level_push (t) : (f.push p).level t = (f.level t).push p := rfl

@[simp] theorem strict_push (t) : (f.push p).strict t = (f.strict t).push p := strict_map ..

theorem Grid.push {f : SimpleScore (Subobject X)} {s} (hs : f.Grid s) : (f.push p).Grid s :=
  hs.map _ _

@[simp] theorem push_const (r) : (const r).push p = const r := map_const ..

@[simp] theorem push_zero : (0 : SimpleScore (Subobject X)).push p = 0 := map_zero ..

@[simp] theorem push_ind (U) : (ind U).push p = ind (U.push p) := map_ind ..

@[simp] theorem push_shift (r) : (f.shift r).push p = (f.push p).shift r := rfl

@[simp] theorem push_scale (r) : (f.scale r).push p = (f.push p).scale r := map_scale ..

@[simp] theorem push_id : f.push (𝟙 X) = f := ext fun _ => Subobject.push_id _

@[simp] theorem push_sup : (f ⊔ f').push p = f.push p ⊔ f'.push p :=
  ext fun _ => Subobject.push_sup ..

theorem push_comp (q : Y ⟶ Z) [Epi q] : f.push (p ≫ q) = (f.push p).push q :=
  ext fun _ => Subobject.push_comp ..

theorem maps_push : f.Maps p (f.push p) := fun _ => le_rfl

variable {f f'}

theorem push_le_iff : f.push p ≤ g ↔ f.Maps p g := Iff.rfl

@[gcongr] theorem push_mono (h : f ≤ f') : f.push p ≤ f'.push p := map_mono _ _ h

theorem push_add_le : (f + f').push p ≤ f.push p + f'.push p :=
  (maps_push f p).add (maps_push f' p)

theorem maps_push_iff {q : Y ⟶ Z} : (f.push p).Maps q k ↔ f.Maps (p ≫ q) k :=
  forall_congr' fun _ => by rw [level_push,Subobject.push_comp]

end

section
variable (f f') (p : Y ⟶ X) [Mono p]

theorem isMap_pull : IsMap (Subobject.pull p) :=
  ⟨fun _ _ => Subobject.pull_mono p,
    (Subobject.pull_bot p).trans (Subobject.kernel_eq_bot_iff.mpr inferInstance), by simp⟩

def pull : SimpleScore (Subobject Y) := f.map _ (isMap_pull p)

@[simp] theorem level_pull (t) : (f.pull p).level t = (f.level t).pull p := rfl

@[simp] theorem strict_pull (t) : (f.pull p).strict t = (f.strict t).pull p := strict_map ..

theorem Grid.pull {f : SimpleScore (Subobject X)} {s} (hs : f.Grid s) : (f.pull p).Grid s :=
  hs.map _ _

@[simp] theorem pull_const (r) : (const r).pull p = const r := map_const ..

@[simp] theorem pull_zero : (0 : SimpleScore (Subobject X)).pull p = 0 := map_zero ..

@[simp] theorem pull_ind (U) : (ind U).pull p = ind (U.pull p) := map_ind ..

@[simp] theorem pull_shift (r) : (f.shift r).pull p = (f.pull p).shift r := rfl

@[simp] theorem pull_scale (r) : (f.scale r).pull p = (f.pull p).scale r := map_scale ..

@[simp] theorem pull_id : f.pull (𝟙 X) = f := ext fun _ => Subobject.pull_id _

@[simp] theorem pull_inf : (f ⊓ f').pull p = f.pull p ⊓ f'.pull p :=
  ext fun _ => Subobject.pull_inf ..

theorem pull_comp (q : Z ⟶ Y) [Mono q] : f.pull (q ≫ p) = (f.pull p).pull q :=
  ext fun _ => Subobject.pull_comp ..


theorem maps_pull : (f.pull p).Maps p f := maps_iff.mpr fun _ => le_rfl

variable {f f'}

theorem le_pull_iff : g ≤ f.pull p ↔ g.Maps p f := maps_iff.symm

@[gcongr] theorem pull_mono (h : f ≤ f') : f.pull p ≤ f'.pull p := map_mono _ _ h

theorem le_pull_add : f.pull p + f'.pull p ≤ (f + f').pull p :=
  (le_pull_iff p).mpr ((maps_pull f p).add (maps_pull f' p))

theorem maps_pull_iff {q : Z ⟶ Y} : k.Maps q (f.pull p) ↔ k.Maps (q ≫ p) f := by
  simp only [maps_iff, level_pull, Subobject.pull_comp]

end

section
variable (f f') [Epi p] [Mono p]

theorem push_inf : (f ⊓ f').push p = f.push p ⊓ f'.push p :=
  ext fun _ => Subobject.push_inf ..

theorem push_add : (f + f').push p = f.push p + f'.push p :=
  map_add_of _ _ _ _ (Subobject.push_inf p) (Subobject.push_sup p)

variable (g g')

theorem pull_sup : (g ⊔ g').pull p = g.pull p ⊔ g'.pull p :=
  ext fun _ => Subobject.pull_sup ..

theorem pull_add : (g + g').pull p = g.pull p + g'.pull p :=
  map_add_of _ _ _ _ (Subobject.pull_inf p) (Subobject.pull_sup p)

@[simp] theorem push_pull : (g.pull p).push p = g := ext fun _ => Subobject.push_pull_of_epi ..

@[simp] theorem pull_push : (f.push p).pull p = f := ext fun _ => Subobject.pull_push_of_mono ..

@[simp] theorem push_le_push : f.push p ≤ f'.push p ↔ f ≤ f' := by
  rw [push_le_iff,← le_pull_iff,pull_push]

@[simp] theorem pull_le_pull : g.pull p ≤ g'.pull p ↔ g ≤ g' := by
  rw [le_pull_iff,← push_le_iff,push_pull]

end

section
variable (f f') (e : X ≅ Y)

def move := f.push e.hom

@[simp] theorem level_move (t) : (f.move e).level t = (f.level t).push e.hom := rfl

@[simp] theorem strict_move (t) : (f.move e).strict t = (f.strict t).push e.hom :=
  strict_push ..

theorem move_eq_pull : f.move e = f.pull e.inv := ext fun _ => Subobject.push_iso ..

@[simp] theorem move_const (r) : (const r).move e = const r := push_const ..

@[simp] theorem move_zero : (0 : SimpleScore (Subobject X)).move e = 0 := push_zero ..

@[simp] theorem move_shift (r) : (f.shift r).move e = (f.move e).shift r := rfl

@[simp] theorem move_scale (r) : (f.scale r).move e = (f.move e).scale r := push_scale ..

@[simp] theorem move_ind (U) : (ind U).move e = ind (U.push e.hom) := push_ind ..

@[simp] theorem move_add : (f + f').move e = f.move e + f'.move e := push_add ..

@[simp] theorem move_inf : (f ⊓ f').move e = f.move e ⊓ f'.move e := push_inf ..

@[simp] theorem move_sup : (f ⊔ f').move e = f.move e ⊔ f'.move e := push_sup ..

@[simp] theorem move_refl : f.move (Iso.refl X) = f := push_id _

theorem move_trans (d : Y ≅ Z) : f.move (e ≪≫ d) = (f.move e).move d :=
  push_comp f e.hom d.hom

@[simp] theorem move_symm : (f.move e).move e.symm = f := by rw [← move_trans]; simp

@[simp] theorem symm_move : (g.move e.symm).move e = g := move_symm _ _

@[simp] theorem move_le_move : f.move e ≤ f'.move e ↔ f ≤ f' := push_le_push ..

@[simp] theorem move_inj : f.move e = f'.move e ↔ f = f' := by simp [le_antisymm_iff]

@[gcongr] theorem move_mono {f f' : SimpleScore (Subobject X)} (h : f ≤ f') :
    f.move e ≤ f'.move e := (move_le_move ..).mpr h
end

section
variable (f f' g g') [Length C]

theorem d₁_push_le (p : X ⟶ Y) [Epi p] : (f.push p).d₁ (f'.push p) ≤ f.d₁ f' :=
  integral_mono (integrable_d₁ ..) (integrable_d₁ ..) fun _ => dist_push_le ..

theorem d₁_pull_le (p : X ⟶ Y) [Mono p] : (g.pull p).d₁ (g'.pull p) ≤ g.d₁ g' :=
  integral_mono (integrable_d₁ ..) (integrable_d₁ ..) fun _ => dist_pull_le ..

variable [Epi p] [Mono p]

theorem d₁_push : (f.push p).d₁ (f'.push p) = f.d₁ f' := by
  refine le_antisymm (d₁_push_le ..) ?_
  simpa using d₁_pull_le (f.push p) (f'.push p) p

theorem d₁_pull : (g.pull p).d₁ (g'.pull p) = g.d₁ g' := by
  rw [← d₁_push (p := p),push_pull,push_pull]

theorem trace_push : (f.push p).trace = f.trace := lovasz_congr fun _ => size_push_of_mono ..

theorem trace_pull : (g.pull p).trace = g.trace := by rw [← trace_push (p := p),push_pull]

@[simp] theorem d₁_move (e : X ≅ Y) : (f.move e).d₁ (f'.move e) = f.d₁ f' := d₁_push ..

@[simp] theorem trace_move (e : X ≅ Y) : (f.move e).trace = f.trace := trace_push ..

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
