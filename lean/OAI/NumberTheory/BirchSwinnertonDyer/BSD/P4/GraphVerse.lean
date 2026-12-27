module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Telegram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Accumulate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Stereo

/-!
# Verse: augmenting with local coordinates

A verse is an adelic paired complex with zero differential in degree zero,
an identification of that term with a lattice `J`, and a designated column
of cycles in degree one parametrized by a lattice `U`.

After any additive functor on lattices and any local frame U ≅ J in its
target, `Verse.send` fills in the differential in degree zero, addressing
the augmentation both to the long and to the rolled pair (even as the frame
need not come from an arithmetic ladder). On the roll we exhibit this change
as an explicit spot correction in the arithmetic roll.

`send_map` is compatibility with further additive functors. When the target
category is abelian the wave's acyclicity is equivalent to good marks on
the underlying muted complex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe u

namespace BSD.P4.Fold

open P3.Paired

variable {C : Type*} [Category C] {X : ℤ → C} {X₂ : ZMod 2 → C} (π : Shuttle X X₂)

@[reassoc] private lemma Shuttle.cast {n m : ℤ} {i j : ZMod 2} (h : n = m) (k : i = j)
    (e : (n : ZMod 2) = i) (f : (m : ZMod 2) = j) :
    eqToHom (congrArg X₂ k) ≫ π m j f = π n i e ≫ eqToHom (congrArg X h) := by
  subst_vars; simp

variable [Preadditive C] (s : Sums X) (t : Sums X₂)

private lemma echo_step : Step π (π.terms s t) .suc (echo s) (echo t) := by
  constructor
  intro n i e
  simp only [echo, Shuttle.terms, Shuttle.bin, Shuttle.reindex, Category.assoc, BinSum.inl_map]
  exact π.cast_assoc (by simp) (by simp) e _ _

private lemma πecho_step :
    Step ((π.terms s t).reindex .suc) π .id (πecho s) (πecho t) := by
  constructor
  intro n i e
  simp only [πecho, Shuttle.terms, Shuttle.bin, Shuttle.reindex, Category.assoc,
    BinSum.map_fst_assoc]
  rw [π.cast (by simp) (by simp) (Offset.pred.follows (Offset.suc.follows e)) e]

variable {π s t}

lemma Steps.ofD {d δ} (h : Step (π.terms s t) (π.terms s t) .suc d δ) :
    Steps π (Blocks.ofD s d) (Blocks.ofD t δ) :=
  let l := (Step.split (k := .id) .suc h).comp (πecho_step π s t)
  let r := h.comp (Step.snd _ _ s t)
  let i := echo_step π s t
  let j := Step.inr (π.reindex .pred) π s t
  ⟨i.comp l, i.comp r, j.comp r, j.comp l⟩

end BSD.P4.Fold

namespace BSD.P4.Graph
open P3.Vol P3.Paired Probe Fold

variable {P : Probe.{u}} [P.Saturated]

structure Verse (J U : Lat P) where
  x : Pair (Lat P) ℤ
  slim : Slim x
  padded : Padded x.blocks
  s : Sums x.R
  seat : J ≅ (s 0).pt
  note : U ⟶ (s 1).pt
  cycle : note ≫ x.blocks.d s 1 = 0

namespace Verse

/-! ### The slots in a roll -/

variable {J U : Lat P} (v : Verse J U)

def parityFrame := Lat.soundstage (v.slim.rolls 1) (v.slim.rolls 0)

def B := Lat.stereo (v.slim.rolls 1) (v.slim.rolls 0)

/-- Swapped slots, so terms in degrees 0 and 1 are identical. -/
def frames : ∀ i : ZMod 2, SumFrame (v.slim.rolls (i-1)) (v.slim.rolls i) v.B :=
  Fin.cases v.parityFrame (Fin.lastCases v.parityFrame.swap (fun i => Fin.elim0 i))

abbrev t : Sums v.slim.rolls := fun i => (v.frames i).bin

def δ (i : ZMod 2) : v.B ⟶ v.B := v.slim.roll.blocks.d v.t i

def π : Shuttle (fun n => (v.s n).pt) (fun _ => v.B) := v.slim.π.terms v.s v.t

def ι : Feed (fun n => (v.s n).pt) (fun _ => v.B) := v.slim.ι.terms v.s v.t

lemma dual : Duality v.π v.ι := v.slim.duality.terms ..

lemma step : Step v.π v.π .suc (v.x.blocks.d v.s) v.δ := v.slim.steps.d ..

@[reassoc] lemma ι_δ (n : ℤ) (i : ZMod 2) (h : (n : ZMod 2) = i) :
    v.ι n i h ≫ v.δ i = v.x.blocks.d v.s n ≫ v.ι _ _ (Offset.suc.follows h) :=
  v.dual.comm v.dual (v.slim.joint.terms v.s v.t) v.step n i h

@[reassoc] lemma δ_sq (i : ZMod 2) : v.δ i ≫ v.δ (i+1) = 0 :=
  v.slim.roll.isDiff.d_sq v.t i

/-- Inclusion of degree zero under the identification with J. -/
def jac : J ⟶ v.B := v.seat.hom ≫ v.ι 0 0 rfl

def rest : v.B ⟶ J := v.π 0 0 rfl ≫ v.seat.inv

@[reassoc] lemma jac_rest : v.jac ≫ v.rest = 𝟙 _ := by
  rw [jac, rest, Category.assoc, ← Category.assoc (v.ι ..), v.dual.same]
  simp

@[reassoc] lemma jac_δ : v.jac ≫ v.δ 0 = 0 := by
  rw [jac, Category.assoc, ι_δ, v.padded.d, zero_comp, comp_zero]

@[reassoc] lemma δ_rest : v.δ 1 ≫ v.rest = 0 := by
  have h : v.x.blocks.d v.s (-1) = 0 :=
    (v.padded.nonneg.zero v.s (-1) (by decide)).eq_of_src _ _
  erw [rest, v.step.comm_assoc (-1) 1 rfl, h, zero_comp, comp_zero]

/-- Marks at degree one carried over to the roll. -/
def chord : U ⟶ v.B := v.note ≫ v.ι 1 1 rfl

@[reassoc] lemma chord_δ : v.chord ≫ v.δ 1 = 0 := by
  erw [chord, Category.assoc, ι_δ, ← Category.assoc, v.cycle, zero_comp]

/-! ### Messages -/

variable {C D : Type*} [Category C] [Category D]

section
variable [Preadditive C] [Preadditive D]
variable (F : Lat P ⥤ C) [F.Additive] (f : F.obj U ≅ F.obj J)

abbrev slot : Sums (fun n => F.obj (v.x.R n)) := fun n => (v.s n).image F

abbrev desk : Sums (fun i => F.obj (v.slim.rolls i)) := fun i => (v.t i).image F

def say : ∀ n, F.obj (v.s n).pt ⟶ F.obj (v.s (n+1)).pt :=
  Function.update (fun n => F.map (v.x.blocks.d v.s n)) 0
    (F.map v.seat.inv ≫ f.inv ≫ F.map v.note)

omit [Preadditive C] [F.Additive] in
lemma say_zero : v.say F f 0 = F.map v.seat.inv ≫ f.inv ≫ F.map v.note :=
  Function.update_self ..

omit [Preadditive C] [F.Additive] in
lemma say_ne (n : ℤ) (h : n ≠ 0) : v.say F f n = F.map (v.x.blocks.d v.s n) :=
  Function.update_of_ne h ..

lemma say_sq (n : ℤ) : v.say F f n ≫ v.say F f (n+1) = 0 := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · exact (F.map_isZero (v.padded.nonneg.zero _ _ h)).eq_of_src _ _
  · erw [say_zero, say_ne _ _ _ _ (by decide), Category.assoc, Category.assoc,
      ← F.map_comp, v.cycle, F.map_zero, comp_zero, comp_zero]
  · rw [say_ne _ _ _ _ h.ne', say_ne _ _ _ _ (by omega), ← F.map_comp, v.x.isDiff.d_sq,
      F.map_zero]

/-- The virtually corrected differential. -/
def echoBack (i : ZMod 2) : F.obj v.B ⟶ F.obj v.B :=
  if i = 0 then F.map (v.δ 0) + F.map v.rest ≫ f.inv ≫ F.map v.chord
  else F.map (v.δ 1)

omit [F.Additive] in
lemma echo_even : v.echoBack F f 0 = F.map (v.δ 0) + F.map v.rest ≫ f.inv ≫ F.map v.chord :=
  rfl

omit [F.Additive] in
lemma echo_odd : v.echoBack F f 1 = F.map (v.δ 1) := rfl

private lemma both (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

lemma echo_sq (i : ZMod 2) : v.echoBack F f i ≫ v.echoBack F f (i+1) = 0 := by
  rcases both i with rfl|rfl
  · erw [echo_even, echo_odd, Preadditive.add_comp,
      ← F.map_comp, v.δ_sq 0, F.map_zero, zero_add, Category.assoc, Category.assoc,
      ← F.map_comp, v.chord_δ, F.map_zero, comp_zero, comp_zero]
  · erw [echo_odd, echo_even, Preadditive.comp_add,
      ← F.map_comp, v.δ_sq 1, F.map_zero, zero_add, ← Category.assoc, ← F.map_comp,
      v.δ_rest, F.map_zero, zero_comp]

lemma send_step : Step (v.π.map F) (v.π.map F) .suc (v.say F f) (v.echoBack F f) := by
  constructor
  intro n i h
  simp only [Shuttle.map, Offset.suc_l, Offset.suc_p]
  rcases both i with rfl|rfl
  · erw [echo_even, Preadditive.add_comp, ← F.map_comp, v.step.comm n 0 h, Category.assoc,
      Category.assoc, ← F.map_comp, chord, Category.assoc v.note]
    by_cases hn : n = 0
    · subst n
      erw [say_zero, v.padded.d, comp_zero, F.map_zero, v.dual.same, Category.comp_id,
        rest, F.map_comp, Category.assoc]
      exact zero_add _
    · erw [say_ne _ _ _ _ hn, v.dual.diff 1 (n+1) 1 rfl (Offset.suc.follows h) (by omega),
        comp_zero, F.map_zero, comp_zero, comp_zero, add_zero, F.map_comp]
  · have hn : n ≠ 0 := by rintro rfl; simp at h
    erw [echo_odd, say_ne _ _ _ _ hn, ← F.map_comp, v.step.comm n 1 h, F.map_comp]

lemma send_steps :
    Steps (v.slim.π.map F) (Blocks.ofD (v.slot F) (v.say F f))
      (Blocks.ofD (v.desk F) (v.echoBack F f)) := by
  have h : (v.slim.π.map F).terms (v.slot F) (v.desk F) = v.π.map F := by
    funext n i h
    exact (BinSum.image_map (v.t i) (v.s n) F _ _).symm
  apply Steps.ofD
  rw [h]
  exact v.send_step F f

@[instance_reducible]
def send : Telex F where
  x := v.x
  slim := v.slim
  loud := Blocks.ofD (v.slot F) (v.say F f)
  coda := Blocks.ofD (v.desk F) (v.echoBack F f)
  loud_ok := Blocks.isDiff_ofD _ _ (v.say_sq F f)
  coda_ok := Blocks.isDiff_ofD _ _ (v.echo_sq F f)
  steps := v.send_steps F f

lemma sent_zero :
    (v.send F f).loud.d (v.slot F) 0 = F.map v.seat.inv ≫ f.inv ≫ F.map v.note :=
  (Blocks.d_ofD ..).trans (v.say_zero F f)

lemma sent_ne (n : ℤ) (h : n ≠ 0) :
    (v.send F f).loud.d (v.slot F) n = F.map (v.x.blocks.d v.s n) :=
  (Blocks.d_ofD ..).trans (v.say_ne F f n h)

lemma sent_reply (i : ZMod 2) : (v.send F f).coda.d (v.desk F) i = v.echoBack F f i :=
  Blocks.d_ofD ..

lemma send_map (G : C ⥤ D) [G.Additive] :
    (v.send F f).map G = v.send (F ⋙ G) (G.mapIso f) := by
  dsimp only [send, Telex.map]
  congr 1
  · rw [Blocks.map_ofD]
    congr 1
    funext n
    by_cases h : n = 0
    · subst n
      erw [say_zero, say_zero, G.map_comp, G.map_comp]
      rfl
    · rw [say_ne _ _ _ n h, say_ne _ _ _ n h]
      rfl
  · rw [Blocks.map_ofD]
    congr 1
    funext i
    rcases both i with rfl|rfl
    · rw [echo_even, echo_even, G.map_add, G.map_comp, G.map_comp]
      rfl
    · rfl

end

variable [Abelian C] (F : Lat P ⥤ C) [F.Additive]

def Rings : Prop :=
  GoodMarks ((v.x.map F).complex' (v.slot F)) (F.map v.note)

abbrev Sonorous : Prop := v.Rings (Lat.toQFunctor P)

lemma send_acyclic_iff (f : F.obj U ≅ F.obj J) :
    (v.send F f).wave.complex.Acyclic ↔ v.Rings F := by
  let K := (v.send F f).wave.complex' (v.slot F)
  let e := (v.send F f).wave.changeSums (std _) (v.slot F)
  have neg (i : ℤ) (hi : i < 0) : IsZero (K.X i) :=
    F.map_isZero (v.padded.nonneg.zero v.s i hi)
  have h : (v.send F f).wave.complex.Acyclic ↔ K.Acyclic :=
    ⟨fun h i => (h i).of_iso e, fun h i => (h i).of_iso e.symm⟩
  rw [h, acyclic_iff_goodMarks K neg]
  refine goodMarks_ext ((F.mapIso v.seat).symm ≪≫ f.symm) (fun _ _ => .refl _) ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, Iso.trans_hom, Category.assoc]
    exact ((Pair.complex'_d ..).trans (v.sent_zero F f)).symm
  · intro i hi
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, Pair.complex'_d]
    exact (((v.send F f).wave.complex'_d (v.slot F) i).trans ((v.sent_ne F f i hi.ne').trans
      (Blocks.map_d ..))).symm

end Verse
end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
