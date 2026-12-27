module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinLane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sys.Base

/-! # Arithmetic recurrence -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open Rope Shore P3.Paired Limits

variable {S : Set Nat.Primes}

lemma Guarded.spaced5 (x : Guarded S) : Spaced (5 * P₀.T) S :=
  x.spaced.mono (by rw [P₀.T_eq]; nlinarith [T₀_large])

namespace Basin

variable (B : Basin) (Y : Primary)

/-- Label for rope removals. -/
@[instance_reducible] def rudder : Paddle B.R.b :=
  ⟨P₀.F, .infinite (), by rw [B.width]; exact P₀.lt_mass⟩

lemma rudder_allowed : B.rudder.Allowed S :=
  fun _ e => by cases e

/-- Actual arithmetic star system for the fixed-window recurrence. -/
abbrev rope : Sys P₀ (Shore B.R) :=
  ((B.pond Y).rename (B.toStars (short P₀))).rope B.rudder rfl

lemma rope_laws : (B.rope Y).Laws :=
  ((B.pond_laws Y).rename _).rope _ _

lemma rope_crest {a b : Test P₀} (h : a.Shrink b) :
    ((B.rope Y).arr h.le).Crest :=
  B.pond_crest Y (h.rename _)

lemma rope_betti_split : ((B.rope Y).map (betti _)).Split :=
  fun _ _ h => (B.rope_crest Y h).betti

theorem sound : (program P₀).Sound (B.rope Y) :=
  .of_map (betti _) (program_sound ((B.rope_laws Y).map _) (B.rope_betti_split Y))

theorem pulse : (program P₀).Pulse (B.rope Y) :=
  .of_map (betti _) (program_local_pulse ((B.rope_laws Y).map _) (B.rope_betti_split Y))

/-- Coordinates on lanes. -/
@[instance_reducible]
def lines : Lines (B.rope Y) (B.lane Y) where
  give _ i := (B.give D₀ Y i).carry
  take _ i := (B.take D₀ Y i).carry

@[reassoc] lemma weight_residual (v) (n) (i : Center n) :
    (B.weight D₀ Y v (.cell n i)).carry ≫ (B.rope Y).residual 0 n i =
      (B.rope Y).residual 0 n i := by
  let W := B.wheel D₀ Y v
  let F := Calm.carry B.R
  change F.map (W.weight _) ≫ _ = _
  rw [W.map_weight]
  have e := (W.map F).weight_residual (B.rope_laws Y) (fun a => 𝟙 _) ?_ n i
  · simpa only [Category.id_comp] using e
  intro a b j h
  rw [Category.id_comp,Category.comp_id]
  exact (B.pond_arr_fixed Y (B.graft D₀ h).le (B.graft D₀ h).center.symm).symm

theorem lines_fit : (B.lines Y).Fits where
  diag n i := by
    dsimp only [lines]
    rw [← Category.assoc,← Calm.comp_carry,give_take,Sys.active,weight_residual_assoc]
  off h := by
    dsimp only [lines]
    rw [← Category.assoc,← Calm.comp_carry,give_take_ne _ _ _ h,Calm.zero_carry,zero_comp]

/-- Paired complex over arithmetic meromorphic arrows. -/
@[instance_reducible] def pair : Pair (Shore B.R) ℤ :=
  (B.sound Y).pair (B.lines_fit Y)

theorem realizes : (program P₀).Realizes (B.pair Y) (B.lines Y) :=
  (B.sound Y).realizes (B.lines_fit Y)

/-- Perturbation blocks. -/
abbrev delta (t : Tag) (n : ℤ) : B.lane Y n ⟶ B.lane Y (t.dst n) :=
  ((B.pair Y).blocks - Blocks.basic _).get t n


theorem delta_eq (t n) :
    B.delta Y t n =
      ∑ i, ∑ j, (B.take D₀ Y i).carry ≫
        (B.rope Y).run ((program P₀).delta t n) i j ≫
        (B.give D₀ Y j).carry := by
  rw [delta,(B.realizes Y).blocks,Script.blocks,add_sub_cancel_left,Script.perturbation_get]
  rfl

theorem lane_zero (n) (h : n ≤ 0) : IsZero (B.lane Y n) :=
  (Calm.carry _).map_isZero (B.hub_zero D₀ Y n h)

variable {Y} {Z : Primary}

/-- Coefficient on rope. -/
abbrev ropeCoeff (f : Y ⟶ Z) : B.rope Y ⟶ B.rope Z :=
  ((B.pondCoeff f).rename _).rope ..

/-- Coefficient on lanes. -/
abbrev laneCoeff (f : Y ⟶ Z) (n) : B.lane Y n ⟶ B.lane Z n :=
  (B.hubCoeff D₀ f n).carry


lemma lines_inter (f : Y ⟶ Z) :
    (B.lines Y).Inter (B.lines Z) (B.ropeCoeff f) (B.laneCoeff f) where
  give n i := by
    have h := congrArg Calm.Hom.carry (B.give_coeff D₀ f i)
    rw [Calm.comp_carry,Calm.comp_carry] at h
    exact h
  take n i := by
    have h := congrArg Calm.Hom.carry (B.coeff_take D₀ f i).symm
    rw [Calm.comp_carry,Calm.comp_carry] at h
    exact h

@[instance_reducible] def pairs : Primary ⥤ Pair (Shore B.R) ℤ where
  obj := B.pair
  map f := (B.realizes _).hom (B.realizes _) (B.lines_inter f)
  map_id Y := by
    ext n : 2
    change B.laneCoeff (𝟙 Y) n = 𝟙 _
    rw [laneCoeff,hubCoeff_id,Calm.id_carry]
  map_comp f g := by
    ext n : 2
    change B.laneCoeff (f ≫ g) n = B.laneCoeff f n ≫ B.laneCoeff g n
    rw [laneCoeff,hubCoeff_comp,Calm.comp_carry]

instance : (B.pairs).Additive where
  map_add {Y Z} f g := by
    ext n : 2
    change B.laneCoeff (f+g) n = B.laneCoeff f n + B.laneCoeff g n
    rw [laneCoeff,hubCoeff_add,Calm.add_carry]

variable (x : Guarded S) (y : Entry S Y)

/-- Restricted arithmetic star recurrence. -/
abbrev rrope (x : Guarded S) (y : Entry S Y) : Sys P₀ (Restrict B.R S) :=
  ((B.shortPond (fun _ : Unit => B.rudder) x.spaced5 (fun _ => B.rudder_allowed) y).rename
    (B.route le_rfl)).rope () rfl

lemma rrope_forget :
    (B.rrope x y).map (Restrict.forget _ _) = B.rope Y := rfl

lemma rrope_laws : (B.rrope x y).Laws :=
  ((B.shortPond_laws _ x.spaced5 _ y).rename _).rope ..

theorem rsound : (program P₀).Sound (B.rrope x y) :=
  .of_map (Restrict.forget _ _) (B.sound Y)

theorem rpulse : (program P₀).Pulse (B.rrope x y) :=
  .of_map (Restrict.forget _ _) (B.pulse Y)

lemma rrope_crest {a b : Test P₀} (h : a.Shrink b) :
    ((B.rrope x y).arr h.le).under.Crest :=
  B.rope_crest Y h


lemma give_in (D : Design) (Y : Primary) {n} (i : Center n) :
    (B.give D Y i).carry.In S :=
  (B.fits_give D Y i).strict_in

lemma take_in (D : Design) (Y : Primary) {n} (i : Center n) :
    (B.take D Y i).carry.In S := by
  refine (B.fits_take D Y i).carry_in (fun p _ => ?_)
  simp [Design.bill]

@[instance_reducible] def rlines (x : Guarded S) (y : Entry S Y) :
    Lines (B.rrope x y) (fun n => (B.lane Y n).restrict S) where
  give _ i := (B.give_in D₀ Y i).restrict
  take _ i := (B.take_in D₀ Y i).restrict

lemma rlines_forget :
    (B.rlines x y).map (Restrict.forget _ _) = B.lines Y := rfl

end Basin

namespace Rope.Lines.Fits
variable {C : Type*} {D : Type*} [Category* C] [Category* D]
variable [Preadditive C] [Preadditive D] {P : Config}
variable {X : Sys P C} {Y : ℤ → C} {L : Lines X Y}

lemma of_map (F : C ⥤ D) [F.Additive] [F.Faithful] (h : (L.map F).Fits) :
    L.Fits where
  diag n i := by
    apply F.map_injective
    rw [F.map_comp,F.map_comp,X.map_active]
    exact h.diag ..
  off e := by
    apply F.map_injective
    rw [F.map_comp,F.map_comp,X.map_active,F.map_zero]
    exact h.off e
end Rope.Lines.Fits


namespace Shore.Restrict
variable {R : P2.Realization} {X : ℤ → Shore R}

/-- Lift blocks. -/
@[instance_reducible] def blocks (d : Blocks X) (h : ∀ t n, (d.get t n).In S) :
    Blocks (fun n => (X n).restrict S) :=
  .of fun t n => (h t n).restrict

lemma blocks_forget (d : Blocks X) (h : ∀ t n, (d.get t n).In S) :
    (blocks d h).map (forget R S) = d := rfl

variable {Y : ℤ → Restrict R S}

lemma get_under (d : Blocks Y) (t n) :
    (d.get t n).under = (d.map (forget R S)).get t n := by
  cases t <;> rfl

lemma blocks_ext {a b : Blocks Y}
    (e : a.map (forget R S) = b.map (forget R S)) : a = b :=
  Blocks.get_ext fun t n => ext (by rw [get_under,get_under,e])


lemma of_blocks (d : Blocks Y) (t n) : ((d.map (forget R S)).get t n).In S := by
  rw [← get_under]
  exact (d.get t n).mem

end Shore.Restrict

namespace Basin

variable (B : Basin) {Y Z : Primary} (x : Guarded S) (y : Entry S Y)

lemma rlines_fit : (B.rlines x y).Fits :=
  .of_map (Restrict.forget _ _) (B.lines_fit Y)

lemma rblocks_forget :
    ((program P₀).blocks (B.rlines x y)).map (Restrict.forget _ _) = (B.pair Y).blocks :=
  Script.map_blocks ..

include x y in
lemma blocks_in (t n) : ((B.pair Y).blocks.get t n).In S := by
  rw [← B.rblocks_forget x y]
  exact Restrict.of_blocks _ _ _

/-- Actual restricted pairing. -/
@[instance_reducible]
def enter (x : Guarded S) (y : Entry S Y) : Pair (Restrict B.R S) ℤ where
  R n := (B.lane Y n).restrict S
  blocks := Restrict.blocks _ (B.blocks_in x y)
  isDiff := (isDiff_map_iff (Restrict.forget _ _)).mp (B.pair Y).isDiff

lemma enter_forget :
    (B.enter x y).map (Restrict.forget _ _) = B.pair Y :=
  rfl

theorem enter_realizes : (program P₀).Realizes (B.enter x y) (B.rlines x y) where
  fits := B.rlines_fit x y
  blocks := Restrict.blocks_ext (B.rblocks_forget x y).symm

lemma enter_get (t n) :
    ((B.enter x y).blocks.get t n).under = (B.pair Y).blocks.get t n :=
  Restrict.get_under ..

lemma enter_delta (t n) :
    (((B.enter x y).blocks - Blocks.basic _).get t n).under = B.delta Y t n := by
  rw [Restrict.get_under,Blocks.map_sub,Blocks.map_basic]
  rfl

include x y in
theorem delta_in (t n) : (B.delta Y t n).In S := by
  rw [← B.enter_delta x y]
  exact Restrict.Hom.mem _

lemma enter_zero (n) (h : n ≤ 0) : IsZero ((B.enter x y).R n) := by
  rw [IsZero.iff_id_eq_zero]
  exact Restrict.ext ((B.lane_zero Y n h).eq_of_src ..)


abbrev rropeCoeff (x : Guarded S) (y : Entry S Y) (z : Entry S Z) (f : Y ⟶ Z) :
    B.rrope x y ⟶ B.rrope x z :=
  ((B.shortCoeff _ _ _ y z f).rename _).rope ..

lemma laneCoeff_in (f : Y ⟶ Z) (n) : (B.laneCoeff f n).In S :=
  (B.fits_hubCoeff D₀ f n).strict_in

lemma rlines_inter (z : Entry S Z) (f : Y ⟶ Z) :
    (B.rlines x y).Inter (B.rlines x z) (B.rropeCoeff x y z f)
      (fun n => (B.laneCoeff_in f n).restrict) where
  give n i := Restrict.ext ((B.lines_inter f).give n i)
  take n i := Restrict.ext ((B.lines_inter f).take n i)


@[instance_reducible]
def enters (x : Guarded S) : Entries S ⥤ Pair (Restrict B.R S) ℤ where
  obj Y := B.enter x Y.2
  map f := (B.enter_realizes x _).hom (B.enter_realizes x _)
    (B.rlines_inter x _ _ f.hom)

  map_id Y := by
    ext n : 2
    exact Restrict.ext (congrArg (fun t => t.f n) (B.pairs.map_id Y.1))
  map_comp f g := by
    ext n : 2
    exact Restrict.ext (congrArg (fun t => t.f n) (B.pairs.map_comp f.hom g.hom))

lemma enter_widen {T} (e : S ⊆ T) :
    (B.enter x y).map (Restrict.widen _ e) = B.enter (x.subset e) (y.subset e) :=
  rfl

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
