module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.TailInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Refill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Archive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum

/-!
# Lifted kernel system

Renewal by reflection, and realization functor to the actual
analytic system on the subquotient.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P4 Invariant OpenPort Rope Depth P3.Vol FlagBan

section
variable {P : BSD.Probe} [P.Saturated] {X Y : PMCat (FlagBan ℝ P)} {f : X ⟶ Y}

private theorem nz_pmU {i j} (h : f.mat i j ≠ 0) :
    ((pmU ℝ P).map f).mat i j ≠ 0 := by
  intro e; apply h; funext n
  exact (U ℝ P).map_injective (congrFun e n)

private theorem nondec_pmU (h : ((pmU ℝ P).map f).mat.Nondec) : f.mat.Nondec := by
  intro i j e; exact h (nz_pmU e)

private theorem push_pmU {r c} (h : Push r c ((pmU ℝ P).map f).mat) : Push r c f.mat :=
  fun i j e => h i j (nz_pmU e)

theorem prefix_pmU {n : ℕ} {g : X ⟶ X}
    (h : ((pmU ℝ P).map g).mat =
      Mat.diag (fun i => if (X.seq.d i).natAbs ≤ n then 𝟙 _ else 0)) :
    g.mat = Mat.diag (fun i => if (X.seq.d i).natAbs ≤ n then 𝟙 _ else 0) := by
  ext i j : 1
  have e := congrFun (congrFun (congrArg Mat.ent h) i) j
  by_cases eq : i = j
  · subst j
    rw [Mat.diag_self] at e ⊢
    split_ifs at e ⊢ <;> funext k <;> cases k
    all_goals exact (U ℝ P).map_injective (congrFun e _)
  rw [Mat.diag_ne _ eq] at e ⊢
  funext k; exact (U ℝ P).map_injective (congrFun e k)
end

section
variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)

abbrev route : P3.Stars.Renaming (short P₀) (home B S hs).domain :=
  B.route le_rfl

abbrev locate (a : Test P₀) : (home B S hs).Test :=
  a.rename (route B S hs)

abbrev stepAt {a b} (e : Step P₀ a b) :
    (home B S hs).Step (locate B S hs a) (locate B S hs b) :=
  (Pond.ropeStep () rfl e).rename (route B S hs)

private theorem step_lo {a b} (e : Step P₀ a b) :
    (stepAt B S hs e).lo = e.lo := by
  rw [stepAt,Pond.Step.rename_lo]; rfl

end

variable {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    {p : Nat.Primes} (hp : p ∉ S) (Y : Entries S)

/-- Lifted kernel at a test. -/
abbrev wetK (p : Nat.Primes) (Y : Entries S) (a : (home B S hs).Test) :=
  slotPM d (colK (home B S hs) p Y a)

abbrev wetStep {a b} (e : (home B S hs).Step a b) :
    wetK d S hs p Y a ⟶ wetK d S hs p Y b :=
  ((pmK_ink (home B S hs) hp Y e).pres d).lift

/-- Flag-valued local system in short geometry. -/
@[instance_reducible]
def localLift : Sys P₀ (PMCat (FlagBan ℝ B.R.sat)) where
  obj a := wetK d S hs p Y (locate B S hs a)
  arr h := wetStep d S hs hp Y (stepAt B S hs (.arr h))
  inv h := wetStep d S hs hp Y (stepAt B S hs (.inv _ h))
  direct h := wetStep d S hs hp Y (stepAt B S hs (.direct _ h))
  branch h := wetStep d S hs hp Y (stepAt B S hs (.branch _ _ _ h))
  cut _ s := ((pmK_cut_ink (home B S hs) hp Y _ (renameSector (route B S hs).e s)).pres d).lift

theorem localLift_U :
    (localLift d S hs hp Y).map (pmU ℝ B.R.sat) =
      (shortFleet B S hs).bridge.sys ((home B S hs).pmK hp Y) := rfl

theorem localLift_step {a b} (e : Step P₀ a b) :
    (localLift d S hs hp Y).step e = wetStep d S hs hp Y (stepAt B S hs e) := by cases e <;> rfl

private theorem localLift_split {a b : Test P₀} (h : a.Shrink b) :
    ∃ f, f.mat.Nondec ∧ f ≫ (localLift d S hs hp Y).arr h.le = 𝟙 _ := by
  obtain ⟨e,r,s⟩ := pmK_shrink (home B S hs) hp Y (h.rename (route B S hs))
  refine ⟨(r.pres d).lift,nondec_pmU s,(pmU ℝ B.R.sat).map_injective ?_⟩
  rw [Functor.map_comp,(pmU ℝ B.R.sat).map_id]
  exact e.id

theorem local_renewable : Renewable (localLift d S hs hp Y) where
  laws := .of_map (pmU ℝ B.R.sat) ((((home B S hs).pmK_laws hp Y).rename _).rope () rfl)
  pushes := {
    nonneg a := (home B S hs).pmK_nonneg hp Y (locate B S hs a)
    chute W hw := by
      obtain ⟨q, hq, g⟩ := (home B S hs).pmK_rise hp Y hw
      refine ⟨q, hq, fun {a b} e w => ?_⟩
      have eq : q * e.changes =
          if (locate B S hs a).center = (locate B S hs b).center then 0 else q := by
        simp [locate, Step.changes]
      rw [eq, localLift_step,← step_lo B S hs e]
      apply push_pmU
      exact g (stepAt B S hs e) (by simpa [locate] using w)
  }
  cut a s := by
    apply nondec_pmU
    exact (home B S hs).pmK_cut_nondec hp Y (locate B S hs a) _
  split := fun h => localLift_split d S hs hp Y h

@[instance_reducible]
def localCoeff {Y Z : Entries S} (f : Y ⟶ Z) :
    localLift d S hs hp Y ⟶ localLift d S hs hp Z where
  app a := ((pmKCoeff_ink (home B S hs) hp f (locate B S hs a)).pres d).lift
  naturality e := by
    rw [localLift_step,localLift_step]
    apply (pmU ℝ B.R.sat).map_injective
    rw [Functor.map_comp,Functor.map_comp]
    exact ((home B S hs).pmKCoeff hp f).naturality (stepAt B S hs e)

theorem local_respectful (f : Y ⟶ Y) : Respectful (localCoeff d S hs hp f) := by
  intro a; apply nondec_pmU
  exact (home B S hs).pmKCoeff_nondec hp f (locate B S hs a)

lemma localCoeff_id (a) : (localCoeff d S hs hp (𝟙 Y)).app a = 𝟙 _ := by
  apply (pmU ℝ B.R.sat).map_injective
  rw [(pmU ℝ B.R.sat).map_id]
  exact congrArg (fun f => Pond.Hom.app f (locate B S hs a)) (((home B S hs).pmKs hp).map_id Y)

variable {Y} {Z W : Entries S}

lemma localCoeff_comp (f : Y ⟶ Z) (g : Z ⟶ W) (a) :
    (localCoeff d S hs hp (f ≫ g)).app a =
      (localCoeff d S hs hp f).app a ≫ (localCoeff d S hs hp g).app a := by
  apply (pmU ℝ B.R.sat).map_injective
  rw [Functor.map_comp]
  exact congrArg (fun f => Pond.Hom.app f (locate B S hs a)) (((home B S hs).pmKs hp).map_comp f g)

lemma localCoeff_add (f g : Y ⟶ Z) (a) :
    (localCoeff d S hs hp (f + g)).app a =
      (localCoeff d S hs hp f).app a + (localCoeff d S hs hp g).app a := by
  apply (pmU ℝ B.R.sat).map_injective
  rw [(pmU ℝ B.R.sat).map_add]
  exact congrArg (fun f => Pond.Hom.app f (locate B S hs a))
    (((home B S hs).pmKs hp).map_add (f := f) (g := g))

theorem local_split (Y : Entries S) : (localLift d S hs hp Y).Split := by
  intro a b h
  obtain ⟨_,_,w⟩ := (local_renewable d S hs hp Y).split h
  exact .mk' ⟨_,w⟩

end BSD.P5.Delta

end

/-!
# Local pair

Whole-star recurrence from the lifted local system, after
complexifying and passing to the invariant subquotient.
On the level of germ cochains this pair represents the formal face
cochains via the usual P4 projection. So we don't need a compression
of finite width here.
-/

@[expose] public noncomputable section

namespace BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory Limits P4 Rope OpenPort Invariant P3.Vol FlagBan Depth P3.Paired

section
variable {E C : Type*} [Category* E] [Preadditive E] [Category* C] [Preadditive C]
    {P : Config} {s : Script P} {sys : E → Sys P C}

@[instance_reducible]
def rawFunctor (r : ∀ Y, s.Raw (sys Y))
    (coeff : ∀ {Y Z}, (Y ⟶ Z) → (sys Y ⟶ sys Z))
    (hid : ∀ Y a, (coeff (𝟙 Y)).app a = 𝟙 _)
    (hcomp : ∀ {Y Z W} (f : Y ⟶ Z) (g : Z ⟶ W) a,
      (coeff (f ≫ g)).app a = (coeff f).app a ≫ (coeff g).app a)
    (hadd : ∀ {Y Z} (f g : Y ⟶ Z) a,
      (coeff (f + g)).app a = (coeff f).app a + (coeff g).app a) :
    E ⥤+ Pair C ℤ :=
  ⟨{ obj Y := (r Y).pair
     map f := (r _).arrow (r _) (coeff f)
     map_id Y := by
       rw [show coeff (𝟙 Y) = 𝟙 _ from Sys.hom_ext (hid Y),(r Y).arrow_id]
     map_comp f g := by
       rw [show coeff (f ≫ g) = coeff f ≫ coeff g from Sys.hom_ext (hcomp f g),
         Script.Raw.arrow_arrow] },
    ⟨fun {Y Z f g} => by
      dsimp
      refine (r Y).arrow_ext _ (fun n i => ?_)
      rw [((r Y).inter ..).give,Pair.add_f,Preadditive.comp_add,((r Y).inter ..).give,
        ((r Y).inter ..).give,hadd,Preadditive.add_comp]⟩⟩
end

/-- Functor on entire propagators. -/
abbrev onward (B : Basin) := entComplexify B.R.sat ⋙ entQ ℂ B.R.sat

/-- Realize on complexified subquotient. -/
abbrev sky (B : Basin) := PMCat.entire _ ⋙ onward B

attribute [local irreducible] FlagBan.instPreadditive

variable {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    {p : Nat.Primes} (hp : p ∉ S) (Y : Entries S)

abbrev tail := (localLift d S hs hp Y).map (sky B)
abbrev tailCoeff {Y Z : Entries S} (f : Y ⟶ Z) := (localCoeff d S hs hp f).map (sky B)

lemma tail_laws : (tail d S hs hp Y).Laws := (local_renewable d S hs hp Y).laws.map _
lemma tail_split : (tail d S hs hp Y).Split := (local_split d S hs hp Y).map _

@[instance_reducible]
def tailRaw : (program P₀).Raw (tail d S hs hp Y) :=
  (program_sound (tail_laws d S hs hp Y) (tail_split d S hs hp Y)).raw

@[instance_reducible]
def localPairImpl : Entries S ⥤+ Pair (EntCat (Ban ℂ B.R.sat)) ℤ :=
  rawFunctor (tailRaw d S hs hp) (tailCoeff d S hs hp)
    (fun Y a => by
      change (sky B).map _ = _; rw [localCoeff_id,(sky B).map_id]; rfl)
    (fun f g a => by
      change (sky B).map _ = _; rw [localCoeff_comp,(sky B).map_comp]; rfl)
    (fun f g a => by
      change (sky B).map _ = _; rw [localCoeff_add,(sky B).map_add]; rfl)

end BSD.P5.Delta

end
end OAI.NumberTheory.BirchSwinnertonDyer
