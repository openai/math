module

public import OAI.NumberTheory.Langlands.Ac.Quiver.AbelBasic
public import OAI.NumberTheory.Langlands.SbFactor

public section

namespace OAI.NumberTheory.Langlands.Ac.Quiver

open Function

noncomputable section

variable {C : Ac} [Abel C]

section Pi

variable {ι : Type*} {X Y Z : ι → C} (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i))

private theorem piInj : Injective (Pi.map (fun i => (f i).act)) ↔ ∀ i, (f i).Monic := by
  classical
  refine ⟨fun h i x y hxy => ?_, fun h => Injective.piMap h⟩
  have : (update 0 i x : ∀ j, El (X j)) = (update 0 i y : ∀ j, El (X j)) := h (funext fun j => by
    by_cases e : j = i
    · subst j; simpa using hxy
    · simp [e])
  simpa using congrFun this i

private theorem piSurj : Surjective (Pi.map (fun i => (f i).act)) ↔ ∀ i, (f i).Epic := by
  classical
  refine ⟨fun h i y => ?_, fun h => Surjective.piMap h⟩
  obtain ⟨x,hx⟩ := h (update 0 i y)
  exact ⟨x i, by simpa using congrFun hx i⟩

private theorem piExact :
    (∀ y, Pi.map (fun i => (g i).act) y = 0 ↔ ∃ x, Pi.map (fun i => (f i).act) x = y) ↔
      ∀ i, ExactA (f i) (g i) := by
  classical
  constructor
  · intro h i y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (h (update 0 i y)).mp (funext fun j => by
        by_cases e : j = i
        · subst j; simpa using hy
        · simp [e])
      exact ⟨x i, by simpa using congrFun hx i⟩
    · rintro ⟨x,rfl⟩
      simpa using congrFun ((h _).mpr ⟨update 0 i x, rfl⟩) i
  · intro h y
    constructor
    · intro hy
      choose x hx using fun i => (h i (y i)).mp (congrFun hy i)
      exact ⟨x, funext hx⟩
    · rintro ⟨x,rfl⟩
      exact funext fun i => (h i _).mpr ⟨x i, rfl⟩

end Pi

variable (Q : Ac.Quiver) {X Y Z : Q.cat C}

@[expose] def model (C : Ac) [Abel C] : ModelA (Q.cat C) where
  El X := ∀ i, El (Q.eval i X)
  act f := {
    toFun := Pi.map fun i => ((Q.eval i).map f).act
    map_add' x y := funext fun i => Mor.map_add ((Q.eval i).map f) (x i) (y i)
    map_zero' := funext fun i => Mor.map_zero ((Q.eval i).map f)
  }
  act_aid x := funext fun i => Mor.aid_apply (x i)
  act_seq f g x := funext fun i => Mor.seq_apply ((Q.eval i).map f) ((Q.eval i).map g) (x i)
  act_add f g x := funext fun i => Mor.add_apply ((Q.eval i).map f) ((Q.eval i).map g) (x i)


theorem natural_apply (e : Q.Edge) (f : Mor X Y) (x) :
    Q.arrow e Y ((Q.eval _).map f x) = (Q.eval _).map f (Q.arrow e X x) := by
  rw [← Mor.seq_apply, Q.natural, Mor.seq_apply]

theorem good : (Q.model C).Good where
  faithful {X Y} f g h := Q.ext fun i => Mor.ext fun x => by
    classical
    have hi := congrFun (show Pi.map (fun j => ((Q.eval j).map f).act) (update 0 i x) =
      Pi.map (fun j => ((Q.eval j).map g).act) (update 0 i x) from h _) i
    simpa using hi
  hasKer {X Y} f := by
    let S := fun i => ((Q.eval i).map f).ker
    have h (e) : (Q.arrow e X).Sends (S _) (S _) := by
      intro x (hx : _ = 0)
      change (Q.eval _).map f (Q.arrow e X x) = 0
      rw [← Q.natural_apply, hx, Mor.map_zero]
    let K := Q.obj (fun i => (S i).obj) (fun e => (h e).restrict)
    let i : Mor K X := Q.hom (fun i => (S i).incl) (fun e => (h e).restrict_incl.symm)
    exact ⟨K, i, (piInj (fun i => (S i).incl)).mpr (fun i => (S i).short.monic),
      (piExact (fun i => (S i).incl) (fun i => (Q.eval i).map f)).mpr fun i => Mor.exact_ker _⟩
  hasCoker {X Y} f := by
    let S := fun i => ((Q.eval i).map f).range
    have h (e) : (Q.arrow e Y).Sends (S _) (S _) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨_, (Q.natural_apply e f x).symm⟩
    let T := Q.obj (fun i => (S i).quot) (fun e => (h e).onQuot)
    let p : Mor Y T := Q.hom (fun i => (S i).proj) (fun e => (h e).proj_onQuot)
    exact ⟨T, p, (piSurj (fun i => (S i).proj)).mpr (fun i => (S i).short.epic),
      (piExact (fun i => (Q.eval i).map f) (fun i => (S i).proj)).mpr fun i => Mor.exact_range _⟩
  reflects {X Y} f hf := by
    have h (i) : ((Q.eval i).map f).IsIso := Mor.isIso_iff.mpr
      ⟨(piInj (fun i => (Q.eval i).map f)).mp hf.1 i,
       (piSurj (fun i => (Q.eval i).map f)).mp hf.2 i⟩
    let a : IsoA X Y := Q.iso (fun i => (h i).iso) (fun e => Q.natural e f)
    exact ⟨a.inv, a.hom_inv, a.inv_hom⟩

instance : Abel (Q.cat C) := ⟨Q.model C, Q.good⟩

theorem monic_iff {f : Mor X Y} : f.Monic ↔ ∀ i, ((Q.eval i).map f).Monic :=
  piInj (fun i => (Q.eval i).map f)

theorem epic_iff {f : Mor X Y} : f.Epic ↔ ∀ i, ((Q.eval i).map f).Epic :=
  piSurj (fun i => (Q.eval i).map f)

theorem exact_iff {f : Mor X Y} {g : Mor Y Z} :
    ExactA f g ↔ ∀ i, ExactA ((Q.eval i).map f) ((Q.eval i).map g) :=
  piExact (fun i => (Q.eval i).map f) (fun i => (Q.eval i).map g)

theorem short_iff {f : Mor X Y} {g : Mor Y Z} :
    ShortExactA f g ↔ ∀ i, ShortExactA ((Q.eval i).map f) ((Q.eval i).map g) :=
  ⟨fun h i => ⟨Q.monic_iff.mp h.monic i, Q.exact_iff.mp h.exact i, Q.epic_iff.mp h.epic i⟩,
   fun h => ⟨Q.monic_iff.mpr fun i => (h i).monic,
     Q.exact_iff.mpr fun i => (h i).exact, Q.epic_iff.mpr fun i => (h i).epic⟩⟩

theorem iso_iff {f : Mor X Y} : f.IsIso ↔ ∀ i, ((Q.eval i).map f).IsIso := by
  simp only [Mor.isIso_iff, Q.monic_iff, Q.epic_iff, forall_and]

theorem eval_exact (i) : (Q.eval (C := C) i).Exact :=
  fun _ _ _ _ _ h => Q.short_iff.mp h i

theorem const_exact : (Q.const C).Exact :=
  fun _ _ _ _ _ h => Q.short_iff.mpr fun _ => h

theorem map_exact {D : Ac} [Abel D] {F : AF C D} (hF : F.Exact) : (Q.map F).Exact :=
  fun _ _ _ _ _ h => Q.short_iff.mpr fun i => hF (Q.short_iff.mp h i)

end
end OAI.NumberTheory.Langlands.Ac.Quiver
