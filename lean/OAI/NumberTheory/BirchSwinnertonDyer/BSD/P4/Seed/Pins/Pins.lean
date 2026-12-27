module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LagoonAct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dawn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Skin
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections

/-!
# Heavy seam vanishing, in the sky

The slot at a pair of window pins. Pin masks are written as the
sky action of indicator coefficients. At leg zero, increase by
a heavy seam dies after applying the two masks, by comparison
with the pond.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Pins

open _root_.CategoryTheory CategoryTheory Category Limits SharedCat P2 P3 Patch _root_.MeasureTheory MeasureTheory
open LegTwist Sense

variable {R : Realization} [R.World] {p : Nat.Primes}


variable (S : Sense R p Bool) (d b : NNReal)

abbrev duo (p) (d b : NNReal) : List (Cut (SBase p Bool)) :=
  [physPin p false d,physPin p true b]
abbrev pair (p) (d b : NNReal) := shallow (duo p d b)

lemma pair_eq : pair p d b = [STw.width p false d, STw.width p true b] := rfl

lemma dieX : S.Killed (pair p d b) (STw.width p false d) :=
  S.killed List.mem_cons_self

lemma dieY : S.Killed (pair p d b) (STw.width p true b) :=
  S.killed (List.mem_cons_of_mem _ List.mem_cons_self)

lemma moored (i) : S.Moored (pair p d b) i := by
  cases i
  · exact (dieX S d b).moored_width
  · exact (dieY S d b).moored_width

lemma dawn : S.Dawn (duo p d b) (Function.Embedding.refl Bool) :=
  fun i => (moored S d b i).pondNil


abbrev slot := S.slot 1 (pair p d b)

abbrev spray (i : Bool) (J : Skin p) : slot S d b ⟶ slot S d b :=
  let act (ps : List (Cut (STw p Bool))) (h : S.Moored ps i) : S.slot 1 ps ⟶ S.slot 1 ps :=
    (S.sky 1).act i (h.live 1) (Mist.red p S.n (coin J))
  act (pair p d b) (moored S d b i)

abbrev dial (i : Bool) (J : Skin p) : Set (Bool → Phase p) :=
  (fun z => z i) ⁻¹' J.1

lemma meas (i : Bool) (J : Skin p) : MeasurableSet (dial i J) :=
  J.2.preimage (by fun_prop)

lemma red_coin (J : Skin p) (n) : Mist.red p n (coin J) =
    (1 : SimpleFunc (Phase p) (WInt p n)).restrict J.1 := by
  ext θ
  rw [Mist.red_apply,coin_apply,SimpleFunc.restrict_apply _ J.2]
  split <;> simp_all

abbrev mask (t) := (dawn S d b).mask t

abbrev wheel (t) := S.lagoonAt (duo p d b) t

lemma slot_mask (i : Bool) (J : Skin p) (t) :
    (mask S d b t).cut (dial i J) ≫ (wheel S d b t).hom =
      (wheel S d b t).hom ≫ (spray S d b i J).app (plain t) := by
  rw [mask,(dawn S d b).mask_cut,dial,S.phaseActs.joint_event _ i J.2,
    ← S.phaseActs.act_indicator _ J.2,← red_coin]
  exact S.pondAct_lagoon (moored S d b i) t _


variable (J K : Skin p)

abbrev hit (t) :=
  (spray S d b false J).app t ≫ (spray S d b true K).app t

lemma slot_hit (t) :
    (mask S d b t).cut (dial false J ∩ dial true K) ≫ (wheel S d b t).hom =
      (wheel S d b t).hom ≫ hit S d b J K (plain t) := by
  rw [MCut.inter _ (meas ..) (meas ..),assoc,slot_mask,← assoc, slot_mask,assoc]

variable (E : Cut Seam) (hc : E.val.Compact)
    (heavy : ∀ z : PhasePair p, z.1 ∈ J.1 → z.2 ∈ K.1 → E.val.Heavy d b z)
include hc heavy

omit hc heavy in
private lemma transport {T C : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    [Category* C] [HasZeroMorphisms C] {F : T ⥤ C} {t r : T} {f : F.obj t ⟶ F.obj t} {q : Cut T}
    (z : QSlot.inc F q t ≫ f = 0)
    (e : t = r + q.val) (l : r ≤ t) :
    F.map (homOfLE l) ≫ f = 0 := by
  obtain rfl : r = t - q.val := eq_sub_iff_add_eq.mpr e.symm
  exact z

lemma stopped (t r : SBase p Bool) (e : t = r + Twist.pair false true E.val) (l : r ≤ t) :
    (S.pond (duo p d b)).map (homOfLE l) ≫
      (mask S d b t).cut (dial false J ∩ dial true K) = 0 := by
  have z := (dawn S d b).redundant (E := E) (c := d) (d := b) (x := false) (y := true) (by decide) hc
    (Killed.pond (dieX S d b)) (Killed.pond (dieY S d b))
    ((meas false J).inter (meas true K))
    (fun _ h => heavy _ h.1 h.2) t
  exact transport z e l


omit hc heavy in
private lemma diag {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y X' Y' : C}
    {u : X ⟶ Y} {u' : X' ⟶ Y'} {v : Y ⟶ Y} {v' : Y' ⟶ Y'}
    {x : X ≅ X'} {y : Y ≅ Y'}
    (a : u ≫ y.hom = x.hom ≫ u') (b : v ≫ y.hom = y.hom ≫ v')
    (z : u ≫ v = 0) : u' ≫ v' = 0 := by
  rw [← cancel_epi x.hom, ← assoc, ← a,assoc,← b,← assoc,z,zero_comp,comp_zero]

lemma stays (t r : SBase p Bool) (e : t = r + Twist.pair false true E.val) (l : r ≤ t) :
    (slot S d b).map (homOfLE (show plain r ≤ (plain t : STw p Bool) from plain.monotone' l)) ≫ hit S d b J K (plain t) = 0 := by
  have h := diag (S.map_lagoon (duo p d b) (homOfLE l)) (slot_hit S d b J K t)
    (stopped S d b J K E hc heavy _ _ e l)
  exact h


omit hc heavy in
lemma zero_leg {t : STw p Bool} (h : t.leg = 0) :
    ∃ a, t = plain a := ⟨t.twist, LegTwist.ext rfl h⟩

lemma stop {t r : STw p Bool}
    (e : t = r + LegTwist.pair false true E.val) (l : r ≤ t) (h : t.leg = 0) :
    (slot S d b).map (homOfLE l) ≫ hit S d b J K t = 0 := by
  have g : r.leg = 0 := by simpa [e] using h
  obtain ⟨r,rfl⟩ := zero_leg g
  obtain ⟨t,rfl⟩ := zero_leg h
  exact stays S d b J K E hc heavy t r (congrArg LegTwist.twist e) l.1


abbrev project (t) :=
  (Γmap (spray S d b false J)).app t ≫ (Γmap (spray S d b true K)).app t

lemma vanishes {t r : STw p Bool}
    (e : t = r + LegTwist.pair false true E.val) (l : r ≤ t) (h : t.leg = 0) :
    (Γ (slot S d b)).map (homOfLE l) ≫ project S d b J K t = 0 := by
  have a := congrArg (sections _ _).map (stop S d b J K E hc heavy e l h)
  rw [hit,Functor.map_comp,Functor.map_comp,Functor.map_zero] at a
  exact a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Pins
