module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Breath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers

/-!
# Jets down the tower

At one face, the decreasing jet filtration has two limits:
zero inside actual objects and the depth kernel inside pro-objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars
open Common P4 Raw Formal
open scoped Formal.Lengths
open Push Beach

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

open Opposite

section

variable {A : Type*} [Category* A]

lemma intersection {L K : A} (k : K ⟶ L) [Mono k] (X : Track A)
    (u : ∀ n, X.obj n ⟶ L) [∀ n, Mono (u n)]
    (e : ∀ n, X.step n ≫ u n = u (n+1))
    (h : ∀ {P} (b : P ⟶ L), Feeds k b ↔ ∀ n, Feeds (u n) b)
    (t : ∀ P, X.Test P) :
    ∃ i : X.apex ≅ K, ∀ n, i.hom ≫ k = X.stem n ≫ u n := by
  let w := X.stem 0 ≫ u 0
  have ju (n) : X.stem n ≫ u n = w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← e,← Category.assoc,X.comm,ih]
  obtain ⟨f,a⟩ := (h w).mpr fun n => ⟨_,ju n⟩
  choose v c using (h k).mp ⟨𝟙 _,Category.id_comp _⟩
  have l n : v (n+1) ≫ X.step n = v n :=
    (cancel_mono (u n)).mp (by rw [Category.assoc,e,c,c])
  obtain ⟨g,d,_⟩ := t _ v l
  refine ⟨⟨f,g,?_,?_⟩,fun n => a.trans (ju n).symm⟩
  · refine (t _ X.stem X.comm).unique (fun n => (cancel_mono (u n)).mp ?_)
      (fun _ => Category.id_comp _)
    rw [Category.assoc f, d, Category.assoc, c,a,ju]
  · apply (cancel_mono k).mp
    rw [Category.assoc, a, ← ju 0, ← Category.assoc,d,c,Category.id_comp]

end

abbrev shelf (C : Context) : Book C ⥤ PIP C := Ind.yoneda ⋙ Pro.const

variable (v : Place ℚ) (a : Sky C S)
abbrev stageJet (d : WithTop ℝ) := (tide D M v).J a d
open scoped ZeroObject

variable {z : ℕ → WithTop ℝ}

def surface (hz : Monotone z) : Track (PIP C) where
  obj n := stageJet D M v a (z n)
  step n := Subobject.ofLE _ _ ((tide D M v).anti a (hz (Nat.le_succ n)))
  apex := stageJet D M v a ⊤
  stem _ := Subobject.ofLE _ _ ((tide D M v).anti a le_top)
  comm _ := Subobject.ofLE_comp_ofLE _ _ _ _ _

def erode (hz : Monotone z) : Track (PIP C) where
  obj := (surface D M v a hz).obj
  step := (surface D M v a hz).step
  apex := 0
  stem _ := 0
  comm _ := zero_comp ..

def into (d : WithTop ℝ) :
    (stageJet D M v a d : PIP C) ⟶ (guests C).obj (band D M v a).L :=
  (stageJet D M v a d).arrow ≫ (β D M v).app a

local instance (d) : Mono (into D M v a d) := by
  exact @mono_comp _ _ _ _ _ _ _ _ (inferInstanceAs (Mono ((β D M v).app a)))

lemma roof_into :
    (roofIso D M v a).hom ≫ into D M v a ⊤ = Pro.const.map (localTag D M v a).ka := by
  unfold into
  erw [roofIso_arrow_assoc,kb_app,β_app]
  exact (Pro.const.map_comp _ _).symm

local notation "B" => band D M v a

lemma jet_into (d : ℝ) :
    (jetIso D M v a d).hom ≫ into D M v a d = (guests C).map ((B).jetι d) := by
  unfold into
  erw [jetIso_arrow_assoc,jet_β]

lemma fits_helper {d : ℝ} {e : WithTop ℝ} (h : (d : WithTop ℝ) ≤ e)
    {U : PIP C} {i : U ⟶ (stageJet D M v a e : PIP C)}
    {j : U ⟶ (guests C).obj ((B).J d)}
    (w : i ≫ into D M v a e = j ≫ (guests C).map ((B).jetι d)) :
    i ≫ Subobject.ofLE _ _ ((tide D M v).anti a h) = j ≫ (jetIso D M v a d).hom := by
  have inc : Subobject.ofLE _ _ ((tide D M v).anti a h)
      ≫ into D M v a d = into D M v a e :=
    Subobject.ofLE_arrow_assoc _ _
  apply (cancel_mono (into D M v a d)).mp
  rw [Category.assoc,Category.assoc,inc,w,jet_into]

lemma fits_step {d e : ℝ} (h : d ≤ e) :
    (jetIso D M v a e).hom ≫ Subobject.ofLE _ _ ((tide D M v).anti a (WithTop.coe_le_coe.mpr h))
      = (guests C).map ((B).jetInc h) ≫ (jetIso D M v a d).hom := by
  refine fits_helper D M v a (WithTop.coe_le_coe.mpr h) ?_
  rw [jet_into,← Functor.map_comp,(B).jetInc_ι]

variable {d : ℕ → ℝ}

abbrev deepen (hd : Monotone d) : Monotone (fun n => (d n : WithTop ℝ)) :=
  fun _ _ h => WithTop.coe_le_coe.mpr (hd h)

lemma surface_good (hd : Monotone d) (deep : ∀ x, ∃ n, x ≤ d n) :
    (surface D M v a (deepen hd)).Good (shelf C) False := by
  let W := (B).localTower hd ⋙ Pro.const
  let s := limit.cone W
  let t := Ind.yoneda.mapCone s
  let k := (localTag D M v a).ka
  let Y := Track.ofCone t
  let u (n) : Y.obj n ⟶ _ := (incl C).map ((B).jetι (d n))
  have hu (n) : Mono (u n) := inferInstanceAs (Mono ((incl C).map ((B).jetι (d n))))
  have e (n) : Y.step n ≫ u n = u (n+1) :=
    ((incl C).map_comp ((B).jetInc (hd (Nat.le_succ n))) ((B).jetι (d n))).symm.trans
      (congrArg (incl C).map ((B).jetInc_ι _))
  have h {P} (b : P ⟶ _) : Feeds k b ↔ ∀ n, Feeds (u n) b := by
    refine (((desk C).per (X D M a)).laur_k v b).trans ⟨fun f n => f _,fun f r => ?_⟩
    obtain ⟨n,l⟩ := deep r
    obtain ⟨g,bg⟩ := f n
    refine ⟨g ≫ (incl C).map ((B).jetInc l),?_⟩
    erw [Category.assoc, ← Functor.map_comp, (B).jetInc_ι]; exact bg
  obtain ⟨i,w⟩ := intersection k Y u e h ((Track.test_cone _).mpr
    ⟨isLimitOfPreserves Ind.yoneda (limit.isLimit W)⟩)
  let level n := jetIso D M v a (d n)
  let j := Pro.const.mapIso i ≪≫ roofIso D M v a
  refine Track.Over.good (X := Track.ofCone s)
    ⟨level,j,fun n => fits_step D M v a (hd (Nat.le_succ n)),fun n => ?_⟩
    ((Track.test_cone _).mpr ⟨limit.isLimit W⟩) False.elim
  refine fits_helper D M v a le_top ?_
  change (Pro.const.map i.hom ≫ (roofIso D M v a).hom) ≫ into D M v a ⊤ =
    Pro.const.map (Y.stem n) ≫ Pro.const.map (u n)
  rw [Category.assoc]
  refine (congrArg (Pro.const.map i.hom ≫ ·) (roof_into D M v a)).trans ?_
  exact (Pro.const.map_comp _ k).symm.trans
    ((congrArg Pro.const.map (w n)).trans (Pro.const.map_comp _ (u n)))

lemma erode_good (hd : Monotone d) (deep : ∀ x, ∃ n, x ≤ d n) :
    (erode D M v a (deepen hd)).Good (guests C) True := by
  let W := (B).localTower hd
  let s := limit.cone W
  have q := (B).contractible_localTower hd deep
  have z := (guests C).map_isZero q.isZero
  refine Track.Over.good (X := Track.ofCone s)
    ⟨fun n => jetIso D M v a (d n),z.iso (isZero_zero _),
     fun n => fits_step D M v a (hd (Nat.le_succ n)),fun _ => z.eq_of_src _ _⟩
    ((Track.test_cone _).mpr ⟨limit.isLimit W⟩) (fun _ _ b => (q.solution b).exists)

lemma jets_good (hz : Monotone z) (real : ∀ n, z n < ⊤)
    (deep : ∀ x : ℝ, ∃ n, x ≤ z n) :
    (surface D M v a hz).Good (shelf C) False ∧
    (erode D M v a hz).Good (guests C) True := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ → ℝ, z = fun n => (d n : WithTop ℝ) :=
    ⟨fun n => (z n).untop (real n).ne, funext fun n => (WithTop.coe_untop _ _).symm⟩
  have hd : Monotone d := fun _ _ l => WithTop.coe_le_coe.mp (hz l)
  have e : ∀ x, ∃ n, x ≤ d n := by simpa using deep
  exact ⟨surface_good D M v a hd e, erode_good D M v a hd e⟩

lemma roof_probe : ProProbe (stageJet D M v a ⊤ : PIP C) :=
  (surface_good D M v a (d := fun n => n) (fun _ _ => Nat.cast_le.mpr)
    exists_nat_ge).peak

lemma leaf_good {A : Sample (hub C S).Valid} (E : (coast D M).Dive A) (w s) :
    ((Breath.roof E).leaf w s).Good (shelf C) False ∧
    ((Breath.center E).leaf w s).Good (guests C) True := by
  have p := jets_good D M w.val (A.stars.obj s) (z := fun n => ((E.cut n).level w).d s)
    (fun _ _ l => E.mono l w s) (fun n => E.real n w s)
    (fun x => (E.deep x).imp fun _ h => h w s)
  exact ⟨p.1,p.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two
