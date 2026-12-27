module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bottom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Local

/-!
# Derived sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B : Box X} {i : ℤ}

/-! Derived sections are arrows `constant X ℤ ⟶ A`.
Maps from ordinary cohomology of sections; to sections and stalks
of cohomology. -/

def secToDHom : A.sec.H.Hom ((constant X ℤ).D A) :=
  toDHom.comp fromInt.H

/-- Comparison from cohomology of sections. -/
def secToD : A.sec.H →+ (constant X ℤ ⟶ A) :=
  secToDHom.toAddMonoidHom

@[simp] theorem secToDHom_apply (s : A.sec.H) : secToDHom s = secToD s := rfl

theorem secToD_cl (s) (hs : A.sec.Cycle s) :
    secToD (A.sec.cl s hs) = dcl (fromInt s) := by
  change toD (fromInt.H _) = _
  rw [DG.Hom.H_cl,toD_cl]

theorem deg_secToD {s} (ds : A.sec.H.Deg i s) : Deg i (secToD s) :=
  secToDHom.deg₀ ds

theorem part_secToD (i) (s : A.sec.H) :
    part i (secToD s) = secToD (A.sec.H.part i s) :=
  secToDHom.graded.part ..

@[reassoc] theorem secToD_natural {u : A.raw B} (cu : u.Closed i)
    (s : A.sec.H) :
    secToD s ≫ dcl u = secToD (cu.sec.H s) := by
  induction s using DG.H_induction with
  | cl s hs =>
    rw [DG.Hom.H_cl, secToD_cl, secToD_cl, ← dcl_comp cu.cyc (fromInt.cycle hs)]
    congr 1
    apply bijective_atOne.1
    simp

@[reassoc] theorem pb_secToD (f : Y ⟶ X) (s : A.sec.H) :
    pb f (secToD s) = secToD ((A.res f).H s) := by
  induction s using DG.H_induction with
  | cl s hs =>
    rw [DG.Hom.H_cl, secToD_cl, secToD_cl, pb_dcl _ (fromInt.cycle hs)]
    congr 1
    apply bijective_atOne.1
    rw [atOne_rp,atOne_fromInt,atOne_fromInt]

theorem Inj.bij_secToD (a : A.Inj) : Function.Bijective (secToD (A:=A)) :=
  (a.bij_toD _).comp
    (fromInt.qi_of_bijective
      (Function.bijective_iff_has_inverse.mpr ⟨atOne,atOne_fromInt,fromInt_atOne⟩)).bijective

theorem RawGE.bij_secToD_slice (a : A.RawGE i) :
    Function.Bijective (secToDHom (A:=A) |>.slice i) := by
  constructor
  · intro s t h
    obtain ⟨s,ds⟩ := s; obtain ⟨t,dt⟩ := t
    obtain ⟨s,hs,ds',rfl⟩ := DG.Deg.exists_cl ds
    obtain ⟨t,ht,dt',rfl⟩ := DG.Deg.exists_cl dt
    have eq : secToD (A.sec.cl s hs) = secToD (A.sec.cl t ht) := congrArg Subtype.val h
    rw [secToD_cl,secToD_cl] at eq
    have e := RawMap.Closed.ext_dcl
      ⟨fromInt.deg₀ ds', fromInt.cycle hs⟩
      ⟨fromInt.deg₀ dt', fromInt.cycle ht⟩
      (constant_rawSingle X ℤ).le a (zero_add _).le eq
    exact Subtype.ext (DG.cl_congr (by simpa using congrArg atOne e))
  · rintro ⟨u,du⟩
    obtain ⟨u,cu,rfl⟩ := Deg.exists_dcl du (constant_rawSingle X ℤ).le a (zero_add _).le
    refine ⟨⟨A.sec.cl (atOne u) (atOne.cycle cu.cyc), (atOne.deg₀ cu.deg).cl _⟩, Subtype.ext ?_⟩
    change secToD (A.sec.cl _ _) = dcl u
    rw [secToD_cl,fromInt_atOne]

/-! ## Map to sections of cohomology -/

def globalEdgeHom : ((constant X ℤ).D A).Hom A.H.sec :=
  atOne.comp ((constant_rawSingle X ℤ).zeroD.closed_classIso.pre.comp HmapHom)

def globalEdge : (constant X ℤ ⟶ A) →+ A.H.sec :=
  globalEdgeHom.toAddMonoidHom

def globalAtHom (x : X.Pt) : ((constant X ℤ).D A).Hom (A.stalk x).H :=
  (A.H.eval x).comp globalEdgeHom

/-- Comparison from derived sections to stalk cohomology. -/
def globalAt (x : X.Pt) : (constant X ℤ ⟶ A) →+ (A.stalk x).H :=
  (globalAtHom x).toAddMonoidHom

variable {s : constant X ℤ ⟶ A}

@[simp] theorem globalEdgeHom_apply (s : constant X ℤ ⟶ A) :
    globalEdgeHom s = globalEdge s := rfl

@[simp] theorem globalAtHom_apply (s : constant X ℤ ⟶ A) (x) :
    globalAtHom x s = globalAt x s := rfl

@[simp] theorem globalEdge_apply (s : constant X ℤ ⟶ A) (x) :
    globalEdge s x = globalAt x s := rfl

theorem Deg.globalAt (ds : Deg i s) (x) : (A.stalk x).H.Deg i (globalAt x s) :=
  (globalAtHom x).deg₀ ds

theorem part_globalAt (s : constant X ℤ ⟶ A) (i x) :
    (A.stalk x).H.part i (globalAt x s) = globalAt x (part i s) :=
  (globalAtHom x).graded.part ..

theorem globalAt_eq (s : constant X ℤ ⟶ A) (x) :
    globalAt x s = Hmap s x ((DG.single ℤ).cl (1 : ℤ) rfl) := rfl

theorem globalAt_comp (s : constant X ℤ ⟶ A) (t : A ⟶ B) (x) :
    globalAt x (s ≫ t) = Hmap t x (globalAt x s) :=
  Hmap_comp_apply s t x _

theorem globalAt_pb (f : Y ⟶ X) (s : constant X ℤ ⟶ A) (y) :
    globalAt y (pb f s) = globalAt (f y) s := by
  exact DFunLike.congr_fun (Hmap_pb_apply f s y) ((DG.single ℤ).cl (1 : ℤ) rfl)

theorem globalAt_dcl {u} (hu : ((constant X ℤ).raw A).Cycle u) (x) :
    globalAt x (dcl u) = (A.stalk x).cl (u x (1 : ℤ)) (cycle_apply hu rfl) :=
  Hmap_dcl_cl hu _ rfl

theorem globalAt_secToD (s : A.sec.H) (x) :
    globalAt x (secToD s) = (A.eval x).H s := by
  induction s using DG.H_induction with
  | cl s hs =>
    rw [secToD_cl,globalAt_dcl (fromInt.cycle hs),DG.Hom.H_cl]
    exact DG.cl_congr (by rw [fromInt_apply,one_smul,eval_apply])

/-- Realize any cohomology germ by derived sections after étale restriction. -/
theorem realizeGlobal (A : Box X) (P : ∀ x, (A.stalk x).H → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f →
      ∀ s : constant Y ℤ ⟶ pull f A, ∀ y, P (f y) (globalAt y s)) :
    ∀ x a, P x a := by
  have h : ∀ x a, P x (A.classMap x a) := by
    refine A.cycles.sub.realizeSec _ (fun _ f hf s y => ?_)
    let t : (pull f A).sec := ⟨fun y => (s y).val, s.gl⟩
    have ht : (pull f A).sec.Cycle t := sec.cycle_iff.mpr fun y => (s y).prop
    have v := k f hf (secToD ((pull f A).sec.cl t ht)) y
    rw [globalAt_secToD,DG.Hom.H_cl] at v
    exact v
  intro x a
  obtain ⟨a,rfl⟩ := A.epic_classMap x a
  exact h _ _

theorem realizeGlobalDeg (A : Box X) (P : ∀ x, (A.stalk x).H → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f →
      ∀ s : constant Y ℤ ⟶ pull f A, Deg i s → ∀ y, P (f y) (globalAt y s)) :
    ∀ x a, (A.stalk x).H.Deg i a → P x a := by
  have h : ∀ x a, P x ((A.stalk x).H.part i a) :=
    A.realizeGlobal _ (fun _ f hf s y => by
      change P _ (((pull f A).stalk y).H.part i (globalAt y s))
      rw [part_globalAt]
      exact k f hf _ (deg_part ..) y)
  exact fun x a d => d.eq ▸ h x a

/-! ## Algebraically closed point -/
section

variable {K : Type} [Field K] [IsAlgClosed K] [Countable K]

private theorem Inj.ac_globalAt {A : Box (spec K)} (a : A.Inj) (x) :
    Function.Bijective (globalAt (A:=A) x) := by
  apply (a.bij_secToD.of_comp_iff _).mp
  have e : globalAt x ∘ secToD = (A.eval x).H := funext fun s => globalAt_secToD s x
  rw [e]
  exact ((A.eval x).qi_of_bijective (A.ac_eval x)).bijective

theorem ac_globalAt (A : Box (spec K)) (x) :
    Function.Bijective (globalAt (A:=A) x) := by
  let r := dcl A.embed
  refine ((bij_Hmap r x).of_comp_iff' _).mp ?_
  have e : Hmap r x ∘ globalAt x = globalAt x ∘ post r :=
    funext fun s => (globalAt_comp s r x).symm
  rw [e]
  exact (A.inj_resolve.ac_globalAt x).comp (bij_post _ _)

theorem ac_secToD (A : Box (spec K)) (x : (spec K).Pt) :
    Function.Bijective (secToD (A:=A)) := by
  refine ((A.ac_globalAt x).of_comp_iff' _).mp ?_
  have e : globalAt x ∘ secToD = (A.eval x).H := funext fun s => globalAt_secToD s x
  rw [e]
  exact ((A.eval x).qi_of_bijective (A.ac_eval x)).bijective

theorem ac_iso_iff {A B : Box (spec K)} {u : A ⟶ B} (du : Deg i u) :
    IsIso u ↔ Function.Bijective (post (A:=constant _ ℤ) u) := by
  constructor
  · intro; exact bij_post ..
  · intro h
    refine du.iso_of_Hmap fun x => ((A.ac_globalAt x).of_comp_iff _).mp ?_
    have e : Hmap u x ∘ globalAt x = globalAt x ∘ post u :=
      funext fun s => (globalAt_comp s u x).symm
    rw [e]
    exact (B.ac_globalAt x).comp h

theorem ac_cart_iff {A : Box (spec K)} {B : Box Y} {f : Y ⟶ spec K}
    {u : pull f A ⟶ B} (du : Deg i u) :
    Cart f u i ↔ Function.Bijective (fun v : constant _ ℤ ⟶ A => pb f v ≫ u) := by
  constructor
  · intro h; exact h.bij _
  · intro h
    rw [cart_iff_adj du, ac_iso_iff du.adj]
    have e : ⇑(post (adj f u)) = adj f ∘ (fun v : constant _ ℤ ⟶ A => pb f v ≫ u) :=
      funext fun v => (adj_naturality_left f v u).symm
    rw [e]
    exact (adj f).bijective.comp h

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
