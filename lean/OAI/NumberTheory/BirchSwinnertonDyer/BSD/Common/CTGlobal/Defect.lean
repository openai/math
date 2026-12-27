module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Classes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CupCompact

/-!
# Compact defects, and cup product calculated via lifts
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory

namespace CTGlobal

open CRep _root_.CochainComplex CochainComplex
open BirchSwinnertonDyer.CochainComplex.mappingFiber hiding map_zero

section Complexes

variable {A B C : CochainComplex (ModuleCat ℤ) ℤ}
    {f : A ⟶ B} {g : B ⟶ C} (e : IsSES f g)

include e in
lemma exists_lift (i : ℤ) (x : C.X i) (hx : C.d i (i+1) x = 0)
    (z : A.X (i+1)) (hz : A.d (i+1) (i+1+1) z = 0)
    (he : e.δ i (C.cls i x hx) = A.cls (i+1) z hz) :
    ∃ y, g.f i y = x ∧ f.f (i+1) z = B.d i (i+1) y := by
  obtain ⟨y, rfl⟩ := (e.f i).surj x
  obtain ⟨a, ha⟩ := ((e.f (i+1)).ex _).mp (by rw [← ModuleCat.comp_apply, ← g.comm, ModuleCat.comp_apply, hx])
  rw [e.δ_cls i _ _ y rfl a ha, A.cls_eq_iff' (j := i) (h := rfl)] at he
  obtain ⟨b, hb⟩ := he
  refine ⟨y - f.f i b, by rw [map_sub, (e.f i).ex.apply_apply_eq_zero, sub_zero], ?_⟩
  rw [map_sub, ← ha, ← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply, hb, map_sub, sub_sub_cancel]

end Complexes

lemma d_map {A B : CochainComplex (ModuleCat ℤ) ℤ} (f : A ⟶ B) (i j) (x) :
    B.d i j (f.f i x) = f.f j (A.d i j x) :=
  ConcreteCategory.congr_hom (f.comm i j) x

lemma dd (A : CochainComplex (ModuleCat ℤ) ℤ) (i j k) (x) :
    A.d j k (A.d i j x) = 0 :=
  ConcreteCategory.congr_hom (A.d_comp_d i j k) x

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
local notation "r" => Ref.canon K

/-- Degree-two cycle for compact support.
Keep a degree-one primitive at *every* place. -/
structure Defect (N : CRep ℤ (GalS K S)) where
  main : N.cochains.X 2
  loc (v : Place K) : (N.loc r v).cochains.X 1
  cycle : N.cochains.d 2 3 main = 0
  eqn (v) : (N.locAt r v).f 2 main = (N.loc r v).cochains.d 1 2 (loc v)

variable {M N E T : CRep ℤ (GalS K S)}

namespace Defect

variable (D : Defect N)

def chain : (N.compact r).X 2 :=
  pair _ 2 1 rfl D.main (fun v => D.loc v)

lemma closed : (N.compact r).d 2 (2+1) D.chain = 0 :=
  (cycle_pair_iff ..).mpr ⟨D.cycle, funext fun v => D.eqn v⟩

def classC : N.Hc r 2 := (N.compact r).cls 2 D.chain D.closed

lemma local_d {i : ℤ} (l : (N.localCochains r).X i)
    (hl : (N.localCochains r).d i (i+1) l = 0) (v : SPlace K S) :
    (N.loc r v).cochains.d i (i+1) (l v) = 0 := congrFun hl v

lemma local_cls {i : ℤ} (l : (N.localCochains r).X i) (hl) (v : SPlace K S) :
    N.localProj r v i ((N.localCochains r).cls i l hl) =
      (N.loc r v).cochains.cls i (l v) (local_d l hl v) :=
  homologyMap_cls _ _ _ _

lemma generic {A B : CochainComplex (ModuleCat ℤ) ℤ} (f : A ⟶ B)
    (x y c) (t : B.homology 1)
    (h : (mappingFiber f).cls 2 (pair f 2 1 rfl x y) c = δ f 1 t) :
    ∃ a, A.d 1 2 a = x ∧ ∃ k, B.cls 1 (y - f.f 1 a) k = t := by
  obtain ⟨l, hl, rfl⟩ := B.exists_cls 1 t
  obtain ⟨z, hz⟩ := ((mappingFiber f).cls_eq_iff' 2 _ _ 1 rfl).mp (h.trans (δ'_cls f 1 2 rfl l hl))
  change (mappingFiber f).d 1 2 z = _ - inr f 2 1 rfl l at hz
  have ha := congrArg ⇑(fst f 2) hz
  rw [map_sub, fst_d, fst_pair, fst_inr, sub_zero] at ha
  have hb := congrArg ⇑(snd f 2 1 rfl) hz
  rw [map_sub, snd_pair, snd_inr, snd_d _ 1 2 0 rfl rfl] at hb
  refine ⟨_, ha, ?_, (B.cls_eq_iff' 1 _ _ 0 rfl).mpr ⟨-snd f 1 0 rfl z, ?_⟩⟩
  · change B.d 1 2 _ = 0
    rw [map_sub, d_map, ha, ((cycle_pair_iff ..).mp c).2, sub_self]
  · rw [map_neg, sub_right_comm, ← hb, sub_sub_cancel_left]

lemma primitive (t : N.localH r 1) (h : D.classC = N.toCompact r 1 t) :
    ∃ a, N.cochains.d 1 2 a = D.main ∧ ∀ v : SPlace K S, ∃ h,
      (N.loc r v).cochains.cls 1 (D.loc v - (N.locAt r v).f 1 a) h =
        N.localProj r v 1 t := by
  obtain ⟨a, ha, k, rfl⟩ := generic (N.locMap r) D.main _ D.closed t h
  exact ⟨a, ha, fun v => ⟨_, (local_cls _ k v).symm⟩⟩

/-- Lift with specified local charges. -/
lemma lift_local {ι : T ⟶ E} {π : E ⟶ N} (e : StrictSES ι π)
    (t : T.localH r 2) (h : e.δc r 2 D.classC = T.toCompact r 2 t) :
    ∃ W, π.cochains.f 2 W = D.main ∧ E.cochains.d 2 3 W = 0 ∧
      ∀ v : SPlace K S, ∃ L c hc, (π.loc r v).cochains.f 1 L = D.loc v ∧
        (ι.loc r v).cochains.f 2 c = (E.locAt r v).f 2 W - (E.loc r v).cochains.d 1 2 L ∧
        (T.loc r v).cochains.cls 2 c hc = T.localProj r v 2 t := by
  obtain ⟨l, hl, rfl⟩ := (T.localCochains r).exists_cls 2 t
  obtain ⟨u, hu, eu⟩ := exists_lift (e.compact r) 2 D.chain D.closed
    _ _ (h.trans (δ_cls (T.locMap r) 2 l hl))
  have h1 := congrArg ⇑(fst (N.locMap r) 2) hu
  have h2 := congrArg ⇑(snd (N.locMap r) 2 1 rfl) hu
  have h3 := congrArg (fun x => fst (E.locMap r) (2+1) x) eu
  have h4 := congrArg (fun x => snd (E.locMap r) (2+1) 2 rfl x) eu
  dsimp only at h3 h4
  rw [fst_map_f, chain, fst_pair] at h1
  rw [snd_map_f, chain, snd_pair] at h2
  rw [fst_map_f, fst_inr, map_zero, fst_d] at h3
  rw [snd_map_f, snd_inr, snd_d _ 2 _ 1 rfl rfl] at h4
  exact ⟨_, h1, h3.symm, fun v => ⟨(snd (E.locMap r) 2 1 rfl u) v, _, _, congrFun h2 v,
    congrFun h4 v, (local_cls _ hl v).symm⟩⟩

lemma lift_local_any {ι : T ⟶ E} {π : E ⟶ N} (e : StrictSES ι π)
    (t : T.localH r 2) (h : e.δc r 2 D.classC = T.toCompact r 2 t) :
    ∃ W, π.cochains.f 2 W = D.main ∧ E.cochains.d 2 3 W = 0 ∧
      ∀ (v : Place K) L, (π.loc r v).cochains.f 1 L = D.loc v → ∃ c hc,
        (ι.loc r v).cochains.f 2 c = (E.locAt r v).f 2 W - (E.loc r v).cochains.d 1 2 L ∧
        ∀ hv, (T.loc r v).cochains.cls 2 c hc = T.localProj r ⟨v, hv⟩ 2 t := by
  obtain ⟨W, hW, dW, ht⟩ := D.lift_local e t h
  refine ⟨W, hW, dW, fun v L hL => ?_⟩
  have f := (e.loc r v).cochains
  have hp : (π.loc r v).cochains.f 2 ((E.locAt r v).f 2 W - (E.loc r v).cochains.d 1 2 L) = 0 := by
    rw [map_sub, ← d_map, hL, ← D.eqn, ← hW, sub_eq_zero]
    rfl
  obtain ⟨c, hc⟩ := ((f.f 2).ex _).mp hp
  have dc : (T.loc r v).cochains.d 2 (2+1) c = 0 := by
    change (T.loc r v).cochains.d 2 3 c = 0
    apply (f.f 3).inj
    rw [← d_map, hc, map_sub, d_map, dW, map_zero, map_zero, dd, sub_self]
  refine ⟨c, dc, hc, fun hv => ?_⟩
  specialize ht ⟨v, hv⟩
  dsimp only at ht
  obtain ⟨L', c', dc', hL', hc', he⟩ := ht
  obtain ⟨s, hs⟩ := ((f.f 1).ex (L'-L)).mp (by rw [map_sub, hL', hL, sub_self])
  refine (((T.loc r v).cochains.cls_eq_iff' 2 _ _ 1 rfl).mpr ⟨s, (f.f 2).inj ?_⟩).trans he
  rw [map_sub, hc, hc', ← d_map, hs, map_sub, sub_sub_sub_cancel_left]

variable (p : Pair M N T) (x : M.Z1)
local notation "g" => GalS.loc S r

/-- Correction and its local charges. -/
structure Response (t : T.localH (Ref.canon K) 2) where
  u : GalS K S → GalS K S → T
  lc : IsLocallyConstant (Function.uncurry u)
  eqn (s b c) :
    p.map (x s) (N.ρ s (ev2 D.main b c)) +
      (T.ρ s (u b c) - u (s*b) c + u s (b*c) - u s b) = 0
  z (v : Place K) : (T.loc r v).cochains.X 2
  charge (v) (s b) :
    ev2 (z v) s b = u (g v s) (g v b) - p.map (x (g v s)) (N.ρ (g v s) (ev1 (M := N.loc r v) (D.loc v) b))
  closed (v) : (T.loc r v).cochains.d 2 (2+1) (z v) = 0
  value (v : SPlace K S) :
    (T.loc r v).cochains.cls 2 (z v) (closed v) = T.localProj r v 2 t

lemma ev_loc (v : Place K) (W : M.cochains.X 2) (s b) :
    ev2 ((M.locAt r v).f 2 W) s b = ev2 W (g v s) (g v b) := by
  change W _ = W _
  refine congrArg W ?_
  ext i; fin_cases i <;> rfl

/-- Given the PT cup value as a sum of local charges (`toCompact`),
produce a global cochain witnessing the value, controlling every
individual local charge. -/
theorem respond [DiscreteTopology N] [DiscreteTopology T] (t : T.localH r 2)
    (h : p.cupC r (H1.mk x) D.classC = T.toCompact r 2 t) :
    Nonempty (Response D p x t) := by
  rw [Pair.cupC_mk] at h
  obtain ⟨W, hW, dW, hz⟩ := D.lift_local_any (p.strict x) t h
  let L (v : Place K) : ((p.extension x).loc r v).cochains.X 1 :=
    (⟨fun i => (0, D.loc v i), continuous_const.prodMk (ContinuousMap.continuous _)⟩ :
      ((p.extension x).loc r v).Cochain 1)
  choose z dz he ht using fun v => hz v (L v) rfl
  refine ⟨⟨fun s b => (ev2 W s b).1, (lc_ev2 W).comp Prod.fst, ?_, z, ?_, dz,
    fun v => ht v v.property⟩⟩
  · intro s b c
    have e := congrArg Prod.fst ((cycle2_iff W).mp dW s b c)
    rw [← hW, add_comm]
    convert! e using 1
    change _ = _ + _ - _ + _ - _
    abel
  · intro v s b
    rw [← ev_loc]
    let E := (p.extension x).loc r v
    refine (congrArg (fun w => (ev2 (M := E) w s b).1) (he v)).trans ?_
    change _ - (ev2 (E.cochains.d 1 2 (L v)) s b).1 = _
    refine congrArg (fun y => _ - y) ?_
    rw [ev2_d]
    change T.ρ _ 0 + _ - 0 + 0 = _
    rw [map_zero, zero_add, sub_zero, add_zero]
    rfl

variable {D p x} {t : T.localH (Ref.canon K) 2}

def cut (v : FPlace K) (s : GalAbs v.Completion) : GalAbs v.Completion :=
  localFrobSection _ (localDegreeMap _ s)

lemma cut_g (v : FPlace K) (hv : v.p ∉ S) (s) :
    g (.finite v) (cut v s) = g (.finite v) s :=
  GalRam.unramLoc_degree r v hv s

lemma unram_zero [Finite T] [DiscreteTopology T]
    (v : FPlace K) (hv : v.p ∉ S)
    (z : (T.loc r (.finite v)).cochains.X 2) (hz)
    (hu : ∀ s b, ev2 z (cut v s) (cut v b) = ev2 z s b) :
    (T.loc r (.finite v)).cochains.cls 2 z hz = 0 := by
  let f := (T.loc r (.finite v)).rest (localFrobSection v.Completion)
  let i := CRep.map (M := T.unram r v) _ (T.unramHom r v hv)
  have h : i.f 2 (f.f 2 z) = z := by
    refine ext2 (fun s b => ?_)
    rw [← hu s b]
    change z _ = z _
    exact congrArg z (funext fun j => by fin_cases j <;> rfl)
  have a : HomologicalComplex.homologyMap f 2 ((T.loc r (.finite v)).cochains.cls 2 z hz) = 0 :=
    ((T.unram r v).subsingleton_H_zhat 2 (by decide)).allEq ..
  have e := congrArg (fun x => HomologicalComplex.homologyMap i 2 x) a
  dsimp only at e
  erw [homologyMap_cls, homologyMap_cls, map_zero] at e
  exact (CochainComplex.cls_congr _ _ h.symm).trans e

lemma Response.zero [Finite T] [DiscreteTopology T] (R : Response D p x t)
    (v : FPlace K) (hv : v.p ∉ S)
    (hu : ∀ s, ev1 (D.loc (.finite v)) (cut v s) = ev1 (D.loc (.finite v)) s) :
    (T.loc r (.finite v)).cochains.cls 2 (R.z _) (R.closed _) = 0 := by
  apply unram_zero v hv
  intros
  rw [R.charge, R.charge, cut_g v hv, cut_g v hv, hu]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CTGlobal.Defect
