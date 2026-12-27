module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT.Limit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactFin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CochainAb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Clearing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ArchSign

/-!
# Construction of the PT interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT

/-! ## The relevant exactness in compact support, with finite places only -/

section

open Common Common.CRep _root_.CategoryTheory CategoryTheory Function P6.Length
open Nat (Primes)

variable {R : Type} [CommRing R]

section

variable {G G' : Type} [Group G] [TopologicalSpace G]
    {X Y : CRep R G}
    [Group G'] [TopologicalSpace G']

lemma down_rest (φ : G' →ₜ* G) (x : X.H1) :
    X.ab.restH1 φ (X.abH1.symm x) =
      (X.res φ).abH1.symm (X.restH1 φ x) := by
  cases x; rfl

lemma down_map (f : X ⟶ Y) (x : X.H1) :
    f.ab.H1 (X.abH1.symm x) = Y.abH1.symm (f.H1 x) := by
  cases x; rfl

variable [IsTopologicalGroup G] [IsTopologicalGroup G']

def enter (X : CRep R G) : X.H1 ≃+ X.ab.H 1 :=
  X.abH1.symm.trans X.ab.h1Equiv.symm.toAddEquiv

lemma enter_apply (x : X.H1) :
    X.ab.h1Equiv (enter X x) = X.abH1.symm x :=
  X.ab.h1Equiv.apply_symm_apply _

lemma enter_map (f : X ⟶ Y) (x : X.H1) :
    f.ab.H 1 (enter X x) = enter Y (f.H1 x) := by
  apply Y.ab.h1Equiv.injective
  rw [h1Equiv_natural,enter_apply,enter_apply,down_map]

lemma enter_rest (φ : G' →ₜ* G) (x : X.H1) :
    X.ab.restH φ 1 (enter X x) = enter _ (X.restH1 φ x) := by
  apply (X.ab.res φ).h1Equiv.injective
  rw [h1Equiv_rest,enter_apply,down_rest]
  exact (enter_apply _).symm

def leave (X : CRep R G) : X.ab.H 2 ≃+ X.H 2 :=
  (X.HAb 2).toLinearEquiv.toAddEquiv

lemma leave_map (f : X ⟶ Y) (x : X.ab.H 2) :
    leave Y (f.ab.H 2 x) = f.H 2 (leave X x) :=
  ConcreteCategory.congr_hom (HAb_naturality f 2) x

lemma leave_rest (φ : G' →ₜ* G) (x : X.ab.H 2) :
    leave (X.res φ) (X.ab.restH φ 2 x) = X.restH φ 2 (leave X x) :=
  ConcreteCategory.congr_hom
    (forgetHIso_naturality _ _ 2 _ _ (cochainsAb_rest X φ)) x

end

variable {S : Finset Primes}

lemma arch_kill {X : CRep R (GalS ℚ S)}
    {i : ℤ} (hi : 0 < i) (x : X.infiniteLocalH ref i) :
    2 • x = 0 := by
  funext v
  let u := GalS.loc S ref (.infinite v)
  have := discrete_arch v
  have : Finite (GalAbs v.Completion) := finite_of_compact_of_discrete
  change 2 • x v = 0
  rw [← gal_degree v, mul_comm, mul_smul]
  exact (congrArg (_ • ·) ((X.res u).card_smul_H hi (x v))).trans (smul_zero _)

variable (M : CRep R (GalS ℚ S))

abbrev Front := M.ab.finiteLocalH ref 1

abbrev Back := M.ab.Hc ref 2

def start : M.H1 →+ Front M :=
  (M.ab.locFiniteH ref 1).toAddMonoidHom.comp (enter M).toAddMonoidHom

def step : Front M →+ Back M :=
  (M.ab.toCompactFin ref 1).toAddMonoidHom

def finish : Back M →+ M.H 2 :=
  (leave M).toAddMonoidHom.comp (M.ab.fromCompact ref 2).hom.toAddMonoidHom

lemma start_apply (x : M.H1) (q : S) :
    start M x q = enter (localAt M q) (hear M x q) :=
  (M.ab.locFiniteH_apply ref 1 (enter M x) q).trans (enter_rest (visit S q) x)

lemma step_sum (x : Front M) :
    step M x = ∑ q : S, M.ab.toCompactAt ref (spot q) 1 (x q) :=
  letI : Fintype (SFPlace ℚ S) := inferInstanceAs (Fintype S)
  M.ab.toCompactFin_sum ref 1 x

lemma exact_start (x : Front M) (hx : step M x = 0) : ∃ y, start M y = x := by
  obtain ⟨z,h,_⟩ := (M.ab.toCompactFin_eq_zero_iff ref 1 x).mp hx
  obtain ⟨y,rfl⟩ := (enter M).surjective z
  exact ⟨y,h⟩

lemma finish_step (x : Front M) : finish M (step M x) = 0 := by
  have h := ((M.ab.loc_exact₁ ref 1).ex (step M x)).mpr ⟨_,rfl⟩
  exact (congrArg (leave M) h).trans (map_zero _)

lemma step_start (x : M.H1) : 2 • step M (start M x) = 0 := by
  rw [← map_nsmul]
  refine (M.ab.toCompactFin_eq_zero_iff ref 1 _).mpr ⟨2 • enter M x,map_nsmul ..,?_⟩
  rw [map_nsmul]
  exact arch_kill (by decide) _

lemma exact_step (x : Back M) (hx : finish M x = 0) :
    ∃ y, step M y = 2 • x := by
  have hx' : M.ab.fromCompact ref 2 x = 0 :=
    (leave M).injective (hx.trans (map_zero _).symm)
  obtain ⟨y,rfl⟩ := ((M.ab.loc_exact₁ ref 1).ex x).mp hx'
  refine ⟨M.ab.localToFinite ref 1 (2 • y), ?_⟩
  refine (congrArg (M.ab.toCompact ref 1) ?_).trans (map_nsmul _ 2 y)
  exact ((M.ab.eq_localFromFinite ref 1).mpr ⟨rfl,(map_nsmul ..).trans (arch_kill (by decide) _)⟩).symm

lemma leave_loc (x : M.ab.H 2) (q : S) :
    leave (localAt M q) (M.ab.locFiniteH ref 2 x q) = restriction M q 2 (leave M x) := by
  rw [locFiniteH_apply]
  exact leave_rest (visit S q) x

lemma finish_zero (q : S) (x : Back M) :
    restriction M q 2 (finish M x) = 0 := by
  have h : M.ab.locFiniteH ref 2 (M.ab.fromCompact ref 2 x) = 0 := by
    change M.ab.localToFinite ref 2 (M.ab.locH ref 2 _) = 0
    rw [((M.ab.loc_exact₂ ref 2).ex _).mpr ⟨x,rfl⟩,map_zero]
  exact (leave_loc M (M.ab.fromCompact ref 2 x) q).symm.trans (by rw [h]; exact map_zero _)

lemma finish_mem (p : Primes) (x : Back M) :
    finish M x ∈ minimal p M := by
  apply LinearMap.mem_ker.mpr
  funext q
  exact finish_zero M ⟨q,q.prop.1⟩ x

lemma finish_onto (x : M.H 2) (h : ∀ q ∈ S, restriction M q 2 x = 0) :
    ∃ y, finish M y = 2 • x := by
  obtain ⟨x,rfl⟩ := (leave M).surjective x
  have hx : M.ab.locFiniteH ref 2 x = 0 := by
    refine funext fun q => (leave (localAt M q.1)).injective ?_
    exact (leave_loc M x q).trans ((h _ q.prop).trans (map_zero _).symm)
  have h2 : M.ab.locH ref 2 (2 • x) = 0 := by
    rw [map_nsmul, ← map_zero (M.ab.localFromFinite ref 2)]
    apply (M.ab.eq_localFromFinite ref 2).mpr
    rw [map_nsmul,map_nsmul]
    exact ⟨(congrArg (2 • ·) hx).trans (smul_zero _),arch_kill (by decide) _⟩
  obtain ⟨y,hy⟩ := ((M.ab.loc_exact₂ ref 2).ex _).mp h2
  exact ⟨y,(congrArg (leave M) hy).trans (map_nsmul ..)⟩

lemma finish_nat (f : M ⟶ M) (x : Back M) :
    finish M (f.ab.Hc ref 2 x) = f.H 2 (finish M x) :=
  (congrArg (leave M)
    (ConcreteCategory.congr_hom (fromCompact_naturality ref f.ab 2) x)).trans (leave_map ..)

end

/-! ## Assembling the Poitou–Tate interface -/

section

open Common Common.CRep _root_.CategoryTheory CategoryTheory Function P6.Length
open Nat (Primes)
open scoped P6.Patch
open P6.Patch (Tight)

variable {S : Finset Primes} {p : Primes}
variable {R : Type} [CommRing R] [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
variable {M D : CRep R (GalS ℚ S)}

open CharacterModule (dual)

def dualCon {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (e : X ≃+ Y) :
    QModZ.Dual X ≃+ QModZ.Dual Y :=
  AddEquiv.ofBijective (QModZ.dual e.symm.toAddMonoidHom)
    ⟨QModZ.dual_injective _ e.symm.surjective,QModZ.dual_surjective _ e.symm.injective⟩

section

variable {I : Type} [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, AddCommGroup (X i)]

def batch : ((i : I) → QModZ.Dual (X i)) ≃+ QModZ.Dual ((i : I) → X i) where
  toFun a := AddMonoidHom.mk' (fun x => ∑ i, a i (x i))
    (fun _ _ => by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])
  map_add' _ _ := DFunLike.ext _ _ fun _ => Finset.sum_add_distrib
  invFun b i := b.comp (LinearMap.single ℤ X i).toAddMonoidHom
  left_inv a := funext fun i => DFunLike.ext _ _ fun x => by
    change ∑ j, a j (Pi.single (M := X) i x j) = a i x
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Pi.single_eq_same]
    intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero]
  right_inv b := DFunLike.ext _ _ fun x => by
    change ∑ i, b (Pi.single i (x i)) = b x
    rw [← map_sum, Finset.univ_sum_single]

end

namespace Limit

variable {d : Duet p M D} {w : Rows d} {hp : p ∈ S} (a : Limit w hp)

def back : Back M ≃+ CharacterModule D.H1 :=
  a.whole.trans (dualCon D.abH1)

def front : Front M ≃+ CharacterModule (Here D) :=
  (AddEquiv.piCongrRight fun q : S =>
    (a.part q).trans (dualCon (localAt D q).abH1)).trans batch

lemma bridge (y : Front M) :
    dual (hear D) (a.front y) = a.back (step M y) := by
  apply CharacterModule.ext
  intro x
  symm
  let φ := (AddMonoidHom.eval (D.abH1.symm x)).comp a.whole.toAddMonoidHom
  change φ (step M y) = ∑ q : S, a.part q (y q) ((localAt D q).abH1.symm (hear D x q))
  let f (q : S) : Back M := M.ab.toCompactAt ref (spot q) 1 (y q)
  have h : step M y = ∑ q : S, f q := step_sum M y
  rw [h,map_sum]
  exact Finset.sum_congr rfl fun q _ =>
    (a.glue q (y q) (D.abH1.symm x)).trans (congrArg (a.part q _) (down_rest (visit S q) x))

def probe' : M.H1 →+ CharacterModule (Here D) :=
  a.front.toAddMonoidHom.comp (start M)

def stop' : CharacterModule D.H1 →+ M.H 2 :=
  (finish M).comp a.back.symm.toAddMonoidHom

lemma probe'_apply (y : M.H1) (x : Here D) :
    a.probe' y x = ∑ q : S, a.part q (enter (localAt M q) (hear M y q))
      ((localAt D q).abH1.symm (x q)) :=
  show (∑ q : S, a.part q (start M y q) ((localAt D q).abH1.symm (x q))) = _ from
    Finset.sum_congr rfl (fun q _ => congrArg
      (fun z => a.part q z ((localAt D q).abH1.symm (x q))) (start_apply M y q))

lemma stop'_back (y : Back M) : a.stop' (a.back y) = finish M y :=
  congrArg (finish M) (a.back.symm_apply_apply y)

section Nat

variable (f : M ⟶ M) (g : D ⟶ D) (hj : d.Adjoint f g)
include hj

lemma probe'_nat (y : M.H1) :
    a.probe' (f.H1 y) = dual (Here.map g) (a.probe' y) := by
  apply CharacterModule.ext
  intro x
  change _ = a.probe' y (Here.map g x)
  rw [probe'_apply,probe'_apply,hear_map]
  refine Finset.sum_congr rfl fun q _ => ?_
  let v := enter (localAt M q) (hear M y q)
  let t := (localAt D q).abH1.symm (x q)
  exact (congrArg (fun z => a.part q z t) (enter_map (f.res (visit S q)) _).symm).trans
    ((a.part_nat f g hj q v t).symm.trans (congrArg (a.part q v) (down_map (g.res (visit S q)) _)))

lemma stop'_nat (x : CharacterModule D.H1) :
    a.stop' (dual g.H1 x) = f.H 2 (a.stop' x) := by
  obtain ⟨y,rfl⟩ := a.back.surjective x
  have h : dual g.H1 (a.back y) = a.back (f.ab.Hc ref 2 y) :=
    CharacterModule.ext _ fun z =>
      (congrArg (a.whole y) (down_map g z).symm).trans (a.whole_nat f g hj _ _)
  rw [h,stop'_back,stop'_back,finish_nat]

end Nat

section Linear

variable (r : R)

omit [Tight R] in
lemma scale_adj : d.Adjoint (r • 𝟙 M) (r • 𝟙 D) :=
  d.balanced r

lemma probe'_scale (y : M.H1) : a.probe' (r • y) = r • a.probe' y := by
  have h := a.probe'_nat _ _ (scale_adj r) y
  rw [Hom.H1_smul,Hom.H1_id,LinearMap.smul_apply,LinearMap.id_apply] at h
  rw [h]
  apply CharacterModule.ext
  intro z
  suffices he : Here.map (r • 𝟙 D) z = r • z from congrArg (a.probe' y) he
  funext q
  change (r • 𝟙 (localAt D q)).H1 (z q) = r • z q
  rw [Hom.H1_smul,Hom.H1_id,LinearMap.smul_apply,LinearMap.id_apply]

lemma stop'_scale (x : CharacterModule D.H1) : a.stop' (r • x) = r • a.stop' x := by
  have h := a.stop'_nat _ _ (scale_adj r) x
  rw [Hom.H1_smul,Hom.H1_id,Hom.H_smul,Hom.H_id] at h
  exact h

end Linear

def stop : CharacterModule D.H1 →ₗ[R] minimal p M :=
  ({ a.stop' with map_smul' := a.stop'_scale } : CharacterModule D.H1 →ₗ[R] M.H 2).codRestrict _
    (fun x => finish_mem M p (a.back.symm x))

lemma back_stop (x : Back M) : (a.stop (a.back x)).val = finish M x :=
  a.stop'_back x

def probe : M.H1 →ₗ[R] CharacterModule (Here D) :=
  { a.probe' with map_smul' := a.probe'_scale }

lemma solo (y : M.H1) (x : (localAt D p).H1) :
    a.probe y (sing D hp x) =
      a.part (home hp) (enter (localAt M p) (hear M y (home hp))) ((localAt D p).abH1.symm x) := by
  change a.probe' y (Pi.single (home hp) x) = _
  rw [probe'_apply, Finset.sum_eq_single_of_mem (home hp) (Finset.mem_univ _),Pi.single_eq_same]
  intro q _ hq
  rw [Pi.single_eq_of_ne hq,map_zero,map_zero]

lemma talk' (K : Common.Port p) (x : (localAt D p).Z1) (y : M.Z1)
    (m : ℕ) (b : GalAbs K → GalAbs K → ZMod (p.val ^ m))
    (hb : ∀ g h, QModZ.ofZMod _ (b g h) = d.pair (x (GalAbs.restrict K.enter g))
      (M.absGal.ρ (K.res g) (y (GalS.proj ℚ S (K.res h))))) :
    Module.finrank ℚ_[p] K • a.probe (H1.mk y) (sing D hp (H1.mk x)) = report K m b := by
  have hx : hear M (H1.mk y) (home hp) = H1.mk (M.restZ1 (visit S p) y) := rfl
  have he (z : (localAt M p).H1) :
      enter (localAt M p) z =
        (localAt M.ab p).h1Equiv.symm ((localAt M p).abH1.symm z) := rfl
  rw [a.solo,hx,he,abH1_symm_mk,abH1_symm_mk]
  refine a.speak K ((localAt D p).abZ1.symm x)
    ((localAt M p).abZ1.symm (M.restZ1 (visit S p) y)) m b (fun g h => ?_)
  rw [hb,K.res_eq,K.res_eq]
  rfl

def present : PT hp d where
  fg := fg_proof d hp
  local_finite h :=
    let c := w.local_finite hp h
    have := c.1
    ⟨Finite.of_equiv _ (leave (localAt M p)).toEquiv,
      (Nat.card_congr (leave (localAt M p)).toEquiv).symm.trans_le c.2⟩
  probe := a.probe
  stop := a.stop
  probe_nat := a.probe'_nat
  stop_nat := a.stop'_nat
  comp_probe y := by
    change 2 • dual (hear D) (a.front (start M y)) = 0
    rw [a.bridge, ← map_nsmul,step_start,map_zero]
  exact_probe x h := by
    obtain ⟨x,rfl⟩ := a.front.surjective x
    rw [a.bridge, map_eq_zero_iff _ a.back.injective] at h
    obtain ⟨y,rfl⟩ := exact_start M x h
    exact ⟨y,rfl⟩
  comp_stop x := by
    obtain ⟨x,rfl⟩ := a.front.surjective x
    rw [a.bridge]
    apply Subtype.ext
    rw [a.back_stop,finish_step]; rfl
  exact_stop x h := by
    obtain ⟨x,rfl⟩ := a.back.surjective x
    obtain ⟨y,hy⟩ := exact_step M x (by rw [← a.back_stop,h]; rfl)
    exact ⟨a.front y, by rw [a.bridge,hy,map_nsmul]⟩
  sunk z := finish_zero M ⟨p,hp⟩ (a.back.symm z)
  onto y h := by
    obtain ⟨z,hz⟩ := finish_onto M y.val (fun q hq => by
      rcases eq_or_ne q p with rfl|ne
      · exact h
      · exact congrFun (LinearMap.mem_ker.mp y.prop) ⟨q,hq,ne⟩)
    exact ⟨a.back z,Subtype.ext ((a.back_stop z).trans hz)⟩
  talk := a.talk'

end Limit

theorem build (hp : p ∈ S) (d : Duet p M D) : Nonempty (PT hp d) := by
  obtain ⟨w⟩ := rows d
  obtain ⟨a⟩ := w.limit hp
  exact ⟨a.present⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT
