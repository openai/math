module
public import Mathlib.GroupTheory.Torsion

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.TopDuality
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ForgetAb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Compact

/-!
# Central duality

Degree-three compact cohomology of a lattice is canonically dual to
its invariant characters to μ_(p∞). The duality is by character push
forward followed by the normalized finite trace; proof by passage to
limits in degree-three finite duality. Here and below characters are
bounded p-power torsion homomorphisms, i.e., equivalently, continuous
or ℤp-linear homomorphisms into μ_(p∞): any such character of the
lattice factors through some (M/p^n M).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Function

section Union

variable {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] {V : Type} [AddCommGroup V]
  (j : ∀ n, Y n →+ V)

lemma union_extend (hu : ∀ v, ∃ n, ∃ y, j n y = v)
    {R : Type} [AddCommGroup R] (k : ∀ n, Y n →+ R)
    (ker : ∀ n y, j n y = 0 → k n y = 0)
    (step : ∀ n y, ∃ z, j (n+1) z = j n y ∧ k (n+1) z = k n y) :
    ∃ h : V →+ R, ∀ n y, h (j n y) = k n y := by
  have up (n m : ℕ) (hle : n ≤ m) (y : Y n) :
      ∃ z, j m z = j n y ∧ k m z = k n y := by
    induction m, hle using Nat.le_induction with
    | base => exact ⟨y,rfl,rfl⟩
    | succ m _ ih =>
      obtain ⟨z,hz,hk⟩ := ih
      rw [← hz,← hk]
      exact step _ _
  choose m a ha using hu
  let f (v : V) := k _ (a v)
  have rep (v n) (hn : m v ≤ n) : ∃ z, j n z = v ∧ k n z = f v :=
    (up _ _ hn (a v)).imp fun _ h => ⟨h.1.trans (ha v),h.2⟩
  have hf (n y) : f (j n y) = k n y := by
    obtain ⟨z,hz,hk⟩ := rep (j n y) _ (le_max_left _ n)
    obtain ⟨w,hw,hl⟩ := up _ _ (le_max_right (m (j n y)) n) y
    rw [← hk, ← hl, ← sub_eq_zero, ← map_sub]
    exact ker _ _ (by rw [map_sub,hz,hw,sub_self])
  refine ⟨AddMonoidHom.mk' f (fun v w => ?_), hf⟩
  obtain ⟨z,hz,_⟩ := rep v _ (le_max_left _ (m w))
  obtain ⟨y,hy,_⟩ := rep w _ (le_max_right (m v) _)
  have h : ∀ n a b, f (j n a + j n b) = f (j n a) + f (j n b) :=
    fun n a b => by rw [← map_add,hf,hf,hf,map_add]
  simpa only [hz,hy] using h _ z y

open QModZ

variable {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Finite (X n)]
  {U : Type} [AddCommGroup U]

/-- duality opposite limits. Y included injectively and covers V. -/
lemma perfectLim (hj : ∀ n, Injective (j n))
    (hu : ∀ v, ∃ n, ∃ y, j n y = v)
    (r : ∀ n, U →+ X n) (t : ∀ n, X (n+1) → X n)
    (ht : IsTowerLimit t (fun n => r n))
    (b : ∀ n, Y n →+ Dual (X n)) (hb : ∀ n, Bijective (b n))
    (step : ∀ n y, ∃ z, j (n+1) z = j n y ∧ ∀ x, b (n+1) z x = b n y (t n x)) :
    ∃ e : U ≃+ Dual V, ∀ u n y, e u (j n y) = b n y (r n u) := by
  obtain ⟨h,hh⟩ := union_extend j hu (fun n => (dual (r n)).comp (b n))
    (fun n y hy => by rw [(hj n) (hy.trans (map_zero _).symm),map_zero])
    (fun n y => by
      obtain ⟨z,hz,hb'⟩ := step n y
      refine ⟨z,hz,DFunLike.ext _ _ fun u => ?_⟩
      exact (hb' _).trans (congrArg _ (ht.comm n u)))
  let f := (dual h).comp (AddMonoidHom.eval : U →+ Dual (Dual U))
  have hf (u n y) : f u (j n y) = b n y (r n u) :=
    DFunLike.congr_fun (hh n y) u
  have he (n) {x w} (h : ∀ y, b n y x = b n y w) : x = w :=
    (eval_bijective (X n)).1 (DFunLike.ext _ _ fun c => by
      obtain ⟨y,rfl⟩ := (hb n).2 c
      exact h y)
  refine ⟨AddEquiv.ofBijective f ⟨?_,fun c => ?_⟩,hf⟩
  · intro u w h
    exact ht.ext fun n => he n (fun y => by rw [← hf,← hf,h])
  · have tmp (n) : ∃ x, ∀ y, b n y x = c (j n y) := by
      obtain ⟨w,hw⟩ := dual_surjective _ (hb n).1 (c.comp (j n))
      obtain ⟨x,rfl⟩ := (eval_bijective (X n)).2 w
      exact ⟨x,DFunLike.congr_fun hw⟩
    choose x hx using tmp
    obtain ⟨u,hu'⟩ := ht.exists_lift x (fun n => he n fun y => by
      obtain ⟨z,hz,hb'⟩ := step n y
      rw [← hb',hx,hx,hz])
    refine ⟨u,DFunLike.ext _ _ fun v => ?_⟩
    obtain ⟨n,y,rfl⟩ := hu v
    rw [hf,hu',hx]

end Union

namespace CRep
open _root_.CategoryTheory CategoryTheory

variable {p : Nat.Primes} {K : Type} [Field K]

section Characters
variable (T : CRep ℤ_[p] (GalAbs K))

/-- Characters of bounded p-power order. -/
abbrev fare := AddCommGroup.primaryComponent (T →+ unitsRep K) p.val

def fareAct (σ : GalAbs K) : T.fare →+ T.fare :=
  let f := cartierAction T.ab (unitsRep K) σ
  (f.comp T.fare.subtype).codRestrict T.fare fun x => by
    obtain ⟨n,hn⟩ := x.prop
    exact ⟨n,(map_nsmul f _ _).symm.trans ((congrArg _ hn).trans (map_zero _))⟩

lemma fareAct_eq (σ : GalAbs K) (x : T.fare) (a : T) :
    (T.fareAct σ x).val a = (unitsRep K).ρ σ (x.val (T.ρ σ⁻¹ a)) := rfl

/-- Invariants in the absolute character group. -/
def fareInv : AddSubgroup T.fare where
  carrier := {x | ∀ σ, T.fareAct σ x = x}
  add_mem' ha hb σ := by rw [map_add,ha σ,hb σ]
  zero_mem' σ := map_zero _
  neg_mem' ha σ := by rw [map_neg,ha σ]

lemma fareAct_eval (σ) (x : T.fare) (a : T) :
    (T.fareAct σ x).val (T.ρ σ a) = (unitsRep K).ρ σ (x.val a) := by
  simp [fareAct_eq]

lemma mem_fareInv (x : T.fare) : x ∈ T.fareInv ↔
    ∀ σ a, x.val (T.ρ σ a) = (unitsRep K).ρ σ (x.val a) := by
  constructor
  · intro h σ a
    rw [← fareAct_eval,h σ]
  · intro h σ
    refine Subtype.ext (DFunLike.ext _ _ fun a => ?_)
    rw [fareAct_eq,← h]
    simp

end Characters

namespace Central
open TopDuality

variable [NumberField K] [Places K] {S : Finset Nat.Primes} (hp : p ∈ S)
    {T : CRep ℤ_[p] (GalAbs K)}

section

variable {Z : CRep ℤ (GalS K S)} {n : ℕ} (hn : SupportedOn S (p.val^n))
  (f : T.ab ⟶ Z.absGal)

/-- A character of Z pulls back to an absolute character of T. -/
def send : (Z ⟶ muS K _ hn) →+ T.fareInv :=
  AddMonoidHom.mk' (fun y => by
    let g := f ≫ y.absGal
    let j := g ≫ muRep.toUnits K _
    let c : T.fare := ⟨j.hom.toAddMonoidHom, n,
      DFunLike.ext _ _ fun t => by
        show p.val^n • muRep.toUnits K _ (g t) = 0
        rw [← map_nsmul,muRep.killedBy,map_zero]⟩
    exact ⟨c,(T.mem_fareInv _).mpr j.comm⟩)
    (fun _ _ => Subtype.ext (Subtype.ext (DFunLike.ext _ _ fun _ =>
      map_add (muRep.toUnits K _).hom _ _)))

lemma send_eval (y t) :
    (send hn f y).val.val t = muRep.toUnits K _ (y (f t)) := rfl

lemma send_injective (hf : Surjective f) : Injective (send hn f) :=
  fun _ _ h => hom_ext (fun z => by
    obtain ⟨t,rfl⟩ := hf z
    exact muRep.toUnits_injective _ _ (congrArg (fun x : T.fareInv => x.val.val t) h))

lemma send_cover [DiscreteTopology Z] (hf : Surjective f)
    (hker : ∀ t, f t = 0 → ∃ s, p.val^n • s = t)
    (x : T.fareInv) (hx : p.val^n • x.val.val = 0) :
    ∃ y, send hn f y = x := by
  have : NeZero (p.val^n) := ⟨hn.ne_zero⟩
  let i := muRep.toUnits K (p.val^n)
  have hi : Injective i := muRep.toUnits_injective ..
  have hz (t) : p.val^n • x.val.val t = 0 := DFunLike.congr_fun hx t
  have tmp (z) : ∃ y, ∀ t, f t = z → i y = x.val.val t := by
    obtain ⟨t,rfl⟩ := hf z
    obtain ⟨y,hy⟩ := ((muRep.strictSES K _).exact _).mp (hz t)
    refine ⟨y,fun w hw => hy.trans ?_⟩
    obtain ⟨s,hs⟩ := hker (t-w) (by rw [map_sub,hw,sub_self])
    show x.val.val t = x.val.val w
    rw [← sub_eq_zero,← map_sub,← hs,map_nsmul,hz]
  choose g hg using tmp
  have h (t) : i (g (f t)) = x.val.val t := hg _ _ rfl
  let a : Z.absGal ⟶ muRep K _ :=
    Hom.ofAdd (AddMonoidHom.mk' g (fun z z' => by
      obtain ⟨t,rfl⟩ := hf z; obtain ⟨t',rfl⟩ := hf z'
      apply hi
      rw [← map_add,h,map_add,map_add,h,h]))
      (fun σ => hf.forall.mpr fun t => by
        show g _ = (muRep K _).ρ σ (g _)
        apply hi
        rw [← f.comm,h,i.comm,h]
        exact (T.mem_fareInv _).mp x.prop σ t)
      continuous_of_discreteTopology
  exact ⟨ofRes _ (GalRam.proj_surjective K S) a,
    Subtype.ext (Subtype.ext (DFunLike.ext _ _ h))⟩

end

private lemma test_transition
    {X Y : CRep ℤ (GalS K S)} (t : Y ⟶ X)
    {m n : ℕ} (hm : SupportedOn S (p.val^m))
    (hn : SupportedOn S (p.val^n)) (d : p.val^m ∣ p.val^n)
    (q : T.ab ⟶ X.absGal) (v : T.ab ⟶ Y.absGal)
    (h : ∀ x, t (v x) = q x) (r : Ref K) (a : X ⟶ muS K _ hm) :
    ∃ b, send hn v b = send hm q a ∧
      ∀ x, test (HcFunctor ℤ S r 3) (trace r hn) b x =
        test (HcFunctor ℤ S r 3) (trace r hm) a (t.Hc r 3 x) := by
  refine ⟨t ≫ a ≫ muS.inclusion K _ hn d,?_,fun x => ?_⟩
  · refine Subtype.ext (Subtype.ext (DFunLike.ext _ _ fun x => ?_))
    rw [send_eval,send_eval,comp_apply,h]
    exact congrArg (·.hom (a (q x))) (muRep.inclusion_toUnits K d)
  · rw [test_apply,test_apply,Functor.map_comp,Functor.map_comp,
      ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
    exact trace_inclusion ..

variable (M : CRep ℤ_[p] (GalS K S)) [IsModuleTopology ℤ_[p] M]
  (e : M.absGal ≅ T)

abbrev bottom (n : ℕ) : T.ab ⟶ (M.modPow n).ab.absGal :=
  e.inv.ab ≫ (M.toModPow n).ab.absGal

omit [IsModuleTopology ℤ_[p] M] in
private lemma left (t) : e.hom (e.inv t) = t :=
  congrArg (·.hom t) e.inv_hom_id

private lemma bottom_surjective (n) : Surjective (bottom M e n) := by
  intro z
  obtain ⟨x,rfl⟩ := M.toModPow_surjective n z
  exact ⟨e.hom x, congrArg (M.toModPow n).hom (congrArg (·.hom x) e.hom_inv_id)⟩

private lemma bottom_ker (n t) (ht : bottom M e n t = 0) :
    ∃ s, p.val^n • s = t := by
  obtain ⟨x,hx⟩ := (ModPow.mk_eq_zero p n (e.inv t)).mp ht
  exact ⟨e.hom x, by rw [← map_nsmul,hx,left]⟩

abbrev hit (n : ℕ) :=
  send ((SupportedOn.prime hp).pow n) (bottom M e n)

/-- All invariant characters come from a finite level. -/
lemma cover (x : T.fareInv) : ∃ n y, hit hp M e n y = x := by
  obtain ⟨n,hn⟩ := x.val.prop
  exact ⟨n,send_cover _ _ (bottom_surjective M e n) (bottom_ker M e n) x hn⟩

variable [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M] (r : Ref K)
include hp

private lemma tower :
    IsTowerLimit (fun n => ((M.modPowDesc (Nat.le_succ n)).ab.Hc r 3))
      (fun n => ((M.toModPow n).ab.Hc r 3)) := by
  have h := M.isCompactTower r hp
  have := h.finiteLevel
  refine (h.toIsReductionTower.homology 3).of_equiv
    (M.HcAb r 3).toLinearEquiv.toEquiv
    (fun n => ((M.modPow n).HcAb r 3).toLinearEquiv.toEquiv) ?_ ?_
  · exact fun n x => ConcreteCategory.congr_hom (HcAb_naturality r (M.toModPow n) 3) x
  · exact fun n x => ConcreteCategory.congr_hom
      (HcAb_naturality r (M.modPowDesc (Nat.le_succ n)) 3) x

theorem duality :
    ∃ E : M.Hc r 3 ≃+ QModZ.Dual T.fareInv, ∀ x n y, E x (hit hp M e n y) =
      trace r _ (y.Hc r 3 ((M.toModPow n).ab.Hc r 3 ((M.HcAb r 3).inv x))) := by
  have hf (n) : Finite (((M.modPow n).ab).Hc r 3) :=
    letI : Finite ((M.modPow n).Hc r 3) := (M.isCompactTower r hp).finiteLevel n 3
    Finite.of_equiv ((M.modPow n).Hc r 3) ((M.modPow n).HcAb r 3).symm.toLinearEquiv.toEquiv
  obtain ⟨E,hE⟩ := perfectLim (X := fun n => ((M.modPow n).ab).Hc r 3)
    (hit hp M e) (fun n => send_injective _ _ (bottom_surjective M e n))
    (cover hp M e)
    (fun n => ((M.toModPow n).ab.Hc r 3).hom.toAddMonoidHom)
    _ (tower hp M r)
    (fun n => test (HcFunctor ℤ S r 3) (trace r _))
    (fun n => bijective_global _ _ ((M.modPow n).ab) ModPow.nsmul_eq_zero)
    (fun n => test_transition (M.modPowDesc (Nat.le_succ n)).ab _ _
      (pow_dvd_pow _ (Nat.le_succ n)) (bottom M e n) (bottom M e (n+1))
      (fun x => M.modPowDesc_mk (Nat.le_succ n) (e.inv x)) r)
  exact ⟨(M.HcAb r 3).toLinearEquiv.symm.toAddEquiv.trans E,fun x => hE _⟩

end Central
end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
