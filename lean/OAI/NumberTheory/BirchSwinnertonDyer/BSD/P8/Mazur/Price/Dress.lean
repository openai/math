module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Price.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Global.Free
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Data
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Cyclotomic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Smooth

/-!
# Paying from a zeta cocycle

`load` and `reload` supply the Kato lengths that enter the Poitou–Tate argument.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Mazur.Price

open P6 P6.Length P6.Brand P6.Patch Common Common.CRep _root_.CategoryTheory CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

private lemma read_weight {p : Primes}
    {A V D : Type} [AddCommGroup A] [Module (Λ p) A] [AddCommGroup D] [Module (Λ p) D]
    {z : A} {b : ℤ_[p]} (hb : b ≠ 0)
    {r : V → Λ p} (x : V) (hx : r x = 1)
    (h : ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 → (2 : Λ p) ∉ v →
      Settled (localized v.primeCompl (LinearMap.id : A →ₗ[Λ p] A))
        (LocalizedModule.mk z 1)
        (algebraMap (Λ p) _ (PowerSeries.C b)) (fun t => algebraMap (Λ p) _ (r t))
        (LocalizedModule v.primeCompl D)) :
    Weight z b D := by
  refine ⟨hb, ?_⟩
  intro v _ ht two
  have eq : localized v.primeCompl (LinearMap.id : A →ₗ[Λ p] A) = LinearMap.id :=
    Length.Port.map_eq _ _ (fun _ => rfl)
  specialize h v ht two
  rw [eq] at h
  obtain ⟨e, _, s, sol, cost⟩ := h
  simp only [LinearMap.id_apply] at sol
  have fx := (sol x (s x)).mpr rfl
  rw [hx, map_one, one_smul] at fx
  have span : Submodule.span (Localization v.primeCompl) {s x} =
      Submodule.span (Localization v.primeCompl) (Set.range s) := by
    refine le_antisymm (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨x,rfl⟩))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨t, rfl⟩
    exact Submodule.mem_span_singleton.mpr
      ⟨algebraMap (Λ p) _ (r t), (sol t _).mp (by rw [smul_comm, fx])⟩
  refine ⟨e, s x, fx, ?_⟩
  rw [idx, LinearMap.range_toSpanSingleton, span]
  exact cost

variable {p : Primes} {E : EC ℚ} {S : Finset Primes} {τ : Branch p}

/-- Choose a zeta cocycle on this branch. -/
theorem load (hs : E.Eligible p S) {y : E.cofShape → ℤ} (hy : E.Vane (sign τ) y) :
    ∃ (b : ℤ_[p]) (z : (Crew hs τ).Z1),
      E.Crit y p (wind τ) {p} b (fun g => z (GalS.proj ℚ S g)) ∧
      Weight (H1.mk z) b (minimal p (Crew hs τ)) := by
  obtain ⟨_, _, ex, _, claim⟩ := cyclotomic_main E p τ
  obtain ⟨b, z₀, hz⟩ := ex S y hs hy
  obtain ⟨_, W, _, inflation, _, settle⟩ := claim S y b z₀ hz
  let z : (Crew hs τ).Z1 := ⟨W.val, W.property.1⟩
  refine ⟨b, z, ?_, ?_⟩
  · convert hz.crit using 1
    exact funext inflation
  let L := Berth.standard (E.cof.act p)
  let i : Crew hs τ ⟶ Crew hs τ := (L.float τ).includeMap (hs.ready_wind τ)
  have r : i = 𝟙 _ := by
    have mat : (L.float τ).mat = 1 :=
      map_one (algebraMap ℤ_[p] (Λ p)).mapMatrix
    refine hom_ext (fun x => ?_)
    change act (L.float τ).mat x = x
    rw [mat, one_act]
  have sett : Settlement p (𝟙 (Crew hs τ)) (H1.mk z) (PowerSeries.C b) (L.input y) := by
    rw [← r]
    exact settle L
  obtain ⟨x, hx⟩ := hy.pair_cast ℤ_[p]
  have input : L.input y x = 1 := by
    rw [Berth.input, show L.mat = 1 from rfl, Matrix.one_mulVec, hx, map_one]
  refine read_weight hz.ne x input (fun v _ ht two => ?_)
  simpa only [Hom.H1_id] using sett.at_prime v ht two

variable {M N P : CRep (Λ p) (GalS ℚ S)}

def mini (f : M ⟶ N) : minimal p M →ₗ[Λ p] minimal p N :=
  ((f.H 2).hom.comp (minimal p M).subtype).codRestrict _ (by
    rintro ⟨x, hx⟩
    apply LinearMap.mem_ker.mpr
    funext q
    change restriction N q 2 (f.H 2 x) = 0
    -- As in Length.Restriction, restriction_natural.
    have e : (f.res (visit S q)).H 2 (restriction M q 2 x) =
        restriction N q 2 (f.H 2 x) :=
      ConcreteCategory.congr_hom (restH_naturality f (visit S q) 2) x
    have h : restriction M q 2 x = 0 := congrFun hx q
    rw [← e, h]
    exact map_zero ((f.res (visit S q)).H 2).hom)

lemma mini_comp (f : M ⟶ N) (g : N ⟶ P) (y : minimal p M) :
    (mini g (mini f y)).1 = Hom.H (f ≫ g) 2 y.1 := by
  rw [Hom.H_comp]; rfl

lemma mini_right (cut : M ⟶ N) (fold : N ⟶ M)
    (h : fold ≫ cut = 2 • 𝟙 _) (y : minimal p N) :
    mini cut (mini fold y) = (2 : Λ p) • y := by
  apply Subtype.ext
  rw [mini_comp, h, two_smul, Hom.H_add, Hom.H_id, two_smul]
  rfl

open CharacterModule (dual)

/-- Characters vanishing on a preimage come from ones vanishing on the target condition. -/
lemma away {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) (U : Submodule R B)
    (y : CharacterModule A) (hy : dual (U.comap f).subtype y = 0) :
    ∃ l, dual f l = y ∧ ∀ x ∈ U, l x = 0 := by
  obtain ⟨l, hl⟩ := QModZ.factor (U.mkQ.comp f).toAddMonoidHom y (by
    intro x hx
    have : x ∈ U.comap f := (Submodule.Quotient.mk_eq_zero U).mp hx
    exact DFunLike.congr_fun hy ⟨x,this⟩)
  refine ⟨dual U.mkQ l, hl, fun x hx => ?_⟩
  have : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hx
  change l (U.mkQ x) = 0
  rw [this, map_zero]

/-- For passing weighted sums of endomorphisms through H¹. -/
def onHere : End M →ₗ[Λ p] Module.End (Λ p) (Here M) where
  toFun := Here.map
  map_add' f g := LinearMap.ext fun x => funext fun q =>
    DFunLike.congr_fun
      (Hom.H1_add (Hom.res f (visit S q)) (Hom.res g (visit S q))) (x q)
  map_smul' r f := LinearMap.ext fun x => funext fun q =>
    DFunLike.congr_fun (Hom.H1_smul (Hom.res f (visit S q)) r) (x q)

end BSD.P8.Mazur.Price

namespace BSD.P8.Mazur.Price

open BSDSpec.Mazur BSDSpec.Kato
open Common Common.CRep P6 P6.Length _root_.CategoryTheory CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {E : EC ℚ} {S : Finset Primes}
variable {hs : E.Eligible p S} {k : ℕ} {t : Basin p}

open CharacterModule (dual)

/-- Transport the projector through an intertwining relation. -/
lemma transport {R X Y : Type} [Monoid R] [AddCommMonoid R] [Module (Λ p) R]
    [AddCommGroup X] [Module (Λ p) X] [AddCommGroup Y] [Module (Λ p) Y]
    (s : A p →* R) (u : Winds p Y) (f : R →ₗ[Λ p] Module.End (Λ p) X)
    (π : Y →ₗ[Λ p] X) (nat : ∀ a x, π (u a x) = f (s a) (π x)) (k : ℕ) (x : Y) :
    π (coin k u x) = f (coin k s) (π x) := by
  simp only [coin, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, nat]

variable (P : Punt hs k t) (T : PT hs.mem P.duet) (m : Measure t k)

def proj : P.D ⟶ P.D :=
  coin (R := End P.D) k P.wind

lemma post_proj (x : t.Xi) :
    P.post (coin k t.path x) = Here.map (proj P) (P.post x) :=
  transport P.wind t.path onHere P.post P.post_path k x

def toll : (Crew hs k).H1 →ₗ[Λ p] t.Ch :=
  (dual P.post).comp (T.probe.comp P.hoist.H1)

lemma agrees (z : (Crew hs k).Z1) :
    P.Agrees (toll P T (H1.mk z)) z := by
  intro K x y h r a ha
  have e : toll P T (H1.mk z) y = T.probe (H1.mk (P.hoist.Z1 z))
      (sing P.D hs.mem (H1.mk x)) := by
    rw [h, ← Hom.H1_mk]
    rfl
  rw [e]
  exact T.talk K x (P.hoist.Z1 z) r a ha

include T in
lemma fg : Module.Finite (Λ p) (CharacterModule (P.records m).S) := by
  have := T.fg
  exact Module.Finite.of_surjective (dual (P.sel m).subtype)
    (CharacterModule.dual_surjective_of_injective _ (P.sel m).subtype_injective)


open Patch
open Brand (Branch sign)
open PowerSeries (C)

/-- Load with denominator 2b; if odd with vanishing residual invariants,
fix that denominator to 1. -/
theorem reload {τ : Branch p} (hs : E.Eligible p S)
    {y : E.cofShape → ℤ} (hy : E.Vane (sign τ) y) (ss : Prop)
    (van : ss → p.val ≠ 2 ∧ Global.Vanished hs τ) :
    ∃ (b : ℤ_[p]) (z : (Crew hs τ).Z1),
      (ss → 2*b = 1) ∧
      E.Crit y p (wind τ) {p} b (fun g => z (GalS.proj ℚ S g)) ∧
      Weight (H1.mk z) (2*b) (minimal p (Crew hs τ)) := by
  obtain ⟨b,z,crit,w⟩ := load hs hy
  by_cases h : ss; swap
  · exact ⟨_,_,fun e => (h e).elim,crit,w.twice⟩
  obtain ⟨odd,v⟩ := van h
  obtain ⟨u,hu⟩ := (unit_two odd).exists_right_inv
  obtain ⟨q,_,ht,h2⟩ := tall p
  obtain ⟨e⟩ := Global.free v q (w.2 q ht h2).1.some
  obtain ⟨x,hx,wt⟩ := w.twice.represent odd e
  obtain ⟨z',rfl⟩ := H1.mk_surjective x
  refine ⟨u,z',fun _ => hu,?_, by rwa [hu]⟩
  refine EC.Crit.unscale ?_ w.twice.1
  rw [show 2*b*u = b by linear_combination b*hu]
  refine crit.coin (continuous_wind _) ?_
  obtain ⟨v,hv⟩ := (H1.mk_eq_zero_iff (z - C (2*b) • z')).mp (by
    rw [map_sub,map_smul,hx,sub_self])
  have : z = C (2*b) • z' + (Crew hs τ).coboundary v := by rw [hv]; abel
  exact ⟨v, congrArg (fun z : (Crew hs τ).Z1 => fun g => z (GalS.proj ℚ S g)) this⟩

/-! ## Passing to a Selmer condition and a branch -/

namespace Bridge
open Function
open CharacterModule (dual_surjective_of_injective)

abbrev selDual := CharacterModule (P.sel m)
abbrev branch : Submodule (Λ p) (selDual P m) := shade k (dualWinds (P.action m))

/-- Restriction to fine classes. -/
def strip : selDual P m →ₗ[Λ p] CharacterModule (hear P.D).ker :=
  dual (Submodule.inclusion (show (hear P.D).ker ≤ P.sel m from fun x hx =>
    ⟨0,m.U.zero_mem, by rw [map_zero,show hear P.D x = 0 from hx]⟩))

abbrev collect := m.mark.rangeRestrict.comp (toll P T)

/-! ### Full sequence maps and restriction -/

abbrev there := CharacterModule (Here P.D)
abbrev world := CharacterModule P.D.H1

def stamp := m.mark.rangeRestrict.comp (dual P.post)
def phi := dual (hear P.D)
def pi := dual (P.sel m).subtype

lemma stamp_surj : Surjective (stamp P m) := by
  have inj : Injective P.post := (sing_injective P.D hs.mem).comp P.inj
  exact m.mark.surjective_rangeRestrict.comp (dual_surjective_of_injective _ inj)

lemma pi_surj : Surjective (pi P m) :=
  dual_surjective_of_injective _ (P.sel m).subtype_injective

lemma pi_zero (x : world P) (hx : pi P m x = 0) :
    ∃ l, phi P l = x ∧ stamp P m l = 0 := by
  obtain ⟨l,e,o⟩ := away (hear P.D) (m.U.map P.post) _ hx
  exact ⟨l,e,Subtype.ext (m.seen _ (fun x hx => o _ ⟨x,hx,rfl⟩))⟩


/-- Fine Selmer classes. -/
abbrev fines := (hear P.D).ker

abbrev restrict := dual (fines P).subtype

lemma restrict_surj : Surjective (restrict P) :=
  dual_surjective_of_injective _ (fines P).subtype_injective

lemma strip_pi (x) : strip P m (pi P m x) = restrict P x := rfl

lemma restrict_zero (x : world P) :
    restrict P x = 0 ↔ ∃ l, phi P l = x := by
  constructor
  · intro h
    exact QModZ.factor (hear P.D).toAddMonoidHom _ (fun y hy =>
      DFunLike.congr_fun h (⟨y,hy⟩ : (hear P.D).ker))
  · rintro ⟨l,rfl⟩
    exact DFunLike.ext _ _ (fun (y : (hear P.D).ker) => (congrArg l (show hear P.D y = 0 from y.2)).trans
      (map_zero l))

/-! ### Projectors with factor 2 -/

def cThere := dual (Here.map (proj P))
def cWorld := dual (proj P).H1

def action : Winds p P.D.H1 where
  toFun a := (P.wind a).H1
  map_one' := by
    rw [map_one]
    exact Hom.H1_id
  map_mul' a b := by
    rw [map_mul]
    exact Hom.H1_comp (P.wind b) (P.wind a)

def fineAction : Winds p (fines P) :=
  subWinds (action P) _ (by
    intro a x hx
    change hear P.D ((P.wind a).H1 x) = 0
    rw [hear_map, show hear P.D x = 0 from hx,map_zero])

abbrev highWind := dualWinds (P.action m)
abbrev lowWind := dualWinds (fineAction P)

abbrev cSel := coin k (highWind P m)
abbrev cFine := coin k (lowWind P)

lemma c_sub {X : Type} [AddCommGroup X] [Module (Λ p) X]
    (s : Winds p X) (f : X →ₗ[Λ p] P.D.H1) (h : ∀ a x, f (s a x) = action P a (f x))
    (y : world P) :
    dual f (cWorld P y) = coin k (dualWinds s) (dual f y) := by
  rw [coin_dual]
  exact DFunLike.ext _ _ (fun x => congrArg y
    (transport P.wind s (show End P.D →ₗ[Λ p] _ from h1Hom) f h k x).symm)

lemma c_pi (x : world P) : pi P m (cWorld P x) = cSel P m (pi P m x) :=
  c_sub P _ _ (P.coe_action m) x

lemma c_restrict (x : world P) : restrict P (cWorld P x) = cFine P (restrict P x) :=
  c_sub P _ _ (fun _ _ => rfl) x

abbrev last := shade k (lowWind P)

def finalMap : branch P m →ₗ[Λ p] last P :=
  (strip P m).restrict (by
    intro x hx
    refine (shade_mem k (lowWind P) _).mpr (fun a ha => ?_)
    rw [← map_smul, ← (shade_mem k (highWind P m) _).mp hx a ha]
    rfl)

lemma coin_two {X : Type} [AddCommGroup X] [Module (Λ p) X]
    (s : Winds p X) {x} (hx : x ∈ shade k s) : coin k s x = (2 : Λ p) • x := by
  rw [coin_of_mem _ _ hx,two_smul,two_smul]

lemma c_phi (l : there P) : phi P (cThere P l) = cWorld P (phi P l) :=
  DFunLike.ext _ _ (fun x => congrArg l (hear_map _ x).symm)

lemma c_probe (z : P.M.H1) :
    T.probe (P.hoist.H1 (P.cut.H1 z)) = cThere P (T.probe z) := by
  simpa only [cThere, Hom.H1_comp, LinearMap.comp_apply] using
    T.probe_nat _ (proj P) P.projectile z

lemma c_stop (x : world P) :
    T.stop (cWorld P x) = mini P.hoist (mini P.cut (T.stop x)) :=
  Subtype.ext ((T.stop_nat _ (proj P) P.projectile x).trans (mini_comp ..).symm)


lemma c_mem (x) : cSel P m x ∈ branch P m := coin_mem _ _ _

lemma c_two {x} (hx : x ∈ branch P m) : cSel P m x = (2 : Λ p) • x := coin_two (highWind P m) hx

lemma c_stamp (l : there P) : stamp P m (cThere P l) = (2 : Λ p) • stamp P m l := by
  have e : dual P.post (cThere P l) = dual (coin k t.path) (dual P.post l) :=
    DFunLike.ext _ _ (fun x => congrArg l (post_proj P x).symm)
  rw [stamp, LinearMap.comp_apply, e, ← coin_dual]
  exact Subtype.ext (coin_mark _ _ _ m.winds _)

lemma detects (l : there P) (h : stamp P m l = 0) :
    pi P m (phi P (cThere P l)) = 0 := by
  apply DFunLike.ext
  intro x
  obtain ⟨w,hw,ew⟩ := x.property
  change l (Here.map (proj P) (hear P.D x)) = 0
  rw [← ew,← post_proj]
  exact m.detects _ (congrArg Subtype.val h) w hw

private lemma descend {R Y X A : Type} [CommRing R] [AddCommGroup Y] [Module R Y]
    [AddCommGroup X] [Module R X] [AddCommGroup A] [Module R A]
    (π : Y →ₗ[R] X) (surj : Surjective π)
    (i : Y →ₗ[R] A) (h : ∀ y, π y = 0 → i y = 0) :
    ∃ j : X →ₗ[R] A, ∀ y, j (π y) = i y := by
  let e := π.quotKerEquivOfSurjective surj
  refine ⟨(π.ker.liftQ i (fun {y} => h y)).comp e.symm.toLinearMap, fun y => ?_⟩
  have : e.symm (π y) = π.ker.mkQ y := e.symm_apply_eq.mpr rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, this]
  exact Submodule.liftQ_apply ..

lemma middle :
    ∃ g : m.mark.range →ₗ[Λ p] branch P m,
      ∀ l : there P, (g (stamp P m l)).val = pi P m (phi P ((2 : Λ p) • cThere P l)) := by
  let g₀ := (pi P m).comp ((phi P).comp ((2 : Λ p) • cThere P))
  let g := g₀.codRestrict (branch P m) (fun l => by
    change pi P m (phi P ((2 : Λ p) • cThere P l)) ∈ _
    rw [← map_smul,c_phi,c_pi]
    exact c_mem P m _)
  obtain ⟨u,h⟩ := descend _ (stamp_surj P m) g (fun l hl => by
    apply Subtype.ext
    change pi P m (phi P ((2 : Λ p) • cThere P l)) = 0
    rw [map_smul,map_smul,detects _ _ _ hl,smul_zero])
  exact ⟨u,fun l => congrArg Subtype.val (h l)⟩

lemma collect_cut (z) :
    collect P T m (P.cut.H1 z) = (2 : Λ p) • stamp P m (T.probe z) := by
  change stamp P m (T.probe (P.hoist.H1 (P.cut.H1 z))) = _
  rw [c_probe,c_stamp]

lemma complex (z : P.M.H1) :
    phi P ((2 : Λ p) • cThere P (T.probe z)) = 0 := by
  have h : (2 : Λ p) • phi P (T.probe z) = 0 := by
    simpa only [two_smul,phi] using T.comp_probe z
  rw [map_smul,c_phi,← map_smul,h,map_zero]

/-- The four-term sequence on the branch. -/
lemma link : Link (collect P T m) (branch P m) (last P) := by
  obtain ⟨g,h⟩ := middle P m
  refine ⟨g, finalMap P m, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change (g (stamp P m (T.probe (P.hoist.H1 x)))).val = 0
    rw [h, complex, map_zero]
  · intro x hx
    obtain ⟨l,rfl⟩ := stamp_surj P m x
    obtain ⟨s,hs',hz⟩ := pi_zero P m _ ((h l).symm.trans (congrArg Subtype.val hx))
    have h0 : phi P ((2 : Λ p) • cThere P l - s) = 0 := by rw [map_sub,hs',sub_self]
    obtain ⟨z,he⟩ := T.exact_probe _ h0
    refine ⟨3, P.cut.H1 z, ?_⟩
    rw [collect_cut,he,map_sub,hz,sub_zero,map_smul,c_stamp,← mul_smul,← mul_smul]
    rw [pow_succ,sq]
  · intro x
    obtain ⟨l,rfl⟩ := stamp_surj P m x
    apply Subtype.ext
    change strip P m (g (stamp P m l)) = 0
    rw [h,strip_pi,restrict_zero]; exact ⟨_,rfl⟩
  · intro y hy
    obtain ⟨x,hx⟩ := pi_surj P m y.val
    obtain ⟨l,rfl⟩ := (restrict_zero P x).mp (by rw [← strip_pi P m,hx]; exact congrArg Subtype.val hy)
    refine ⟨2, stamp P m l, Subtype.ext ?_⟩
    rw [h, map_smul,c_phi,map_smul,c_pi,hx,c_two _ _ y.property,sq,mul_smul]; rfl
  · intro w
    obtain ⟨x,hx⟩ := restrict_surj P w.val
    exact ⟨⟨_,c_mem P m (pi P m x)⟩,Subtype.ext (by
      change strip P m (cSel P m (pi P m x)) = (2 : Λ p) • w.val
      rw [← c_pi,strip_pi,c_restrict,hx]
      exact coin_two (lowWind P) w.property)⟩

/-! ### Fine dual to H² -/

lemma bridge :
    ∃ j : last P →ₗ[Λ p] minimal p (Crew hs k),
      ∀ (y : last P) x, restrict P x = y.val → j y = mini P.cut (T.stop x) := by
  obtain ⟨u,hu⟩ := descend (restrict P) (restrict_surj P) T.stop (by
    intro x hx
    obtain ⟨l,rfl⟩ := (restrict_zero P x).mp hx
    exact T.comp_stop l)
  refine ⟨(mini P.cut).comp (u.comp (last P).subtype), fun y x e => ?_⟩
  change mini P.cut (u y.val) = _
  rw [← e, hu]

section

variable (j : last P →ₗ[Λ p] minimal p (Crew hs k))
variable (nat : ∀ (y : last P) x, restrict P x = y.val → j y = mini P.cut (T.stop x))
include nat

lemma ker_bridge (y) (hw : j y = 0) : (2 : Λ p)^2 • y = 0 := by
  obtain ⟨x,e⟩ := restrict_surj P y.val
  rw [nat y x e] at hw
  obtain ⟨l,(hl : phi P _ = _)⟩ := T.exact_stop (cWorld P x) (by rw [c_stop,hw,map_zero])
  have he : restrict P ((2 : Λ p) • cWorld P x) = 0 := by
    rw [restrict_zero]; exact ⟨l,by rw [hl,two_smul,two_smul]⟩
  have two : cFine P y.val = (2 : Λ p) • y.val := coin_two (lowWind P) y.property
  rw [map_smul,c_restrict,e,two,← mul_smul,← sq] at he
  exact Subtype.ext he

abbrev cost := (localAt P.M p).H 2

def loc : minimal p (Crew hs k) →ₗ[Λ p] cost P :=
  (restriction P.M p 2).comp ((minimal p P.M).subtype.comp (mini P.hoist))

lemma joins : Joins j (loc P) where
  comp y := by
    obtain ⟨x,e⟩ := restrict_surj P y.val
    change restriction P.M p 2 (mini P.hoist (j y)).1 = 0
    rw [nat y x e,← c_stop]
    exact T.sunk _
  lift y hy := by
    obtain ⟨x,hx⟩ := T.onto (mini P.hoist y) hy
    let z : last P := ⟨cFine P (restrict P x), coin_mem _ (lowWind P) _⟩
    refine ⟨3, z, ?_⟩
    have hx' : T.stop x = (2 : Λ p) • mini P.hoist y := by rw [hx,two_smul,two_smul]
    rw [nat z (cWorld P x) (c_restrict P x), c_stop, mini_right _ _ P.right, hx',
      map_smul, mini_right _ _ P.right]
    rw [pow_succ,sq,mul_smul,mul_smul]

lemma bij (odd : p.val ≠ 2) [Subsingleton (cost P)] : Bijective j := by
  have u : IsUnit (2 : Λ p) := by simpa [map_ofNat] using (unit_two odd).map C
  refine ⟨(injective_iff_map_eq_zero _).mpr
    (fun _ hw => (u.pow 2).smul_eq_zero.mp (ker_bridge P T j nat _ hw)),
    fun y => ?_⟩
  obtain ⟨n,x,hx⟩ := (joins P T j nat).lift y (Subsingleton.elim _ _)
  obtain ⟨r,hr⟩ := (u.pow n).exists_left_inv
  exact ⟨r • x,by rw [map_smul,hx,← mul_smul,hr,one_smul]⟩

lemma sameGauge (v : Ideal (Λ p)) [v.IsPrime] (ht : v.height = 1) (two : (2 : Λ p) ∉ v) :
    gauge v.primeCompl (last P) = gauge v.primeCompl (minimal p (Crew hs k)) := by
  have := (T.local_finite P.finite).1
  exact (joins P T j nat).same v ht two
    (fun x hx => ⟨_,v.primeCompl.pow_mem two 2,ker_bridge P T j nat _ hx⟩)

end

include T in
lemma reprice (ss : Prop) (hs' : ss → p.val ≠ 2 ∧ Subsingleton (cost P))
    {z : (Crew hs k).H1} {b : Z p} (w : Weight z b (minimal p (Crew hs k))) :
    Weight z b (last P) := by
  obtain ⟨j,n⟩ := bridge P T
  have eq : ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 → (2 : Λ p) ∉ v →
      gauge v.primeCompl (last P) = gauge v.primeCompl (minimal p (Crew hs k)) := by
    by_cases h : ss
    · obtain ⟨odd,_⟩ := hs' h
      intro v _ _ _
      exact gauge_equiv _ (LinearEquiv.ofBijective j (bij P T j n odd))
    · exact sameGauge P T j n
  refine ⟨w.1,fun v _ ht h2 => ?_⟩
  rw [eq v ht h2]
  exact w.2 v ht h2

end Bridge

open Comparator.Kato (placesQ)

public theorem canPlay (P : Punt hs k t)
    {W : WeierstrassCurve ℤ} (F : Frame W p placesQ E.cofShape)
    (log : Log (W.baseChange ℚ) p)
    (vane : E.Vane ((-1)^k) (F.y ((-1)^k)))
    (residual : Strong W p → Global.Vanished hs k ∧ Subsingleton (localAt P.D p).invariants)
    (presents : ∀ m : Measure t k,
      Presents placesQ log (fun y => t.ask y ∈ m.U) (P.records m))
    (ident : ∀ (b : Z p) (z : (Crew hs k).Z1) (chip : t.Ch),
      E.Crit (F.y ((-1)^k)) p (Patch.wind k) {p} b (fun g => z (GalS.proj ℚ S g)) →
      P.Agrees chip z → Identity F t k (2*b) chip) :
    CanPlay F log t k := by
  obtain ⟨T⟩ := PT.available hs.mem P.duet
  obtain ⟨b,z,den,crit,wt⟩ := reload (τ := k) (y := F.y ((-1)^k)) hs
    (by rwa [Brand.sign_nat]) (Strong W p) (fun h => ⟨h.2,(residual h).1⟩)
  refine ⟨2*b, toll P T (H1.mk z), wt.1, den, ident b z _ crit (agrees P T z), ?_⟩
  have top := Bridge.reprice P T (Strong W p)
    (fun h => ⟨h.2,T.local_trivial (residual h).2⟩) wt
  intro m
  obtain ⟨d,L,hn,ho,price,paid⟩ := charge m.reaches (Bridge.link P T m) top Global.plain
  refine ⟨d,L,hn,ho,price,_,presents m,fg P T m,fun hL => ?_⟩
  obtain ⟨tors,len⟩ := paid hL
  exact ⟨tors,fun v _ ht two => (len v ht two).symm⟩

end BSD.P8.Mazur.Price

end OAI.NumberTheory.BirchSwinnertonDyer
