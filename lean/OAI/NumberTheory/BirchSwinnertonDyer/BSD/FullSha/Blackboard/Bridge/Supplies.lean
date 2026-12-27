module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Bridge

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.DVR
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExtResidue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# Arithmetic grid existence
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD.Common

namespace BSD.FullSha.Blackboard

open P2 Filter IsLocalRing
variable {O : Type} [CommRing O]

namespace Bridge

variable {X : Surface} {M : Sketch O X.n} (B : Bridge X M)
variable {K L : Level} {i : O →+* K} {i' : O →+* L}

abbrev ups (h : K ≤ L) : K →+* L := (Level.incl h).toRingHom

lemma ups_comp (h : K ≤ L) (hi : B.Compatible i) (hi' : B.Compatible i') :
    (ups h).comp i = i' := by
  ext x
  exact DFunLike.congr_fun (hi.trans hi'.symm) x

lemma image_ups (h : K ≤ L) (hi : B.Compatible i) (hi' : B.Compatible i') (x : M.G.pt i) :
    B.image hi' (M.G.map _ (B.ups_comp h hi hi') x) = B.image hi x := by
  apply congrArg B.equiv
  rw [GS.map_map]
  rfl

@[instance_reducible]
def levels : RingNet Level Qbar where
  obj K := K
  map := ups
  ι K := algebraMap K Qbar
  map_refl _ := rfl
  map_trans _ _ := rfl
  ι_map _ := rfl
  surj x := by
    obtain ⟨K,hK⟩ := Level.exists_mem x
    exact ⟨K,⟨x,hK⟩,rfl⟩
  inj h := ⟨_,le_rfl,Subtype.ext h⟩

lemma eventually_mem (x : Qbar) : ∀ᶠ K : Level in atTop, x ∈ K.toIntermediateField := by
  obtain ⟨K,hK⟩ := Level.exists_mem x
  exact (eventually_ge_atTop K).mono fun _ h => h hK

lemma eventually_sub {ι : Type} (l : Filter ι) {S : Type} [CommRing S]
    (φ : O →+* S) (T : ι → Subring S)
    (h : ∀ x, ∀ᶠ i in l, x ∈ T i) (hO : Algebra.FiniteType ℤ O) :
    ∀ᶠ i in l, ∀ x, φ x ∈ T i := by
  obtain ⟨s,hs⟩ := hO.1
  filter_upwards [eventually_all.mpr fun x : s => h (φ x.val)] with i hi x
  let U := (T i).comap φ
  let V : Subalgebra ℤ O := { U with algebraMap_mem' := fun z => intCast_mem U z }
  have H : ⊤ ≤ V := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact fun y hy => hi ⟨y,hy⟩
  exact H (show x ∈ (⊤ : Subalgebra ℤ O) from trivial)

lemma eventually_compatible : ∀ᶠ K : Level in atTop, ∃ i : O →+* K, B.Compatible i := by
  filter_upwards [eventually_sub atTop B.base (fun K => K.toIntermediateField.toSubring)
    eventually_mem B.finite] with K hK
  exact ⟨B.base.codRestrict K.toIntermediateField hK,rfl⟩

lemma eventually_range (x : X.Pt) : ∀ᶠ K : Level in atTop, ∀ (i : O →+* K) (hi : B.Compatible i),
    x ∈ Set.range (B.image hi) := by
  obtain ⟨L,j,hj⟩ := B.eventually_compatible.exists
  let b : (levels.tail L).Base B.base :=
    { of := fun t => (ups t.le).comp j
      map_of := fun _ => rfl
      ι_of := fun _ => hj }
  have : Smooth M.G.space.scheme.hom := inferInstanceAs (Smooth M.G.scheme.hom)
  obtain ⟨t,y,hy⟩ := b.exists_pt (X := M.G.space) (B.equiv.symm x)
  let u : O →+* t.val := b.of t
  have hu : B.Compatible u := b.ι_of t
  filter_upwards [eventually_ge_atTop t.val] with K h i hi
  refine ⟨_, (B.image_ups h hu hi y).trans ?_⟩
  exact (congrArg B.equiv hy).trans (B.equiv.apply_symm_apply x)

/-- A place below. -/
lemma exists_refines (h : K ≤ L) (w : FPlace L) :
    ∃ v : FPlace K, v.p = w.p ∧ Refines (ups h) v w := by
  let := (ups h).toAlgebra
  exact ⟨w.below K,w.p_below _,w.abs_algebraMap⟩

lemma eventually_fits_ex : ∃ S : Finset Nat.Primes,
    ∀ᶠ L : Level in atTop, ∀ i' : O →+* L, B.Compatible i' →
      ∀ w, w.p ∉ S → Fits i' w := by
  obtain ⟨K,i,hi⟩ := B.eventually_compatible.exists
  have hf : {v | ¬ Fits i v}.Finite := eventually_sub cofinite i (fun v => (ringAt v).toSubring)
    FPlace.eventually_norm_le_one B.finite
  use (hf.image FPlace.p).toFinset
  filter_upwards [eventually_ge_atTop K] with L h i' hi' w hw x
  obtain ⟨v,e,hv⟩ := exists_refines h w
  have hfit : Fits i v := by
    by_contra hn
    exact hw (Set.Finite.mem_toFinset _ |>.mpr ⟨v,hn,e⟩)
  rw [← B.ups_comp h hi hi', RingHom.comp_apply, hv]
  exact hfit x

abbrev tests (T : Finset Nat.Primes) (K : Level) : Set (FPlace K) := {v | v.p ∈ T}

lemma tests_finite (T) (K) : (tests T K).Finite := by
  have h : (T : Set Nat.Primes)ᶜ ∈ cofinite := by rw [mem_cofinite,compl_compl]; exact T.finite_toSet
  have : (tests T K)ᶜ ∈ cofinite := FPlace.tendsto_p h
  rwa [mem_cofinite,compl_compl] at this

lemma tests_nonempty {T : Finset Nat.Primes} (hne : T.Nonempty) (K) : (tests T K).Nonempty := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨v,hv⟩ := FPlace.below_surjective ℚ K (ratPlace p)
  refine ⟨v,?_⟩
  change v.p ∈ T
  rw [← v.p_below ℚ,hv]
  exact hp

lemma eventually_primitive (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∀ᶠ L : Level in atTop, ∃ ζ : L, IsPrimitiveRoot ζ ℓ := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar ℓ
  filter_upwards [eventually_mem ζ] with L h
  refine ⟨⟨ζ,h⟩,?_⟩
  exact IsPrimitiveRoot.of_map_of_injective hζ (algebraMap L Qbar).injective

variable {T : Finset Nat.Primes}

/-- A unit-size linear form over any high level frames all points
coming from the lower level, even on reductions at all test places. -/
lemma eventually_frame (hi : B.Compatible i)
    (fits : ∀ v ∈ tests T K, Fits i v) (m : ℕ) :
    ∀ᶠ L : Level in atTop, ∀ (h : K ≤ L) (i' : O →+* L) (hi' : B.Compatible i')
      (fits' : ∀ w ∈ tests T L, Fits i' w),
      ∃ b : Fin X.n → L, ∃ norm : ∀ w : Place L, ∀ j, w.abs (b j) ≤ 1,
      ∀ w, ∀ hw : w ∈ tests T L,
        m < Nat.card (ResidueField (ringAt w)) ∧
        ∀ x, M.Frame (fun j => ⟨b j,norm (.finite w) j⟩)
          (M.lift (fits' w hw) (M.G.map _ (B.ups_comp h hi hi') x)) := by
  let q (v : FPlace K) := Nat.card (ResidueField (ringAt v))
  obtain ⟨N,hN⟩ := ((tests_finite T K).image fun v => max (q v) (q v ^ X.n)).bddAbove
  obtain ⟨ℓ,hℓ,hp⟩ := Nat.exists_infinite_primes (max N m + 1)
  filter_upwards [eventually_primitive ℓ hp.pos] with L hL h i' hi' fits'
  obtain ⟨ζ,hζ⟩ := hL
  have norm (w : Place L) : w.abs ζ = 1 :=
    (pow_eq_one_iff_of_nonneg (w.abs.nonneg _) hp.pos.ne').mp
      (by rw [← map_pow,hζ.pow_eq_one,map_one])
  refine ⟨fun j => ζ ^ j.val, fun w j => by rw [map_pow,norm,one_pow], ?_⟩
  intro w hw
  obtain ⟨v,e,hr⟩ := exists_refines h w
  have hv : v ∈ tests T K := show v.p ∈ T from e.symm ▸ hw
  have hq : max (q v) (q v ^ X.n) ≤ N := hN ⟨v,hv,rfl⟩
  let z : ringAt w := ⟨ζ,(norm (.finite w)).le⟩
  have ho := hr.order_res hp z hζ (show q v < ℓ by omega)
  refine ⟨lt_of_lt_of_le (show m < orderOf (res w z) by omega) orderOf_le_card,?_⟩
  intro x
  have : q v ^ X.n < orderOf (res w z) := by omega
  exact hr.frame_power z this (B.ups_comp h hi hi') (fits v hv) (fits' w hw) x

variable (P : M.Pins X.g) {s : ℕ}

lemma reduction_unique (v : FPlace K) (hv : Fits i v) (x y : M.G.pt i)
    (hx : ∃ t, stride s • x = P.atPt i t) (hy : ∃ t, stride s • y = P.atPt i t)
    (h : M.reduction hv x = M.reduction hv y) : x = y := by
  obtain ⟨t,hx⟩ := hx
  obtain ⟨u,hy⟩ := hy
  have he : t = u := by
    apply P.sep ((res v).comp hv.base)
    change P.atPt _ _ = P.atPt _ _
    rw [← P.reduction_atPt, ← P.reduction_atPt, ← hx, ← hy,map_nsmul,map_nsmul,h]
  apply (M.lift hv).injective
  apply M.G.nsmul_ext_residue (stride s) ?_ h
  · rw [← map_nsmul, ← map_nsmul, hx, hy, he]
  · simpa [stride,map_ofNat] using (M.un.map hv.base).pow s

local instance stride_ne (s : ℕ) : NeZero ((stride s : ℕ) : Qbar) :=
  ⟨by unfold stride; exact_mod_cast pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)⟩

local instance sites_finite (r s) : Finite (Sites X r s) := by
  have : Finite (ntors X.Pt (stride s)) := X.A.finite_ntors _ _
  exact inferInstanceAs (Finite (Fin r × ntors X.Pt (stride s)))

lemma sites_card (r s) : Nat.card (Sites X r s) = r * stride s ^ (2 * X.g) := by
  rw [Sites,Nat.card_prod,Nat.card_fin]
  exact congrArg (r * ·) (X.A.card_ntors (algebraMap X.K Qbar) (stride s))


lemma aliases (s) : ∃ a : Fin P.r → X.Pt, ∀ j, stride s • a j = B.pin P j :=
  Classical.skolem.mp fun _ => X.A.surjective_nsmul _ _ _

def node (a : Fin P.r → X.Pt) (t : Sites X P.r s) := a t.1 + t.2.val

section
variable (a : Fin P.r → X.Pt) (ha : ∀ j, stride s • a j = B.pin P j)
include ha

lemma node_smul (t : Sites X P.r s) : stride s • node P a t = B.pin P t.1 := by
  rw [node,smul_add,ha,t.2.property,add_zero]

lemma node_injective : Function.Injective (node (s := s) P a) := by
  intro t u e
  have et : t.1 = u.1 := P.sep _ (B.equiv.injective (show B.pin P t.1 = B.pin P u.1 by
    rw [← B.node_smul P a ha, ← B.node_smul P a ha,e]))
  rw [node,node,et,add_right_inj] at e
  exact Prod.ext et (Subtype.ext e)

lemma over (hi : B.Compatible i) (t : Sites X P.r s)
    (x : M.G.pt i) (hx : B.image hi x = node P a t) :
    ∃ j, stride s • x = P.atPt i j := by
  refine ⟨t.1, B.image_injective hi ?_⟩
  rw [map_nsmul,hx,image_pin,B.node_smul P a ha]
end

public theorem supplies_impl : ∃ S, B.Supplies P S := by
  obtain ⟨S,hS⟩ := B.eventually_fits_ex
  refine ⟨S, B.eventually_compatible, fun _ => sites_finite _ _, B.aliases P, ?_⟩
  intro T hne hT menu _ z s a ha
  have fits : ∀ᶠ K : Level in atTop, ∀ i : O →+* K, B.Compatible i → ∀ v ∈ tests T K, Fits i v :=
    hS.mono fun _ h i hi v hv => h i hi v fun hn => Finset.disjoint_left.mp hT hn hv
  let I := Sites X P.r s
  obtain ⟨K,hfits,⟨i,hi⟩,hx,hy⟩ := (fits.and (B.eventually_compatible.and
    ((eventually_all.mpr fun t : I => B.eventually_range (node P a t)).and
      (eventually_all.mpr fun m => B.eventually_range (z m))))).exists
  choose x hx using fun t => hx t i hi
  choose y hy using fun m => hy m i hi
  filter_upwards [B.eventually_frame hi (hfits i hi) (Nat.card menu), eventually_ge_atTop K, fits]
    with L hL h fits' i' hi'
  specialize fits' i' hi'
  obtain ⟨b,norm,hb⟩ := hL h i' hi' fits'
  let map := M.G.map _ (B.ups_comp h hi hi')
  have frame (p : M.G.pt i) : M.Frame b (map p) := by
    obtain ⟨w,hw⟩ := tests_nonempty hne L
    have t := ((hb w hw).2 p).map _ (fits' w hw).compat
    rw [M.map_inc_lift] at t
    exact t
  let H : Grid M i' s I menu := {
    site := fun t => map (x t)
    z := fun m => map (y m)
    b := b
    norm := norm
    frame := by intros; rw [← map_add, ← map_nsmul]; apply frame }
  have hs (t) : B.image hi' (H.site t) = node P a t :=
    (B.image_ups h hi hi' _).trans (hx t)
  have ho (t) := B.over P a ha hi' t _ (hs t)
  refine ⟨H, ?_,hs,fun m => (B.image_ups h hi hi' _).trans (hy m)⟩
  refine ⟨sites_card _ _, ho, tests_finite T L, tests_nonempty hne L, fun hw => fits' _ hw,
    fun hw => (hb _ hw).1, ?_, ?_⟩
  · intro w hw t u e
    have he := reduction_unique P w (fits' w hw) _ _ (ho t) (ho u) e
    exact B.node_injective P a ha (by rw [← hs, ← hs,he])
  · intro w hw t m
    rw [← map_add, ← map_nsmul]
    change M.Frame _ (M.lift _ (stride s • (map (x t) + map (y m))))
    rw [← map_add, ← map_nsmul]
    exact (hb w hw).2 _

end Bridge
end BSD.FullSha.Blackboard

end OAI.NumberTheory.BirchSwinnertonDyer
