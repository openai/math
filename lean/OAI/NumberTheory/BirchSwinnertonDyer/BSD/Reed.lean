module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Guide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sloop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Dividers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.Gears
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QAdm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tab


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open Common _root_.CategoryTheory CategoryTheory Function

namespace Strict
open Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Opposite
open Plumb Reverb

variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "R" => ℤ_[p]
local notation "r" => Ref.canon ℚ

variable {A D R₀ : Type*} [Category* A] [Abelian A] [Category* D] [Abelian D]
  [Category* R₀] [Preadditive R₀]
  {W : ModuleCat.{0} ℤ ⥤ A} {y : A ⥤ D}
  [W.Additive] [y.Additive]
  [HasCountableLimits A] [HasLimitsOfShape ℕᵒᵖ D]
  {σ : Signal S W y} {u : Spread p W}
  (π : Pact σ u)

omit [HasCountableLimits A] in
lemma port_bounds {X Y : Plumb S A} {f : X ⟶ Y} (k : Levels f p)
    (x : Port S) (i) (h : x.Range i) :
    QuasiIsoAt ((port _ x).map f) i := by
  cases x with
  | B => exact k.B.iso i h
  | L v => exact (k.L v).iso i h
  | G => cases h
  | D => exact k.D.iso i h
  | P => exact k.P.iso i h
  | C => exact (quasiIso_iff _).mp k.compact i

open Splice P3.Paired Ordinary

namespace Guide
variable {L : Lantern R₀ S A}
  {V V' : Coeff} {h : V.Small S p} {h' : V'.Small S p} {P P' : Pair R₀ ℤ}

lemma left_qi (M : CRep R (GalS ℚ S)) (x : Port S) :
    QuasiIso ((port _ x).map ((ambientRes S R r).app M)) :=
  quasi_ambientRes ..

/-- The ambient comparison. -/
def seam (g : Guide σ L h P) : Seam u.U (diagram (V.repS h)) (L.scene.obj P) where
  Z := (ambient S R r).obj (V.repS h)
  left := (ambientRes S R r).app (V.repS h)
  right := π.ev g.track
  lqi := left_qi _
  rqi := port_bounds (π.levels g.track)

variable (g : Guide σ L h P) (g' : Guide σ L h' P')
  (f : V ⟶ V') (w : P ⟶ P')

lemma natural (hh : g.Square g' f w) (x : Port S) (i k) :
    u.U.map (homologyMap ((port _ x).map ((model S p).map (f.repS h h'))) i) ≫
      ((g'.seam π).cmp x i k).hom =
    ((g.seam π).cmp x i k).hom ≫ homologyMap ((port _ x).map (L.scene.map w)) i :=
  Seam.natural _ _ _ _ _
    ((ambientRes S R r).naturality _)
    (π.natural (T := g.track) (T' := g'.track) _ _ _ (fun _ => L.cone_naturality ..) hh)
    ..

variable (hp : p ∈ S)
local notation "v" => (Subtype.mk p hp : S)
local notation "ML" => atFin (V.repS h) v

lemma produce
    (srt : Sortie u.U (ratPlace p).loc (LRep.of (V.localRep p).toCRep)
      _ ((π.ev g.track).L v)) (s : Springlet (V.localRep p)) :
    ∃ b, g.Water hp s b ∧
      ∀ (N : ℕ) t, ((L.scene.obj P).L v).IsRep (𝟭 _) 1
        (N • b + t ≫ ((L.scene.obj P).L v).d 0 1)
        (N • (u.root.hom ≫ u.U.map (bit ((ML).cls1 s.z)) ≫
          ((g.seam π).cmp (.L v) 1 le_rfl).hom)) := by
  refine ⟨_, π.point_L g.track v s.aural, fun N t => ?_⟩
  refine Ferry.corrected s _ srt _ _ ((ML).d_to1 s.z) ?_ _
    ((g.seam π).via (.L v) 1 le_rfl) _ _ _
  exact ContinuousMap.ext fun x => s.res_aural x

end Guide
end Strict
end BSD.P4

/-! ## Ordinary pike -/

namespace BSD.P4
open Common _root_.CategoryTheory CategoryTheory Function

open Strict ZWeight Module
open Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open SharedCat Adic
variable {p : Nat.Primes}
local notation "R" => ℤ_[p]

section
variable {M : ModuleCat.{0} ℤ_[p]} {N : Submodule ℤ_[p] M}

lemma Crisp.tf (h : Crisp N) : TF p (ModuleCat.of R (M ⧸ N)) := by
  rw [TF, ModuleCat.mono_iff_injective]
  change Function.Injective (p.val • LinearMap.id : (M ⧸ N) →ₗ[R] (M ⧸ N))
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x,rfl⟩ := N.mkQ_surjective x
  change p.val • N.mkQ x = 0 at hx
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul R, ← LinearMap.mem_ker, N.ker_mkQ] at hx
  rw [← LinearMap.mem_ker, N.ker_mkQ]
  exact h (Nat.cast_ne_zero.mpr p.2.ne_zero) hx

lemma Crisp.firm (h : Crisp N) {Z : ModuleCat ℤ_[p]} (e : M ≅ Z) :
    Firmly p (Clip.sub N ≫ e.hom) := by
  have j : ExactPair (Clip.sub N) (ModuleCat.ofHom N.mkQ) :=
    ExactPair.of_module (LinearMap.exact_subtype_mkQ _)
  exact ⟨inferInstance, _, e.inv ≫ ModuleCat.ofHom N.mkQ,
    j.of_iso (.refl _) e (.refl _) (by simp) (by simp), h.tf⟩

end

end BSD.P4

namespace BSD.Common.CRep.Plan
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open P4 P4.Strict P4.Strict.Ordinary

variable {p : Nat.Primes} {S : Finset Nat.Primes} {M : CRep ℤ_[p] (GalS ℚ S)}
  (T : M.Plan)
local notation "R" => ℤ_[p]

abbrev post (q : S) := ModuleCat.of R (T q)

abbrev bank (q : S) : T.post q ⟶ ((diagram M).L q).homology 1 :=
  ModuleCat.ofHom (T q).subtype ≫ (atFin M q).h1Equiv.symm.toModuleIso.hom

abbrev append (q : S) : T.post q ⟶ T.deck.condition :=
  ModuleCat.ofHom (T.spanIso.symm.toLinearMap.comp (LinearMap.single R (fun q : S => T q) q))

lemma append_bank (q : S) :
    T.append q ≫ Clip.sub T.span = T.bank q ≫ homologyMap ((diagram M).incl q) 1 := by
  ext x
  change (T.spanIso.symm (Pi.single q x)).val =
    (diagram M).LP q 1 ((atFin M q).h1Equiv.symm x.val)
  apply (fin M).injective
  rw [fin_LP, LinearEquiv.apply_symm_apply]
  funext v
  change (T.spanIso (T.spanIso.symm _) v).val = _
  rw [LinearEquiv.apply_symm_apply]
  by_cases h : v = q
  · subst v; simp
  rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
  rfl

lemma biprod_col {J : Type} [Finite J] [DecidableEq J] (X : J → PMod p) (j : J) :
    biproduct.ι X j ≫ (ModuleCat.biproductIsoPi X).hom =
      ModuleCat.ofHom (LinearMap.single R (fun j => X j) j) := by
  rw [← cancel_mono (ModuleCat.biproductIsoPi X).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply biproduct.hom_ext
  intro k
  rw [Category.assoc, ModuleCat.biproductIsoPi_inv_comp_π]
  by_cases h : j = k
  · subst k
    rw [biproduct.ι_π_self]
    ext x
    exact (Pi.single_eq_same (M := fun j => X j) j x).symm
  · rw [biproduct.ι_π_ne _ h]
    ext x
    exact (Pi.single_eq_of_ne (M := fun j => X j) (Ne.symm h) x).symm

lemma append_iso : IsIso (biproduct.desc T.append) := by
  have : biproduct.desc T.append =
      (ModuleCat.biproductIsoPi T.post).hom ≫ T.spanIso.symm.toModuleIso.hom := by
    apply biproduct.hom_ext'
    intro q
    rw [biproduct.ι_desc, ← Category.assoc, biprod_col]
    rfl
  rw [this]
  infer_instance

lemma firm_bank {T : M.Plan} (h : T.Firm) (q : S) : Firmly p (T.bank q) :=
  Crisp.firm (M := ModuleCat.of R (atFin M q).H1) (h q) _

end BSD.Common.CRep.Plan

namespace BSD.P4
open Common _root_.CategoryTheory CategoryTheory Function ZWeight Strict
open Module hiding Finite Injective
open scoped BSD.ModuleTop

variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]

namespace Coeff
variable {V : Coeff}
def outlying (V : Coeff) (S : Finset Nat.Primes) (p : Nat.Primes) : ℤ :=
  ∑ q ∈ S.erase p, (alog p (V.raft p q) : ℤ)

lemma append_cost (f : V.Flow) (hp : p ∈ S) (h : V.Small S p) :
    Cost ((V.bay h).append ⟨p,hp⟩).hom (V.outlying S p) := by
  have c : Cost (V.emerge hp) (V.outlying S p) := by
    have := fg_surface (V := V) (p := p) (S := S)
    refine ⟨V.emerge_inj hp, (FGP.finite_iff p _).mpr ?_, ?_⟩
    · have w := (V.emerge hp).range.finrank_quotient_add_finrank
      rw [LinearMap.finrank_range_of_inj (V.emerge_inj hp),
        raft_rank (f.fixed p), surface_rank (f.fixed p) hp] at w
      omega
    · rw [alog_quotient_emerge, Nat.cast_sum, outlying]
  exact c.transport (.refl ..) (V.bay h).spanIso (fun _ => LinearEquiv.apply_symm_apply ..)

end Coeff

namespace Strict
variable {Y : Primary} {I : Type} [Finite I] {b : Basis I ℚ_[p] (Y.tangent p)}
local notation "V" => Y.obj

namespace Iceberg
variable (ice : Iceberg Y p b)

def pearl (i : I) : (V).raft p p :=
  ⟨CRep.H1.mk (ice.sp i).z, by
    rw [Coeff.raft, Submodule.mem_comap, (V).sheet_self, ice.exp]
    exact ⟨_, map_nsmul _ _ _⟩⟩

variable (f : Y.obj.Flow) (hp : p ∈ S) (h : Y.obj.Small S p)
local notation "wgt" => weight p (Y.obj.raftInc p p) (Y.obj.bub p ∘ b)
local notation "s" => Y.obj.sloop h
local notation "T" => Y.obj.bay h
local notation "v" => (Subtype.mk p hp : S)

include f in
lemma pearl_cost :
    Cost (nailgun p ice.pearl) (wgt + Nat.card I * (ice.n : ℤ)) := by
  have e : (ice.n : ℤ) = (((p : K)^ice.n)).valuation := by
    rw [Padic.valuation_pow, Padic.valuation_p, mul_one]
  rw [e]
  refine cost_of_based (Coeff.based_page (f.fixed p) b)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)) (fun i => ?_)
  rw [pound, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact ice.exp i

def pike : Pike I s v where
  regular := f.regular hp h
  torsionFree := f.tf hp h
  N := (T).post
  inc := (T).bank
  firm := CRep.Plan.firm_bank (Coeff.firm h)
  add := (T).append
  assemble := (T).append_iso
  add_inc := (T).append_bank
  few _ hq := (V).finite_raft_of_ne (fun e => hq (Subtype.ext e))
  fg := (V).fg_raft p p
  away := (V).outlying S p
  add_cost := Coeff.append_cost f hp h
  n := ice.n
  w := wgt
  probe := ModuleCat.ofHom (nailgun p ice.pearl)
  probe_cost := ice.pearl_cost f

local notation "Pv" => Ordinary.atFin (Y.obj.repS h) v

lemma pike_probe (i : I) :
    grid.col p i ≫ (ice.pike f hp h).probe ≫ (ice.pike f hp h).inc v =
      bit ((Pv).cls1 (ice.sp i).z) := by
  let x : I → (T).post v := ice.pearl
  change _ ≫ ModuleCat.ofHom (nailgun p x) ≫ (T).bank v = _
  rw [← Category.assoc, grid.col_bit, bit_comp]
  exact congrArg _ (((Pv).h1Equiv).symm_apply_eq.mpr (((Pv).h1Equiv_cls1 _).symm))

end Iceberg

variable (f : Y.obj.Flow) (hp : p ∈ S) (h : Y.obj.Small S p)
local notation "s" => Y.obj.sloop h

lemma xi_relation {J : Type} [Fintype J] (m : J → Marking Y) (a : J → R) :
    ∑ j, a j • (m j).xi f hp h = 0 ↔ ∑ j, (a j : K) • (m j).z p = 0 := by
  rw [← (f.unfurl_inj hp h).eq_iff, map_sum, map_zero]
  refine iff_of_eq (congrArg (· = 0) ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.map_smulₛₗ, Marking.xi_unfurl]
  rfl

variable (m : I → Marking Y)
local notation "ξ" => (fun i => Marking.xi (m i) f hp h)
local notation "ζ" => (fun i => Marking.z (m i) p)

lemma xi_indep (inj : Injective (nailgun p ξ)) : LinearIndependent K ζ :=
  indep_inj inj (f.unfurl_inj hp h) (fun i => by rw [pound, Marking.xi_unfurl])

lemma Iceberg.stamp (ice : Iceberg Y p b)
    (hf : (V).Frost p) (li : LinearIndependent K ζ) :
    (s).Stamp ξ ((V).thawIx S p ζ b - ((ice.pike f hp h).w + (ice.pike f hp h).away)) := by
  have r : Nat.card I = finrank K ((V).tangent p) :=
    letI := Fintype.ofFinite I
    (Nat.card_eq_fintype_card ..).trans (finrank_eq_card_basis b).symm
  apply (f.stamp_iff hp h _ ζ (fun i => (m i).xi_unfurl ..) _).mpr
  refine ⟨hf, (f.based_boat_iff h r).mpr ⟨hf, fun i => (m i).z_mem_pool p, li⟩, ?_⟩
  rw [Coeff.thawIx, ite_eq_left hp, sub_zero, add_assoc]

  exact add_sub_cancel_right ..

end Strict
end BSD.P4

/-! ## Scale on amplification -/

namespace BSD.P4
open Common _root_.CategoryTheory CategoryTheory Function

namespace Strict
open Limits SharedCat Adic Probe P3.Vol Reverb

variable {P : Probe} [P.Saturated] {p : Nat.Primes}
  {W : ModuleCat.{0} ℤ ⥤ P.RAb} [W.Additive]
  (u : Spread p W)

lemma complete_amp (W : ModuleCat.{0} ℤ ⥤ P.RAb) [W.Additive] (X : PMod p) :
    Complete p ((amp p W).obj X) := by
  apply Complete.of_isLimit (limit.isLimit ((ampTower p W).obj X))
  intro n
  apply complete_of_killed n.unop
  change _ • 𝟙 (W.obj ((forgetAb _).obj _)) = _
  erw [← W.map_id, ← W.map_nsmul]
  apply (congrArg W.map _).trans (W.map_zero _ _)
  ext x
  exact ModPow.nsmul_eq_zero x

variable (price : ∀ X : ModuleCat.{0} ℤ, Finite X →
  (W.obj X).entropy = ENNReal.ofReal (Real.log (Nat.card X)))

omit [P.Saturated] [W.Additive] in
include price in
lemma size_spread {X : PMod p} (h : Finite X) :
    (u.U.obj X).entropy = ENNReal.ofReal (alog p X * Real.log p) := by
  have := amp.isIso_η W X (alog p X)
    (fun x => show (p.val ^ alog p X • 𝟙 X) x = 0 by rw [finite_kill h]; rfl)
  rw [RAb.entropy_iso (asIso (u.ρ.app X)), ← RAb.entropy_iso (asIso (amp.η W X)),
    price _ h]
  change ENNReal.ofReal (Real.log (Nat.card X)) = _
  rw [FGP.card_eq p X, Nat.cast_pow, Real.log_pow]

lemma complete_spread {X : PMod p} (h : FG X) : Complete p (u.U.obj X) :=
  (complete_amp W X).of_retract (u.ρ.app X) _ (IsIso.hom_inv_id _)

include price

lemma spread_scale : Scale u.U where
  complete := complete_spread u
  size := size_spread u price

omit price
open P3.Raw

lemma sheet_scale {C : Context} [C.R.P.up.Saturated] (u : Spread p (Sheet.base C).W) : Scale u.U :=
  spread_scale u (fun X _ =>
    (Sheet.elen_W (Sheet.base C) X).trans (by rw [Sheet.charge, Sheet.base_volume, one_mul]))

end Strict
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
