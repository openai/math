module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.HenselAverage
import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Weights
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Lang
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Field
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Frob
import Mathlib.FieldTheory.Finite.Basic
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
import OAI.NumberTheory.Transcendence.Deep.Kummer.Torsor

/-!
# Lang's theorem in an étale neighborhood

For a smooth group over S, pulled back **as a small-site sheaf** to a
finite field, we show H¹ vanishes if the special fiber is geometrically
connected. The stalk is calculated on a strict henselian local ring and
does not see just the special fiber. On a torsor under that stalk we find
a Frobenius-fixed point by first solving modulo the maximal ideal (ordinary
Lang), then equivariantly lifting by henselian averaging.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G : AGp S} {k Ω : Type}
    [Field k] [Finite k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

private lemma fixed_affine (v : Sp k ⟶ S)
    [Smooth G.alg.π] (good : (G.baseChange v).Good)
    {R : Type} [CommRing R] [HenselianLocalRing R]
    (p : R →+* Ω) [IsLocalHom p] (hp : Function.Surjective p)
    (s : S.pt R) (he : v.pt (Sp.pt (algebraMap k Ω)) = s.map p)
    (σ : Gal(Ω/k)) (hs : ∀ x, σ x = x ^ Nat.card k)
    (F : R →+* R) [IsLocalHom F] (hf : ∀ x, p (F x) = σ (p x)) (e : s.map F = s)
    (τ : G.pt s → G.pt s)
    (add : ∀ a b, τ (a+b) = G.map F e a + τ b)
    (per : ∀ a, ∃ d : ℕ, 0 < d ∧ τ^[d] a = a) :
    ∃ a, τ a = a := by
  let c := G.cart v
  let f := σ.toAlgHom.toRingHom
  let t := Sp.pt (algebraMap k Ω)
  have ft : t.map f = t := (Sp.pt_map _ _).trans
    (congrArg _ (RingHom.ext fun x => σ.commutes x))
  have ft' : (s.map p).map f = s.map p := by rw [← he, ← Scheme.pt.pt_map, ft]
  let red := G.map p (rfl : s.map p = _)
  let φ := G.map F e
  let φ' := G.map f ft'
  have sq (a) : red (φ a) = φ' (red a) := by
    unfold red φ φ'
    rw [map_map, map_map]
    exact DFunLike.congr_fun (map_congr (RingHom.ext hf)) _

  -- Lang after reduction gives a point fixed modulo the maximal ideal.
  obtain ⟨a,ha⟩ : ∃ a, red (τ a) = red a := by
    obtain ⟨w, hw⟩ := good.lang_surjective t f hs ft ((c.pt he).symm (red (τ 0)))
    beta_reduce at hw
    have lang : (c.pt he) w - φ' (c.pt he w) = red (τ 0) := by
      rw [show φ' = G.map f ft' from rfl, ← c.pt_map he he f ft ft',
        ← map_sub, hw, AddEquiv.apply_symm_apply]
    obtain ⟨a,ra,fa⟩ := (G.alg.π.smoothAt _).exists_lift_henselian hp (c.pt he w).property
    let x := G.mkPt a fa
    have rx : red x = c.pt he w := pt.ext ((val_map ..).trans ra)
    refine ⟨x, ?_⟩
    have ex : τ x = φ x + τ 0 := by simpa only [add_zero] using add x 0
    rw [ex, map_add, sq, rx, ← lang, add_sub_cancel]

  -- Average the orbit after taking a as origin.
  obtain ⟨d, hd, pd⟩ := per a
  have hc : (Nat.card k : Ω) = 0 := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card, ← map_natCast (algebraMap k Ω),
      Nat.cast_card_eq_zero, map_zero]
  obtain ⟨w, hw, wf, wd⟩ := Hensel.cyclicWeights p hp Nat.card_pos hc F
    (fun x => (hf x).trans (hs _)) hd
  let t' x := τ (x+a) - a
  have t_eq (x) : t' x = φ x + (τ a - a) := by
    dsimp only [t']
    rw [add, add_sub_assoc]
  have t_red (x) (h : red x = 0) : red (t' x) = 0 := by
    rw [t_eq, map_add, sq, h, map_zero, map_sub, ha, sub_self, add_zero]
  have sc : Function.Semiconj (· + a) t' τ := fun x => sub_add_cancel ..
  have t_per : t'^[d] 0 = 0 := by
    apply add_right_cancel (b := a)
    exact (sc.iterate_right d 0).trans (by rw [zero_add, pd])
  obtain ⟨x, -, hx⟩ := fixed_average hp F e _ t' t_eq t_red t_per w hw wf wd
  exact ⟨x+a, (sc x).symm.trans (congrArg (· + a) hx)⟩

variable [Algebra.IsAlgebraic k Ω]

omit [IsAlgClosed Ω] in
private lemma sep_surjective (k : Type) [Field k] [Finite k] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] {L : Type} [Field L] [IsSepClosed L]
    (f : L →+* Ω) : Function.Surjective f := by
  let p := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have hΩ : CharP Ω p := ((algebraMap k Ω).charP_iff_charP p).mp inferInstance
  have hL : CharP L p := (f.charP_iff_charP p).mpr hΩ
  let := f.toAlgebra
  let := (ZMod.castHom (dvd_refl p) k).toAlgebra
  let := (ZMod.castHom (dvd_refl p) Ω).toAlgebra
  let := (ZMod.castHom (dvd_refl p) L).toAlgebra
  have : IsScalarTower (ZMod p) k Ω := .of_algebraMap_eq' (Subsingleton.elim ..)
  have : IsScalarTower (ZMod p) L Ω := .of_algebraMap_eq' (Subsingleton.elim ..)
  have : Algebra.IsAlgebraic (ZMod p) Ω := .trans _ k _
  have : Algebra.IsSeparable L Ω := Algebra.isSeparable_tower_top_of_isSeparable (ZMod p) L Ω
  exact IsSepClosed.algebraMap_surjective L Ω

open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ OverPoint IsLocalRing

variable [IsLocallyNoetherian S]

private lemma primitive {X : Scheme.{0}} (f : X ⟶ S) (v : Sp k ⟶ X)
    [Smooth G.alg.π] (good : (G.baseChange (v ≫ f)).Good)
    (σ : Gal(Ω/k)) (hs : ∀ x, σ x = x ^ Nat.card k) :
    let F := (EtSite.map v).pullAb (G.et f)
    ∀ z : F.D1, F.δ1 z = 0 → ∃ t, F.δ0 t = z := by
  intro F z hz
  let T := F.torsor z hz
  let x := Edge.pt k Ω
  let y := x.push v
  let p : y.O →+* Ω := y.val
  have : IsLocalHom p := inferInstanceAs (IsLocalHom y.val)
  have hp : Function.Surjective p := by
    rw [← ResidueField.lift_comp_residue p]
    exact (sep_surjective k (ResidueField.lift p)).comp residue_surjective
  let s := f.pt y.locPoint
  have he : (v ≫ f).pt (Sp.pt (algebraMap k Ω)) = s.map p := Scheme.pt.ext (by
    change Sp.map (algebraMap k Ω) ≫ v ≫ f = y.locPt.hom ≫ y.locMap ≫ f
    rw [← Edge.pt_hom, ← Category.assoc, ← Category.assoc, locPt_locMap])
  let g := Edge.gen σ
  let g' : (EtSite X).Gen y y := g.push (EtSite.map v)
  have : IsLocalHom g'.onO := .of_surjective _ (g'.bijective_onO rfl).surjective

  have hf (a) : p (g'.onO a) = σ (p a) := by
    dsimp only [g', g, Edge.gen]
    rw [Site.Gen.ofField_push]
    exact Site.Gen.ofField_onO _ _ a
  let τ : G.pt s → G.pt s := g.act T
  have e := et_genPt f g'
  have lin (a : G.pt s) : g.act F.sheets a = G.map g'.onO e a :=
    (g.push_act (EtSite.map v) (G.et f).sheets a).symm.trans (G.et_gen f g' a)
  obtain ⟨a, ha⟩ := fixed_affine _ good p hp s he σ hs g'.onO hf e τ
    (fun a b => (g.act_map₂ (F.torsor_action z hz) a b).trans
      (congrArg (· + τ b) (lin a)))
    (Edge.Gen.periodic T σ)
  obtain ⟨t,-⟩ := ((Edge.Gen.sections_dense T
    (OAI.AlgebraicGeometry.FunctionFieldBSD.FiniteFrob.dense σ (.inl hs)) a).mp ha).exists
  exact ⟨_, (F.torsor_global_iff z hz _).mp t.isGlobal⟩

public theorem subsingleton_H_one_pull {X : Scheme.{0}} (f : X ⟶ S) (v : Sp k ⟶ X)
    [Smooth G.alg.π] (good : (G.baseChange (v ≫ f)).Good) :
    Subsingleton (((EtSite.map v).pullAb (G.et f)).H 1) := by
  let := Fintype.ofFinite k
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨z,hz,rfl⟩ := AbSh.clLow_surj x
  exact (AbSh.clLow_eq_zero hz).mpr (primitive f v good
    (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))
    (fun _ => by rw [Nat.card_eq_fintype_card]; rfl)
    z hz)

end OAI.NumberTheory.Transcendence.AGp
