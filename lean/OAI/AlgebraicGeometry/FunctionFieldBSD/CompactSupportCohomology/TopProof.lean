module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.TopGeom
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HS
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Coinv
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.WeakMW
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.ActAPI
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.HomDescent
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Tame
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Setup
import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine
import OAI.NumberTheory.Transcendence.Deep.Lisse.Paths

/-!
# Duality for arithmetic top compact cohomology

Take coinvariants on top geometric cohomology and use Frobenius descent
for morphisms.
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open La Sel Sea

variable {p ℓ : ℕ} [Fact p.Prime]

section descent
variable {A B : SystemCoeff p}

private abbrev onTop (f : (base A).Hom (base B)) :
    (sea A).C.H 2 →+ (sea B).C.H 2 :=
  ((C p).hc 2).map f

private abbrev frobTop (A : SystemCoeff p) :=
  (act (φk p) A).C.H 2

/-- Intertwining Frobenius can be checked on top geometric cohomology. -/
private lemma reflect_frob (f : (base A).Hom (base B))
    (detect : Injective (onTop (A := A) (B := B)))
    (comm : ∀ x, frobTop B (onTop f x) = onTop f (frobTop A x)) :
    (actBase (φk p) B).comp f.arrow = f.arrow.comp (actBase (φk p) A) := by
  -- Candidate conjugate g, uniquely determined by F f = g F.
  have hi : (actBase (φk p) A).IsPull :=
    ((down p).isPull_pullAbArrow A).of_comp (by
      rw [act_unit]
      exact (down p).isPull_pullAbArrow A)
  obtain ⟨g,hg⟩ := (actBase (φk p) A).exists_over_hom hi
    ((actBase (φk p) B).comp f.arrow) (Geom.id_comp _)
  have e : ((C p).packMap g).arrow.comp (act (φk p) A) =
      (act (φk p) B).comp ((C p).packMap f).arrow :=
    (pack_pulling _ _).arrow_ext hg (fun _ => (Geom.comp_id _).trans (Geom.id_comp _).symm)
  have eq := congrArg (fun a => a.C.H 2) e
  simp only [Pocket.Arrow.comp_C, Cx.Hom.comp_H, Pocket.Hom.arrow_C] at eq
  have : g = f := by
    apply detect
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := (bijective_act_H (φk p) A 2).2 y
    exact (DFunLike.congr_fun eq x).trans (comm x)
  exact hg.symm.trans (by rw [this])

private lemma base_injective (ha : A.Lisse) (hb : B.Lisse) :
    Injective (baseMap (A := A) (B := B)) := by
  intro f g e
  have := (line (ZMod p)).connected
  have := (C p).connected
  obtain ⟨x,-⟩ := OverPoint.center_surjective (Classical.ofNonempty : Sp (Gg p))
  have h := Site.FPath.map_unique (EtSite.preconnected _) ha hb f.map g.map
    (p := down p x) (congrArg (fun a : (base A).Hom (base B) => ⇑(a.app x)) e)
  ext y t
  exact congrFun (congrFun h y) t

private lemma realize [HS.{0}] (ha : A.Lisse) (hb : B.Lisse)
    (duality : Bijective (onTop (A := A) (B := B)))
    (w : (sea A).C.H 2 →+ (sea B).C.H 2)
    (hw : ∀ x, frobTop B (w x) = w (frobTop A x)) :
    ∃ a : A.Hom B, onTop (baseMap a) = w := by
  have := (line (ZMod p)).connected
  have := (C p).connected
  obtain ⟨x,-⟩ := OverPoint.center_surjective (Classical.ofNonempty : Sp (G p))
  obtain ⟨f,rfl⟩ := duality.2 w
  obtain ⟨a,ha⟩ := descend_hom (setupG p) (EtSite.preconnected _) (EtSite.preconnected _)
    x ha hb f (reflect_frob f duality.1 hw)
  exact ⟨a, congrArg onTop ha⟩

end descent

namespace Coinv

variable (c : Coinv p ℓ) {F M : Coeff p}

private lemma bijective (m : Pulls M) (s : LisseMod ℓ M.U)
    (fix : ∀ x, frobTop M.U x = x) : Bijective (c.q m s) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun x h => ?_), c.surj m s⟩
  obtain ⟨y,rfl⟩ := ((c.exact m s) x).mp h
  exact sub_eq_zero.mpr (fix y).symm

include c in
private lemma perfect [HS.{0}] (m : Pulls M) (s : LisseMod ℓ M.U)
    (fix : ∀ x, frobTop M.U x = x)
    (f : Pulls F) (t : LisseMod ℓ F.U)
    (duality : Bijective (onTop (A := F.U) (B := M.U))) :
    Bijective (fun a : F.Hom M => a.C.H 3) := by
  have b := c.bijective m s fix
  have nat (a : F.Hom M) (x) :
      c.q m s (onTop (baseMap a.U) x) = a.C.H 3 (c.q f t x) :=
    c.nat a f t m s x
  constructor
  · intro a a' h
    change a.C.H 3 = _ at h
    apply f.injective_U
    apply base_injective t.lisse s.lisse
    apply duality.1
    exact AddMonoidHom.ext fun x => b.1 (by rw [nat, nat, h])
  · intro r
    let w := (AddEquiv.ofBijective _ b).symm.toAddMonoidHom.comp (r.comp (c.q f t))
    have hw (x) : c.q m s (w x) = r (c.q f t x) :=
      (AddEquiv.ofBijective _ b).apply_symm_apply _
    obtain ⟨a,ha⟩ := realize t.lisse s.lisse duality w fun x => by
      have eq : c.q f t (x - frobTop F.U x) = 0 :=
        (c.exact f t).apply_apply_eq_zero x
      rw [map_sub, sub_eq_zero] at eq
      apply b.1
      rw [fix, hw, hw, ← eq]
    obtain ⟨a,rfl⟩ := (f.bijective_U m).2 a
    refine ⟨a, AddMonoidHom.ext fun x => ?_⟩
    obtain ⟨y,rfl⟩ := c.surj f t x
    rw [← nat, ha, hw]

end Coinv

private lemma vanish_two (b : Bounds p ℓ) {A : AGp (Sp (G p))} (t : Tame A ℓ) :
    Subsingleton ((ℓ • AbSh.Hom.id A.pocketG.U).kernel.H 2) := by
  refine b.zero 1 ?_ _ (by decide) (by decide)
  rw [pow_one]
  exact .of_killed
    (AbSh.Lisse.of_arrow t.lisse _ (t.torsion_bijective (Sp.map (cG p)) (Category.comp_id _)))
    (AbSh.torsion_killed _ _)

public instance [CoinvTheory] [HS.{0}] [BoundsTheory] [BridgeTheory]
    [Mu.Curves] [TameTheory] : TopTheory where
  top {p ℓ} _ _ ne := by
    have t := TameTheory.gm ((Nat.coprime_primes Fact.out Fact.out).mpr ne.symm)
    have b := BoundsTheory.bounds ne
    obtain ⟨c⟩ := CoinvTheory.coinv ne
    refine ⟨vanish_two b t, fun f h k _ => c.vanish f (.of_killed h k) _,
      fun f h k => c.finite f (.of_killed h k), ?_, ?_⟩
    · intro M m hm
      obtain ⟨card,fix,-⟩ := GeoTop.facts ne b hm
      have s : LisseMod ℓ M.U := hm.symm ▸ t.lisseMod
      exact (Nat.card_congr (Equiv.ofBijective _ (c.bijective m s fix))).symm.trans card
    · intro F M f h k m hm
      obtain ⟨-,fix,dual⟩ := GeoTop.facts ne b hm
      have s : LisseMod ℓ M.U := hm.symm ▸ t.lisseMod
      have u := LisseMod.of_killed h k
      exact c.perfect m s fix f u (dual (u.pull _))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
