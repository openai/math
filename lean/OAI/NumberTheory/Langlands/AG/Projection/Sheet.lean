module

public import OAI.NumberTheory.Langlands.AG.Cap
public import OAI.NumberTheory.Langlands.AG.Projection.Tensor
public import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.ChartHom
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.IsBC.Res

/-!
# Tor systems for projection

Some formal properties, for use in proving the projection formula. A Tor
system acts like a sheaf on the flat-test category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG


namespace Projection
open Space Function

variable {k : Type} [Field k] {X Y : Space k}
variable {A B : CommAlgCat.{0} k} {x : X A}

variable {M N : QC X}

private lemma over [IsScheme Y] (f : X ⟶ Y)
    (hx : Flat (ofPoint x)) {m n : M.obj x}
    (h : ∀ ⦃B C⦄ (φ : A ⟶ B), Flat (ofPoint (X.map φ x)) →
      ∀ (y : Y C), Flat (ofPoint y) → ∀ (ψ : C ⟶ B),
        IsChart y → Y.map ψ y = f.app (X.map φ x) →
          M.map φ rfl m = M.map φ rfl n) : m = n := by
  apply sub_eq_zero.mp
  refine eq_zero_of_near fun (p : PrimeSpectrum A) => ?_
  obtain ⟨B, φ, q, rfl, flat, C, y, hy, ψ, e⟩ :=
    (zar_factors_chart (f.app x)).fpqc.exists_flat p
  have hx' : Flat (ofPoint (X.map φ x)) := by
    rw [ofPoint_map]
    exact Locally.comp (locally_spec.mpr flat) hx
  have eq := h φ hx' y hy.flat ψ hy (e.trans (f.naturality φ x).symm)
  exact (M.isBC φ rfl).nearZero flat (.of_eq_zero _ (by simp [eq]))

lemma hom_flat [IsScheme X]
    (g : ∀ ⦃A⦄ (x : X A), Flat (ofPoint x) → M.obj x →ₗ[A] N.obj x)
    (nat : ∀ ⦃A B⦄ (x : X A) (z : X B) (hx hz) (φ : A ⟶ B)
      (e : X.map φ x = z) (m), g z hz (M.map φ e m) = N.map φ e (g x hx m)) :
    ∃ a : M ⟶ N, ∀ ⦃A⦄ (x : X A) (hx) (m), a.app x m = g x hx m := by
  obtain ⟨a, ha⟩ := QC.exists_chart_hom (fun _ x h => g x h.flat)
    (fun _ _ x z hx hz => nat x z hx.flat hz.flat)
  refine ⟨a, fun _ x hx m => over (𝟙 X) hx ?_⟩
  intro B C φ hz y hy ψ h e
  change X.map ψ y = X.map φ x at e
  have eq : a.appL (X.map φ x) = g _ hz := by
    refine (M.isBC ψ e).ext fun v => ?_
    change a.app _ (M.map _ _ v) = g _ hz (M.map _ _ v)
    rw [a.naturality, ha y h, nat y _ hy]
  rw [← a.naturality, ← nat x _ hx hz]
  exact LinearMap.congr_fun eq _

lemma ext_flat [IsScheme X] [IsScheme Y] (f : X ⟶ Y) {L : QC Y}
    {a b : (QC.pull f).obj L ⟶ M}
    (h : ∀ ⦃A B⦄ (y : Y A), Flat (ofPoint y) → ∀ (x : X B), Flat (ofPoint x) →
      ∀ (φ : A ⟶ B) (e : Y.map φ y = f.app x) (v),
        a.app x (L.map φ e v) = b.app x (L.map φ e v)) : a = b := by
  refine QC.chart_hom_ext fun _ x hx m => over f hx.flat ?_
  intro B C φ hz y hy ψ _ e
  have eq : a.appL (X.map φ x) = b.appL _ :=
    (L.isBC ψ e).ext (h y hy _ hz ψ e)
  rw [← a.naturality, ← b.naturality]
  exact LinearMap.congr_fun eq _

structure Sheet (P : WPerf X) (M : QC X) (i : ℤ) where
  obj : QC X
  sys : P.TorSystem M i obj

namespace Sheet

variable {P : WPerf X} {i : ℤ} (T : Sheet P M i)

abbrev ev (x : X A) : T.obj.obj x →ₗ[A] tor (P.obj x) (M.obj x) i :=
  T.sys.app x

lemma bij (hx : Flat (ofPoint x)) : Bijective (T.ev x) := T.sys.bij x hx

lemma nat {z : X B} (φ : A ⟶ B) (e : X.map φ x = z) (v) :
    T.ev z (T.obj.map φ e v) =
      cross i (P.map ⟨e⟩) (M.mapL φ e) (T.ev x v) :=
  T.sys.nat φ e v

lemma make [IsScheme X]
    (g : ∀ {A} (x : X A), N.obj x →ₗ[A] tor (P.obj x) (M.obj x) i)
    (h : ∀ {A B} (x : X A) (z : X B) (φ : A ⟶ B) (e : X.map φ x = z) (m),
      g z (N.map φ e m) = cross i (P.map ⟨e⟩) (M.mapL φ e) (g x m)) :
    ∃ a : N ⟶ T.obj, ∀ {A} (x : X A), Flat (ofPoint x) →
      ∀ v, T.ev x (a.app x v) = g x v := by
  let p {A} (x : X A) (hx : Flat (ofPoint x)) :=
    (LinearEquiv.ofBijective _ (T.bij hx)).symm.toLinearMap.comp (g x)
  have e {A} (x : X A) hx v : T.ev x (p x hx v) = g x v :=
    (LinearEquiv.ofBijective _ (T.bij hx)).apply_symm_apply _
  obtain ⟨a, ha⟩ := hom_flat (@p) fun _ _ x z hx hz φ eq v =>
    (T.bij hz).1 (by rw [e z hz, nat, e x hx, h])
  exact ⟨a, fun x hx v => by rw [ha x hx, e x hx]⟩

lemma cross_eq {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
    {P : BComplex R} {Q : BComplex S} {M : ModuleCat.{0} R} {N : ModuleCat.{0} S}
    {f : BComplex.Map σ P Q} {a b : M →ₛₗ[σ] N} {v}
    (e : ∀ x, a x = b x) :
    cross i f a v = cross i f b v := by rw [LinearMap.ext e]

set_option backward.isDefEq.respectTransparency.types false in
lemma move [IsScheme X] (S : Sheet P N i) (a : M ⟶ N) :
    ∃ g : T.obj ⟶ S.obj, ∀ {A} (x : X A), Flat (ofPoint x) →
      ∀ v, S.ev x (g.app x v) = run i _ (a.appL x) (T.ev x v) := by
  apply S.make (fun x => (run i _ (a.appL x)).comp (T.ev x))
  intro A B x z φ e v
  simp only [LinearMap.comp_apply, nat, run_cross, cross_run]
  exact cross_eq (a.naturality φ e)

def go [IsScheme X] (S : Sheet P N i) (a : M ⟶ N) := (T.move S a).choose

lemma ev_go [IsScheme X] (S : Sheet P N i) (a : M ⟶ N)
    (hx : Flat (ofPoint x)) (v) :
    S.ev x ((T.go S a).app x v) = run i _ (a.appL x) (T.ev x v) :=
  (T.move S a).choose_spec x hx v

def pull {f : Y ⟶ X} (hf : Flat f) :
    Sheet (P.pull f) ((QC.pull f).obj M) i where
  obj := (QC.pull f).obj T.obj
  sys := {
    app := fun y => T.ev (f.app y)
    nat := fun φ e v => T.sys.nat φ (by rw [← e, f.naturality]) v
    bij := fun _ hy => T.bij (hf.ofPoint hy) }

variable {f : Y ⟶ X} {K : QC Y}
variable (U : Sheet (P.pull f) K i)

def Tracks (a : (QC.pull f).obj M ⟶ K) (g : (QC.pull f).obj T.obj ⟶ U.obj) : Prop :=
  ∀ {A} {y : Y A}, Flat (ofPoint y) →
    ∀ v, U.ev y (g.app y v) = run i _ (a.appL y) (T.ev (f.app y) v)

lemma bridge [IsScheme Y] (a : (QC.pull f).obj M ⟶ K) :
    ∃ g, T.Tracks U a g := by
  suffices h : ∃ g : (QC.pull f).obj T.obj ⟶ U.obj, ∀ {A} (y : Y A), Flat (ofPoint y) →
      ∀ v, U.ev y (g.app y v) = run i _ (a.appL y) (T.ev (f.app y) v) from
    h.imp fun g hg => fun hy => hg _ hy
  apply U.make (N := (QC.pull f).obj T.obj) (fun y => (run i _ (a.appL y)).comp (T.ev (f.app y)))
  intro A B x y φ e v
  change run i _ (a.appL y) (T.ev _ (T.obj.map φ ?_ v)) = _
  erw [nat, run_cross, LinearMap.comp_apply, cross_run]
  exact cross_eq (a.naturality φ e)

variable {T U} {a : (QC.pull f).obj M ⟶ K}
variable {g : (QC.pull f).obj T.obj ⟶ U.obj}

lemma Tracks.eq (h : T.Tracks U a g) {y : Y B} (hy : Flat (ofPoint y))
    (φ : A ⟶ B) (e : X.map φ x = f.app y) (v) :
    U.ev y (g.app y (T.obj.map φ e v)) =
      cross i (P.map ⟨e⟩) ((a.appL y).comp (M.mapL φ e)) (T.ev x v) := by
  erw [h hy, nat]
  exact run_cross ..

lemma Tracks.nat [IsScheme X] [IsScheme Y] {L : QC Y}
    {S : Sheet P N i} {V : Sheet (P.pull f) L i}
    {b : (QC.pull f).obj N ⟶ L} {g' : (QC.pull f).obj S.obj ⟶ V.obj}
    (h : T.Tracks U a g) (h' : S.Tracks V b g')
    {c : M ⟶ N} {d : K ⟶ L} (sq : (QC.pull f).map c ≫ b = a ≫ d) :
    (QC.pull f).map (T.go S c) ≫ g' = g ≫ U.go V d := by
  apply ext_flat f
  intro A B x hx y hy φ e v
  apply (V.bij hy).1
  change V.ev y (g'.app y ((T.go S c).app (f.app y) _)) =
    V.ev y ((U.go V d).app y (g.app y _))
  rw [(T.go S c).naturality, h'.eq hy, ev_go _ _ _ hx,
    ev_go _ _ _ hy, h.eq hy, cross_run]
  symm
  refine (run_cross (P.map ⟨e⟩) _ _ _).trans (cross_eq ?_).symm
  intro w
  change b.app y (N.map φ e (c.app x w)) = d.app y (a.app y (M.map φ e w))
  rw [← c.naturality]
  exact congrArg (fun (q : (QC.pull f).obj M ⟶ L) => q.app y (M.map φ e w)) sq

end Sheet

def sheet [CapAPI k] [FTSep X] (P : WPerf X) (M : QC X) (i : ℤ) : Sheet P M i :=
  ⟨_, ((CapAPI.tor P M).choose_spec i).some⟩

end Projection
end OAI.NumberTheory.Langlands.AG
