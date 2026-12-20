module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Based
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.StrictFiber
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Rings
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite

/-!
# Bases of Godement rings

Finite bases of the strict stalk algebras assemble to an R0-basis.
Under a finite morphism such a basis is preserved by the global-germ
operator `v1`, and R1-bases are preserved by `e12`.
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Function

variable {ι : Type*} [Fintype ι]

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A B : S.pt → Type*}
  [∀ p, CommRing (A p)] [∀ p, CommRing (B p)]

lemma based (k : ∀ p, A p →+* B p) (b : ι → ∀ p, B p)
    (h : ∀ p, (k p).Based (fun i => b i p)) (p : S.pt) :
    (mapRingHom k).Based (fun i => global (b i) p) := by
  let f q (a : ι → A q) := ∑ i, k q (a i) * b i q
  have r (a : G (fun q => ι → A q) p) :
      (∑ i, mapRingHom k (split a i) * global (b i) p) = map f a := by
    induction a using G.inductionOn with | _ U s x =>
      simp only [split, map_germ, mapRingHom_germ, global_eq_germ _ x, ← germ_mul]
      simp only [← germAddHom_apply, ← map_sum]
      congr 1
      ext q y
      simp only [Finset.sum_apply]
      rfl
  unfold RingHom.Based
  have w : Bijective (split (B := fun _ : ι => A) (p := p)) := splitEquiv.bijective
  rw [← w.of_comp_iff, Function.comp_def]
  rw [funext r]
  exact ⟨map_injective fun q => (h q).1, map_surjective fun q => (h q).2⟩

end OAI.NumberTheory.Transcendence.Site.G

open OAI.NumberTheory.Transcendence
open Site (G)

variable {X Y : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.EtSite

universe u
variable (f : X ⟶ Y)
  {A : (EtSite Y).pt → Type*} {B : (EtSite X).pt → Type u}
  [∀ y, CommRing (A y)] [∀ x, CommRing (B x)]
  (k : ∀ x, A (map f x) →+* B x)

open OverPoint

lemma based_gOver [IsFinite f] [EtIntegralBC.{max u 1}]
    (b : ι → ∀ x, B x)
    (h : ∀ y, (fiberLiftRingHom f k y).Based (fun i t => b i t.up))
    (y : Y.GeomPt) :
    (fiberLiftRingHom f (fun _ => (map f).gOverRingHom k) y).Based
      (fun i t => G.global (b i) t.up) := by
  let c (i) (y) : fiber f B y := fun t => b i t.up
  let : ∀ y, Ring (G (S := EtSite Y) (fiber f B) y) := fun y => inferInstance
  let ρ := fiberLiftRingHom f (A := G (S := EtSite Y) (fiber f B)) (gFiberRingHom f B)
  have hb := G.based (S := EtSite Y) (fiberLiftRingHom f k) c h y
  have r (i) : ρ y (G.global (S := EtSite Y) (c i) y) = (fun t : y.Lift f => G.global (b i) t.up) := by
    funext t
    induction y, t using Lift.induction with
    | taut x =>
      change gFiber f B x (G.global (c i) (map f x)) = G.global (b i) x
      unfold gFiber
      rw [Geom.gOver_global]
      rfl
  rw [← funext r]
  refine (RingHom.based_iff_of_bijective (i := RingHom.id _) (j := ρ y)
    bijective_id (bijective_fiber_gFiber f B y) ?_).mp hb
  intro a
  funext t
  induction y, t using Lift.induction with
  | taut x => exact (gOver_eq_gFiber f B (fun x => k x) x a).symm

lemma based_iff
    {C D : Type*} [CommRing C] [CommRing D]
    (i : ∀ y, C →+* A y) (j : ∀ x, D →+* B x) {g : C →+* D}
    (hi : Bijective fun c y => i y c) (hj : Bijective fun d x => j x d)
    (w : ∀ x c, j x (g c) = k x (i _ c)) (b : ι → D) :
    g.Based b ↔ ∀ y, (fiberLiftRingHom f k y).Based (fun l t => j t.up (b l)) := by
  refine RingHom.based_iff_pi g b (fiberLiftRingHom f k) i
    (fun _ => RingHom.pi fun t => j t.up) hi ((fiberEquiv f B).symm.bijective.comp hj) ?_
  intro y c
  funext t
  induction y, t using Lift.induction with
  | taut x => exact w x c

end OAI.NumberTheory.Transcendence.EtSite

open _root_.AlgebraicGeometry.Scheme EtSite

namespace OAI.NumberTheory.Transcendence.OverPoint

variable (y : Y.GeomPt) (f : X ⟶ Y)

def fiberR0 : X.R0 →+* y.FiberRing f :=
  RingHom.pi fun t => t.up.r0

lemma fiberR0_r0 (a) : y.fiberR0 f (f.r0 a) = y.diagFiber f (y.r0 a) := by
  funext t
  induction y, t using Lift.induction with | taut x => exact eval_r0 x f a

lemma bijective_fiberR0 (f : X ⟶ Y) :
    Bijective fun a (y : Y.GeomPt) => y.fiberR0 f a :=
  (fiberEquiv f _).symm.bijective.comp X.prodR0.bijective

def fiberR1 : X.R1 →+* fiber f (G (EtO X)) y :=
  RingHom.pi fun t => t.up.r1

def diagFiber1 : G (EtO Y) y →+* fiber f (G (EtO X)) y :=
  fiberLiftRingHom f (fun x => x.mapG f) y

lemma fiberR1_r1 (a) : y.fiberR1 f (f.r1 a) = y.diagFiber1 f (y.r1 a) := by
  funext t
  induction y, t using Lift.induction with | taut x => exact eval_r1 x f a

end OAI.NumberTheory.Transcendence.OverPoint

open OverPoint

namespace AlgebraicGeometry.Scheme.Hom

variable (f : X ⟶ Y)

lemma r0_based_iff (b : ι → X.R0) :
    f.r0.Based b ↔ ∀ y : Y.GeomPt, (y.diagFiber f).Based (y.fiberR0 f ∘ b) :=
  based_iff f (EtO.map f) _ _ Y.prodR0.bijective X.prodR0.bijective
    (fun x => eval_r0 x f) b

lemma r1_based_iff (b : ι → X.R1) :
    f.r1.Based b ↔ ∀ y : Y.GeomPt, (y.diagFiber1 f).Based (y.fiberR1 f ∘ b) :=
  based_iff f (fun x => x.mapG f) _ _ Y.prodR1.bijective X.prodR1.bijective
    (fun x => eval_r1 x f) b

lemma r2_based_iff (b : ι → X.R2) :
    f.r2.Based b ↔ ∀ y : Y.GeomPt,
      (fiberLiftRingHom f (fun x => x.mapG2 f) y).Based (fun i t => t.up.r2 (b i)) :=
  based_iff f (fun x => x.mapG2 f) _ _ Y.prodR2.bijective X.prodR2.bijective
    (fun x => eval_r2 x f) b

end AlgebraicGeometry.Scheme.Hom

namespace RingHom.Based

variable {f : X ⟶ Y} [IsFinite f]

lemma congr {A B : Type*} [CommRing A] [CommRing B] {g : A →+* B} {b c : ι → B}
    (h : g.Based b) (e : b = c) : g.Based c := e ▸ h

lemma v1 [EtIntegralBC.{1}] {b : ι → X.R0} (h : f.r0.Based b) :
    f.r1.Based (X.v1 ∘ b) := by
  rw [f.r1_based_iff]
  intro y
  exact (based_gOver f (EtO.map f) (fun i => X.prodR0 (b i)) ((f.r0_based_iff b).mp h) y).congr
    (funext fun i => funext fun t => (eval_v1 t.up _).symm)

lemma e12 [EtIntegralBC.{1}] {b : ι → X.R1} (h : f.r1.Based b) :
    f.r2.Based (X.e12 ∘ b) := by
  rw [f.r2_based_iff]
  intro y
  exact (based_gOver f (fun x => x.mapG f) (fun i => X.prodR1 (b i)) ((f.r1_based_iff b).mp h) y).congr
    (funext fun i => funext fun t => (eval_e12 t.up _).symm)

variable {X' Y' : Scheme.{0}} {i : Y' ⟶ Y} {j : X' ⟶ X} {g : X' ⟶ Y'}

lemma pull [EtIntegralBC.{0}] {b : ι → X.R0} (h : f.r0.Based b)
    (sq : IsPullback j g f i) :
    g.r0.Based (j.r0 ∘ b) := by
  rw [g.r0_based_iff]
  intro y
  have w := ((f.r0_based_iff b).mp h (y.push i)).pushout (y.pushout_mapFiber sq)
  refine w.congr ?_
  funext l t
  exact (eval_r0 t.up j (b l)).symm

end RingHom.Based
