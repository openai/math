module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cowl
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Axle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.ToneSpeed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.GleamCap
import OAI.NumberTheory.Langlands.BlochKato.TP.Lantern

/-!
# Blocker for the p-cap interpolation

On the foreign axis, transfer a fast scalar multiplier through the
decoder. At the first level, it is an actual Teich step: its image
contains the kernel of projection to one fixed window. Later we'll
use a step chosen so it also kills a modification quotient.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local Function
open scoped LiftChain Tower

section
variable {R I : Type} [Ring R]

private theorem transfer {X Y : Tower R} (r : I → X ⟶t Y)
    (b : ∀ m, Bijective (LinearMap.pi fun i => (r i).f m))
    (a : Y ⟶t Y) (W : Submodule R (X.X 1))
    (h : ∀ z ∈ W, ∀ i, (r i).f 1 z ∈ LinearMap.range (a.f 1)) :
    ∃ c : X ⟶t X, (∀ i m z, (r i).f m (c.f m z) = a.f m ((r i).f m z)) ∧
      W ≤ LinearMap.range (c.f 1) := by
  let c := ((Tower.Hom.pi r).inverse b).comp (Tower.Hom.pi fun i => a.comp (r i))
  have eq (i m z) : (r i).f m (c.f m z) = a.f m ((r i).f m z) :=
    congrFun ((LinearEquiv.ofBijective _ (b m)).apply_symm_apply
      (fun j => a.f m ((r j).f m z))) i
  refine ⟨c,eq,fun z hz => ?_⟩
  choose y hy using h z hz
  obtain ⟨x,hx⟩ := (b 1).surjective y
  refine ⟨x,(b 1).injective (funext fun i => ?_)⟩
  exact (eq i 1 x).trans ((congrArg (a.f 1) (congrFun hx i)).trans (hy i))

private theorem transferDC {X Y : LiftChain R} (r : I → X ⟶l Y) (a : Y ⟶l Y)
    (r' : ∀ m, I → (X.X m).Hom (Y.X m)) (a' : ∀ m, DC.End (Y.X m))
    (hr : ∀ m i, (r i).f m = r' m i) (ha : ∀ m, a.f m = a' m)
    (W : Submodule R ((X.X 1).cycles 0))
    (b : ∀ m, Bijective (LinearMap.pi fun i => (r' m i).cycles 0))
    (h : ∀ z ∈ W, ∀ i, (r' 1 i).cycles 0 z ∈ LinearMap.range ((a' 1).cycles 0)) :
    ∃ c : X.cycles 0 ⟶t X.cycles 0,
      (∀ m i (z : (X.X m).cycles 0),
        (r' m i).f (c.f m z).val = (a' m).f ((r' m i).f z)) ∧
      W ≤ LinearMap.range (c.f 1) := by
  have er : (fun m i => (r i).f m) = r' := funext fun m => funext <| hr m
  have ea : a.f = a' := funext ha
  subst r' a'
  obtain ⟨c,g,e⟩ := transfer (fun i => (r i).cycles 0) b (a.cycles 0) W h
  exact ⟨c,fun m i z => congrArg Subtype.val (g i m z),e⟩

end


variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] (g : Gleam p X (tack K))
  {x : ℕ} {L : Set (Paint K)} {q : Light p} {t : ℝ}

local notation "e" => timer p (tack K x)

private lemma scalar_start (u : X.Flat p) (s : (g.lit 1 x).Speed)
    (h : (X.F 1).RadReg e L) (b : q.Fast t) (d)
    (z : ((X.F 1).cap [e] L d).cycles 0)
    (hz : ((X.F 1).capEval [e] L d t b.nonneg).f z = 0) :
    z ∈ LinearMap.range (((g.lit 1 x).capOne L d q).cycles 0) := by
  have kill : (p : DC.End ((X.F 1).cap [e] L d))^1 = 0 := u.cap_kills (RingHom.id _)
  rw [pow_one] at kill
  have aq : (g.lit 1 x).capOne L d q =
      (g.lit 1 x).capOne L d (Light.lift (Light.red q)) := by
    rw [← Light.viaRed_red _ kill q, ← Light.viaRed_red _ kill (Light.lift _),Light.red_lift]
  rw [aq]
  exact s.cap_image_cycles_tone h b.ne b.nonneg b.le _ z hz



variable {I : Type} [Fintype I] [DecidableEq I]
  {S : ENV.Shader p I} {T : ENV.Staff X I} {O : ENV.Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  (c : O.Crew ρ D) {y : ℕ} {a k : ℝ}
local notation "Y" => T.patch y a k

include c in
theorem musette (u : X.Flat p) (s : (g.lit 1 x).Speed)
    (h : (X.F 1).RadReg e L)
    (f : ∀ m, (X.F m).CapGuard (timer p (tack K y)) [e] L)
    (j : ∀ m, ((Y).F m).CapGuard (timer p (tack K y)) [e] L)
    (b : q.Fast t) (d) :
    ∃ v : ((Y).cap [e] L d).cycles 0 ⟶t ((Y).cap [e] L d).cycles 0,
      (∀ m i (z : (((Y).F m).cap [e] L d).cycles 0),
        (O.decode y a k m (f m) d i).f (v.f m z).val =
          ((g.lit m x).capOne L d q).f ((O.decode y a k m (f m) d i).f z)) ∧
      LinearMap.ker ((((Y).capEval [e] L d t b.nonneg).cycles 0).f 1)
        ≤ LinearMap.range (v.f 1) := by
  refine transferDC (c.decode y a k f d) (g.capOne x L d q)
    (fun m => O.decode y a k m (f m) d) (fun m => (g.lit m x).capOne L d q)
    (fun m i => c.decode_f _ _ _ _ _ i m) (g.capOne_f x L d q) _
    (fun m => O.decode_cycles_bij _ _ _ _ _ ((c.ok ..).good m) (j m) ..) ?_

  intro z hz i
  apply scalar_start g u s h b
  have he : ((((Y).F 1).capEval [e] L d t b.nonneg).f z.val) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hz)
  obtain ⟨w,hw,hg⟩ := f 1 t b.nonneg
  exact (O.decode_eval y a k 1 (f 1) d i t b.nonneg hw hg z.val).trans (by
    rw [he,map_zero])


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
