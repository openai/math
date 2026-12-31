module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Sun
import OAI.NumberTheory.Langlands.LatticeModifications.Rent
import OAI.NumberTheory.Langlands.LatticeModifications.RedeemGap

/-!
# Era wax and patching price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open Supply
open scoped _root_.Topology

variable {B : Backdrop} [GenericKit.{0}] {o : Outpost B}
variable {l : S.Scope o.p} {a : S.QuakeShape}
variable (z : Origin l a) (x : ℕ)

variable {I : Type} (D : Daylight S) (T : I → Terrain l (fun _ => a))

variable {z x D T} {U : UFrame I} {f : Pose l}
variable [VelocityKit.{0}] [Serre.Available.{0}]

open Terrain

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
variable {P : Lander.Plate l E s} {tag : KH.Tag o P}
variable (k : KH.PointLights D o P tag)

namespace Sunny

variable {t : Terrain l (fun _ => a)} {g : I → Badge → ℕ} {A : Badges}
variable (h : z.Sunny x D T U t g A) (lock : z.Locked U x (fun i => (T i).venue))

include k h lock

private lemma settled (p : z.Valid f) :
    ∃ hc : (cap o T t g A).Valid U, (lease o T t g A (z.fleck f x _)).Settled hc z.j :=
  k.settles h.fits (h.morn _ (p.first_light lock) rfl)

private lemma won (p : z.Valid f) :
    let L := lease o T t g A (z.fleck f x _)
    U.CI ∧ L.Redeemable U f.price ∧
      L.Redeems U f.price (z.ask x T f (fun i => A.withZoom (g i))) := by
  have m := h.morn _ (p.first_light lock) rfl
  have ci : U.CI := ⟨_,m.flight.serial m.nonempty⟩
  obtain ⟨_,good⟩ := h.settled k lock p
  have r := good.redeemable p.fare
  exact ⟨ci,r,signet_redeems r m.nonempty m.flight⟩

lemma wax (p : z.Valid f) {w : I → Sigils}
    (e : ∀ᶠ i in U.f, w i = A.withZoom (g i)) :
    Query.Pass U.f
      (fun i => Terrain.wax (j := x) o (T i) (z.blot f)
        (some (z.center f ((T i).venue.tag x))) f.price (w i))
      (z.ask x T f w) := by
  obtain ⟨-,r,a⟩ := h.won k lock p
  intro n
  filter_upwards [(pass_wax r _).mpr a n,e] with i c d
  unfold ask
  rw [d]
  exact c

lemma err (p : z.Valid f) (π : Finpartition f.u)
    {W : I → ℝ} (hw : ∃ b > 0, ∀ᶠ i in U.f, b ≤ W i)
    {w : I → Sigils} (e : ∀ᶠ i in U.f, w i = A.withZoom (g i)) :
    Tendsto (fun i => z.patchError x T f π i (w i) (W i)) U.f (𝓝 0) := by
  have ci := (h.won k lock p).1
  obtain ⟨hc,_⟩ := h.settled k lock p
  have r : Rent (r := Terrain.land T t g) hc (z.fleck f x _) z.j f.price
      (fun v => z.ask x T (f.shrink v) (fun i => A.withZoom (g i))) :=
    { price := p.fare
      settled := fun hv => by
        obtain ⟨_,a⟩ := h.settled k lock (p.shrink hv)
        exact a
      jet := fun hv => (h.won k lock (p.shrink hv)).2.2.1 }
  refine (r.splitW π hw).congr' (e.mono ?_)
  intro i hi
  change _ = z.patchError x T f π i (w i) (W i)
  rw [hi]
  unfold patchError
  rw [← lease_unit (o := o) (t := t) (f := z.fleck f x _)]
  rfl

end Sunny

include k

lemma Sunshine.clear {d : Deck U} {w} (h : z.Sunshine x D T d w) :
    z.Clear x T d w where
  wax p := by
    filter_upwards [h.years,d.epoch.eventually_iff.mp h.locked] with _ hy lock
    obtain ⟨_,_,_,a,e⟩ := hy
    exact a.wax k lock p e
  split p π _ hw := by
    obtain ⟨b,pos,bdd⟩ := hw
    refine tendsto_def.mpr fun _ hs => d.epoch.eventually_iff.mpr ?_
    filter_upwards [h.years,d.epoch.eventually_iff.mp h.locked,
      d.epoch.eventually_iff.mp bdd] with _ hy lock hi
    obtain ⟨_,_,_,a,e⟩ := hy
    exact tendsto_def.mp (a.err k lock p π ⟨b,pos,hi⟩ e) _ hs

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
