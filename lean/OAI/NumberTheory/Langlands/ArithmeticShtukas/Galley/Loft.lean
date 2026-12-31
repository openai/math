module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Splice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Boarding
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Zoom
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aye
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture.Moonbeam

/-!
# Activating the antenna
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}

variable {F : Face} {L : Layout S} {A : Dock z F L} {B : Dock w F L}
    {η : Enh A.D B.D}

variable {σ : Type} {d : σ → ℕ}
    {a : Aperture z F d} {a' : Aperture w F d}
    (r : Antenna H a a') (W : Wake H A B η) {m : S.Move}

namespace Antenna

variable [Fintype σ] [Db.Law]
variable [WakeLaw] [CertLaw] [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools]
    [S.Pulls] [U.CI] [V.CI]
    (i : a.Inked A m) (i' : a'.Inked B m) (hm : Bay L m)
include i i' hm

theorem loft :
    ∃ j : A.batch.post ((g.pour.post (shape ℚ d)).comp (a.lamp A m)).h ≅
          A.batch.post ((a'.lamp B m).comp η).h,
      ∀ v X t, a.Sees v t →
        g.pour.h.map (a.ink A m v X t) ≫ atV (j.hom.app ⟨v, X⟩) (corner d t.level) =
          r.splice W m v X t := by
  let R := (a.log m L).post g.pour.h
  have l := i.mirror.post g.pour
  have left : Mirror (R := R)
      (X := A.batch.post ((g.pour.post (shape ℚ d)).comp (a.lamp A m)).h)
      (fun u t => g.pour.h.map (a.ink A m u.y u.X t)) := {
    iso := l.iso
    tick := l.tick
    edge := by
      intro u v e t hu hv
      dsimp only [DG.Graph.Rep.post]
      rw [DGCat.Obj.comp_h_map]
      exact l.edge e t hu hv }
  have right : Mirror (R := R)
      (X := A.batch.post ((a'.lamp B m).comp η).h)
      (fun u => r.splice W m u.y u.X) := {
    iso u := r.splice_iso W i i' hm u.y u.X
    tick u _ _ := r.splice_tick W i i' hm u.y u.X
    edge := by
      intro u v e t hu hv
      dsimp only [DG.Graph.Rep.post]
      rw [DGCat.Obj.comp_h_map, W.left.read e]
      exact r.splice_edge W i i' hm (Bow.read e) t hu hv }
  have p : (y.metal.portrait d).Positive R := by
    refine ⟨fun u => i.opens.high u.y, ?_⟩
    intro u t _
    obtain ⟨X', ⟨c⟩⟩ := H.k.exists_cover (a.row u t)
    have b := Db.lands y.E (y.Ws.F X')
    exact ⟨Cuts.high_iso _ b.1 c.step.symm, Cuts.low_iso _ b.2 c.step.symm⟩
  obtain ⟨j, h⟩ := left.align right y.good p
  exact ⟨j, fun v X => h ⟨v, X⟩⟩

variable [SealLaw] [ComparisonAPI]

theorem launch :
    ∃ j : (g.pour.post (shape ℚ d)).comp (a.lamp A m) ≅ (a'.lamp B m).comp η,
      ∀ v X t, a.Sees v t →
        g.pour.h.map (a.ink A m v X t) ≫ glider m j.hom t (A.cell v X) =
          r.splice W m v X t := by
  obtain ⟨c, h⟩ := Course.exists_runs i.opens.cover
  obtain ⟨s, u⟩ := W.runs
  have l : A.Runs (c.price d y.good) (1*1)
      (DMap.mk ((g.pour.post (shape ℚ d)).comp (a.lamp A m))) := by
    rw [DMap.mk_comp]
    exact fun _ hz => (i.runs x.good h hz).trans
      (c.shows_post x.good y.good g.shows_pour hz)
  have q : A.Runs (c.price d y.good) (s*1)
      (DMap.mk ((a'.lamp B m).comp η)) := by
    rw [r.agreement] at h
    rw [DMap.mk_comp]
    exact fun _ hz => (u hz).trans (i'.runs y.good h hz)
  obtain ⟨k, e⟩ := r.loft W i i' hm
  obtain ⟨j, z⟩ := Dock.compare W.left.ready (fun _ => c.complete y.good A.mode) l q k
  refine ⟨j, fun v X t ht => ?_⟩
  change _ ≫ atV (atV j.hom (A.batch.obj ⟨v, X⟩)) _ = _
  rw [z]
  exact e v X t ht

theorem broadcast : r.Ready W m := by
  obtain ⟨j, h⟩ := r.launch W i i' hm
  have fits : (Brand.sig j).Fits _ _ := ⟨j, rfl⟩
  have eq : fits.iso = j := Brand.injective fits.sig_iso
  have k (v) {X X'} (c : Cover g X X') {t e} (ht : a.Sees v t) (he : r.Certified W v t e) :
      g.pour.h.map (a.ink A m v X t) ≫ reach W m fits.iso.hom t v c =
        (c.zip e).step.hom ≫ a'.ink B m (W.echo v) X' t := by
    rw [eq, reach, ← Category.assoc, h v X t ht]
    exact r.knot W i i' hm ht X c he
  apply r.ready
  refine ⟨_, fits, fun v => k v, ?_⟩
  intro v X X' c p t ht cp
  obtain ⟨e, he⟩ := r.exists_cert W i.opens i'.opens ht
  exact r.glints W i i' ht cp he (k v c ht he)

end Antenna

omit [Serre.Available] in
theorem broadcasting [SealLaw] [ComparisonAPI] [WakeLaw] [CertLaw] [InkLaw]
    [PrismLaw] [PricingAPI] [Rollout.Tools] :
    AntennaLaw where
  holds W := fun r _ o o' hm =>
    r.broadcast W (o.inked W.left.ready hm) (o'.inked W.right.ready hm) hm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
