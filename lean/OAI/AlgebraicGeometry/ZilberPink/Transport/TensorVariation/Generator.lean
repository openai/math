module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Combination
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
import OAI.AlgebraicGeometry.ZilberPink.Transport.DenseChains

/-!
One side of an atomic input.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec

open VariationTuple

namespace SeedFamily

variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

def limb (f : SeedFamily n) (a : Arc f.B) : VariationTuple where
  J := Unit
  t _ := ⟨f.E,f.ι,f.B,f.G,a⟩

private lemma map_integer {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (g : GL n ℤ) :
    GeneralLinearGroup.map i (integer R g) = integer S g := by
  ext a b : 2
  exact map_intCast i _

private lemma dockVia {H : MarkedSystems.Hall} {x y : H.Pt} (e : x = y) :
    via (.id ℂ) (by rw [e]; rfl) = H.dock e := by
  subst y
  rw [via_id,Hall.dock_rfl]; rfl

namespace Ready

variable {f : SeedFamily n} (r : f.Ready d) (a : Arc f.B)

def relabel (x y : f.B.U.Mark) (e : f.B.U.loc x = f.B.U.loc y) :=
  (r.good.bettiIntegral x y e).choose

lemma markQ (x y e) :
    integer ℚ (r.relabel x y e) = f.V.shift x y e :=
  (r.good.bettiIntegral x y e).choose_spec

lemma markC (x y e) :
    integer ℂ (r.relabel x y e) =
      GeneralLinearGroup.map (algebraMap ℚ ℂ) (f.V.shift x y e) := by
  rw [← markQ r,map_integer]

lemma loc {x y : (f.limb a).Mark} (e : (f.limb a).Same x y) :
    f.B.U.loc (x ()) = f.B.U.loc (y ()) :=
  Sol.ext (fun _ => DFunLike.congr_fun (e ()) _)

open ArithmeticSystem.Integral

def side : TensorPresentation (f.limb a) n where
  B := f.V.pair
  F x := f.V.F (x ())
  tr {x y} p := r.good.integral.trZ (x ()) (y ()) (p ())
  shift e := r.relabel _ _ (loc a e)
  continuous_tr := (r.good.integral.continuous_trZ _ _).comp (continuous_apply ())
  tr_then p q := up_injective (by erw [up_trZ,map_mul,up_trZ,up_trZ]; exact f.V.tr_trans ..)
  tr_sail {x y} p s := up_injective (by
    obtain ⟨q,e⟩ := s ()
    erw [up_trZ,map_one,e]
    exact f.V.tr_sail ..)
  tr_shift e := up_injective (by
    erw [up_trZ,map_integer]
    have h : e.route () = f.B.U.dock (loc a e) := dockVia _
    erw [h,f.V.tr_dock, ← markQ r,map_integer])
  isom e := by erw [markC]; exact r.good.isom ..
  flag e := by erw [markC]; exact r.good.flag ..
  positive _ := r.good.positive _
  horizontal g z h c := r.good.horizontal (fun x => g x ()) z (continuousAt_pi.mp h ()) (c ())

lemma side_hit [Current] {φ s τ x} (h : f.V.Hit a φ s τ x) :
    (r.side a).Hit φ s τ x := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨fun _ => p,Smooth.ext rfl rfl (r.good.integral.up_trZ _ _ p.route).symm⟩

def generator (p) :=
  r.relabel (f.G.finish p) f.G.cp (f.B.U.covering.monodromy p ⟨f.G.cp,rfl⟩).property

lemma betti (p) : integer ℚ (r.generator p) = f.V.betti f.G.cp f.G.cp p :=
  markQ ..

private lemma travel {x y : f.B.U.Mark} {j} (t : f.G.ReturnPath x y j) :
    (r.side a).Travel (fun _ => x) (fun _ => y) (j+1) 1 := by
  induction t with
  | @step x y m k hx hy s =>
    have x' : (f.limb a).Cheap (fun _ => x) m := fun _ => hx
    have y' : (f.limb a).Cheap (fun _ => y) k := fun _ => hy
    exact .step (x'.mono (by omega)) (y'.mono (by omega)) (fun _ => s)
  | @trans _ _ _ m k _ _ h i =>
    rw [show m+k+1+1 = (m+1)+(k+1) by omega]
    simpa using h.trans i

lemma ride {p} (hp : p ∈ f.G.loops) :
    (r.side a).Drive (d+2) (r.generator p) := by
  obtain ⟨j,jc,t⟩ := f.G.budget_cost p hp
  have e : f.B.U.loc (f.G.finish p) = f.B.U.loc f.G.cp :=
    (f.B.U.covering.monodromy p ⟨_,rfl⟩).property
  have s : (f.limb a).Same (fun _ => f.G.finish p) (f.limb a).cp :=
    fun _ => congrArg Sol.toRingHom e
  have cheap : (f.limb a).Cheap (fun _ => f.G.finish p) 1 :=
    fun _ => Or.inl (congrArg f.B.open.coord e)
  refine ⟨j+1+1,Nat.add_le_add_right (Nat.add_le_add_right (jc.trans r.cost) 1) 1,?_⟩
  rw [← mul_one (r.generator p)]
  exact (travel r a t).trans (.shift s cheap ((f.limb a).cheap_cp 1))

lemma genSize {p} (hp : p ∈ f.G.loops) (i j) :
    ((r.generator p).val i j).natAbs ≤ d := by
  have h := r.monodromy p hp i j
  rw [← r.betti] at h
  rw [← Nat.cast_le (α:=ℚ), Nat.cast_natAbs, Int.cast_abs]
  exact h

lemma top :
    Algebra.adjoin ℂ {M | ∃ p ∈ f.G.loops, (integer ℂ (r.generator p)).val = M} = ⊤ := by
  refine top_unique ?_
  rw [← r.good.generates]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨p,hp,rfl⟩
  rw [← r.betti]
  exact ⟨p,hp,congrArg Units.val (map_integer (algebraMap ℚ ℂ) _).symm⟩

end Ready
end SeedFamily
end OAI.AlgebraicGeometry.ZilberPink.Transport
