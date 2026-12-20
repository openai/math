module
public import OAI.NumberTheory.EllipticRank.Rebase.Sections
public import OAI.NumberTheory.EllipticRank.Rebase.ThroughPre
public import OAI.NumberTheory.EllipticRank.Rebase.Many
public import OAI.NumberTheory.EllipticRank.Rebase.Shrink
public import OAI.NumberTheory.EllipticRank.Rebase.Reed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

section
open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem fan {P : RadialView X} {Q : RadialView X'} {a b}
    (h : P.On a b) (s : ∀ x, Sends r r (P x) (Q x))
    (leg : Legal Q := by legal) :
    Q.On a b :=
  ⟨leg, fun x y => ((s x).comp (s y)).eq (s _) (h.comp x y),
    (s a).zero_of h.left,(s b).self h.right⟩

theorem Frames.shade {P : RadialView X} {Q : RadialView X'} {a b}
    (hr : Frames r L U)
    (h : P.On a b) (s : ∀ x, Sends r r (P x) (Q x))
    {x y} (e : x ≤ y) :
    (Q.slice x y).range.dim =
      ((P.slice x y).image U).dim - ((P.slice x y).image L).dim := by
  exact ((s y).sub (s x)).projector_dim hr (h.slice_proj e)

end

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem evap
    {I : NSA.Obj.{0}} [b.paper.G.Small I] {x} {s : I → Slot} (hx : b.paper.Width x)
    (leg : Legal s) (live : ∀ i, b.paper.Live (s i))
    (apart : ∀ i j, i ≠ j → (s i).Apart (s j))
    (d : b.paper.G.res x = Scale.sum (fun i => b.paper.G.res (s i).mu)) :
    (Hom.pi (fun i => b.paper.ev (s i) x)).Surjective := by
  have : z.G.Small I := show b.paper.G.Small I from inferInstance
  have raw : ∀ i, z.Live (s i) := live
  change z.G.res x = Scale.sum (fun i => z.G.res (s i).mu) at d
  have factor (k : z.G.R) :
      k * z.G.res x = Scale.sum (fun i => k * z.G.res (s i).mu) := by
    rw [d, ← Scale.sum_mul]
    exact Scale.legal_res_of_mod (by legal) (fun i => by trop [raw i])
  have inj := (b.fx (b.slim hx)).pi_inj (K := fun i => z.restrict b.L (s i).mu) (f' := fun i => b.paper.ev (s i) x)
    (fun i {_ _} m => (b.fx (b.slim (live i).mu)).lower_iff ((b.sends_ev (live i) hx).sends m))
    (z.ev_pi_inj (b.width hx) leg raw apart d.le)
    (by
      rw [Sub.dim_pi (fun i => z.restrict b.L (s i).mu),b.syncL.dim_restrict (b.width hx), factor]
      exact congrArg Scale.sum <| funext fun i => b.syncL.dim_restrict (raw i).mu)
  refine (inj.bijective ?_).2
  apply le_of_eq
  exact (dim_pi _).trans ((congrArg Scale.sum <| funext fun i =>
    b.dim_slim (b.slim (live i).mu)).trans
      ((factor _).symm.trans (b.dim_slim (b.slim hx)).symm))

theorem band {s t x} (hs : b.paper.Live s) (ht : t ≤ s) (hx : b.paper.Width x) :
    (b.paper.res s t).comp (b.paper.ev s x) = b.paper.ev t x :=
  ((b.sends_res hs ht).comp (b.sends_ev hs hx)).eq (b.sends_ev (hs.mono ht) hx)
    (z.res_ev hs ht (b.width hx))

theorem swing {s x y} (hs : b.paper.Live s) (hx : b.paper.Width x)
    (hy : b.paper.Width y) (h : x ≤ y) :
    (b.paper.ev s y).comp (b.paper.vx x y 1) = b.paper.ev s x := by
  have j := hx.pass hy (by trop)
  apply ((b.sends_ev hs hy).comp (b.sends_vx j)).eq (b.sends_ev hs hx)
  rw [z.ev_vx hs (b.pass j),z.ver_one hs,Hom.id_comp]

instance cold : ColdPage b.paper where
  ev_self hs := (b.sends_ev hs hs.mu).self (z.ev_self hs)
  ev_pi_dim_mass hx := b.paper.cold_balance b.paper.dim_V_mass b.band b.swing b.evap hx
  br_one hs := (b.sends_br hs (show b.paper.CheapB 1 by trop)).self (z.br_one hs)
  br_add hs a d := (b.sends_br hs (a.add d)).eq ((b.sends_br hs a).add (b.sends_br hs d))
    (z.br_add hs (b.cheapB a) (b.cheapB d))
  br_mul hs a d := (b.sends_br hs (a.mul d)).eq ((b.sends_br hs a).comp (b.sends_br hs d))
    (z.br_mul hs (b.cheapB a) (b.cheapB d))
  br_full hs a f := (b.sends_br hs a).auto (z.br_full hs (b.cheapB a) f).1
  ev_vx hs j := ((b.sends_ev hs j.right).comp (b.sends_vx j)).eq
    ((b.sends_br hs ((b.paper.cheapB_vert _).mpr j.cheap)).comp (b.sends_ev hs j.left))
    (z.ev_vx hs (b.pass j))
  res_ev := b.band
  res_br hs ht a := ((b.sends_res hs ht).comp (b.sends_br hs a)).eq
    ((b.sends_br (hs.mono ht) a).comp (b.sends_res hs ht))
    (z.res_br hs ht (b.cheapB a))
  rad_on hs := fan (z.rad_on hs) (b.sends_rad hs)
  rad_rank_mass hs c := ((b.fx (b.slim hs.mu)).shade (z.rad_on hs) (b.sends_rad hs)
    c.2.1).trans (by rw [(b.syncU.cold hs).tight c,(b.syncL.cold hs).tight c,← sub_mul]; rfl)
  res_rad hs ht a := ((b.sends_res hs ht).comp (b.sends_rad hs a)).eq
    ((b.sends_rad (hs.mono ht) a).comp (b.sends_res hs ht)) (z.res_rad hs ht a)
  rad_br hs d a := ((b.sends_rad hs a).comp (b.sends_br hs d)).eq
    ((b.sends_br hs d).comp (b.sends_rad hs a)) (z.rad_br hs (b.cheapB d) a)

end Span

end OAI.NumberTheory.RankCircuits.Square
