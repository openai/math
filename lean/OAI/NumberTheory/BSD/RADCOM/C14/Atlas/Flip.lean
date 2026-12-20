module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Spin

/-! Swapping addresses of equal type. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Atlas
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob} {M : Type 1} [RankLat M]
  (D : Atlas base M)

/-- A realization of an address swap on charts and cuts. -/
structure Flip (τ : α → α) where
  next : Chart W α → Chart W α
  act : RIso M M
  inv : Function.Involutive τ
  loc {s A e} : D.Loc s A e → D.Loc (s.image τ) A (next e)
  pre (e u) : next (e.pre u) = (next e).pre u
  mul {s t A B e d} : D.Loc s A e → D.Loc t B d → Disjoint s t →
    next (e * d) = next e * next d
  twice {s A e} : D.Loc s A e → next (next e) = e
  port (i) : next (D.port i) = D.port (τ i)
  carries {s A e} : D.Loc s A e → D.Carries act A e (next e)

namespace Flip
variable {D} {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}
  {u v : W.C.Back.Arr}
  {τ : α → α} (F : D.Flip τ)

theorem send (he : D.Loc s A e) {f : W.G.Back.NFlag} (hf : f.host = W.H A) :
    pushF F.act (D.send e f) = D.send (F.next e) f :=
  (F.carries he).send he (F.loc he) hf

theorem act_act : F.act * F.act = 1 := by
  refine D.loc_one.ext_tensor ?_
  intro t B d hd _ x hx
  rw [one_mul] at hx ⊢
  rw [RIso.mul_apply, F.carries hd x hx, F.carries (F.loc hd) x hx, F.twice hd, RIso.one_apply]

theorem act_spin {e'} (he : D.Loc s A e) (he' : D.Loc s A e') :
    F.act * D.spin e e' = D.spin (F.next e) (F.next e') * F.act := by
  refine he.ext_tensor ?_
  intro t B d hd dj x hx
  rw [RIso.mul_apply, RIso.mul_apply, he.spin_mul he' hd dj x hx,
    F.carries (he'.mul hd dj) x hx, F.mul he' hd dj,
    F.carries (he.mul hd dj) x hx, F.mul he hd dj,
    (F.loc he).spin_mul (F.loc he') (F.loc hd)
      ((Finset.disjoint_image F.inv.injective).mpr dj) x hx]

end Flip
end OAI.NumberTheory.BSD.RADCOM.C14.Atlas
