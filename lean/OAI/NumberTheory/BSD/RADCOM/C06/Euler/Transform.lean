module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Valid
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth

/-!
# Transformations of Euler polynomials and tests

* `Sound.ep_pull`, `ep_slice`, `ep_ren`, etc.
* `Valid.pushT`, `Good.pushT`: push along strict maps
* `Tests.J_pushT`, `Pen.ep_rank_pushT`
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Eul
variable {T : Tower} {C D : Sheet}

namespace Pen
namespace Sound
variable [C.Linear KB] [T.Laws] {F : Pen T C} {P : C.Ob → Prop} {ν : C.Ob → ℝ}
  (h : F.Sound P) (hν : AdditiveOn P ν)
variable {S : Finset ℕ} {Q : QMat ℕ ℕ} {u b : HMat ℕ}
include h hν

lemma ep_over {D' : Set (HMat ℕ)}
    (hs : D' ⊆ F.dom) (hd : Domain F.supp D') (hne : D'.Nonempty) :
    (F.over D').ep ν = F.ep ν :=
  (h.over hs hd hne).ep_congr hν h rfl fun _ _ => rfl

lemma ep_slice (hs : S ⊆ F.supp) (hne : (F.slice S b).dom.Nonempty) (hu : u.On S) :
    (F.slice S b).ep ν u = F.ep ν (u+b) :=
  let g := h.slice hs hne
  g.cone.eq_on (g.ink_ep hν) ((h.ink_ep hν).shift b)
    (fun _ hw => (g.ep_eq hν hw).trans (h.ep_eq hν hw.2).symm) u hu

lemma ep_shift (hb : b.Width F.supp) :
    (F.shift b).ep ν = Poly.shift b (F.ep ν) := by
  refine (h.shift hb).ep_eq_of hν ((h.pins_ep hν).shift b) ?_
  intro u hu
  rw [Poly.shift_apply]
  exact (h.ep_eq hν hu.2).symm

lemma ep_pull (hq : FitsPull S F.supp Q) (hne : (F.pull S Q b).dom.Nonempty)
    (hu : u.On S) : (F.pull S Q b).ep ν u = F.ep ν (u.pull Q + b) :=
  let g := h.pull hq hne
  g.cone.eq_on (g.ink_ep hν) (((h.ink_ep hν).shift b).pull hq.allowed.tint)
    (fun _ hw => (g.ep_eq hν hw).trans (h.ep_eq hν hw.2).symm) u hu

variable {f : ℕ → ℕ}

lemma ep_renAdd (hf : ∀ i ∈ S, color (f i) = color i) (hm : Set.MapsTo f S F.supp)
    (hne : (F.renAdd S f b).dom.Nonempty) (hu : u.On S) :
    (F.renAdd S f b).ep ν u = F.ep ν (u.ren f + b) := by
  have g := h.renAdd hf hm hne
  rw [hu.ren_eq]
  refine g.cone.eq_on (g.ink_ep hν) (((h.ink_ep hν).shift b).pull (.selectOn hf)) ?_ u hu
  intro w hw
  rw [← hw.1.on.ren_eq]
  exact (g.ep_eq hν hw).trans (h.ep_eq hν hw.2).symm

lemma ep_ren (hf : ∀ i ∈ S, color (f i) = color i) (hm : Set.MapsTo f S F.supp)
    (hne : (F.ren S f).dom.Nonempty) (hu : u.On S) :
    (F.ren S f).ep ν u = F.ep ν (u.ren f) := by
  simpa using h.ep_renAdd hν hf hm (b := 0) (by simpa) hu

end Sound

lemma ep_rank_push [C.Length] [D.Length] (L : C.Map D) [L.PP] [L.LengthPreserving]
    {F : Pen T C} (hd : F.All L.Dom) :
    (F.push L).ep Ob.rk = F.ep Ob.rk :=
  ep_push_of fun _ hw => L.rk_ob (hd hw)

lemma ep_rank_pushT [C.Length] [D.Length] (L : C.Map D) [L.Total] [L.PP] [L.LengthPreserving]
    (F : Pen T C) :
    (F.push L).ep Ob.rk = F.ep Ob.rk :=
  ep_rank_push L (fun _ _ => L.dom_all _)

end Pen
namespace Tests
variable {Y : Tests T C}

lemma J_push_of_rank [C.Length] [D.Length] (Y : Tests T C)
    (L : C.Map D) (hr : ∀ X, (L.ob X).rk = X.rk) :
    (Y.push L).J = Y.J :=
  funext fun _ => Pen.ep_push_of fun _ _ => hr _

lemma J_pushT [C.Length] [D.Length] (Y : Tests T C)
    (L : C.Map D) [L.Total] [L.PP] [L.LengthPreserving] :
    (Y.push L).J = Y.J :=
  Y.J_push_of_rank L fun _ => L.rk_ob (L.dom_all _)

variable [C.Linear KB] [D.Linear KB] [C.Tensor] [D.Tensor]
variable (L : C.Map D) [L.Linear KB] [L.Sym] [L.StrictMul]

lemma Valid.push [L.ExactOn] (h : Y.Valid) (hd : ∀ S, Batch S → (Y S).All L.Dom) :
    (Y.push L).Valid where
  fine hs := (h.fine hs).push L (hd _ hs)
  supp hs := h.supp hs
  diag := h.diag
  product hs ht hst := (h.product hs ht hst).push L (hd _ hs) (hd _ ht)
  emp := h.emp.push L

lemma Valid.pushT [L.Total] [L.ExactOn] (h : Y.Valid) :
    (Y.push L).Valid :=
  h.push L fun _ _ _ _ => L.dom_all _

lemma Good.pushT_of_rank [C.Length] [D.Length] [L.Total] [L.ExactOn] (h : Y.Good)
    (hr : ∀ X, (L.ob X).rk = X.rk) :
    (Y.push L).Good :=
  ⟨h.valid.pushT L, by rw [J_push_of_rank _ L hr]; exact h.test⟩

lemma Good.pushT [C.Length] [D.Length] [L.Total] [L.PP] [L.LengthPreserving]
    (h : Y.Good) : (Y.push L).Good :=
  h.pushT_of_rank L fun _ => L.rk_ob (L.dom_all _)

end Tests
end OAI.NumberTheory.BSD.RADCOM
