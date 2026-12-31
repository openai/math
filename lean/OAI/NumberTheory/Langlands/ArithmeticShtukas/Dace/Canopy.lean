module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Heartwood
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Square

/-!
# The free rebase compared across specialization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable {t : Twin} {σ : Strait t} {ρ : Jacquard a M} {τ : Jacquard o M} {Ω : M}


omit [Serre.Available] in
private theorem twist {C D E : Type} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {H : C ⥤ E} {F : C ⥤ D} {G : D ⥤ E}
    {s t : C} {p q : D} {x y x' y' : E}
    {u : s ⟶ t} {v : p ⟶ q} {a : x ⟶ y} {b : x' ⟶ y'}
    {h : H.obj s ≅ x} {i : H.obj t ≅ y} {h' : G.obj p ≅ x'} {i' : G.obj q ≅ y'}
    {f : F.obj s ⟶ p} {g : F.obj t ⟶ q}
    (e : H ≅ F ⋙ G)
    (k : H.map u ≫ i.hom = h.hom ≫ a)
    (l : G.map v ≫ i'.hom = h'.hom ≫ b)
    (m : F.map u ≫ g = f ≫ v) :
    (h.inv ≫ e.hom.app _ ≫ G.map f ≫ h'.hom) ≫ b =
    a ≫ i.inv ≫ e.hom.app _ ≫ G.map g ≫ i'.hom := by
  simp only [Category.assoc, ← l]
  erw [← Functor.map_comp_assoc, ← m, Functor.map_comp_assoc]
  erw [show G.map (F.map u) = (F ⋙ G).map u from rfl, ← NatTrans.naturality_assoc]
  erw [← cancel_epi h.hom, Iso.hom_inv_id_assoc, ← Category.assoc h.hom, ← k,
    Category.assoc, Iso.hom_inv_id_assoc]

variable (v : JointWord a t) {g : SSP.Gate a.br.W o.br.W}
    {u : Arc e g} (W : u.Awake t.face (joint r))

open Brine

abbrev carried := W.shove v (Bark.unit a.br)

variable [WakeLaw] [Db.Law] [S.Pulls] [a.U.CI] [o.U.CI]
    [PrismLaw] [Probe.PricingAPI] [InkLaw] [Rollout.Tools]

omit [WakeLaw] [o.U.CI] in
theorem girth_eq (h : (jointDock a t).Open) :
    girth v = (jointDock a t).parcel v (a.br.Ws.F.map (Bark.unity a.br)) := by
  rw [← arr_heartParcel]
  exact h.realized _ (heartParcel a)

theorem carry_girth :
    (e.pass t.face (joint r)).h.map (girth v) ≫ (carried v W).hom =
      W.start v (.unit g) ≫ girth (t := t) (W.echo v) := by
  rw [girth_eq _ W.left, girth_eq _ W.right]
  have h := W.parcel v (.unit g) (u.flight.k.cover (Bark.unit a.br))
    (f := a.br.Ws.F.map (Bark.unity a.br)) (Stored.supports_passive ..)
  rw [W.core, Castor.pass_unity] at h
  exact h

variable {v} {L : Metal}

theorem Window.crown
    (i : Window σ v L) (j : Window σ (W.echo v) L)
    (a₀ : Abundant σ ρ Ω) (o₀ : Abundant σ τ Ω)
    (c : i.look ≅ (e.pass t.face (joint r)).h ⋙ j.look)
    (k : (i.chestnut ρ Ω).Visa (j.chestnut τ Ω)
      (i.center.inv ≫ c.hom.app _ ≫ j.look.map (carried v W).hom ≫ j.center.hom)) :
    i.Agrees j (F := (e.pass t.face (joint r)).h) (W.start v (.unit g)) ρ τ Ω :=
  ⟨c, outer (i.rebound a₀) (j.rebound o₀) k
    (twist c i.beats j.beats (carry_girth v W))⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
