module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Launch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Late
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote

/-!
# Bringing a lagged pass back to center
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open scoped Ac
open LatticeModifications Slot FieldSetup Filter

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I : Type} {U : UFrame I} {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape} {f : Supply.Face}
local notation "T" => Terrain l (fun _ => a)

open Query Scope.Quake
variable {t : I → ℤ → Terrain l (fun _ => a)}
  {t₀ : Terrain l (fun _ => a)} {A : Badges} {z : I → Badge → ℕ}

/-- A passing unary family observed at annual angle remains passing
at angle zero. -/
lemma Launches.pass
    {x : ∀ i, ℤ → o.Cuts S (A.withZoom (z i))}
    (h : Launches o.vox U t (X := fun i => o.bundle S (A.withZoom (z i))) x 0)
    (rank : ∀ i k, rk (x i k) = rk (x i 0))
    (near : Terrain.Climate U f (fun i => t i 0) t₀)
    (rate : Tender.Rate U f A z)
    (far : Tender.Pass (Tender.actual o (fun j : Late I => t j.1 j.2)) (later U)
      A (fun j => z j.1) (fun j => x j.1 j.2)) :
    Tender.Pass (Tender.actual o (fun i => t i 0)) U A z (fun i => x i 0) := by
  intro n
  obtain ⟨r,d,supply,adm,h⟩ := h
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp rate.single
  obtain ⟨m,mn,me⟩ := exists_toll_lt (toll_pos n) n
  have pass (n) : ∀ᶠ i in U.f, ∀ᶠ k in Night.f,
      Terrain.tender o (t i k) (A.withZoom (z i)) n (x i k) := far n
  filter_upwards [h, pass n, pass m,
    supply.unary U (stable near rate.toOn) n _ (sub_pos.mpr me)] with i h pn pm ok
  change Terrain.tender _ _ _ _ _
  constructor
  · obtain ⟨k,rk,_⟩ := pn.exists
    unfold Terrain.unit at *
    rwa [rank, h.sched] at rk
  · have eng : Nonempty (Engine a (fun k => (t i k).venue.tag j) 0) := by
      simp only [h.tag _ j]
      exact h.engine
    have cb := capture_zero (b := toll m) ok hj h.sched eng.some adm h.target
    have cap := cb (pm.frequently.filter_mono night_late |>.mono fun k hk P hp =>
      hk.2 _ (Terrain.rects_mono _ _ _ mn ⟨P,hp,rfl⟩))
    rw [add_sub_cancel] at cap
    rintro _ ⟨P,hp,rfl⟩
    exact cap P hp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
