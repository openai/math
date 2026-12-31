module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Leap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Stalk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Bind

/-!
# Positive chain along a stalk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
open Pebble

variable {R : Rates K} {P : Packets K} {E : Point}

structure PathBook {L : Type} [ConditionallyCompleteLattice L] [Ranked L]
    (R : Rates K) (a : Stalk P) (t : Weight) (w : ℕ → Box (Pole K) → L) : Prop where
  price n : Price (coin R) (t.atThread P (a.s n)) (w n)
  step n : w n = soak (w (n+1)) (a.r n).i (a.r n).j (a.p n)

variable [Fine K] [HaveEdgeGeometry] [Mirror R]
  (a : Stalk P) (f : P.Feasible R)
  (X : Bundle K E) {t : Weight} (h : Price (coin R) t X.W)
  (fill : Fills (inks X.W))
include f h fill

private theorem seq :
    ∃ (Y : ℕ → Bundle K E), Y 0 = X ∧
      (∀ n, Price (coin R) (t.atThread P (a.s n)) (Y n).W ∧ Fills (inks (Y n).W)) ∧
      ∀ n, ∃ g : (Y n).A →ₗ[E.R] (Y (n+1)).A, Function.Injective g ∧
        ∀ B, soak (Y (n+1)).W (a.r n).i (a.r n).j (a.p n) B = send g ((Y n).W B) := by
  let S n := {Y : Bundle K E //
    Price (coin R) (t.atThread P (a.s n)) Y.W ∧ Fills (inks Y.W)}
  have step n (y : S n) :
      ∃ z : S (n+1), ∃ g : y.val.A →ₗ[E.R] z.val.A, Function.Injective g ∧
        ∀ B, soak z.val.W (a.r n).i (a.r n).j (a.p n) B = send g (y.val.W B) := by
    obtain ⟨Y,g,pr,fl,ig,eq⟩ :=
      leap y.property.1 y.property.2 (a.r n).ne ⟨a.pn n,P,f,a.pm n⟩
    have e : t.atThread P (a.s (n+1)) =
        (t.atThread P (a.s n)).lift (loss (a.r n).i (a.r n).j (a.p n)) := by
      rw [a.step, Weight.atThread, map_add,pullout_single, Weight.atThread,t.lift_lift,add_comm]
    exact ⟨⟨Y,e.symm ▸ pr,fl⟩,g,ig,eq⟩
  choose next rel using step
  let s : ∀ n, S n := Nat.rec ⟨X, by rwa [a.base,t.atThread_zero], fill⟩ next
  exact ⟨fun n => (s n).1,rfl,fun n => (s n).2,fun n => rel n (s n)⟩

theorem pathBook :
    ∃ (C : Chest E) (w : ℕ → Box (Pole K) → Pebble E C.A)
      (i : X.A →ₗ[E.R] C.A),
      PathBook R a t w ∧ Function.Injective i ∧
      (∀ B, w 0 B = send i (X.W B)) ∧ (∀ x, ∃ n B, x ∈ (w n B).sub) := by
  obtain ⟨Y,e,pr,r⟩ := seq a f X h fill
  choose g ig eq using r
  obtain ⟨C,j,inj,comp,all⟩ := bind (fun n => (Y n).toChest) g ig
  subst X
  refine ⟨C,fun n B => send (j n) ((Y n).W B),j 0,
    ⟨fun n => (price_send_iff (inj n)).mpr (pr n).1, fun n => ?_⟩,inj 0, fun _ => rfl, ?_⟩
  · funext B
    rw [soak_send (pr _).1 (inj _),eq,← send_comp,comp]
  intro x
  obtain ⟨n,y,rfl⟩ := all x
  obtain ⟨B,m⟩ := (pr n).2 y
  exact ⟨n,B,y,m,rfl⟩
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
