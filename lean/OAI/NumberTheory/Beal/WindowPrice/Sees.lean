module

public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
public import OAI.NumberTheory.Beal.SectorTap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {L} {W : World L.series} {x : W.Val (fun _ => X)}

theorem Tap.sees_read {t : Tap K A} {h : ℝ} :
    W.Sees (t.read L h) x ↔ W.Assigns (fun _ => A) x ∧
      W.HasTapMod t.cut h t.m (fun j ω => t.x (x j ω)) :=
  World.sees_tapMod t.typed

omit [Finite X] [Nonempty X] in
theorem Win.glob_typed (w : Win K A) :
    ∀ᶠ j in L.U, A.Typed w.cut.I (fun y => L.glob j (w.x y)) :=
  Eventually.of_forall fun _ => w.typed.post _

theorem Win.sees_read {w : Win K A} {D : Band} {h s : ℝ} :
    W.Sees (w.read L D h s) x ↔ W.Assigns (fun _ => A) x ∧
      L.RealizesProfile W w.cut (D.lid 0 h s) (fun j ω => w.x (x j ω)) := by
  rw [read, World.sees_read w.glob_typed]
  exact and_congr_right fun hx =>
    ⟨fun hh => ⟨hx.typed (Eventually.of_forall fun _ => w.typed), hx.zero.map _, hh⟩, (·.has)⟩

end WindowPrice
end OAI.NumberTheory.Beal
