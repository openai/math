module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Melt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

/-- Unit positive tests. -/
def Pale (Z : E.Ray) := ∀ w, (Z w).Within 0 1

omit [Deep G] in
theorem Pale.value {Z : E.Ray} (h : Pale Z) :
    Z.energy ≤ Z.tr ∧ Z.tr ≤ 1 := by
  constructor <;> pilot E <;> intro w <;> stage (Z w) (Z w) [h w]
    <;> intros <;> xtrop

namespace Deck
variable (d : Deck E)

/-- Response of clipped square to tester Z (signed depending on s),
i.e., Wind pairing with linear term removed. -/
def tap (u : Pairing) (s : Bit) (Z : E.Ray) :=
  (d.Wind u s).pair Z - punch G * (d.X u s).pair Z

@[legal] theorem legal_tap : Legal d.tap := by unfold tap; legal

/-- Cancellation between sides. -/
theorem tap_flip (u s) {Z} (z : d.bay.Cal Z) :
    d.tap u s Z + d.tap u (rev s) Z =ₐ[peak G] 0 := by
  unfold tap
  have h := (d.X_beam u s).splits z
  have k := (d.Wind_beam u s).splits z
  simp only [Ray.Splits] at h k
  rw [Ray.pair_comm Z,Ray.pair_comm Z] at h k
  have m : punch G ≼ₐ[peak G] 1 := by rtrop
  xtrop

theorem tap_one (u) :
    (d.X u plus).energy ≤
      d.tap u plus (E.const 1) + 4 * burn (d.X u plus) clip := by
  unfold tap burn; rw [d.wind]; unfold punch
  pilot E; intro w; stage (d.X u plus w) (d.X u plus w)
  intro x; intros; rw [wallop_eq,sign_plus]; dsimp [peeling]
  by_cases h : clip ≤ |x|
  · linarith [peel_square (by trop) h,show 0 ≤ square x from sq_nonneg _]
  · unfold square; rw [min_eq_left (by trop),sq_abs]
    linarith [sq_nonneg (peel clip x)]

theorem tap_le (u) {Z : E.Ray} (z : Pale Z) :
    d.tap u plus Z ≤
      G.res' (warm^2) (by trop) * Z.tr + 4 * burn (d.X u plus) warm := by
  unfold tap burn; rw [d.wind]; unfold punch
  pilot E; intro w; stage (d.X u plus w) (Z w) [z w]
  intro x y; intros; rw [wallop_eq,sign_plus]; dsimp [peeling]
  by_cases h : warm ≤ |x|
  · have : square x ≤ x^2 := by unfold square; xtrop
    nlinarith [peel_square (by trop) h]
  · have : square x ≤ warm^2 := by unfold square; xtrop
    nlinarith [sq_nonneg (peel warm x)]

variable {d}

/-- Average on positive side equals Vane pairing through J,
since linear term vanishes with M. -/
theorem Plays.tap_avg (p : d.Plays) (b)
    (mean : d.M b plus ≈ᵣ[jGoal G] 0)
    {Z : E.Ray} (cal : d.bay.Cal Z) (z : Pale Z) :
    ravg (fun i => d.tap (ipair b i) plus Z) =ₐ[jGoal G] (d.Vane b plus).pair Z := by
  unfold tap
  rw [ravg_sub (by legal) (by legal),ravg_mul _ (by legal)]
  have m : Z.Mild (jGoal G) := by trop only [z.value]
  have v := mean.pair_l m
  rw [Ray.zero_pair] at v
  xrtrop only [p.M_pair b plus cal,p.V_pair b plus cal,v]

theorem cal_one (d : Deck E) : d.bay.Cal (E.const 1) := by
  let f : Curve G := ⟨fun _ => 1,fun _ _ _ => le_rfl,by intros; trop,by legal⟩
  have : E.const 1 = (0:E.Ray).bend f := by
    pilot E; intro w
    stage ((E.const 2) w) ((E.const 2) w); intros; rfl
  rw [this]
  apply Bay.Cal.bendZ _ .zero .zero
  unfold f; intro; dsimp; intros; trop

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
