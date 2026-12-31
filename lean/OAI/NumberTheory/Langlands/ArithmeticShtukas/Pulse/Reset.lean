module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Recipe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Shuttle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ChangeLetter
import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EntropyTensorBasic

/-!
# Local reset
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Geo finiteKit}
variable {M A : Lab finiteKit} {Λ : Period ι}

variable {B C : Lab finiteKit} {D : ALab finiteKit} {w t : ℝ}

variable {y : State H A} {x : State H D.lab}

abbrev catchOn (D : ALab finiteKit) (z : A → D) (y : State H A) (x : State H D.lab) :=
  push (shear D ⟨z, True.intro⟩).symm (y ⊗ₑ x)

open FinLaw

lemma dist_catch [ReadingComparisonResults] (g : Good H w) (low : LowAll y 0)
    (cap : Caps D x 0 t) (z z' : A → D) :
    dist (catchOn D z y x) (catchOn D z' y x) ≤ 4 * √((unif A).entropy (z - z')) * t * √w := by
  have := g.control
  let b := shear D ⟨z, True.intro⟩
  let c := shear D ⟨z', True.intro⟩
  change dist (push b.symm _) (push c.symm _) ≤ _
  rw [← dist_push b, push_push_symm, ← push_trans, ← entropy_piece_comp (.fst A D.lab)]
  rw [dist_comm]
  refine g.change cap.le (low.tens cap.lowAll) (cap.high.onSnd _) _ _ ?_
  exact fun (a,d) => Prod.ext rfl (show d + -z' a + z a = d + (z a - z' a) by abel)

lemma dist_listen_le [ReadingComparisonResults] (g : Good H w) (cap : Caps D x 0 t) (z z' : A → D) :
    dist (listen D z x) (listen D z' x) ≤ 4 * √((unif A).entropy (z - z')) * t * √w :=
  dist_catch g (lowAll_zero _ _) cap z z'

lemma tap_catch (y : State H A) (z : B → D) (e : Gate (A.prod B) (A.prod B))
    (fresh : push e (y ⊗ₑ 0) = y ⊗ₑ 0) (x : State H D.lab) (t : ℝ) (a : State H B) :
    dist (tap (catchOn D (fun i => z (e i).2) (y ⊗ₑ 0) x) t)
      (push e.symm (y ⊗ₑ a) ⊗ₑ anchor H D.lab t) = miss D z t x a := by
  let f := (e.prod (.refl D.lab)).trans (.assoc ..)
  have h : push f (catchOn D (fun i => z (e i).2) (y ⊗ₑ 0) x) = y ⊗ₑ listen D z x := by
    rw [push_eq_iff, ← tile_id_eq, tile_push _ f.symm, tile_tens _ y (listen ..), tile_listen,
      catchOn,tile_push,tile_tens,← mul_assoc]
    congr 1
    have k : push e.symm (y ⊗ₑ 0) = y ⊗ₑ 0 := (push_eq_iff ..).mpr fresh.symm
    rw [← k,tile_push,tile_tens]
    rfl
  rw [← dist_push f, tap, push_heat _ _ ((Piece.snd ..).comp (.snd ..)) (fun _ _ => Iff.rfl),
    h, heat_comp_snd, push_trans, push_prod, push_push_symm, push_refl, push_assoc,
    dist_tens_tens_left]

local instance resetHeatLaws : HeatLaws H where
  dist := dist_heat_le
  push p q f e h := push_heat _ _ _ (by simp [h, e.injective.eq_iff])
  tens := heat_prod

namespace Board
omit [DecidableEq ι]

lemma after (s : Board ι M A) (f : s.latch) [Split H] (C : Lab finiteKit) (t : ℝ) (x : State H A) :
    (s.loom C).run Loom.after t (s.start f C t x) =
      (Recipe.mk s f).output t x := by
  let p : Shuttle (s.loom C) (s.loom finiteKit.unit) :=
    ⟨.empty C,.all _,.all _,.all _,.all _⟩
  apply has_all.mp (p.run _ _ _)
  unfold start
  have z : Has (.empty C) (anchor H C t) (anchor H finiteKit.unit t) :=
    Subsingleton.elim (0 : State H finiteKit.unit) (anchor H finiteKit.unit t) ▸ has_empty _
  exact ((has_all.mpr rfl).tens z).push _ _ (wire
    ⟨fun (u,c) => ((c,u),u,u,u), fun ((c,u),_) => (u,c),fun _ => rfl,fun _ => rfl⟩) (fun _ => rfl)

lemma reset [ReadingComparisonResults] (s : Board ι M A) (f : s.latch)
    (g : Good H w) (cap : Caps D x 0 t) (low : LowAll (s.mold H t) 0)
    {r : State H (s.loom D.lab).reg} (z : s.ctl.prod s.U → D)
    (shape : push (s.side _) r = catchOn D z (s.mold H t ⊗ₑ 0) x)
    (a : State H A) (z' : s.U → D) {η}
    (wrap : 4 * √((unif _).entropy (z - fun i => z' (f i.1 i.2))) ≤ η) :
    dist ((s.loom D.lab).read t r) ((Recipe.mk s f).output t a) ≤
      η * (t * √w) + miss D z' t x (a ⊗ₑ anchor H s.Q t) := by
  have := g.split
  have := g.control
  rw [← s.after f D.lab]
  refine ((s.loom D.lab).dist_run Loom.after t (heat (s.loom _).a r t) _).trans ?_
  rw [← dist_push (s.side _), push_heat _ _ (.snd ..) (fun _ _ => Iff.rfl), shape, start,
    push_push_symm,inject]
  have h := low.control_self (s.twist f) (fun _ => rfl)
  rw [anchor_zero] at h
  rw [← tap_catch _ _ _ h]
  apply (dist_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  refine (dist_heat_le _ _ _ _).trans ((dist_catch g (low.tens (lowAll_zero _ _)) cap _ _).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right wrap (mul_nonneg cap.le (Real.sqrt_nonneg _))

end Board

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
