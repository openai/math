module

public import OAI.NumberTheory.BSD.C05.Grid.Calls.API
public import OAI.NumberTheory.BSD.C05.Grid.Abel.API
public import OAI.NumberTheory.BSD.C05.Var.Border.Theory
import OAI.NumberTheory.BSD.C05.Grid.Calls.Capture
import OAI.NumberTheory.BSD.C05.Grid.Abel.Laws
import OAI.NumberTheory.BSD.C05.Grid.Pair.Cap
import OAI.NumberTheory.BSD.C05.Grid.Raise.DirectionCap
import OAI.NumberTheory.BSD.C05.Grid.Pair.Exchange
import OAI.NumberTheory.BSD.C05.Grid.Sect.Convex
import OAI.NumberTheory.BSD.C05.Var.Apply

/-!
# Discharge of Calls.API and GridMassAPI
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Calls
open ShaFiniteness

section
variable {ι : Bool → Type} [∀ b, Finite (ι b)]

private theorem curveGeo : CurveGeo ι where
  b_pos := DFace.b_pos
  cap_point hf := hf.cap
  cap_dir hf := hf.cap
  cut hf cut := (cut.val_cost hf.curve).symm.trans (hf.val _)
  free hf := hf.exists_free

private theorem geo {M : MarkAlg} {C : Stage} {k : C.Scalars Kalg} :
    Abel.Geo ι M k where
  toCurveGeo := curveGeo
  dir hf := hf.exists_direction
  point := DFace.exists_point ι
  conn P step ex g := by
    obtain ⟨f,hf⟩ := ex
    rw [← PCFace.conn P (fun _ _ _ _ cut => propext (step _ _ cut)) f g]
    exact hf
  width h f _ bd := (h.pencil.mid f).constant (by
    obtain ⟨m,hm⟩ := bd
    exact ⟨m, Set.forall_mem_range.mpr hm⟩)

end

public theorem massAPI : GridMassAPI where
  laws := Abel.laws geo

section
variable {M : MarkAlg} {A : Env} (W : DSys M A.C A.scalars)

private theorem regular : Regular W.d A.scalars :=
  fun hx => hx.reg

private theorem monoReady : MonoReady W.d := by
  intro s r X Y p hp m w a hw ha
  have h : a = -(m*w) := eq_neg_of_add_eq_zero_left ha
  rw [h, show -(m*w)-w = -((m+1)*w) by rw [add_mul, one_mul, neg_add]; rfl]
  exact hp.exists_ker_mono r.x hw m

end

public theorem api [BorderTheory] : API where
  realize W _ _ S a s _ _ hl hr h _ _ Z :=
    realize (BorderTheory.profiles W S.toPlot) a s curveGeo (regular W) (monoReady W) hl hr h Z
  reg W _ _ _ s _ _ Z _ hx := Regular.diag s Z (regular W) hx

end OAI.NumberTheory.BSD.C05.Calls
