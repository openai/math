module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Pivot.Spin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Header
public import OAI.NumberTheory.Langlands.LocalState
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.EmGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk.Hammer

/-! # Turning a digital model in the local room -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open EN OrdFrame Meters Digit Arrows

variable {o : OrdFrame} {p : Nat.Primes} (F : GField) (m : o.Axes)
    {D V : o.Width} (h : D.w = V.w)

def rollerPivot : Pivot (wire F m D) (wire F m V) :=
  pivot _ _ (step V D (fun _ => .id _)) (step D V (fun _ => .id _))
    (swap F m D V h).hom_inv (swap F m D V h).inv_hom

lemma rollerPivot_k : (rollerPivot F m h).k = rad F m D V 0 := (rad_zero ..).symm

namespace Disk

open ArithmeticGeometry.Langlands

variable [Fire] (L : Disk o p)

local notation "R" => vecRep F m D
local notation "A" => vecLab F m V
local notation "g" => o.digit p R
local notation "Raw" => OShell p (vec F m D)
local notation "r" => rollerPivot F m h

def baseEm (x : Raw) : Em L.G (vecLab F m D) :=
  Classical.epsilon fun z => z.state = L.M.read R x

def turn (x : Raw) : Em L.G A :=
  (r).spin L.W (L.baseEm F m x)

variable {L} [∀ i, PPower p ((vecRep F m D).seq i)] (s : L.Valid) {x y : OShell p (vec F m D)}

lemma baseEm_eq (hx : (g).valid x) :
    L.baseEm F m x = (s.emulates R).em hx := by
  apply Em.ext
  rw [Emulates.state_em]
  exact Classical.epsilon_spec (p := fun z : Em L.G _ => z.state = L.M.read R x)
    ⟨_,(s.emulates R).state_em hx⟩

include s

lemma pad (hx : (g).valid x) :
    push (r).σ.symm.gate (L.M.read R x ⊗ₑ 0) = (L.turn F m h x).state ⊗ₑ 0 := by
  rw [turn,L.baseEm_eq F m s hx]
  rw [← (s.emulates R).state_em hx]
  exact (r).state L.W _

lemma turn_std : L.turn F m h (g).std = 0 := by
  rw [turn,L.baseEm_eq F m s (g).valid_std, Emulates.em_std,Pivot.spin_zero]

variable {d : ℝ} (Q : Win.Room (L.W.clock (tape F m V)) d)

omit s in
def pull (x : Raw) : Q :=
  L.W.readLocalWire (wire F m V) Q (L.turn F m h x)

local notation "C" => L.W.chartWire (wire F m V) Q

lemma pull_std : L.pull F m h Q (g).std = 0 := by
  rw [pull,L.turn_std F m h s,(C).map_zero]

lemma pull_inf (hx : (g).valid x) (hy : (g).valid y) :
    L.pull F m h Q (x ⊓ y) = L.pull F m h Q x ⊔ L.pull F m h Q y := by
  unfold pull turn
  rw [L.baseEm_eq F m s hx,L.baseEm_eq F m s hy,
    L.baseEm_eq F m s ((g).valid_inf hx hy),Emulates.em_inf,
    Pivot.spin_sup,(C).map_sup]

lemma pull_mono (hx : (g).valid x) (hy : (g).valid y) (hz : (g).gap x y = 0) :
    L.pull F m h Q y ≤ L.pull F m h Q x := by
  have hl := ((s.emulates R).em_le hy hx).mpr hz
  unfold pull turn
  rw [L.baseEm_eq F m s hx,L.baseEm_eq F m s hy,← sup_eq_right,
    ← (C).map_sup,← Pivot.spin_sup,sup_eq_right.mpr hl]

lemma pull_dist (hx : (g).valid x) (hy : (g).valid y) :
    d₂ (L.pull F m h Q x) (L.pull F m h Q y)^2 = (g).dSq x y := by
  unfold pull turn
  rw [← dist_eq_d₂, ← (C).dist,(C).decode_apply,(C).decode_apply]
  refine ((r).spin_dist_sq L.W (L.baseEm F m x) (L.baseEm F m y)).trans ?_
  rw [L.baseEm_eq F m s hx,L.baseEm_eq F m s hy]
  exact ((s.emulates R).dSq hx hy).trans (one_mul _)

omit s [∀ i, PPower p ((vecRep F m D).seq i)]

lemma decoded (x) :
    L.W.localStateWire (wire F m V) Q (L.pull F m h Q x) = (L.turn F m h x).state :=
  (C).decode_apply _

lemma pull_header [BoxBranchAPI] (u : Header p F) (e : L.Works u) {H : ℝ} (hH : 0 ≤ H)
    (hu : u.Exact D H) :
    (g).valid (u.ink m D H) ∧
    L.pull F m h Q (u.ink m D H) = Q.lift (L.entry u m V 0 H) := by
  have := hu.1.vec F m
  have z := e.tag m (U := D) (by rwa [sub_zero]) hH
  rw [sub_zero] at z
  have hv : (g).valid (u.ink m D H) := z.valid
  refine ⟨hv, ?_⟩
  have eq : L.baseEm F m (u.ink m D H) = L.face (L.entry u m D 0 H) := by
    rw [L.baseEm_eq F m e.ready hv]
    exact Em.ext (e.face_read hH hu).symm
  rw [pull,turn,eq,face,Pivot.spin_read _ _ le_rfl hH,rollerPivot_k,
    ← e.send m V (U := D) (by rwa [sub_zero]) hH]
  exact L.W.readLocalWire_readWire _ Q _

end Disk
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
