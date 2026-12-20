module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Arrow
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Vertex
public import OAI.NumberTheory.BSD.C06.Lex.Width

/-!
# Vertical pencil system

Total construction of the PSD-completed section module on the vertical
variables in a View. We work with the full LexMod. Also, evaluation
at a single slot gives the vertical factor of the coupled BLex.

`VerticalAPI`: under validity, the system gives the original
actions on all fitted diagonal widths. If a full marker action
exists and the packet system is also full, we relate all fitted
real widths as well (only expose respect for packets in this case).

Proof plan: assemble from coordinate steps in the diagonal case;
use a larger generating set (all real valid PD widths) in the full
case and compare via diagonal detection. No uniqueness of the full
marker or of the resulting off-diagonal comparison is assumed.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable {κ : Type} {Y : Scope}

namespace View

open scoped ComplexOrder

/-- Valid PD width on coordinates in the View, real entries;
`A` its extension by the frozen widths. -/
structure FullFit (v : View κ Y) (W : Width) (A : Herm κ ℚ) : Prop where
  valid : GoodWidthIn Y W
  pd : W.PD Y
  real : RealMatrix W
  eq : A = v.full W

end View

variable [RFClosed]
variable {S : ArithSys} {G E : Geo} {cv : Color} [Finite κ]
variable {pkt : PacketSys S G κ}

namespace Marks

variable (M : Marks pkt E cv) (v : View κ Y)

structure VerticalScore (F : LexMod (widthChart E Y) (S.R G))
    (f : ∀ a, F.eval (v.wt a) ⟶ₒ pkt.W (Herm.diag a)) : Prop where
  linear : F.IsLinear (S.kRF G)
  goodPD : F.GoodPD
  bijective {a} (ha : v.Fit a) : Function.Bijective (f a)
  act {a b} (ha : v.Fit a) (hb : v.Fit b)
    {y : Y} (step : AxisStep (v.e y) a b)
    {s} (hs : s ∈ marks E (y.val.w (b (v.e y) - a (v.e y)))) :
    f b ∘ₒ F.act _ _ s = M.arrow y (v.e y) a b s ∘ₒ f a

def vertical : LexMod (widthChart E Y) (S.R G) :=
  Classical.epsilon (fun F => ∃ f, M.VerticalScore v F f)

def vertMap : ∀ a, (M.vertical v).eval (v.wt a) ⟶ₒ pkt.W (Herm.diag a) :=
  Classical.epsilon (M.VerticalScore v (M.vertical v))

theorem vertical_spec (h : ∃ F f, M.VerticalScore v F f) :
    M.VerticalScore v (M.vertical v) (M.vertMap v) :=
  Classical.epsilon_spec (Classical.epsilon_spec h)

abbrev slot (M : Marks pkt E cv) (B : Box) (w : ℝ) (v : View κ Y) :
    BLex (widthChart E Y) S.A :=
  (M.vertical v).rfVertex (.slot B w)

abbrev Scored := M.VerticalScore v (M.vertical v) (M.vertMap v)

variable {M v} in
@[expose]
def Scored.iso (h : M.Scored v) {a} (ha : v.Fit a) :
    (M.vertical v).eval (v.wt a) ≅ₒ pkt.W (Herm.diag a) :=
  ⟨_, h.bijective ha⟩

structure Realization where
  iso {W A} (h : v.FullFit W A) : (M.vertical v).eval W ≅ₒ pkt.W A
  diag {a} (ha : v.Fit a) (h : v.FullFit (v.wt a) (Herm.diag a)) :
    (iso h).hom = M.vertMap v a
  respects {W W' A A'} (h : v.FullFit W A) (h' : v.FullFit W' A')
      {s} (hs : s ∈ marks E (W'-W)) :
    pkt.Respects ((iso h').hom ∘ₒ (M.vertical v).act W W' s ∘ₒ (iso h).symm.hom)

end Marks

class VerticalAPI : Prop where
  scored {S : ArithSys} {G E : Geo} {cv : Color} {κ : Type} [Finite κ] {Y : Scope}
    {pkt : PacketSys S G κ} {M : Marks pkt E cv}
    (h : M.Valid) {m d} (hp : pkt.Base m d)
    {v : View κ Y} (hv : v.Valid cv) :
    M.Scored v
  realized {S : ArithSys} {G E : Geo} {cv : Color} {κ : Type} [Finite κ] {Y : Scope}
    {pkt : PacketSys S G κ} {M : Marks pkt E cv}
    (h : M.IsFull) {d} (hp : pkt.Base .full d)
    {v : View κ Y} (hv : v.Valid cv) :
    Nonempty (M.Realization v)

alias Marks.Valid.scored := VerticalAPI.scored
alias Marks.IsFull.realized := VerticalAPI.realized

namespace Coupled

variable {ch : Color} {η : Type} [Finite η] {Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

abbrev V := C.marks.slot C.B C.w C.view

variable {C}
theorem Valid.scored [VerticalAPI] (h : C.Valid) : C.marks.Scored C.view := by
  obtain ⟨_,_,_,hp⟩ := h.packet
  exact h.marker.scored hp.toBase h.view

end Coupled
end OAI.NumberTheory.BSD.C07
