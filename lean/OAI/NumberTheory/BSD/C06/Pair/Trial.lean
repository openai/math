module

public import OAI.NumberTheory.BSD.C06.Pair.Source
public import OAI.NumberTheory.BSD.C06.Pair.Normalize
public import OAI.NumberTheory.BSD.C07.Pair.Board
import OAI.NumberTheory.BSD.C04.Herm.Order

/-!
# Fixed-width board for a trial
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Pair

open RankCircuits.EC (Geo)
open C07

variable {δ s : ℚ} {ι : Type}

lemma Ready.scaled {M : Finset ι} {a b} (h : Ready δ M a b) (x : Single δ s) :
    (∀ i, 0 < (s • a) i) ∧ ∀ i, 0 < ((x.r * s) • b) i := by
  have hs : 0 < s := by exact_mod_cast x.s_pos
  have hr : 0 < x.r := by exact_mod_cast x.r_pos
  exact ⟨fun i => mul_pos hs (h.left i), fun i => mul_pos (mul_pos hr hs) (h.right i)⟩

variable [RFClosed] {S : ArithSys} {E : Geo} {c : Color} [Finite ι]

namespace Source
variable (D : Source S E c ι) (x : Single δ s) (a b : ι → ℚ)

def board : Board S auxCurve ι ι :=
  D.pkt.board x.B x.B.m (.diag (s • a)) ((x.r * s) • b)

abbrev diag (i) := (D.board x a b).diag (.axis i) i 0 x.l x.e

abbrev diags (M : Finset ι) := (D.board x a b).diags
  (fun i : M => .axis i) Subtype.val 0 (fun _ => x.l) (fun _ => x.e)

variable {a b} {M : Finset ι}

lemma frame (h : Ready δ M a b) :
    PktMode.full.Frame (D.board x a b).a (fun i : M => .axis i) :=
  .axes _ (Herm.isDiag_diag _) (Herm.pd_diag_iff.mpr (h.scaled x).1)
    ⟨Subtype.val, Subtype.val_injective⟩

lemma Valid.board {D : Source S E c ι} (hD : D.Valid) (h : Ready δ M a b) :
    (D.board x a b).Valid .full where
  packets := ⟨_, hD.packet⟩
  pd := (D.frame x h).pd
  pos := (h.scaled x).2

lemma span (h : Ready δ M a b) (i) :
    (D.board x a b).span (.axis i) = ((s • a) i : ℝ) := by
  classical
  change ((Herm.span (.diag (s • a)) _ : ℚ) : ℝ) = _
  rw [Herm.span, Herm.inv_diag (fun i => ((h.scaled x).1 i).ne'), Col.vec_axis,
    Herm.quad_single, Herm.diag_diag, inv_inv]

lemma e_lt_crit (h : Ready δ M a b) {i} (hi : i ∈ M) :
    x.e < (D.board x a b).crit (.axis i) i := by
  rw [Board.crit, D.span x h]
  change x.e < harm (x.B.band.lower * ↑(s * a i)) ↑(x.r * s * b i)
  push_cast
  exact x.e_lt (h.fits i hi)

lemma diags_eq : D.diags x a b M = ⨅ i : M, D.diag x a b i := rfl

end Source
end OAI.NumberTheory.BSD.C06.Pair
