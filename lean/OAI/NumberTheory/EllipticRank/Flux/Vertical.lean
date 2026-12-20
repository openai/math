module
public import OAI.NumberTheory.EllipticRank.Flux.Pass
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}}

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

namespace Port
variable {b} (w : b.Port) {A B : Wire}
attribute [local instance] wire_small

abbrev cell : Wire := ⟨fixed Unit⟩
/-- Room of a single cell; compiled object of dimension one. -/
abbrev stone := w.room cell

theorem dim_stone : w.stone.dim = 1 := by
  rw [stone,w.room_dim]
  rw [show (hcard cell.ix : ℝˢ) = 1 by change (hcard (fixed Unit) : ℝˢ) = 1; standardize; simp]
  xrtrop

abbrev coil (I : NSA.Obj.{0}) : Wire := Little.pi (fun _ : I => cell)

theorem coil_count [compileScale.Small I] : hcard (coil I).ix = hcard I := by
  rw [coil,Little.pi_ix _ (by legal)]
  let P := Little.pack (fun _ : I => cell)
  change hcard (ISigma P) = _
  have hi := (inferInstance : compileScale.Small I).finite
  have e : ∀ i, P i = fixed Unit := Little.pack_apply _ (by legal)
  generalize P = q at *
  standardize with hi e
  rw [show q = (fun _ => Unit) from funext e]
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card,Fintype.card_sigma]

private theorem whole_ext (A : Wire) (n d : w.K.Zone A) (l : d ≤ n)
    (e : (⟨A,n,d,l⟩ : w.K.Obj).dim = (w.room A).dim) :
    (⟨A,n,d,l⟩ : w.K.Obj) = w.room A := by
  rw [Lucid.dim (w.room A)] at e
  change n.dim - d.dim = _ at e
  have h := Whole.le (w.room A) n
  have eqn := Zone.eq_of_le_of_dim_ge h (e ▸ sub_le_self _ d.dim_nonneg)
  subst n
  have eqd : d = ⊥ := Zone.dim_eq_zero.mp (sub_eq_self.mp e)
  subst d
  rfl

/-- Power of stone equals corresponding room by dimension. -/
theorem room_coil [compileScale.Small I] : w.stone.pow I = w.room (coil I) := by
  have e : (w.stone.pow I).dim = (w.room (coil I)).dim := by
    rw [dim_pi (fun _ : I => w.stone),Scale.sum_const,w.dim_stone,mul_one,
      w.room_dim,coil_count]
  exact w.whole_ext (coil I) (w.stone.pow I).num (w.stone.pow I).den (w.stone.pow I).le e

theorem coarse : XTR.ledgerD ≤ compileScale := by trop

variable (A)

/-- Vertical on a Little room. -/
def vertical [XTR.ledgerD.Small A.ix] :
    XTR.Vertical XTR.ledgerD (p.V.pow A.ix) (w.room A) where
  slack := b.slack
  legal_slack := by legal
  sl_nn x := by xrtrop only [b.nn x]
  sl_inf_sup := b.submod
  south := b.s.pow A.ix
  north := b.n.pow A.ix
  ord := Sector.pow_mono b.le
  sl_south := b.tight_s.2.2
  sl_north := b.tight_n.2.2
  coarse := coarse
  fine := high z
  pass := w.post A
  pass_legal {_ _ x} l t := by
    let k x (_ : b.Tight x) := w.post A x
    have lk : Legal k := w.legal_post A
    change Legal (fun i => k _ (t i))
    legal
  pass_inf t u := Sub.zone_injective (w.read_inf A t u)
  pass_sup t u := Sub.zone_injective (w.read_sup A t u)
  onto {_ _ y} l := by
    obtain ⟨x,lx,tx,e⟩ := w.read_onto A (U := fun i => (y i).zone) (by legal)
    exact ⟨x,lx,tx,fun i => Sub.zone_injective (e i)⟩
  unit := b.unit
  unit_pos := b.unit_pos
  bound := by
    xrtrop only [b.bound (I := A.ix),XTR.ledgerD.small_mod A.ix,b.unit_pos,
                 (b.n.pow A.ix).lo.leak_nonneg (b.s.pow A.ix).hi]
  width t u _ := by
    rw [w.dim_post A t,w.dim_post A u]
    xrtrop only [Band.Tight.width t u]

/-- All windows are viable. -/
inductive Deliver (w : b.Port) : XTR.Recipient m.C
  | ok (A : Wire) [XTR.ledgerD.Small A.ix] (r : (w.vertical A).Window) :
      Deliver w r.obj r.Live

/-- Power of stone has its vertical lift; required IDC from Mill. -/
theorem equipped : XTR.Equipped w.stone w.Deliver where
  coarse := coarse
  fine := by xrtrop
  issues I _ _ := by
    have : XTR.ledgerD.Small (coil I).ix :=
      ⟨(coil I).small.finite, by rw [coil_count]; exact XTR.ledgerD.small_mod I⟩
    rw [show (Πₕ _ : I, w.stone) = w.room (coil I) from w.room_coil]
    exact ⟨_,w.vertical (coil I), m.idc _ _ (Regime.age (z := z)), Deliver.ok _⟩
