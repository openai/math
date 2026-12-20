module
public import OAI.NumberTheory.EllipticRank.Apex.Burn.Hydro
public import OAI.NumberTheory.RankCircuits.Aero.Board
public import OAI.NumberTheory.EllipticRank.Apex.Gas.Winder
public import OAI.NumberTheory.EllipticRank.Apex.Gas.Yield

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

open Aero Bose Device Spool
namespace Cage
variable (c : Cage D)
variable (d : Aero.Inner K L) (r : d.Rep S) (n : ℕ) (i : d.State S)

open MvPolynomial

def logbook (s : F.Slot) := (c.book n s).map C.site

/-- Dummy rents for the slots, to be subtracted. -/
def fee := ∑ s, d.rent i (c.logbook n s)

/-- Gas parameters: facets come from slot books; row common by design. -/
def gas : Gas S.Site F.Slot where
  core := S.core 0
  row := d.heat i ((c.row n).map C.site)
  facets s := d.web i (c.logbook n s)

variable (f : F.Slot → Row S L)

lemma fork_lower (s : F.Slot) :
    port (d.price i) ⟨(c.gas d n i).row.site,-(c.gas d n i).row.score⟩ (inv (f s)) +
      bank (d.price i) ((c.gas d n i).facets s) (y (f s)) +
      coin (-d.rent i (c.logbook n s)) ≤ d.solders i n (c.starter (α := α) f s) := by
  let b := (c.cut n s).map C.site
  have incl : b.lo ∈ b.B.pairs := by
    change _ ∈ (c.logbook n s).pairs
    rw [logbook,Inner.pairs_map]
    exact Finset.mem_image_of_mem _ (c.center_mem n s)
  have dummy : d.rentUp i b.B b.lo = d.rent i b.B := by
    rw [Inner.rentUp,Inner.rent,Finset.union_singleton,Finset.insert_eq_of_mem incl]
  rw [add_comm (port ..),starter,d.solders_one]
  change _ ≤ d.fork i _ b _
  rw [Inner.fork,packet,dummy]
  exact add_le_add (add_le_add (le_add_of_nonneg_right (stock_bank ..).pos) le_rfl) le_rfl

/-- What the blank splits provide: gas walls/facet legs and reader ports,
less fee. -/
lemma ignition :
    (c.gas d n i).readerPorts f (d.price i) +
      issue (Gas.insertVars f) ((c.gas d n i).walls (d.price i)) +
      coin (-c.fee d n i) ≤ d.solders i n (c.ignite (α := α) f) := by
  rw [Gas.readerPorts,Gas.walls,map_sum,fee,←Finset.sum_neg_distrib,map_sum,ignite,map_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun s _ => ?_)
  simpa [bank_sum,issue_port,Gas.insertVars] using c.fork_lower d n i (α := α) f s

variable (a : ℝ) (h : F.I → ℝ)

/-- Flash records supply precisely center taps for gas (`pot`).
Note sign: slot signal is negative row variable and routes to positive y. -/
lemma pot_eq :
    issue (Gas.insertVars f)
        ((c.gas d n i).pot (d.price i) (a/i.t) (fun j => h j/i.t)) =
      d.solders i n (flash (α := α) f a h) := by
  simp only [Gas.pot,map_add,map_sum,flash,rodTap,d.solders_one,Inner.solder,issue_port,
    Inner.prong]
  simp only [spawn,Fleet.emit,Fleet.quad,map_sum,map_mul,map_neg,route_variableAt,neg_neg,
    Gas.insertVars,aeval_X,Inner.heat,billPair,rod,add_div,mul_div_assoc]
  rfl

/-- Gross gas price including center taps. -/
def gross := (c.gas d n i).gross (d.price i) (a/i.t) (fun j => h j/i.t)

variable [Finite α]

/-- Installing slots and flash increases board price by at least any
lower bound on gross minus fee; splice gas onto old board. -/
lemma board_est (x : Config S K α) (t : Tape S L α)
    (inj : Function.Injective f) (fresh : ∀ s, f s ∉ used t)
    {e : ℝ} (le : ↑(c.fee d n i - e) ≤ c.gross d n i a h) :
    play (d.board i n x t) ≤
      play (d.board i n x (t+c.ignite f+flash f a h)) + e := by
  have est : play (d.board i n x t) + c.gross d n i a h + ↑(-c.fee d n i) ≤
      play (d.board i n x (t+c.ignite f+flash f a h)) := by
    rw [gross,Gas.gross,←Gas.splice f inj _ _ fresh (d.board_wound _ _ _ Subset.rfl),
      ←play_coin]
    apply play_mono
    rw [map_add,pot_eq,←add_assoc ((c.gas d n i).readerPorts (α := α) f (d.price i)), add_assoc,
      add_right_comm _ (d.solders i n (flash f a h)) (coin _),Inner.board,Inner.board,map_add,map_add,
      add_assoc (d.solders i n t),←add_assoc _ (d.solders i n t)]
    exact add_le_add le_rfl (add_le_add (c.ignition d n i f) le_rfl)
  simpa only [add_assoc,←EReal.coe_add,
    show c.fee d n i-e+(-c.fee d n i+e)=0 by ring,EReal.coe_zero,add_zero] using
    add_le_add_left ((add_le_add (add_le_add le_rfl le) le_rfl).trans est) (e:EReal)

end Cage
end OAI.NumberTheory.EllipticRank.Apex
