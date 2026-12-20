module

public import OAI.NumberTheory.EllipticRank.Inv.Probe
public import OAI.NumberTheory.EllipticRank.Inv.API.Clamp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

abbrev Question (P : Palette) (v : Option P.K.V) :=
  Block P.C.tokens.Sym (P.K.ports v)

open scoped Classical

/-- Probe of interest for reset discrepancy or split rebate. Nil for cash. -/
def Trade.atom (v : Option P.K.V) : P.Trade → P.Question v
  | .reset x y .. => x.diff y
  | .split f .. => f.input.proj 0 P.s.B
  | .cash .. => .nil

@[implicit_reducible] def Joint.part (j : P.Joint) (i : j.list.I) (v : Option P.K.V) :
    P.Question v :=
  if h : j.v = v then h ▸ j.list.slot i else .nil

namespace Cabinet

theorem small_nil (C : P.Cabinet) : C.Small (.nil _) :=
  ⟨by rw [SlotList.size_nil]; exact Nat.zero_le _,C.fits_nil⟩

theorem probe_nil (C : P.Cabinet) {Q : Ports} : C.Probe (.nil (P := Q)) :=
  ⟨C.small_nil,Block.clamp_nil⟩

end Cabinet

namespace Book

/-- Selected probes: individual components of joint requests and trade probes.
Target stabilization on these (cold) and use them for smoothing (hot).
Note that no need to stabilize coupon asks. -/
def atoms (B : P.Book) (v) : Finset (P.Question v) :=
  B.trades.image (Trade.atom v) ∪
    B.joints.biUnion (fun j => Finset.univ.image (fun i => j.part i v))

variable (B : P.Book)

theorem atoms_card (v) : (B.atoms v).card ≤ P.s.M^3 := by
  refine (Finset.card_union_le ..).trans ((Nat.add_le_add
    (Finset.card_image_le.trans B.nt)
    (Finset.card_biUnion_le_card_mul B.joints _ P.s.M (fun j _ =>
      Finset.card_image_le.trans (by rw [Finset.card_univ]; exact j.size)))).trans ?_)
  pay [B.nj]

theorem trade_atom {t} (h : t ∈ B.trades) (v) : t.atom v ∈ B.atoms v :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem joint_atom {j} (h : j ∈ B.joints) (i) : j.list.slot i ∈ B.atoms j.v := by
  have e : j.list.slot i = j.part i j.v := by simp [Joint.part]
  rw [e]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨j,h,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)

theorem small_reset {α : Shape P.g} {x y : Bundle P.C.tokens α} {hx hy}
    (h : Trade.reset x y hx hy ∈ B.trades) :
    B.Small (x.slots.prod y.slots) := by
  have xfit : B.Fits x.slots := Cabinet.fits_of_lot (B.input h)
  have yfit : B.Fits y.slots := Cabinet.fits_of_lot (B.output h)
  refine ⟨?_,xfit.prod yfit⟩
  simp only [slot_simp]
  pay [hx.1,hy.1]

theorem trade_probe {t} (h : t ∈ B.trades) (v) : B.Probe (t.atom v) := by
  cases t with
  | reset x y _ _ =>
    rw [Trade.atom]
    refine ⟨?_,Bundle.clamp_diff x y (by pay)⟩
    rw [Bundle.slots_diff]
    exact B.small_reset h
  | split f _ _ =>
    exact ⟨(B.split h).small,Bundle.clamp_proj _ _ _ (by pay) (by pay [P.s.B_le])⟩
  | «cash» => exact Cabinet.probe_nil _

theorem atom {v} {A} (a : A ∈ B.atoms v) : B.Probe A := by
  rcases Finset.mem_union.mp a with a|a
  · obtain ⟨_,h,rfl⟩ := Finset.mem_image.mp a
    exact B.trade_probe h _
  · obtain ⟨j,h,m⟩ := Finset.mem_biUnion.mp a
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp m
    unfold Joint.part
    split
    · subst v
      exact B.probe h i
    · exact Cabinet.probe_nil _

variable {ι : Type} [Fintype ι]

theorem pi_fits {v} {A : ι → P.Question v} (a : ∀ i, A i ∈ B.atoms v) :
    B.Fits (Block.pi A).slots :=
  Cabinet.fits_pi fun i => (B.atom (a i)).fits

theorem pi_size {v} {A : ι → P.Question v} (a : ∀ i, A i ∈ B.atoms v) :
    (Block.pi A).slots.size ≤ Fintype.card ι * P.s.M^5 := by
  rw [Block.slots_pi,SlotList.size_pi]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => (B.atom (a i)).size)).trans (by simp)

end Book

end OAI.NumberTheory.EllipticRank.Inv.Palette
