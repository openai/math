module

public import OAI.NumberTheory.EllipticRank.Inv.API.Clamp

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Score
public import OAI.NumberTheory.EllipticRank.Inv.Lock.Peel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

/-- Production task: realize one child (false: kernel, true: image). -/
abbrev Task (P : Palette) := P.C.Fork × Bool

/-- Fork whose sources are already visible. -/
structure Feed (C : P.Cabinet) (f : P.C.Fork) : Prop where
  good : P.GoodFork f
  fits : C.Fits f.input.slots

/-- Production blueprint. False variant also measures projection price. -/
@[implicit_reducible]
def printBlock (f : P.C.Fork) (b : Bool) : P.QueryBlock :=
  f.input.proj (if b then -1 else 0) (if b then 0 else 1)

/-- One stamp ready as output for this task (mask specifies input representatives). -/
structure Certified (μ : P.Mask) (f : P.C.Fork) (b : Bool)
    (x : State W) (d : ℝ) (s : P.Stamp) : Prop where
  plenty : x.w.Plenty d ⟨(f.child b).shape,s⟩
  sharp : s.err ≤ P.precision f.depth
  witness : Witness x.w (μ.portfolio f.input) b s

variable {C : P.Cabinet} {μ : P.Mask} {x : State W} {d : ℝ} {f : P.C.Fork}

@[slot_simp] theorem slots_blueprint {K I : Shape P.g} (u : Bundle P.W (K.prod I)) (b) :
    (blueprint u b).slots = u.slots := rfl

@[slot_simp] theorem slots_printBlock (f : P.C.Fork) (b) :
    (printBlock f b).slots = f.input.slots := rfl

theorem map_printBlock (μ : P.Mask) (f : P.C.Fork) (b) :
    (printBlock f b).map μ.play = blueprint (μ.portfolio f.input) b := rfl

theorem value_false (μ : P.Mask) (x : State W) (f : P.C.Fork) :
    x.value μ (printBlock f false) = x.w.q.proj (μ.portfolio f.input) := rfl

theorem Feed.small (h : Feed C f) : C.Small f.input.slots :=
  ⟨show f.src.size ≤ _ by pay [h.good.size],h.fits⟩

theorem Feed.probe (h : Feed C f) (b) : C.Probe (printBlock f b) :=
  ⟨h.small, Bundle.clamp_proj _ _ _
    (by cases b <;> simp; pay) (by cases b <;> simp; pay)⟩

theorem Feed.vol (h : Feed C f) : (f.K.shape.prod f.I.shape).vol ≤ P.s.M := by
  rw [← Shape.vol_eq_of_iso f.e]
  exact h.good.vol

namespace Ready

variable (r : Ready C μ x d)
include r

theorem fork (h : Feed C f) :
    x.w.Rich d (μ.portfolio f.input).slots :=
  r.rich h.fits

theorem fork_err (h : Feed C f) :
    we (μ.portfolio f.input) ≤ P.s.M * P.precision (f.depth-1) := by
  unfold we
  simp only [slot_simp]
  change f.src.total (fun t => (μ.tag t).err) ≤ _
  have hv : f.src.All C.Visible := h.fits
  refine (SlotList.total_bound (r := P.precision (f.depth-1)) ?_).trans ?_
  · intro i
    exact (r.sharp (hv i)).trans (prec_mono (Nat.le_sub_one_of_lt (f.arg_lt i)))
  · pay (products := 2) [P.prec_low (f.depth-1),h.good.size]

/-- Batch fine within new precision: use calmness on blueprint to bound loss. -/
theorem batch_fines (h : Feed C f) (b : Bool) (sf : x.Safe)
    (u : ℕ) (big : P.s.T ≤ u)
    (le : u * (P.s.T : ℝ) ≤ d) (low : u * (P.s.T : ℝ) ≤ P.s.H)
    (calm : Calm μ x (u * (P.s.T : ℝ)) (printBlock f b)) :
    x.w.fines (μ.portfolio f.input) b (2*u) ≤ P.precision f.depth := by
  let A := blueprint (μ.portfolio f.input) b
  have size : A.slots.size ≤ P.s.M := h.good.size
  have rich : x.w.Rich (u * (P.s.M : ℝ)^2) A.slots :=
    (r.fork h).mono (by pay [le])
  have loss := sf.loss A rich (show 2 ≤ 2*u by pay [big])
    (by pay (products := 2) [size]) (by pay) low (fun y e =>
      calm (x.below_refl.mono (by pay)) e)
  have depth := P.prec_succ (f.depth-1)
  rw [Nat.sub_add_cancel (show 1 ≤ f.depth by unfold Catalog.Fork.depth; omega)] at depth
  unfold Wallet.fines
  dsimp only [A] at loss
  pay [loss, depth, P.prec_low (f.depth-1), r.fork_err h]

end Ready

namespace Wallet.Production

variable {y z : State W} {n : ℕ} {b : Bool} {s : P.Stamp}

/-- Certification persists via `Preserves` plus stability of projection price. -/
theorem certify (h : Production x.w (μ.portfolio f.input) b n y.w s)
    (good : P.GoodFork f)
    (fines : x.w.fines (μ.portfolio f.input) b n ≤ P.precision f.depth)
    (rich : y.w.Rich n (μ.portfolio f.input).slots)
    (p : y.w.Preserves n z.w d) (big : (P.s.T : ℝ) ≤ d)
    (delta : |x.value μ (printBlock f false) - z.value μ (printBlock f false)| ≤
      (P.s.F : ℝ)⁻¹) :
    Certified μ f b z d s := by
  have mint : Mint x.w y.w ⟨(f.child b).shape,s⟩ false n := by
    cases b <;> exact h.mint
  have plenty : y.w.Plenty n ⟨(f.child b).shape,s⟩ :=
    ⟨mint.hero,fun _ => Nat.cast_le.mpr mint.copies⟩
  have size : (f.src.size : ℝ) + 1 ≤ d := by pay [big,good.size]
  have e := fines.trans (prec_high good.2)
  have nn := (f.K.shape.prod f.I.shape).vol_nonneg
  refine ⟨p.plenty plenty,h.err.trans fines,?_,?_,?_,?_⟩
  · rw [h.rate]
    rw [value_false,value_false] at delta
    split <;> pay [delta]
  · rintro rfl
    refine le_trans (p.cold (A := Bundle.minusK (μ.portfolio f.input) (s.one _)) ?_ ?_) ?_
    · rw [Bundle.slots_minusK]; exact rich.prod plenty.rich
    · simpa only [slot_simp,Nat.cast_add,Nat.cast_one] using size
    · refine (h.kernel rfl).trans ?_
      pay [nn,e]
  · rintro rfl
    refine le_trans (p.cold (A := Bundle.minusI (s.one _) (μ.portfolio f.input)) ?_ ?_) ?_
    · rw [Bundle.slots_minusI]; exact plenty.rich.prod rich
    · simpa only [slot_simp,Nat.cast_add,Nat.cast_one] using le_trans (add_comm _ _).le size
    · refine (h.image rfl).trans ?_
      pay [nn,e]

  · rintro rfl
    refine le_trans (p.wire (rich.prod plenty.rich) ?_) ((h.wire rfl).trans ?_)
    · simpa only [slot_simp,Nat.cast_add,Nat.cast_one] using size
    · pay [nn,e]

end Wallet.Production

/-- Mint one child at batch size 2u, under blueprint calmness.
Bound travel; also preserve exactly at radius 2u.
Get stamp certified in subsequent states under preservation and projection stability. -/
theorem Ready.mint (r : Ready C μ x d)
    (h : Feed C f) (b : Bool) (sf : x.Safe)
    (u : ℕ) (big : P.s.T ≤ u)
    (le : u * (P.s.T : ℝ) ≤ d) (low : u * (P.s.T : ℝ) ≤ P.s.H)
    (calm : Calm μ x (u * (P.s.T : ℝ)) (printBlock f b)) :
    ∃ y, x.Below (u * (P.s.T : ℝ)) y ∧
      x.w.Preserves (2*u) y.w (2*u) ∧
      ∃ s, ∀ z : State W, y.w.Preserves (2*u) z.w u →
        |x.value μ (printBlock f false) - z.value μ (printBlock f false)| ≤
          (P.s.F : ℝ)⁻¹ →
        Certified μ f b z u s := by
  have e := r.batch_fines h b sf u big le low calm
  let A := blueprint (μ.portfolio f.input) b
  have rich (m) : x.w.Rich d (A.copies m).slots :=
    rich_pi fun _ => r.fork h
  have size (m) (hm : m ≤ 2*u+2) :
      ((A.copies m).slots.size : ℝ) ≤ u * (P.s.M : ℝ)^2 := by
    simp only [Block.slots_copies,SlotList.size_pi,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]
    pay (products := 2) [show A.slots.size ≤ P.s.M from h.good.size,hm,big]

  obtain ⟨w,s,good,prod⟩ := W.produce x.good (μ.portfolio f.input) b (2*u)
    (by pay [big]) h.vol (r.fork h).hero
    ((rich _).has (by pay [le,size _ le_rfl]))
  have bound := size (2*u) (by omega)
  have mv : x.w.Move (A.copies (2*u)).slots w := prod.move
  obtain ⟨y,rfl,walk⟩ := sf.walk good mv
    ((rich _).combine x.has x.owned.special (by pay [le,bound])).swap
    (by pay [low,bound])
  have p : x.w.Preserves (2*u) y.w (2*u) :=
    mv.preserves_rich walk.has.left (rich _) (by pay [le,bound])
  refine ⟨y,walk.below (by pay [bound]),p,s,?_⟩
  intro z p' delta
  refine prod.certify h.good e ?_ ?_ (Nat.cast_le.mpr big) delta
  · push_cast
    exact p.rich ((r.fork h).mono (by pay [le]))
  · push_cast
    exact p'

end OAI.NumberTheory.EllipticRank.Inv.Palette
