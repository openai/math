module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Layout
import Mathlib.Data.Fin.Tuple.Sort

/-!
## Building the planner

We sort the sender profiles, placing them on the grid in stripe-major
order. A stripe is good if all the profiles there agree. We also
lay out receivers on the same grid: no sorting constraint, but
phase and stripe color must agree with the paired sender's.
Within each key, use color-matching.

For hardware: the sender keys on the grid can be computed via
cumulative counts. Receiver keys use one tag query for metadata.
The last query uses feedback to deliver path labels and the join
address (for probes).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
noncomputable section

open Fintype (card)

variable (s : Kit)

/-! Sorting and colors -/

def stripeRank : s.Grid ≃ s.Raw :=
  (Equiv.prodComm _ _).trans
    (finProdFinEquiv.trans (finCongr s.stripe_eq))

theorem stripeRank_val (j a) :
    (s.stripeRank (j,a)).val = j.val + s.F.L*a.val := rfl

abbrev Keys := s.Raw → s.F.Profile

def order (p : s.Keys) : s.Grid ≃ s.Raw :=
  s.stripeRank.trans (Tuple.sort (rank ∘ p))

def sorted (p : s.Keys) (i) := p (s.order p i)

theorem mono (p : s.Keys) {i i'} (h : s.stripeRank i ≤ s.stripeRank i') :
    rank (s.sorted p i) ≤ rank (s.sorted p i') :=
  Tuple.monotone_sort (rank ∘ p) h

def colorLut (t : s.F.Profile × s.F.Profile) : s.Color :=
  if t.1 = t.2 then some t.1 else none

def col (p : s.Keys) (a) :=
  s.colorLut (s.sorted p (0,a), s.sorted p (s.last,a))

theorem clamp (p : s.Keys) (j a) :
    rank (s.sorted p (0,a)) ≤ rank (s.sorted p (j,a)) ∧
    rank (s.sorted p (j,a)) ≤ rank (s.sorted p (s.last,a)) := by
  constructor <;> apply s.mono <;> apply Fin.le_iff_val_le_val.mpr <;>
    simp [stripeRank_val,s.last_val]
  omega

theorem col_some (p : s.Keys) {a c} (h : s.col p a = some c) (j) :
    s.sorted p (j,a) = c := by
  simp [col,colorLut] at h
  obtain ⟨e,rfl⟩ := h
  obtain ⟨lo,hi⟩ := s.clamp p j a
  rw [← e] at hi
  exact rank.injective (le_antisymm hi lo)

theorem col_none (p : s.Keys) {a a'} (h : s.col p a = none) (l : a < a') :
    rank (s.sorted p (0,a)) < rank (s.sorted p (0,a')) := by
  simp [col,colorLut] at h
  apply lt_of_lt_of_le (lt_of_le_of_ne (s.clamp p s.last a).1
    (fun e ↦ h (rank.injective e)))
  apply s.mono
  have w := Nat.mul_le_mul_left s.F.L (show a.val+1 ≤ a'.val from l)
  rw [mul_add, mul_one] at w
  rw [Fin.le_iff_val_le_val, s.stripeRank_val, s.stripeRank_val]
  omega

theorem bad_le (p : s.Keys) :
    pop (fun a ↦ decide (s.col p a = none)) ≤ card s.F.Profile := by
  rw [← card_active]
  refine Fintype.card_le_of_injective (fun a ↦ s.sorted p (0,a.val)) ?_
  rintro ⟨a,h⟩ ⟨b,k⟩ e
  simp at h k
  rcases lt_trichotomy a b with l|rfl|l
  · exact ((s.col_none p h l).ne (congrArg rank e)).elim
  · rfl
  · exact ((s.col_none p k l).ne (congrArg rank e.symm)).elim

/-! Slot layouts and physical tile map -/

section

variable (σ : Equiv.Perm s.Raw) (p : s.Keys)

def aKey (i) := s.sorted p (s.raw.symm i)

theorem balanceA : SameColors (s.aKey p) p :=
  sameColors_of (s.raw.symm.trans (s.order p)) (by intros; rfl)

def send := s.raw.trans (colorPerm (s.balanceA p))

theorem send_key (i) : p (s.send p i) = s.sorted p i :=
  (colorPerm_key (s.balanceA p) (s.raw i)).trans (by simp [aKey])

abbrev Badge := s.Phase × s.Color

def badge (i : s.Grid) : s.Badge := (i.1, s.col p i.2)

def bKey (i) := s.badge p (s.raw.symm i)

def bRaw (i) := s.badge p ((s.send p).symm (σ i))

theorem balanceB : SameColors (s.bKey p) (s.bRaw σ p) :=
  sameColors_of ((s.raw.symm.trans (s.send p)).trans σ.symm)
    (by simp [bKey,bRaw])

def recv := s.raw.trans (colorPerm (s.balanceB σ p))

/-- Physical receiver to sender. -/
def phys := ((s.recv σ p).trans σ).trans (s.send p).symm

theorem phys_badge (i) : s.badge p (s.phys σ p i) = s.badge p i :=
  (colorPerm_key (s.balanceB σ p) (s.raw i)).trans (by simp [bKey])

theorem phys_phase (i) : (s.phys σ p i).1 = i.1 :=
  congrArg (fun x : s.Badge ↦ x.1) (s.phys_badge σ p i)

theorem phys_col (i) : s.col p (s.phys σ p i).2 = s.col p i.2 :=
  congrArg Prod.snd (s.phys_badge σ p i)

/-! Chaining -/

/-- Right endpoint stripe coordinate in each phase, going
backwards from final stripe. -/
def pathStripe (j : s.Phase) : Equiv.Perm s.Stripe :=
  if h : j ≠ s.last then
    (pathStripe (j+1)).trans (slices (s.phys σ p) (s.phys_phase σ p) (j+1))
  else Equiv.refl _
termination_by s.remaining j
decreasing_by exact s.remaining_lt h

theorem pathStripe_final (a) :
    s.pathStripe σ p s.last a = a := by
  rw [pathStripe, _root_.dite_eq_right (not_not.mpr rfl)]
  rfl

theorem pathStripe_prev {j} (hj : j ≠ s.last) (a) :
    s.pathStripe σ p j a = (s.phys σ p (j+1, s.pathStripe σ p (j+1) a)).2 := by
  rw [pathStripe, _root_.dite_eq_left hj]
  rfl

theorem pathStripe_col (j a) :
    s.col p (s.pathStripe σ p j a) = s.col p a := by
  induction j using (measure s.remaining).wf.induction with
  | h j ih =>
    by_cases k : j = s.last
    · subst j; rw [s.pathStripe_final]
    rw [s.pathStripe_prev σ p k, s.phys_col]
    exact ih _ (s.remaining_lt k)

def right : Equiv.Perm s.Grid where
  toFun i := (i.1, s.pathStripe σ p i.1 i.2)
  invFun i := (i.1, (s.pathStripe σ p i.1).symm i.2)
  left_inv _ := by simp
  right_inv _ := by simp

def arranged : s.Layout where
  slot
    | false => s.send p
    | true => s.recv σ p
  chain
    | false => (s.right σ p).trans (s.phys σ p)
    | true => s.right σ p
  color := s.col p
  phase := by
    rintro (_|_) i
    · exact s.phys_phase σ p (s.right σ p i)
    · rfl
  final a := Prod.ext rfl (s.pathStripe_final σ p a)
  static hj a := s.pathStripe_prev σ p hj a
  bad := s.bad_le p

theorem arranged_addr (i) :
    σ ((s.arranged σ p).entry true i) = (s.arranged σ p).entry false i :=
  ((s.send p).apply_symm_apply (σ (s.recv σ p (s.right σ p i)))).symm

theorem arranged_tile (i) :
    (s.arranged σ p).tile i = s.phys σ p i := by
  obtain ⟨i,rfl⟩ := ((s.arranged σ p).chain true).surjective i
  rw [Layout.tile_chain]
  rfl

theorem arranged_good (a c) (h : (s.arranged σ p).color a = some c) (j) :
    p ((s.arranged σ p).entry false (j,a)) = c := by
  let i := s.phys σ p (s.right σ p (j,a))
  have hi : s.col p i.2 = some c :=
    (s.phys_col σ p (s.right σ p (j,a))).trans
      ((s.pathStripe_col σ p j a).trans h)
  exact (s.send_key p i).trans (s.col_some p hi i.1)

theorem first_recv (μ i) :
    (s.arranged σ p).first μ true i = μ (σ (s.recv σ p i)) := by
  rw [Layout.first, ← s.arranged_addr, Layout.entry, Equiv.trans_apply, Layout.chain_coord]
  rfl

end

/-! Hardware: computing the sorted array -/

theorem pop_drop {I : Type} [Fintype I] {a b : I → Bool}
    (h : ∀ i, a i → b i) : pop a ≤ pop b := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  cases e : a i
  · exact Nat.zero_le _
  · rw [h i e]

theorem initial_of {I : Type} [Fintype I] {n : ℕ}
    (r : I ≃ Fin n) (m : I → Bool)
    (h : ∀ i j, r i ≤ r j → m j → m i) (i) :
    initial r (pop m) i = m i := by
  rw [Bool.eq_iff_iff, initial_eq]
  constructor
  · intro k
    by_contra a
    refine k.not_ge ?_
    calc
      _ ≤ pop (initial r (r i).val) := pop_drop fun j z ↦
        (initial_eq ..).mpr (Fin.lt_def.mp
          (lt_of_not_ge fun e ↦ a (h i j e z)))
      _ ≤ _ := pop_initial_le ..
  · intro z
    calc
      (r i).val < pop (initial r ((r i).val+1)) := by
        rw [pop_initial r (r i).isLt]
        exact Nat.lt_succ_self _
      _ ≤ pop m := pop_drop fun j e ↦
        h j i (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp ((initial_eq ..).mp e))) z

theorem readBit (p : s.Keys) (k i) :
    initial s.stripeRank (pop (fun j ↦ thermometer (p j) k)) i =
      thermometer (s.sorted p i) k := by
  rw [← pop_equiv _ (s.order p)]
  apply initial_of
  intro i j h
  simp only [thermometer,decide_eq_true_eq]
  exact le_trans (s.mono p h)

theorem rawCard : card s.Raw = s.N := Fintype.card_fin _

variable {Ω X : Type} [View X] {Γ : Info Ω} {p : Ω → s.Keys}

theorem sorting (hp : Pay Γ 0 p) :
    Pay Γ (s.n^3*s.R) (fun ω ↦ s.sorted (p ω)) := by
  have cap : s.N < 2^s.high := by kit_bounds s
  have capR : card s.Raw < 2^s.high := by rwa [s.rawCard]
  have capG : card s.Grid < 2^s.high := by rwa [s.card_Grid]
  have bit (k) : Pay Γ 0 (fun ω i ↦ thermometer (p ω i) k) :=
    .all fun i ↦ ((Pay.comap thermometer thermometer_injective).mp (hp.app i)).app k
  apply Pay.start
  buy bits := Pay.pi fun k ↦
    ((bit k).pop s.high capR).initial s.stripeRank s.high capG
      (fun _ ↦ (pop_le _).trans_lt capR)
  refine .finish (.all fun i ↦ (Pay.comap thermometer thermometer_injective).mpr
    (.all fun k ↦ ((bits.app k).app i).congr (fun ω ↦ s.readBit (p ω) k i))) ?_
  kit_bounds s [s.rawCard,s.card_Grid]

theorem coloring (h : Pay Γ 0 (fun ω ↦ s.sorted (p ω))) :
    Pay Γ (s.n^3*s.R) (fun ω ↦ s.col (p ω)) := by
  refine (Pay.pi fun a ↦
    ((h.app (0,a)).both (h.app (s.last,a))).lut s.colorLut
      (s.thinProfile.prod s.thinProfile) s.thinColor).mono ?_
  simp only [Stripe,Fintype.card_fin,Fintype.card_prod]
  kit_bounds s

/-! Hardware: layout actions -/

theorem rawCap : card s.Raw < 2^s.wide :=
  (show card s.Raw < 2^s.high by kit_bounds s [s.rawCard]).trans_le
    (Nat.pow_le_pow_right (by decide) (by kit_bounds s (unfold := [wide])))

theorem profileWide : Thin s.wide s.F.Profile :=
  s.thinProfile.mono (by kit_bounds s (unfold := [wide]))

theorem toSender
    (hp : Pay Γ 0 p) (ha : Pay Γ 0 (fun ω ↦ s.aKey (p ω)))
    {x : Ω → s.Raw → X} (hx : Pay Γ 0 x) (w : Thin s.wide X) :
    Pay Γ (s.n^3*s.R) (fun ω i ↦ x ω (s.send (p ω) i)) := by
  refine ((ha.colors hp (fun ω ↦ s.balanceA (p ω)) hx s.profileWide w s.rawCap).reindex
    s.raw).mono ?_
  kit_bounds s (unfold := [wide,routeCost]) [s.rawCard]

theorem fromSender
    (hp : Pay Γ 0 p) (ha : Pay Γ 0 (fun ω ↦ s.aKey (p ω)))
    {x : Ω → s.Grid → X} (hx : Pay Γ 0 x) (w : Thin s.wide X) :
    Pay Γ (s.n^3*s.R) (fun ω i ↦ x ω ((s.send (p ω)).symm i)) := by
  refine (ha.colorsBack hp (fun ω ↦ s.balanceA (p ω)) (hx.reindex s.raw.symm)
    s.profileWide w s.rawCap).mono ?_
  kit_bounds s (unfold := [wide,routeCost]) [s.rawCard]

theorem badgeWidth : Thin (s.B + (s.B+1)) s.Badge :=
  s.thinPhase.prod s.thinColor

theorem toReceiver
    (σ : Ω → Equiv.Perm s.Raw)
    (hb : Pay Γ 0 (fun ω ↦ s.bKey (p ω)))
    (hr : Pay Γ 0 (fun ω ↦ s.bRaw (σ ω) (p ω)))
    {x : Ω → s.Raw → X} (hx : Pay Γ 0 x) (w : Thin s.wide X) :
    Pay Γ (s.n^3*s.R) (fun ω i ↦ x ω (s.recv (σ ω) (p ω) i)) := by
  have thin : Thin s.wide s.Badge := s.badgeWidth.mono (by kit_bounds s (unfold := [wide]))
  refine ((hb.colors hr (fun ω ↦ s.balanceB (σ ω) (p ω)) hx thin w s.rawCap).reindex
    s.raw).mono ?_
  have c : card s.Badge = s.F.L * card s.Color := by simp [Badge,Phase]
  kit_bounds s (unfold := [wide,routeCost]) [s.rawCard,c,s.card_Color]

/-! Planner -/

theorem learn
    (width : Thin s.wide X)
    (σ : Ω → Equiv.Perm s.Raw)
    {x : Ω → Bool → s.Raw → X}
    {μ : Ω → s.Raw → s.Label}
    {ν : Ω → s.Stripe → s.Label}
    (addr : Pay Γ 0 (fun ω i ↦ σ ω i))
    (hp : Pay Γ 0 p) (hx : Pay Γ 0 x) (hμ : Pay Γ 0 μ) (hν : Pay Γ 0 ν) :
    Ask s.g s.v Γ (s.n^50*s.R) 2 (fun _ ↦ 2) (fun ω ↦
      (s.arranged (σ ω) (p ω)).infoOut (x ω) (μ ω) (ν ω)) := by
  let l ω := s.arranged (σ ω) (p ω)
  apply Ask.start
  buy sorted := s.sorting hp
  buy color := s.coloring sorted
  have ha : Pay Γ 0 (fun ω ↦ s.aKey (p ω)) := sorted.reindex s.raw.symm
  have badge : Pay Γ 0 (fun ω ↦ s.badge (p ω)) :=
    .all fun i ↦ (Pay.const i.1).both (color.app i.2)
  buy metaData := s.fromSender hp ha (.all fun i ↦ (badge.app i).both (.const (s.raw i)))
    ((s.badgeWidth.prod s.thinRaw).mono (by kit_bounds s (unfold := [wide])))
  have thin : Thin s.v ((s.Badge × s.Raw) × s.Label) :=
    ((s.badgeWidth.prod s.thinRaw).prod s.thinLabel).mono (by kit_bounds s)
  query recvMeta := Ask.send σ addr
    (.all fun i ↦ (metaData.app i).both (hμ.app i)) thin
  have hb : Pay Γ 0 (fun ω ↦ s.bKey (p ω)) := badge.reindex s.raw.symm
  have hr : Pay Γ 0 (fun ω ↦ s.bRaw (σ ω) (p ω)) :=
    .all fun i ↦ (recvMeta.app i).fst.fst
  buy grid := s.toReceiver σ hb hr recvMeta
    (thin.mono (by kit_bounds s (unfold := [wide])))
  have tile : Pay Γ 0 (fun ω i ↦ s.raw ((l ω).tile i)) :=
    .all fun i ↦ (grid.app i).fst.snd.congr fun ω ↦
      congrArg s.raw (s.arranged_tile (σ ω) (p ω) i).symm
  query paths := s.learnPaths l tile color hν
  buy sendLabels := s.toSender hp ha hμ
    (s.thinLabel.mono (by kit_bounds s (unfold := [wide])))
  buy sendX := s.toSender hp ha (hx.app false) width
  buy recvX := s.toReceiver σ hb hr (hx.app true) width
  have labels : Pay Γ 0 (fun ω ↦ (l ω).first (μ ω)) := by
    refine .all ?_
    rintro (_|_)
    · exact .all fun i ↦ (sendLabels.app i).congr fun ω ↦ ((l ω).first_sender (μ ω) i).symm
    · exact .all fun i ↦ (grid.app i).snd.congr fun ω ↦
        (s.first_recv (σ ω) (p ω) (μ ω) i).symm
  have data : Pay Γ 0 (fun ω b i ↦ x ω b ((l ω).slot b i)) := by
    refine .all ?_
    rintro (_|_)
    · exact sendX
    · exact recvX
  refine .finish ((tile.both paths.fst).both (color.both (data.both (labels.both paths.snd)))) ?_
  exact ⟨by kit_bounds s, le_rfl, fun _ ↦ rfl⟩

end

/-- Existence of canonical layout planner. -/
public theorem havePlanner (s : Kit) : Nonempty s.Planner :=
  ⟨{ plan := s.arranged
     address := s.arranged_addr
     good := s.arranged_good
     learn := fun w σ ↦ s.learn w σ }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
