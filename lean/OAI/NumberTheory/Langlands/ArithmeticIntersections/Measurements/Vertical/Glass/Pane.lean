module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Endpoint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gate

/-!
# Patching a row or column of ports

Factor a gate measurement at cap `c` through one at another cap. The new gate
gets extra ports: on a bank (subset of oscillators) at the low or high endpoints,
pose the old ports, and the opposites of the new ports. Causal feedback
then allows using the new gate price to bound the old, provided contraction
on matching ports recovers the literal entries. Here we specify the criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- A bank of ports to patch and the new cap there. -/
structure Pane where
  low : Bool
  bank : Finset Var
  cap : ℕ

def keep (S : Finset Var) (x : Ix) : Ix := x.filter (· ∈ S)

def put (S : Finset Var) (x b : Ix) : Ix :=
  keep S b + x.filter (· ∉ S)

@[simp] theorem keep_apply (S x o) : keep S x o = if o ∈ S then x o else 0 := by
  by_cases h : o ∈ S <;> simp [keep,h]

@[simp] theorem put_apply (S x b o) : put S x b o = if o ∈ S then b o else x o := by
  by_cases h : o ∈ S <;> simp [put,h]

/-- A row index bounds predicate. -/
structure Fits (f : Frame s) (S : Finset Var) (n : Var → ℕ) (i : s.ι) (x : Ix) : Prop where
  on : On x S
  le (o) : x o ≤ n o * f.k i

theorem fits (f : Frame s) (S : Finset Var) (n : Var → ℕ) (i : s.ι)
    (a : f.Indices S n i) : Fits f S n i (f.foot S n i a) where
  on := f.foot_on ..
  le o := by
    rw [f.foot_apply]
    split
    · exact Nat.le_of_lt_succ (a _).isLt
    · exact Nat.zero_le _

theorem foot_inj (f : Frame s) (S : Finset Var) (n : Var → ℕ) (i : s.ι) :
    Function.Injective (f.foot S n i) := by
  intro x y e
  funext o
  apply Fin.ext
  simpa only [Frame.foot_slot] using DFunLike.congr_fun e (o : Var)

theorem Fits.exists_indices {f : Frame s} {S : Finset Var} {n : Var → ℕ} {i : s.ι} {x : Ix}
    (h : Fits f S n i x) : ∃ a, f.foot S n i a = x := by
  refine ⟨fun o ↦ ⟨x o, Nat.lt_succ_of_le (h.le o)⟩, ?_⟩
  ext o
  rw [f.foot_apply]
  split
  · rfl
  · exact (h.on.zero ‹_›).symm

/-- An address for a patched table, retaining the original gate indices and
adding the old and new bank indices. -/
structure Path (G : Gate s p L) (i : s.ι) where
  y : G.dst.Row i
  x : G.src.Row i
  a : Ix
  b : Ix

abbrev Patch (G : Gate s p L) :=
  L → G.I → ∀ i, Path G i → Poly p Var

/-- A gate layout addressed by paths. -/
structure Plug (G : Gate s p L) where
  src : Bundle s
  dst : Bundle s
  path : ∀ i, dst.Row i → src.Row i → Path G i

def Plug.make {G : Gate s p L} (u : Plug G) (E : Patch G) : Gate s p L where
  time := G.time
  src := u.src
  dst := u.dst
  I := G.I
  score := G.score
  val l t i y x := E l t i (u.path i y x)

namespace Pane

variable (P : Pane)

def old (c : Caps) := if P.low then c.1 else c.2

def new : Var → ℕ := fun _ ↦ P.cap

def raised (n : Var → ℕ) (o : Var) := if o ∈ P.bank then P.cap else n o

def caps (c : Caps) : Caps :=
  if P.low then (P.raised c.1,c.2) else (c.1,P.raised c.2)

def oldIx (Y X : Ix) := keep P.bank (if P.low then X else Y)

def newY (Y b : Ix) := if P.low then Y else put P.bank Y b

def newX (X b : Ix) := if P.low then put P.bank X b else X

variable (f : Frame s) (M : Osc p L) (d : Penalty) (c : Caps)

def At (t : ℝ) : Prop := ∀ o ∈ P.bank, (M.port o).time P.low = t

def toll (i : s.ι) (a : Ix) :=
  ∑ o ∈ P.bank, (M.port o).score (d o) P.low (f.pos i (a o))

variable {G : Gate s p L}

def fee (t : G.I) (i) (e : Path G i) :=
  G.total t i e.y e.x + P.toll f M d i e.a - P.toll f M d i e.b

def Ok (i) (e : Path G i) : Prop :=
  Fits f P.bank (P.old c) i e.a ∧ Fits f P.bank P.new i e.b

abbrev seats (i : s.ι) := f.Indices P.bank P.new i
def index {i} (z : P.seats f i) := f.foot P.bank P.new i z

def contract (T : Stamp s p N L) (E : Patch G)
    (l : L) (t : T.tag.Val) (u : G.I) (i : s.ι)
    (Y X : Ix) (a : T.rack.dst.Row i) (b' : T.rack.src.Row i)
    (y : G.dst.Row i) (x : G.src.Row i) :=
  ∑ᶠ z : P.seats f i,
    let b := P.index f z
    M.extract l (P.newY Y b) (P.newX X b)
      (T.tile l t i a b' * E l u i ⟨y,x,P.oldIx Y X,b⟩)

def Bridge (T : Stamp s p N L) (E : Patch G)
    (e : Entries (QpBar p) L (f.src M d c T ⊗ᵦ G.src) (f.dst M d c T ⊗ᵦ G.dst)
      (T.tag ⊗ₜₛ G.tag)) : Prop :=
  ∀ l t u, ∀ᶠ i in s.U, ∀ y x,
    e l (t,u) i y x = P.contract f M T E l t u i
      (f.foot M.dom c.2 i y.1.1) (f.foot M.dom c.1 i x.1.1) y.1.2 x.1.2 y.2 x.2

end Pane

abbrev zone (f : Frame s) (M : Osc p L) (d : Penalty)
    (low : Bool) (S : Finset Var) (n : Var → ℕ) : Bundle s :=
  .split (fun o : S ↦ f.space (n o))
    (fun o ↦ (M.port o).time low)
    (fun o ↦ f.scores _ _ ((M.port o).score_continuous (d o) low))

namespace Pane

variable (P : Pane)
variable (f : Frame s) (M : Osc p L) (d : Penalty) (c : Caps) (G : Gate s p L)

abbrev band (n : Var → ℕ) := zone f M d P.low P.bank n

def plug : Plug G :=
  if P.low then
    { src := G.src ⊗ᵦ P.band f M d (P.old c)
      dst := G.dst ⊗ᵦ (P.band f M d P.new).opp
      path := fun i y x ↦ ⟨y.1,x.1,f.foot _ _ i x.2,f.foot _ _ i y.2⟩ }
  else
    { src := G.src ⊗ᵦ (P.band f M d P.new).opp
      dst := G.dst ⊗ᵦ P.band f M d (P.old c)
      path := fun i y x ↦ ⟨y.1,x.1,f.foot _ _ i y.2,f.foot _ _ i x.2⟩ }

theorem plug_ok :
    ∀ i y x, P.Ok f c i ((P.plug f M d c G).path i y x) := by
  rcases P with ⟨_|_,_,_⟩ <;> exact fun i y x ↦ ⟨fits ..,fits ..⟩

theorem plug_ports (time : P.At M G.time)
    (hs : G.src.At G.time) (ht : G.dst.At G.time) (eq : G.src.grade = G.dst.grade) :
    (P.plug f M d c G).src.At G.time ∧
    (P.plug f M d c G).dst.At G.time ∧
    (P.plug f M d c G).src.grade = (P.plug f M d c G).dst.grade := by
  unfold plug
  split
  all_goals
    refine ⟨?_,?_,?_⟩
    · rintro (i|o)
      · exact hs i
      · exact time o o.2
    · rintro (i|o)
      · exact ht i
      · exact time o o.2
    · simp only [Bundle.grade_pair, Bundle.grade_opp, eq]
      rfl

theorem band_score (n : Var → ℕ) (i) (x : (P.band f M d n).Row i) :
    (P.band f M d n).score i x = P.toll f M d i (f.foot _ _ i x) := by
  change (∑ᶠ o : P.bank, (M.port o).score (d o) P.low (f.pos i (x o))) = _
  rw [finsum_eq_sum_of_fintype,toll,← Finset.sum_attach P.bank]
  simp

set_option backward.isDefEq.respectTransparency.types false in
theorem plug_fee (E : Patch G) :
    ∀ (t : G.I) i y x, ((P.plug f M d c G).make E).total t i y x =
      P.fee f M d t i ((P.plug f M d c G).path i y x) := by
  unfold plug
  by_cases h : P.low
  all_goals first | rw [ite_eq_left h] | rw [ite_eq_right h]
  all_goals
    intro t i y x
    simp only [Gate.total, Plug.make, fee, Bundle.score_pair, Bundle.score_opp, band_score]
    ring

end Pane
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
