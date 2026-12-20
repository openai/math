module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Atom
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Fold

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
/-- List of tokens (both signs), waves in one bay. Base indexed by reads;
paths intended prefix sums. -/
structure Deck (E : Lab C) [Deep G] where
  bay : Bay E (peak G)
  tok : Tok → E.Ray
  legal : Legal tok
  wave (t s) : bay.Wave (tok (ipair t s)) (tok (ipair t (rev s)))

attribute [legal] Deck.legal

namespace Deck
variable (d : Deck E)

def base (r : Reads) (s : Bit) := d.tok (ipair (readName r) s)
def path (b : Bit) (q : Page) (s : Bit) (j : ℕˢ) := d.tok (ipair (pathName b q j) s)
def x (u : Pairing) := d.base {u}
def a (u : Pairing) (c : Cell) (s : Bit) :=
  (d.x u (side c s)).bend (dial G c s)
/-- Instruction applied to singleton wave of base. -/
def atom (b : Bit) (q : Page) (s : Bit) (i : Bank) :=
  d.a (ipair b i) (q i) s

@[legal] theorem legal_base : Legal d.base := by unfold base; legal
@[legal] theorem legal_path : Legal d.path := by unfold path; legal
@[legal] theorem legal_x : Legal d.x := by unfold x; legal
@[legal] theorem legal_a : Legal d.a := by unfold a; legal
@[legal] theorem legal_atom : Legal d.atom := by unfold atom; legal

theorem base_wave (r s) : d.bay.Wave (d.base r s) (d.base r (rev s)) := d.wave _ _
theorem path_wave (b q s j) :
    d.bay.Wave (d.path b q s j) (d.path b q (rev s) j) := d.wave _ _
theorem x_wave (u s) : d.bay.Wave (d.x u s) (d.x u (rev s)) := d.base_wave _ _
theorem a_wave (u c s) : d.bay.Wave (d.a u c s) (d.a u c (rev s)) := by
  unfold a
  rw [side_rev,dial_rev]
  exact (d.x_wave ..).bend (dial_tame ..) (dial_whole _ _)
theorem atom_wave (b q s i) :
    d.bay.Wave (d.atom b q s i) (d.atom b q (rev s) i) := d.a_wave ..

def Box (r : ℤˢ) := ∀ t, (d.tok t).ZBox r

/-- Paths implement running programs through peak. -/
structure Plays : Prop where
  zero (b q s) : d.path b q s 0 ≈ᵣ[peak G] 0
  step (b q s i) :
    d.path b q s (hval i + 1) ≈ᵣ[peak G] d.path b q s (hval i) + d.atom b q s i

theorem smallCard : G.res (hcard Bank) ≼ₐ[peak G] 1 := by rtrop

variable {d}

theorem Plays.fold (p : d.Plays) (b q s) : Fold (peak G) (d.atom b q s) (d.path b q s) :=
  ⟨by legal, by legal,p.zero b q s,fun _ _ => (d.path_wave ..).fst.mild,p.step b q s⟩

theorem Plays.score (p : d.Plays) (b q s) :
    d.bay.Score (d.atom b q s) (d.path b q s N) :=
  (p.fold b q s).score smallCard (fun _ => (d.atom_wave ..).beam.span)

/-- Can expand pairing against calibrated testers (also superadditive
inequality against mild testers) for the prefix. -/
theorem Plays.score_at (p : d.Plays) (b q s) {j} (h : j ≤ N) :
    d.bay.Score (Fold.mask (d.atom b q s) j) (d.path b q s j) :=
  (p.fold b q s).score_at smallCard (fun _ => (d.atom_wave ..).beam.span) _ h

@[internal] def twin (t : Tok) : Tok := ★((t.1,!t.2))

@[simp] theorem twin_pair (n s) : twin (ipair n s) = ipair n (rev s) := by standardize; rfl
@[simp] theorem twin_twin (t) : twin (twin t) = t := by standardize; simp

theorem duo (d : Deck E) (t) : d.bay.Wave (d.tok t) (d.tok (twin t)) := by
  rw [show t = ipair (ifst t) (isnd t) by standardize; rfl,twin_pair]
  exact d.wave ..

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
