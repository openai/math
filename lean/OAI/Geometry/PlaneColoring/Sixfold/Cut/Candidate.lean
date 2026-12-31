module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Base

/-!
# Candidate word enumeration rules

For each initial pair-blocker graph, `Top` bounds the words that can occur. A triple
in the alphabet cannot contain an edge of that graph. Adjacent letters are disjoint.
Opposite letters together use at most four colors, and every pair of letters omits
at least one color.

The enumeration builds each word in order, using masks to keep only the letters
allowed by these tests at each position. The tests are necessary conditions from
`Sixfold.WheelCandidate`.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold.Cut

open Words

namespace Candidate

abbrev Pal := BitVec 6
abbrev J := BitVec 3

variable (d : Db)

/-! ### Permitted alphabet -/

def Alphabet (k : K) (m : Mark) : Prop :=
  ∀ W, d.fits k W → ∀ p ∈ W.letters, bit m p

def remove (m : Mark) (q : Pal) : Mark := m &&& ~~~(singletonBit q)

lemma alphabet (k : K) (x y : Mark) :
    d.Context k x y →
    Alphabet d k ((cardBits 2 ||| cardBits 3) &&& ~~~y) := by
  intro h W ctx p hp
  rw [bit_and, bit_or, bit_cardBits, bit_cardBits, bit_not]
  constructor
  · have := W.letter_size hp; omega
  · rw [← h.2]
    exact fun neg => disj_mark.mp ctx.2 p neg ((bit_worldMark W p).mpr (Or.inl hp))

private lemma required_letter {k x y} (h : d.Context k x y) {W} (ctx : d.fits k W)
    (p : Pal) (small : (maskCount p).toNat ≤ 3) (hx : x.getLsbD p.toNat) :
    paletteOf p ∈ W.letters := by
  rw [← h.1] at hx
  apply (bit_worldMark_letters W (by rw [paletteOf_card]; exact small)).mp
  apply sub_mark.mp ctx.1
  rwa [bit, mask_paletteOf]

lemma alphabet_trim (k : K) (x y m : Mark) (p q : Pal) :
    d.Context k x y →
    Alphabet d k m →
    (maskCount p).toNat ≤ 3 ∧ x.getLsbD p.toNat ∧ p &&& q = p ∧ p ≠ q →
    Alphabet d k (remove m q) := by
  rintro h a ⟨small,hx,sub,ne⟩ W ctx v hv
  rw [remove, bit_and, bit_not, bit_singleton]
  refine ⟨a W ctx v hv, ?_⟩
  rintro rfl
  apply ne
  exact paletteOf_injective <| W.letter_antichain
    (required_letter d h ctx p small hx) hv (paletteOf_subset.mpr sub)

/-! ### Degree test (reject some contexts outright) -/

/-- For a singleton `a`, `N` accumulates known neighbors. -/
def Degree (k : K) (a N : Pal) : Prop :=
  ∀ W, d.fits k W → ∀ c : Color, paletteOf a = {c} →
    ∀ t ∈ paletteOf N, ({c,t} : Palette) ∈ W.letters

lemma degree_zero (k : K) (a : Pal) :
    Degree d k a 0 := by
  intro W ctx c h; rw [paletteOf_zero]; simp

lemma degree_step (k : K) (x y : Mark) (a N b : Pal) :
    d.Context k x y →
    Degree d k a N →
    ((maskCount b).toNat = 1 ∧ (maskCount (a ||| b)).toNat ≤ 3 ∧ x.getLsbD (a ||| b).toNat) →
    Degree d k a (N ||| b) := by
  rintro h prev ⟨hb,small,hx⟩ W ctx c h' t ht
  rw [paletteOf_or, Finset.mem_union] at ht
  rcases ht with ht | ht
  · exact prev W ctx c h' t ht
  · rw [← paletteOf_card] at hb
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hb
    rw [hu, Finset.mem_singleton] at ht
    have := required_letter d h ctx _ small hx
    rwa [paletteOf_or, h', hu, ← ht, Finset.singleton_union] at this

lemma degree_lost (k : K) (a N : Pal) :
    Degree d k a N →
    (maskCount a).toNat = 1 ∧ 3 < (maskCount N).toNat →
    d.Lost k := by
  rintro prev ⟨ha,hn⟩ W ctx
  rw [← paletteOf_card] at ha hn
  obtain ⟨c,h⟩ := Finset.card_eq_one.mp ha
  exact hn.not_ge (W.degree c _ (prev W ctx c h))

/-! ### Binary tests -/

/-- Zero pattern fields are wildcards. -/
def Accept (p : Pal) (q : Palette) : Prop := p = 0 ∨ paletteOf p = q

def Compat (j : J) (p : Pal) (m : Mark) : Prop :=
  ∀ (W : World), ∀ w ∈ W.actual,
    Accept p (w j.toNat) → bit m (w 0)

lemma compat (j : J) (p : Pal) :
    Compat j p (~~~0) := by
  intro W w _ _; rw [bit_not]; exact bit_zero _

def conflict (j : J) (p q : Pal) : Prop :=
  q ||| p = 63 ∨
  ((j = 1 ∨ j = 5) ∧ q &&& p ≠ 0) ∨
  (j = 3 ∧ 4 < (maskCount (q ||| p)).toNat)

lemma compat_trim (j : J) (p : Pal) (m : Mark) (q : Pal) :
    Compat j p m →
    p ≠ 0 ∧ conflict j p q →
    Compat j p (remove m q) := by
  rintro prev ⟨ne,bad⟩ W w hw h
  rw [remove, bit_and, bit_not, bit_singleton]
  refine ⟨prev W w hw h, ?_⟩
  have hp : paletteOf p = _ := h.resolve_left ne
  intro hq
  rcases bad with full | ⟨adj,r⟩ | ⟨rfl,r⟩
  · apply W.letter_not_union (W.letter_at hw 0) (W.letter_at hw j.toNat)
    rw [hq, ← hp, ← paletteOf_or, full, paletteOf_full]
  · apply r
    apply paletteOf_disjoint.mp
    rw [hp, ← hq]
    rcases adj with rfl|rfl
    · exact W.adjacent hw 0
    · exact (W.adjacent hw 5).symm
  · rw [← paletteOf_card, paletteOf_or, hp, ← hq] at r
    exact r.not_ge (W.opposite hw 0)

/-! ### Branching and coverage -/

def Matches (pat : Raw) (w : Word) : Prop :=
  ∀ i, Accept (slot pat i) (w i)

/--
For any actual word matching `pat` (in a frame rotated by `i`),
we have either covered the word (`s`), or the letter in slot zero is
still among the pending branches (`m`).
-/
def Pending (k : K) (s : S) (i : J) (pat : Raw) (m : Mark) : Prop :=
  ∀ W, d.fits k W → ∀ w ∈ W.actual, Matches pat (rho i.toNat w) →
    w ∉ d.words s → bit m ((rho i.toNat w) 0)

lemma test (k : K) (s : S) (i : J) (pat : Raw) (a b c e f g : Mark) :
    Alphabet d k a →
    Compat 1 (slot pat 1) b →
    Compat 2 (slot pat 2) c →
    Compat 3 (slot pat 3) e →
    Compat 4 (slot pat 4) f →
    Compat 5 (slot pat 5) g →
    Pending d k s i pat (a &&& b &&& c &&& e &&& f &&& g) := by
  intro ha hb hc he hf hg W ctx w hw h _
  have hr := (W.actual_rho i.toNat w).mpr hw
  simp only [bit_and, and_assoc]
  exact ⟨ha W ctx _ (W.letter_at hr 0), hb W _ hr (h 1), hc W _ hr (h 2),
    he W _ hr (h 3), hf W _ hr (h 4), hg W _ hr (h 5)⟩

def extend (pat : Raw) (p : Pal) : Raw :=
  slots (fun j =>
    if staticNat (j+1).val = 0 then p else slot pat (j+1))

lemma step (k : K) (s : S) (i : J) (pat : Raw) (m : Mark) (p : Pal) :
    i < 6 →
    Pending d k s i pat m →
    Pending d k s (i+1) (extend pat p) 0 →
    Pending d k s i pat (remove m p) := by
  intro hi curr child W ctx w hw h miss
  rw [remove, bit_and, bit_not, bit_singleton]
  refine ⟨curr W ctx w hw h miss, ?_⟩
  intro hp
  apply bit_zero _
  apply child W ctx w hw _ miss
  have eq : ((i+1).toNat : Hex) = 1 + i.toNat := by
    clear * - hi
    revert i; decide +kernel
  intro j
  rw [rho_apply, eq, ← add_assoc, ← rho_apply (i.toNat : Hex) w (j+1), extend, slot_slots, staticNat_eq]
  split
  · rename_i hj
    have : j+1 = 0 := by exact (ZMod.val_eq_zero _).mp hj
    right
    rw [this, hp]
  · exact h _

lemma finish (k : K) (s : S) :
    Pending d k s 0 0 0 → d.Top k s := by
  intro done W ctx w hw
  by_contra miss
  exact bit_zero _ (done W ctx w hw (fun _ => Or.inl (slot_zero _)) miss)

def filled (pat : Raw) : Prop :=
  slot pat 0 ≠ 0 ∧ slot pat 1 ≠ 0 ∧ slot pat 2 ≠ 0 ∧
  slot pat 3 ≠ 0 ∧ slot pat 4 ≠ 0 ∧ slot pat 5 ≠ 0

lemma leaf (k : K) (s : S) (pat : Raw) (t : S) :
    filled pat →
    d.One t pat →
    d.Included t s →
    Pending d k s 6 pat 0 := by
  intro full one st W ctx w hw h miss
  unfold Db.Included at st
  exfalso
  apply miss
  apply st
  rw [one]
  change w = raw.symm pat
  change Matches pat (rho 0 w) at h
  funext i
  have nz : slot pat i ≠ 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := full
    rcases hex_split i with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  change w i = paletteOf (slot pat i)
  have eq := (h i).resolve_left nz
  rw [rho_apply, add_zero] at eq
  exact eq.symm
