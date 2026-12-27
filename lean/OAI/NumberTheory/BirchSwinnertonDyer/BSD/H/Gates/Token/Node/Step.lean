module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Local

@[expose] public section
noncomputable section

/-!
# Spectral induction at internal token node

A single deposit purchase on the family of all previous coefficients.
Each allowed deposit assigns child scales by slot. Update coefficients
by a convolution, except that the constant term must remain literally b.
This exception disappears on positive bands by the bit identity. Then
jets behave as if convolving the jets themselves; by deposit localization
we need only slot bands over which the color invariant is available.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token.Node

variable (n : Node)

abbrev Idx := Slot × Fin n.s × Fin n.s

/-- Constant-term address; must be shared across deposits. -/
def origin (i : Slot) : n.Idx :=
  ⟨i,⟨0,n.pos⟩,⟨0,n.pos⟩⟩

def addr (f : Frac) (i : Slot) (k : ℕ) : n.Idx :=
  if k = 0 then n.origin i
  else (i, ⟨_,n.child_lt f i⟩, ⟨k % n.s, Nat.mod_lt _ n.pos⟩)

def addrs (f) (k : Triple ℕ) (i : Slot) := n.addr f i (k i)

@[simp] lemma addrs_zero (f) : n.addrs f 0 = n.origin := by
  funext i
  simp [addrs,addr]

lemma addr_scale (f i k) :
    (n.addr f i k).2.1.val = 0 ∨ (n.addr f i k).2.1.val = n.child f i := by
  unfold addr
  split
  · exact .inl rfl
  · exact .inr rfl

variable {W : Type} [CommRing W]

def word (c : ℕ → ℕ → W) (a : n.Idx) :=
  twist a.1 a.2.2 (c a.2.1 a.2.2)

variable {b : W} {c : ℕ → ℕ → W}

lemma word_addr (hc : ∀ s < n.s, c s 0 = b)
    (f i k) (h : k ≤ n.child f i) :
    n.word c (n.addr f i k) = twist i k (c (n.child f i) k) := by
  have lt := n.child_lt f i
  by_cases e : k = 0
  · subst k
    simp [addr,origin,word,hc 0 n.pos,hc _ lt]
  · simp [addr,e,word,Nat.mod_eq_of_lt (h.trans_lt lt)]

open Classical in
def kept (H : Hoard n.Idx W) : Finset H.deck :=
  {d | n.knob.Allowed (H.frac d)}

omit [CommRing W] in
lemma mem_kept (H : Hoard n.Idx W) (d) :
    d ∈ n.kept H ↔ n.knob.Allowed (H.frac d) := by
  simp [kept]

def update (H : Hoard n.Idx W) (b : W) (k : ℕ) :=
  if k = 0 then b
  else ∑ d ∈ n.kept H, ∑ m ∈ group (n.child (H.frac d)) k, H.out d (n.addrs (H.frac d) m)

@[simp] lemma update_zero (H : Hoard n.Idx W) : n.update H b 0 = b := _root_.ite_eq_left rfl

abbrev Slip (c : ℕ → ℕ → W) (H : Hoard n.Idx W) (t : Test W) (J : Band) :=
  Law n.knob J (fun a => t (n.word c a)) H.frac (fun d q => t (H.out d q))

variable {n} {H : Hoard n.Idx W} {t : Test W} {J : Band} (L : n.Slip c H t J)

local notation "u(" d ")" => n.child (H.frac d)

include L in
private lemma positive (hc : ∀ s < n.s, c s 0 = b) (bit : t b ^ 2 = t b) (k) :
    listen J (t (n.update H b k)) =
    ∑ d ∈ n.kept H, ∑ m ∈ group (u(d)) k, listen J (t (H.out d (n.addrs (H.frac d) m))) := by
  by_cases e : k = 0
  · subst k
    simp only [update_zero,group_zero,Finset.sum_singleton,addrs_zero]
    rw [Finset.sum_subset (Finset.subset_univ _), ← map_sum, L.sum_pay n.origin]
    · simp only [word,origin,hc 0 n.pos,map_twist]
      exact (residual_twist _ _ _ bit).symm
    · intro d _ hd
      rw [L.pay]
      by_contra nz
      exact hd ((n.mem_kept H d).mpr (L.fires d n.origin _ (fun _ => .refl _) nz).1)
  · simp only [update,_root_.ite_eq_right e,map_sum]

/-- Deposit pieces used for a particular target window. -/
private def piece (I : Band) (d : H.deck) (i : Slot) (k : ℕ) : t.R :=
  let x := L.part d i (n.addr (H.frac d) i k)
  if Active (u(d) i) then listen (window (u(d) i) I) x else x

variable {I : Band}

private lemma localize (sub : J.sub (window n.s I))
    {d : H.deck} (g : n.knob.Allowed (H.frac d)) (m) :
    listen J (t (H.out d (n.addrs (H.frac d) m))) =
      L.form d (fun i => piece L I d i (m i)) := by
  rw [L.pay]
  refine L.form_eq d _ _ _ (fun _ => .refl _) ?_ ?_
  · intro i
    dsimp only [piece]
    split
    · exact .listen _ _
    · exact .refl _
  · intro i z hz near
    dsimp only [piece,addrs] at hz
    split at hz
    · rename_i a
      obtain ⟨lo,hi⟩ := n.near g sub a near
      exact (live_rest hz).2.elim lo.not_ge hi.not_ge
    · rw [sub_self] at hz
      exact Spectral.live_zero hz

private lemma listened (sub : J.sub (window n.s I))
    (hc : ∀ s < n.s, c s 0 = b) (bit : t b ^ 2 = t b) (D j) :
    listen J (t (jet D n.s j (n.update H b))) =
      ∑ d ∈ n.kept H, jet D n.s j (fun k =>
        ∑ m ∈ group (u(d)) k, L.form d (fun i => piece L I d i (m i))) := by
  rw [map_jet,map_jet, ← jet_sum]
  refine jet_congr (fun k _ => ?_)
  rw [positive L hc bit k]
  exact Finset.sum_congr rfl fun d hd =>
    Finset.sum_congr rfl fun m _ => localize L sub ((n.mem_kept H d).mp hd) m

variable {D : ℕ} {z : ℕ → W} {g : FilterInk t.R} {p : Mood}

private lemma piece_color (hc : ∀ s < n.s, c s 0 = b) (bit : t b ^ 2 = t b)
    (ih : ∀ s < n.s, Color t D b z s (c s))
    (hz : Start D (t b) (fun s => t (z s)) g I p)
    (d : H.deck) (i : Slot) {j} (hj : j ≤ u(d) i) :
    g (p.grade (u(d) i) j) (jet D (u(d) i) j (piece L I d i)) := by
  by_cases a : Active (u(d) i)
  · have h := (ih _ (n.child_lt _ i)).twist i a bit g I p hz j
    obtain ⟨op,w,e⟩ := L.proj d i (window (u(d) i) I)
    have h' := w.on_ink h
    rw [map_jet,map_jet,map_jet] at h'
    convert h' using 1
    refine jet_congr ?_
    intro k hk
    dsimp only [piece]
    simp only [_root_.ite_eq_left a,e,n.word_addr hc _ _ _ hk]
  · have e := n.child_idle a
    rw [e] at hj
    rw [e,Nat.eq_zero_of_le_zero hj,grade_zero]
    exact g.all _

lemma color_update (hc : ∀ s < n.s, c s 0 = b)
    (ih : ∀ s < n.s, Color t D b z s (c s))
    (v : H.Valid n.knob (n.word c) t) :
    Color t D b z n.s (n.update H b) := by
  intro _ bit g I p hz j
  apply Ink.by_thin _ _ n.knob.pos
  intro J sub thin
  obtain ⟨L⟩ := v J thin
  rw [listened L sub hc bit]
  apply Ink.sum
  intro d hd
  rw [jet_conv (n.sum_lt _).le (L.form d) (piece L I d)]
  apply Ink.zsmul
  apply Ink.sum
  intro k hk
  obtain ⟨h,rfl⟩ := mem_group.mp hk
  exact g.lower (n.grade_le ((n.mem_kept H d).mp hd) p k)
    (L.color d g.toScaleInk _ _ (fun i => piece_color L hc bit ih hz d i (h i)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token.Node
