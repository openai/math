module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Fold
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Carrier

/-!
# Generic motion principle

To get generic projector naturality, advance the arrow through successive
epochs. At each moment we need the restriction clock, and at each step
we need compatibility with the axis just activated: its vertical packets
and a square of arrows across the relevant width increment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig
open Sheet Arr

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)
variable {j : ℕ} {A A' : HMat ℕ} {B B' : Box} {u v : ℝ}

variable {r} in
lemma Built.good (hb : r.Built) (ha : A.DP (r.y j)) (B u) :
    (r.cell j A B u).Good :=
  r.furnished.good (hb.cell ha ..)


abbrev proj (j A B u) := (r.cell j A B u).proj

lemma proj_on (j A B u M) :
    r.proj j A B u M :ₒ (r.arena j A B u).gslot ⟶ (r.arena j A B u).gslot :=
  Cell.proj_on ..

/-- Typed clock compatibility. -/
structure Compatible (j A A' B B' u v) (f : W.G.Arr) : Prop where
  on : f :ₒ (r.arena j A B u).gslot ⟶ (r.arena j A' B' v).gslot
  clk (b) : b ≤ B' → f.map ((r.arena j A B u).clk b) ≤ (r.arena j A' B' v).clk b

/-- Compatibility for trial axis. -/
structure Fresh (j A A' B B' u v) (f : W.G.Arr) (t : Draw) : Prop where
  packet (z b) : f.map ((r.arena j A B u).packet t z b) ≤ (r.arena j A' B' v).packet t z b
  rise : ∃ g, (g :ₒ (r.arena j (A+t.rise) B u).gslot ⟶ (r.arena j (A'+t.rise) B' v).gslot) ∧
    ∀ a ∈ T.H t.rise, g ⊚ r.gmark j A (A+t.rise) B u a =
      r.gmark j A' (A'+t.rise) B' v a ⊚ f

/-- Arrow predicate that can advance to the next epoch. -/
structure Motion (B B' : Box) (u v : ℝ) (R : ℕ → HMat ℕ → HMat ℕ → W.G.Arr → Prop) : Prop where
  le : B' ≤ B
  compatible {j : ℕ} {A A' : HMat ℕ} (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j))
    {f} (h : R j A A' f) : r.Compatible j A A' B B' u v f
  advance {j : ℕ} {A A' : HMat ℕ} (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j))
    {f} (h : R j A A' f) :
      ∃ g, R (j+1) (r.grow j A) (r.grow j A') g ∧
        r.Fresh (j+1) (r.grow j A) (r.grow j A') B B' u v g (r.draw j) ∧
        r.gfold j A' B' v ⊚ g * (r.gx j).id = f ⊚ r.gfold j A B u

lemma legal_step (j A B u n e l) :
    (r.cell j A B u).Legal ⟨n+1,e,l⟩ ↔
      (r.cell (j+1) (r.grow j A) B u).Legal ⟨n,e,l⟩ := by
  change (r.draw (j+(n+1))).w.Legal B e l ↔ (r.draw (j+1+n)).w.Legal B e l
  rw [Nat.add_assoc, Nat.add_comm n 1]

variable {r} {R : ℕ → HMat ℕ → HMat ℕ → W.G.Arr → Prop} {f : W.G.Arr}

lemma Built.win_le (hb : r.Built) (ha : A.DP (r.y j)) (B u t i s) :
    (r.cell j A B u).win t i s ≤ (r.arena j A B u).gslot.full :=
  (hb.good ha B u).gen_le _

theorem Motion.win (h : r.Motion B B' u v R) (hb : r.Built)
    (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j)) (hf : R j A A' f)
    (n : ℕ) {e l} (he : (r.cell j A B u).Legal ⟨n,e,l⟩)
    (he' : (r.cell j A' B' v).Legal ⟨n,e,l⟩) (i s) :
    f.map ((r.cell j A B u).win ⟨n,e,l⟩ i s) ≤ (r.cell j A' B' v).win ⟨n,e,l⟩ i s := by
  induction n using Nat.strong_induction_on generalizing j A A' f with | h n ih =>
  obtain ⟨g, hg, hg', sq⟩ := h.advance ha ha' hf
  have ft := (h.compatible ha ha' hf).on
  have da := r.dp_grow ha
  have da' := r.dp_grow ha'
  have c := h.compatible da da' hg
  have gt := c.on
  have carry {U V} (hu : (g * (r.gx j).id).map U ≤ V) :
      f.map ((r.gfold j A B u).map U) ≤ (r.gfold j A' B' v).map V := by
    have := r.gfold_on ha B u
    have := r.gfold_on ha' B' v
    rwₒ [← map_comp, ← sq, map_comp]
    exact map_mono _ hu
  cases n with
  | zero =>
    rw [win_zero, win_zero]
    obtain ⟨_,on',square⟩ := hg'.rise
    have shift : (r.draw j).Shift B B' e e l 0 :=
      ⟨le_rfl, by simpa using h.le, by simp, he, he'⟩
    refine carry (r.furnished.carries (r.game ha B u) (r.game ha' B' v)
      shift gt hg'.packet ?_ on' square i s)
    simpa using! c.clk
  | succ n =>
    rw [win_succ, win_succ]
    apply carry
    rw [map_mul_id _ le_rfl]
    · rw [legal_step] at he he'
      exact mul_le_mul' (ih n (Nat.lt_succ_self _) da da' hg he he') le_rfl
    · rw [gt.src]
      exact hb.win_le da ..

variable [Decoder]

theorem Motion.proj (h : r.Motion B B' u v R) (hb : r.Built)
    (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j)) (hf : R j A A' f)
    {M} (hm : MeasurableSet M) :
    r.proj j A' B' v M ⊚ f = f ⊚ r.proj j A B u M :=
  Carrier.Direct.comm (c := r.cell j A B u) (c' := r.cell j A' B' v) (k := 0) {
    box := h.le
    clk := (h.compatible ha ha' hf).clk
    widths := fun _ => rfl
    wins := h.win hb ha ha' hf
  } (hb.good ha B u) (hb.good ha' B' v) (h.compatible ha ha' hf).on hm

namespace Built

lemma proj_gfold (hb : r.Built) (ha : A.DP (r.y j)) (B u) {M} (hm : MeasurableSet M) :
    r.proj j A B u M ⊚ r.gfold j A B u =
      r.gfold j A B u ⊚ r.proj (j+1) (r.grow j A) B u M * (r.gx j).id := by
  refine Carrier.Direct.comm_mul (k := 1) ?_ (hb.good (r.dp_grow ha) ..)
    (hb.good ha ..) (r.gfold_on ha B u) hm
  exact {
    box := le_refl B
    clk := fun b _ => (r.gfold_clk ha B u b).le
    widths := fun n => by
      change (r.draw (j+(n+1))).w = (r.draw (j+1+n)).w
      rw [Nat.add_assoc, Nat.add_comm n 1]
    wins := fun _ _ _ _ _ _ _ => le_rfl
  }

omit [Decoder] in
lemma good_extra (hb : r.Built) {t} (ht : r.Extra A t) (B u) :
    (r.extra A B u t).Good :=
  r.furnished.good (hb.extra ht ..)

lemma proj_extra (hb : r.Built) {t} (ht : r.Extra A t) (B u) {M} (hm : MeasurableSet M) :
    (r.extra A B u t).proj M = r.proj 0 A B u M * (r.o.gx t).id := by
  have sq := Carrier.Direct.comm_mul (k := 1) (f := (r.extra A B u t).host.id)
      (Y := r.o.gx t) ?_ (hb.good ht.dp B u) (hb.good_extra ht B u) ⟨rfl,rfl⟩ hm
  · rw [comp_id (Cell.proj_on ..).src,
      id_comp (by rw [tgt_mul, Ob.tgt_id, (Cell.proj_on ..).tgt]; rfl)] at sq
    exact sq
  · exact {
      box := le_refl B
      clk := fun _ _ => by rw [Ob.map_id]; exact inf_le_left
      widths := fun _ => rfl
      wins := fun _ _ _ _ _ _ _ => by rw [Ob.map_id]; exact inf_le_left
    }

end Built
end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
