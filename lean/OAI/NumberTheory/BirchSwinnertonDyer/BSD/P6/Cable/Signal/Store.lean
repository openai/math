module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Rack

/-! # Splittings on sturdy coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Log P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I V : Type} {R : Type*} [Ring R] {W : C}

variable [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)] [CostLinear ℝ C]

namespace Signal

open Mechanism P4 Wide Laurent

variable {s : Signal V R W} {b : PBase W I}

namespace Sturdy

variable {X Y Z : I → DSeq (Raw R)} {x : ∀ i, Rope (X i)} {y : ∀ i, Rope (Y i)}
    {z : ∀ i, Rope (Z i)} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
variable (hx : s.Sturdy b x) (hy : s.Sturdy b y) (hz : s.Sturdy b z)

lemma canForward (hx0 : ∀ i c, 0 ≤ (X i).d c) (hy0 : ∀ i r, 0 ≤ (Y i).d r)
    (hf : s.Clear b f)
    (w : I → ℕ) (hw : b.Bill (fun i => w i))
    (ha : ∀ i (d : ℕ), w i ≤ d → (f i).Allows d d) :
    CanForward hx.port hy.port (s.send x y f) where
  right := hx.right ..
  left := hy.left ..
  supported := hf.mem hx.printed hy.printed
  decay := by
    refine PMatrix.decay_const_of_band (hx.weight hy hf) hw.div_rate ?_
    rintro ⟨i,r,c⟩ hn
    unfold PMatrix.dropF
    split
    · rename_i h
      change layer ((Y i).d r.1) < layer ((X i).d c.1) at h
      change (layer ((X i).d c.1):ℝ) ≤ w i
      rw [Nat.cast_le]
      by_contra! lt
      have hx' := hx0 i c.1
      have hy' := hy0 i r.1
      apply hn
      apply s.post_zero_of (x i).label (y i).label
      show f i r.1 c.1 = 0
      apply (ha i ((X i).d c.1).natAbs ?_).eq_zero
      all_goals unfold layer at *; split_ifs at * <;> omega
    · exact Nat.cast_nonneg _

lemma splitValid (p : hx.port ⟶ hy.port) (q : hy.port ⟶ hz.port)
    (hf : p.floor = s.send x y f) (hg : q.floor = s.send y z g)
    (e : ∀ i, Splitting (f i) (g i))
    (hr : CanForward hy.port hx.port (s.send y x (fun i => (e i).r)))
    (hs : CanForward hz.port hy.port (s.send z y (fun i => (e i).s))) :
    SplitValid p q (s.send y x (fun i => (e i).r)) (s.send z y (fun i => (e i).s)) where
  back := hr
  section_ := hs
  zero := by
    rw [hf, hg, ← s.send_comp, ← map_zero (s.send x z)]
    exact congrArg (s.send x z) (funext fun i => (e i).zero)
  retraction := by
    rw [hf, ← s.send_comp]
    exact congrArg (s.send x x) (funext fun i => (e i).i_r)
  section_right := by
    rw [hg, ← s.send_comp]
    exact congrArg (s.send z z) (funext fun i => (e i).s_p)
  total := by
    rw [hf, hg, ← s.send_comp, ← s.send_comp]
    refine (map_add (s.send y y) _ _).symm.trans ?_
    exact congrArg (s.send y y) (funext fun i => (e i).total)

end Sturdy

namespace Ready

variable {X Y Z : I → Oval V R}
variable {f : ∀ i, (X i).wide ⟶ (Y i).wide} {g : ∀ i, (Y i).wide ⟶ (Z i).wide}
variable (hx : s.Ready b X) (hy : s.Ready b Y) (hz : s.Ready b Z)

/-- Criterion in terms of literal splittings preserving tails above model heads. -/
lemma valid {a c} (hf : s.ReadyMap b a f) (hg : s.ReadyMap b c g)
    (e : ∀ i, Splitting (s.script X Y f i) (s.script Y Z g i))
    (hr : s.Clear b (fun i => (e i).r)) (hs : s.Clear b (fun i => (e i).s))
    (ha : ∀ i d, ((X i).film s.D).H ≤ d → ((Y i).film s.D).H ≤ d →
      ((Z i).film s.D).H ≤ d → (e i).r.Allows d d ∧ (e i).s.Allows d d) :
    SplitValid (hx.play hy hf) (hy.play hz hg)
      (s.send (s.reels Y) (s.reels X) (fun i => (e i).r))
      (s.send (s.reels Z) (s.reels Y) (fun i => (e i).s)) := by
  let w i := (X i).head + (Y i).head + (Z i).head
  have hw : b.Bill (fun i => w i) := by
    unfold w; push_cast
    exact (hx.bill.add hy.bill).add hz.bill
  have t i (d : ℕ) (h : w i ≤ d) := ha i d
    ((X i).H_le_of s.D (by dsimp [w] at h; omega))
    ((Y i).H_le_of s.D (by dsimp [w] at h; omega))
    ((Z i).H_le_of s.D (by dsimp [w] at h; omega))
  exact hx.sturdyY.splitValid hy.sturdyY hz.sturdyY _ _ (hx.play_floor hy hf) (hy.play_floor hz hg) e
    (hy.sturdyY.canForward hx.sturdyY (fun i => ((Y i).film s.D).Y_nonneg)
      (fun i => ((X i).film s.D).Y_nonneg) hr w hw (fun i d h => (t i d h).1))
    (hz.sturdyY.canForward hy.sturdyY (fun i => ((Z i).film s.D).Y_nonneg)
      (fun i => ((Y i).film s.D).Y_nonneg) hs w hw (fun i d h => (t i d h).2))

end Ready

variable [Nontrivial V]

abbrev spare (D : Station V) (x y z : Oval V R)
    {f : x.wide ⟶ y.wide} {g : y.wide ⟶ z.wide} (e : ESES f g) :
    Splitting (x.play D y f) (y.play D z g) :=
  e.Y x.frame y.frame z.frame (x.film D) (y.film D) (z.film D)

abbrev sparePair (s : Signal V R W) (x y z : Oval V R)
    {f : x.wide ⟶ y.wide} {g : y.wide ⟶ z.wide} (e : ESES f g) :=
  (s.post (y.ropeY s.D).label (x.ropeY s.D).label (spare s.D x y z e).r,
   s.post (z.ropeY s.D).label (y.ropeY s.D).label (spare s.D x y z e).s)

lemma Ready.spareValid {X Y Z : I → Oval V R}
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {g : ∀ i, (Y i).wide ⟶ (Z i).wide}
    (hx : s.Ready b X) (hy : s.Ready b Y) (hz : s.Ready b Z)
    {a c} (hf : s.ReadyMap b a f) (hg : s.ReadyMap b c g)
    {e : ∀ i, ESES (f i) (g i)} (he : s.GoodESES b e) :
    SplitValid (hx.play hy hf) (hy.play hz hg)
      (fun i => (s.sparePair (X i) (Y i) (Z i) (e i)).1)
      (fun i => (s.sparePair (X i) (Y i) (Z i) (e i)).2) := by
  have t := he.tame.Y hx.tame hy.tame hz.tame hx.film hy.film hz.film hf.tame hg.tame
  have p i := (he.support i _ le_rfl).Y (hx.point i) (hy.point i) (hz.point i)
    (hx.film_point i) (hy.film_point i) (hz.film_point i)
    (hf.support i _ le_rfl) (hg.support i _ le_rfl)
  refine hx.valid hy hz hf hg (fun i => spare s.D (X i) (Y i) (Z i) (e i))
    ⟨t.r,fun i => (p i).r⟩ ⟨t.s,fun i => (p i).s⟩ ?_
  intro i d hd hd' hd''
  have h := max_le hd (max_le hd' hd'')
  exact ⟨((e i).Y_r_fringe ..).high h, ((e i).Y_s_fringe ..).high h⟩

def supply (s : Signal V R W) : Rack s.plus where
  pair := s.sparePair
  valid hx hy hz _ _ _ _ hf hg _ he := hx.spareValid hy hz hf hg he

lemma rack_impl (s : Signal V R W) : Nonempty (Rack s.box.plus) := by
  rw [box_eq]
  exact ⟨s.supply⟩

end Signal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
