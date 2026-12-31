module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Spun
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Far

/-!
# Comparing far measurements
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter EN Lab Grant Probability.Langlands.Cov

/-- Two measurements. -/
def meter {G : Geo finiteKit} {A : Lab finiteKit} (b : Bool) (x y : State G A) : ℝ :=
  match b with
  | false => dist x y
  | true => lon y - lon x

section
variable {G : Geo finiteKit} {A B : Lab finiteKit}

lemma meter_push (b) (e : Gate A B) (x y : State G A) :
    meter b (push e x) (push e y) = meter b x y := by
  cases b
  · exact dist_push ..
  · simp only [meter,lon_push]

lemma meter_left (b) (x y : State G A) (z : State G B) :
    meter b (x ⊗ₑ z) (y ⊗ₑ z) = meter b x y := by
  cases b
  · exact dist_tens_tens_right ..
  · simp [meter,lon_tens]

lemma meter_right (b) (z : State G B) (x y : State G A) :
    meter b (z ⊗ₑ x) (z ⊗ₑ y) = meter b x y := by
  cases b
  · exact dist_tens_tens_left ..
  · simp [meter,lon_tens]

lemma meter_soft (b) (d : Fog G) {m ε : ℝ} (hm : 1 ≤ m) (he : 0 ≤ ε)
    (lonlip : ∀ x y : State G A, |lon x - lon y| ≤ m * d.gap x y)
    {x y x' y' : State G A} (h : dist x y ≤ d.gap x y + ε)
    (h' : dist x' y' ≤ d.gap x' y' + ε)
    (e : Gate A A) :
    |meter b x' y' - meter b x y| ≤
      m * (d.gap (push e x) x' + d.gap (push e y) y') + ε := by
  cases b
  · have k (u v a b : State G A) : d.gap u v ≤ d.gap u a + d.gap a b + d.gap b v :=
      (d.triangle ..).trans (add_le_add (d.triangle ..) le_rfl)
    simp only [meter]
    rw [abs_le]
    have z := le_mul_of_one_le_left (add_nonneg (d.nonneg (push e x) x') (d.nonneg (push e y) y')) hm
    constructor
    · linarith only [h,k (push e x) (push e y) x' y',d.le x' y',z,d.symm y' (push e y),d.iso e x y]
    · linarith only [h',k x' y' (push e x) (push e y),d.le x y,z,d.symm x' (push e x),d.iso e x y]
  · rw [← meter_push _ e x y]
    simp only [meter,abs_le]
    constructor <;> linarith only [he,abs_le.mp (lonlip (push e x) x'),abs_le.mp (lonlip (push e y) y')]

end

section
variable {g : Ground} {Ω : Type} {p : Run Ω} {w : Fogs g p}
    {A : ℕ → Lab finiteKit} {x y x' y' : ∀ k, State (g.G k) (A k)}

def RateCost (g : Ground) (A : ℕ → Lab finiteKit) :=
  ∃ m, ∀ᶠ k in home.f, Real.sqrt ((g.G k).rate (A k)) ≤ m

lemma Focus.meter (s : Focus w) (r : RateCost g A) (b)
    (lx : g.Lit x) (ly : g.Lit y) (lx' : g.Lit x') (ly' : g.Lit y')
    (e : ∀ i, Gate (A (p.k i)) (A (p.k i)))
    (a : (tiny p).Pays fun i => (w i).gap (push (e i) (x (p.k i))) (x' (p.k i)))
    (c : (tiny p).Pays fun i => (w i).gap (push (e i) (y (p.k i))) (y' (p.k i))) :
    home.N 0.39 (fun k => meter b (x' k) (y' k) - meter b (x k) (y k)) := by
  obtain ⟨n,r⟩ := r
  let m := max 1 n
  have hm : 1 ≤ m := le_max_left ..
  obtain ⟨z,hz,h⟩ := ((a.add c).times m (zero_le_one.trans hm)).add tiny_dapple
  apply (Run.n_pull (p := p)).mp
  apply hz.bound
  filter_upwards [h,s.lon,s.sharp lx ly,s.sharp lx' ly',p.tendsto.eventually r] with i h l f g r
  exact (meter_soft b _ hm (dapple_pos _).le (fun u v => (l u v).trans
    (mul_le_mul_of_nonneg_right (r.trans (le_max_right ..)) ((w i).nonneg ..))) f g (e i)).trans h

end

abbrev reach := home.scale 0.81
abbrev finish := home.scale 0.39

variable {κ : Type} {E : κ → Type} [∀ a, Finite (E a)] [∀ a, Nonempty (E a)]
    {W : ℕ → Type} [∀ k, Finite (W k)] [∀ k, CommRing (W k)] {g : Ground}
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def RateCosts (g : Ground) (W : ℕ → Type) [∀ k, Finite (W k)] [∀ k, CommRing (W k)] :=
  ∀ (C : Type) [Finite C], RateCost g (fun k => ofFinite (Ribbon (W k) C))

namespace Cloth

open Analysis.Langlands

/-- Far measurements. -/
def measure (c : Cloth g E W) (b : Bool) : FarRead home.U E :=
  fun L Q R => home.U.cls fun k => meter b (c.weave L k (Q k)) (c.weave L k (R k))

variable {c : Cloth g E W}

lemma Law.pads (H : c.Law) (b : Bool) : FarRead.Pads (c.measure b) where
  left L M Q R := by
    unfold measure
    ultra with k
    unfold Cloth.weave
    rw [(H.sound k).sum, (H.sound k).sum]
    exact (meter_push ..).trans (meter_left ..)
  right L M Q R := by
    unfold measure
    ultra with k
    unfold Cloth.weave
    rw [(H.sound k).sum, (H.sound k).sum]
    exact (meter_push ..).trans (meter_right ..)


variable {Ω : Type} {p : Run Ω} {w : Fogs g p}

variable {L : Layout E I C}
    {m n : ∀ i, Equiv.Perm (Ribbon (W (p.k i)) C)}

def Drives (c : Cloth g E W) (L : Layout E I C) (p : Run Ω)
    (n : ∀ i, Equiv.Perm (Ribbon (W (p.k i)) C)) (F : ℕ → Frame C) : Prop :=
  ∀ Q, Hue Q → (tiny p).Pays fun i => dist (sendBy (n i) (c.ideal L (p.k i) (Q (p.k i))))
    (c.ideal L (p.k i) (F (p.k i) • Q (p.k i)))

lemma fee_iff (u v : home.U.H ℝ) (x y : ℕ → ℝ) (ex : u = home.U.cls x)
    (ey : v = home.U.cls y) :
    Negligible finish (u - v) ↔ home.N 0.39 (fun k => x k - y k) := by
  rw [ex,ey,UFrame.cls_sub]
  rfl

lemma Law.keeps (H : c.Law) (r : RateCosts g W) (s : Focus w)
    (pay : Spun c L w (tiny p) m n)
    {F : ℕ → Frame C} (f : Safe reach F) (d : Drives c L p n F) (b : Bool) :
    brush.Keeps reach finish (c.measure b L) F := by
  intro Q R q h
  have t := s.meter (r C) b (H.weave L Q).lit (H.weave L R).lit
    (H.weave L (fun k => F k • Q k)).lit
    (H.weave L (fun k => F k • R k)).lit
    (fun i => regate (m i))
    (pay (Q := Q) (R := fun k => F k • Q k) q (q.act f) (d Q q))
    (pay (Q := R) (R := fun k => F k • R k) h (h.act f) (d R h))
  exact (fee_iff _ _ _ _ rfl rfl).mpr t
end Cloth

end OAI.NumberTheory.Langlands.BlochKato.Cal
