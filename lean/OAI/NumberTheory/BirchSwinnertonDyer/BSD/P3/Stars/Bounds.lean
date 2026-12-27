module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry

/-!
# Bounded masks and small masks

"Bounded" controls all active time differences and depths (there is no
depth bound at a singleton). "Small" controls variation of all active time
differences, e.g. after subdivision to short windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

variable {ι G : Type}

namespace Box

def Pos (x : Box ι G) (s : Finset ι) : Prop := ∀ i ∈ s, 0 < x.a i

def Tight (x : Box ι G) (s : Finset ι) (R : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, |x.t i - x.t j| ≤ R

/-- Depth bound unless the face is a singleton. -/
def Low (x : Box ι G) (s : Finset ι) (H : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x.a i ≤ H

variable {x : Box ι G} {s t : Finset ι} {R R' H H' : ℝ}

lemma Pos.sub (h : x.Pos s) (l : t ⊆ s) : x.Pos t :=
  fun i hi => h i (l hi)

lemma Tight.sub (h : x.Tight s R) (l : t ⊆ s) : x.Tight t R :=
  fun i hi j hj => h i (l hi) j (l hj)

lemma Low.sub (h : x.Low s H) (l : t ⊆ s) : x.Low t H :=
  fun i hi j hj => h i (l hi) j (l hj)

lemma Tight.mono (h : x.Tight s R) (l : R ≤ R') : x.Tight s R' :=
  fun i hi j hj => (h i hi j hj).trans l

lemma Low.mono (h : x.Low s H) (l : H ≤ H') : x.Low s H' :=
  fun i hi j hj ne => (h i hi j hj ne).trans l

end Box

namespace Window

def Bounded (w : Window) (R H : ℝ) : Prop :=
  ∀ t, 0 < w t → |t| ≤ R ∧ w t ≤ H

lemma Bounded.mono {w : Window} {R R' H H' : ℝ} (h : w.Bounded R H)
    (r : R ≤ R') (k : H ≤ H') : w.Bounded R' H' :=
  fun t ht => ⟨(h t ht).1.trans r,(h t ht).2.trans k⟩

open Filter

lemma eventually_bounded (w : Window) : ∀ᶠ R in atTop, w.Bounded R R := by
  have c : IsCompact (tsupport w.toFun) := w.compact
  obtain ⟨R,h⟩ := c.bddAbove_image continuous_abs.continuousOn
  obtain ⟨H,k⟩ := c.bddAbove_image w.smooth.continuous.continuousOn
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop H] with S hS kS
  intro t ht
  have ht' := subset_tsupport w.toFun ht.ne'
  exact ⟨(h ⟨t,ht',rfl⟩).trans hS,(k ⟨t,ht',rfl⟩).trans kS⟩

end Window

open Filter

lemma Palette.eventually_bounded (p : Palette G) {w} (h : p.good w) :
    ∀ᶠ R in atTop, ∀ g, (w g).Bounded R R := by
  have k : ∀ᶠ R in atTop, ∀ v ∈ Set.range w, v.Bounded R R :=
    (eventually_all_finite (p.finite h)).mpr (fun v _ => v.eventually_bounded)
  exact k.mono fun _ k' g => k' _ ⟨g,rfl⟩

lemma Palette.exists_short (p : Palette G) {w} (h : p.good w) :
    ∃ ℓ, ShortWind ℓ w := by
  obtain ⟨R,k⟩ := (p.eventually_bounded h).exists
  exact ⟨R- -R+1,-R,R,by linarith,fun g t ht => abs_le.mp (k g t ht).1⟩

namespace Aster

variable [Group G] {A : Aster ι G} {x : Box ι G} {i : ι}

def Bounded (A : Aster ι G) (R H : ℝ) : Prop :=
  ∀ x ∈ A.mask, x.Tight A.face R ∧ x.Low A.face H

lemma Bounded.mono {R H R' H'} (h : A.Bounded R H)
    (r : R ≤ R') (k : H ≤ H') : A.Bounded R' H' :=
  fun x hx => ⟨(h x hx).1.mono r,(h x hx).2.mono k⟩

lemma depth_lt_window (hx : x ∈ A.mask) (hi : A.Leaf i) :
    x.a i < A.wind i (x.g i * (x.g A.root)⁻¹) (x.t i - x.t A.root) :=
  lt_trans (lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) (hx.1 _ A.root_mem)))
    (hx.2 i hi)

lemma wind_pos_of_mem (hx : x ∈ A.mask) (hi : A.Leaf i) :
    0 < A.wind i (x.g i * (x.g A.root)⁻¹) (x.t i - x.t A.root) :=
  (hx.1 i hi.1).trans (depth_lt_window hx hi)

lemma bounded_of_wind {R H : ℝ} (hr : 0 ≤ R) (hk : 0 ≤ H)
    (h : ∀ i, A.Leaf i → ∀ g, (A.wind i g).Bounded R H) :
    A.Bounded (2*R) (Real.exp R * H) := by
  intro x hx
  have near (i) (hi : i ∈ A.face) : |x.t i - x.t A.root| ≤ R := by
    obtain rfl|n := eq_or_ne i A.root
    · simpa
    exact (h i ⟨hi,n⟩ _ _ (wind_pos_of_mem hx ⟨hi,n⟩)).1
  constructor
  · intro i hi j hj
    have l := abs_le.mp (near i hi)
    have k := abs_le.mp (near j hj)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro i hi j hj ne
    obtain rfl|n := eq_or_ne i A.root
    · have hl : A.Leaf j := ⟨hj,ne.symm⟩
      have hm : Real.exp (x.t A.root - x.t j) * x.a A.root ≤ H :=
        (le_add_of_nonneg_left (hx.1 j hj).le).trans
          ((hx.2 j hl).le.trans (h j hl _ _ (wind_pos_of_mem hx hl)).2)
      calc
        _ = Real.exp (x.t j - x.t A.root) * (Real.exp (x.t A.root - x.t j) * x.a A.root) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul
          (Real.exp_le_exp.mpr (abs_le.mp (near j hj)).2) hm
          (mul_nonneg (Real.exp_pos _).le (hx.1 _ A.root_mem).le) (Real.exp_pos _).le
    · have hl : A.Leaf i := ⟨hi,n⟩
      exact (depth_lt_window hx hl).le.trans
        ((h i hl _ _ (wind_pos_of_mem hx hl)).2.trans
          (le_mul_of_one_le_left hk (Real.one_le_exp hr)))

end Aster

lemma Base.Valid.eventually_bounded [Group G] {b : Base ι G}
    {A} (h : b.Valid A) : ∀ᶠ R in atTop, A.Bounded R R := by
  have k : ∀ᶠ R in atTop, ∀ i ∈ A.face, ∀ g, (A.wind i g).Bounded R R :=
    (eventually_all_finite A.face.finite_toSet).mpr
      (fun i _ => b.palette.eventually_bounded (h.2 i))
  obtain ⟨R,hr,hR⟩ := ((eventually_ge_atTop 0).and k).exists
  filter_upwards [eventually_ge_atTop (2*R),eventually_ge_atTop (Real.exp R * R)] with T s t
  exact (Aster.bounded_of_wind hr hr (A:=A) (fun i hi => hR i hi.1)).mono s t

/-- Relative-time diameter < d. We only require strict inequality pairwise. -/
def Fine (d : ℝ) (s : Finset ι) (S : Set (Box ι G)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ s, ∀ j ∈ s,
    |(x.t i - x.t j) - (y.t i - y.t j)| < d

lemma Fine.weaken {d d' : ℝ} {s t : Finset ι} {S T : Set (Box ι G)}
    (h : Fine d s S) (l : d ≤ d') (u : t ⊆ s) (v : T ⊆ S) : Fine d' t T :=
  fun x hx y hy i hi j hj => (h x (v hx) y (v hy) i (u hi) j (u hj)).trans_le l

lemma Aster.fine [Group G] {A : Aster ι G} {ℓ} (hp : 0 < ℓ)
    (h : ∀ i, A.Leaf i → ShortWind ℓ (A.wind i)) : Fine (2*ℓ) A.face A.mask := by
  intro x hx y hy i hi j hj
  have near (k) (hk : k ∈ A.face) :
      |(x.t k - x.t A.root) - (y.t k - y.t A.root)| < ℓ := by
    obtain rfl|n := eq_or_ne k A.root
    · simpa
    have l : A.Leaf k := ⟨hk,n⟩
    obtain ⟨a,b,r,z⟩ := h k l
    obtain ⟨x₁,x₂⟩ := z _ _ (wind_pos_of_mem hx l)
    obtain ⟨y₁,y₂⟩ := z _ _ (wind_pos_of_mem hy l)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have ni := abs_lt.mp (near i hi)
  have nj := abs_lt.mp (near j hj)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
