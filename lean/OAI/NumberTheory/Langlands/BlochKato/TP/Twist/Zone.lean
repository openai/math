module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Lane

/-!
# Zones: support constraints
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

/-- Bounded band or half-line, presented as an increasing family of bands. -/
structure Zone where
  band : ℝ → ℝ × ℝ
  mono : Monotone band

def fore (b : ℝ) : Zone := ⟨fun i => (b, i), fun _ _ h => ⟨le_rfl, h⟩⟩
def back (a : ℝ) : Zone := ⟨fun i => (i, -a), fun _ _ h => ⟨h, le_rfl⟩⟩
def baseband (d : ℝ) : Zone := ⟨fun _ => (d, 0), fun _ _ _ => le_rfl⟩

def Zone.has (W : Zone) (I : ℝ × ℝ) : Prop := ∃ i, I ≤ W.band i

lemma in_fore {b : ℝ} {I : ℝ × ℝ} (h : I.1 ≤ b) : (fore b).has I := ⟨_, h, le_rfl⟩
lemma in_back {a : ℝ} {I : ℝ × ℝ} (h : I.2 ≤ -a) : (back a).has I := ⟨_, le_rfl, h⟩
lemma in_baseband (d) : (baseband d).has (d, 0) := ⟨0, le_rfl⟩

namespace Frame

/-- Elements supported in the zone after marking with t. -/
def region (W : Zone) (t : Tw (Option μ)) : AddSubgroup g.Space where
  carrier := {x | ∃ p i, x ∈ F.slot t p (W.band i)}
  zero_mem' := ⟨0, 0, Slice.zero_mem _⟩
  neg_mem' := by rintro x ⟨p, i, h⟩; exact ⟨p, i, Slice.neg_mem _ h⟩
  add_mem' := by
    rintro x y ⟨p, i, h⟩ ⟨q, j, k⟩
    exact ⟨p ⊔ q, i ⊔ j, Slice.add_mem _
      (F.slot_mono t le_sup_left (W.mono le_sup_left) h)
      (F.slot_mono t le_sup_right (W.mono le_sup_right) k)⟩

variable {W : Zone} {I : ℝ × ℝ}

lemma slot_region (t p) (h : W.has I) :
    (F.slot t p I).sub ≤ F.region W t :=
  let ⟨i, hi⟩ := h
  fun _ hx => ⟨p, i, F.slot_mono t le_rfl hi hx⟩

lemma lane_region (z : Stamp μ) (h : W.has I) :
    (F.atMark (lane z I)).sub ≤ F.region W 0 :=
  fun _ hx => F.slot_region 0 _ h (F.atMono (lane_bound z I) hx)

lemma lane_dye_region (z : Stamp μ) (f r) (h : W.has I) :
    (F.atMark (lane z I + dye f r)).sub ≤ F.region W (atom f r) := by
  intro x hx
  have k := F.atMono (add_le_add (lane_bound z I) (le_refl (stained (atom f r))))
  rw [at_stain] at k
  exact F.slot_region _ _ h (k hx)

lemma level_region {x : g.Actor} (h : F.level x) (W t) :
    ∀ ⦃y⦄, y ∈ F.region W t → x y ∈ F.region W t := by
  obtain ⟨q, hq⟩ := h
  rintro y ⟨p, i, hy⟩
  have k := hq.maps (bump p (W.band i) + stained t)
  rw [add_right_comm, bump_add, add_zero, F.at_stain, F.at_stain] at k
  exact ⟨p + q, i, k (x.image_mem hy)⟩

lemma region_disjoint {U V : Zone} {t t'}
    (h : ∀ p i q j, F.slot t p (U.band i) ⊓ F.slot t' q (V.band j) ≤ ⊥) :
    Disjoint (F.region U t) (F.region V t') :=
  AddSubgroup.disjoint_def.mpr (by
    rintro x ⟨p, i, hp⟩ ⟨q, j, hq⟩
    exact h p i q j ⟨hp, hq⟩)

end Frame

def root (c : K) : Poly (Option μ) := Z - MvPolynomial.C c

lemma root_zero : root (μ := μ) 0 = Z := by simp [root]
lemma root_one : root (μ := μ) 1 = Z - 1 := by simp [root]

namespace Frame

/-- The constraint for evaluation at c with strip thickness d. -/
def ideal (c : K) (d : ℚ) := F.region (back 0) (atom (root c) d)

lemma edge {c : K} (hc : c = 0 ∨ c = 1)
    {f : Poly (Option μ)} (hf : Good f) (hn : plug none c f ≠ 0)
    {r d : ℚ} (hr : 0 ≤ r) (hd : 0 ≤ d) :
    Disjoint (F.region (baseband d) (atom f r)) (F.ideal c d) := by
  apply region_disjoint
  intro p i q j
  exact F.obey (Req.edge none hc hf hn hr hd (add_zero _) (neg_zero))

lemma edge_empty {c : K} (hc : c = 0 ∨ c = 1) {d : ℚ} (hd : 0 ≤ d) :
    Disjoint (F.region (baseband d) 0) (F.ideal c d) := by
  have k := F.edge hc (f := 1) ⟨integral_one, one_ne_zero⟩ (by simp) (le_refl 0) hd
  refine k.mono_left ?_
  rintro x ⟨p, i, hp⟩
  refine ⟨p, i, ?_⟩
  rw [← at_stain, show stained _ = 0 from dye_one (le_refl 0), add_zero]; exact hp

lemma ideal_zero [Finite μ] {d : ℚ} (hd : 0 ≤ d) :
    F.ideal 0 d = F.region (back d) 0 := by
  rw [ideal, root_zero]
  have e p i : F.slot (atom Z d) p ((back 0).band i) =
      F.slot 0 p ((back d).band (i + d)) := by
    rw [← at_stain]
    change F.atMark (bump p (i, -0) + dye Z d) = _
    rw [dye_Z hd, bump_add, add_zero, at_bump, Prod.mk_add_mk, neg_zero, zero_add]
    rfl
  apply le_antisymm
  · rintro x ⟨p, i, hp⟩; rw [e] at hp; exact ⟨_, _, hp⟩
  · rintro x ⟨p, i, hp⟩; exact ⟨_, i - d, by rw [e, sub_add_cancel]; exact hp⟩

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
