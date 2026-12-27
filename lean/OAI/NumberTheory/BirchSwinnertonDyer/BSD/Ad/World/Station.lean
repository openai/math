module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.PadAmbient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-!
# Finite temperatures, ambient views

Here: definitions. The test costs use **simultaneous** gates across wires.
-/

open CAT Labels _root_.Filter Filter Topology Set

namespace World

variable {S : World}

namespace Sky

section

variable {X : Type} [Finite X] [AddCommGroup X]

abbrev BoundedBy (x : S.Sky X) (I : Span) : Prop := x.Caps I.lo I.hi

def clip (J : Span) (x : S.Sky X) : S.Sky X :=
  (x.high (S.beacon X J.lo)).low (S.beacon X J.hi)

end

variable {α β : Type} [Finite α] [Finite β]

def coolCost {b : α → Band} (x : S.Sky (Labels b)) (l : ℝ) (j : ℤ)
    (m : α → ZMod 2) : ℝ :=
  (S.beacon _ l).disp (stride b j m) x

def warmCost {b : α → Band} (x : S.Sky (Labels b)) (u : ℝ) (j : ℤ)
    (m : α → ZMod 2) : ℝ :=
  x.disp (toggle b j m) (S.beacon _ u)

/-- Quantitative cold below a threshold. -/
def Cool {b : α → Band} (x : S.Sky (Labels b)) (l K h : ℝ) : Prop :=
  ∀ (j : ℤ) m, x.coolCost l j m ≤ decay K (h - j) * √(Nat.card α)

/-- Quantitative hot above a threshold. -/
def Warm {b : α → Band} (x : S.Sky (Labels b)) (u K h : ℝ) : Prop :=
  ∀ (j : ℤ) m, x.warmCost u j m ≤ decay K (j - h) * √(Nat.card α)

/-- Restrict bands by grading twice, discarding low digits first.
Used only when `c ≤ b`. -/
def restrict {b : α → Band} (c : α → Band)
    (x : S.Sky (Labels b)) : S.Sky (Labels c) :=
  Classical.epsilon fun y => ∀ {a d e} (g : Split b a e) (h : Split e c d),
    y = (x.tail g.equiv).head h.equiv

abbrev fstBand {b : α ⊕ β → Band} (x : S.Sky (Labels b)) :
    S.Sky (Labels (b ∘ Sum.inl)) :=
  x.head (EquivLike.toEquiv (bundle b)).symm

abbrev sndBand {b : α ⊕ β → Band} (x : S.Sky (Labels b)) :
    S.Sky (Labels (b ∘ Sum.inr)) :=
  x.tail (EquivLike.toEquiv (bundle b)).symm

end Sky

variable {α β : Type} [Finite α] [Finite β] {I : Span}

namespace Ambient

/-- Finite-band view, extending restriction. -/
def view (b : α → Band) : S.Ambient I α → S.Sky (Labels b) :=
  Classical.epsilon fun f =>
    LipschitzWith 1 f ∧ ∀ {c}, b ≤ c → ∀ y : S.Sky (Labels c), f (insertBand I y) = y.restrict b

def Indoor (x : S.Ambient I α) : Prop :=
  ∀ b, (x.view b).BoundedBy I

def Cool (x : S.Ambient I α) (K h : ℝ) : Prop :=
  ∀ b, (x.view b).Cool I.lo K h

def Warm (x : S.Ambient I α) (K h : ℝ) : Prop :=
  ∀ b, (x.view b).Warm I.hi K h

def head : S.Ambient I (α ⊕ β) → S.Ambient I α :=
  Classical.epsilon fun f =>
    LipschitzWith 1 f ∧ ∀ {b} (y : S.Sky (Labels b)),
      f (insertBand I y) = insertBand I y.fstBand

def tail : S.Ambient I (α ⊕ β) → S.Ambient I β :=
  Classical.epsilon fun f =>
    LipschitzWith 1 f ∧ ∀ {b} (y : S.Sky (Labels b)),
      f (insertBand I y) = insertBand I y.sndBand

/-- Pad locus, closure of localized points. -/
def site (S : World) (I : Span) (α : Type) [Finite α] : Set (S.Ambient I α) :=
  closure {x | x.Indoor ∧ ∃ K, x.Cool K 0 ∧ x.Warm K 0}

end Ambient

namespace Sky

variable {b : α → Band}

lemma restrict_eq {a c d e : α → Band} (g : Split b a e) (h : Split e c d)
    (x : S.Sky (Labels b)) :
    x.restrict c = (x.tail g.equiv).head h.equiv := by
  have he : ∃ y, ∀ {a' d' e'} (g' : Split b a' e') (h' : Split e' c d'),
      y = (x.tail g'.equiv).head h'.equiv := by
    refine ⟨(x.tail g.equiv).head h.equiv, ?_⟩
    intro a' d' e' g' h'
    obtain ⟨rfl,rfl,rfl⟩ := split_inner_unique g h g' h'
    rfl
  exact Classical.epsilon_spec he g h

private lemma test_stable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {p : S.Sky X → S.Sky Y} (hp : Isometry p) (hw : W.Preserves p) (g : Equiv.Perm Y) (c : ℝ) :
    W.Stable {x | dist (p x) ((p x).perm g) ≤ c} := by
  let q := perm g ∘ p
  have hq : Isometry q := (isometry_perm g).comp hp
  have hk : W.Preserves q := (preserves_perm g).comp hw
  refine ⟨isClosed_le (hp.continuous.dist hq.continuous) continuous_const,⟨?_⟩,?_⟩
  · intro t ht x y hx hy
    change dist (p _) (q _) ≤ c
    rw [hp.catMix,hq.catMix]
    refine (dist_mix_mix_le ht ..).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hy ht.1)).trans (le_of_eq (by ring)))
  · intro f hf hm
    change dist (p _) (q _) ≤ c
    rw [hw.map_center hf,hk.map_center hf]
    exact W.center_dist_le (hp.continuous.comp_continuousOn hf)
      (hq.continuous.comp_continuousOn hf) (fun _ hz => hm hz)

lemma cool_stable (l K h : ℝ) :
    W.Stable {x : S.Sky (Labels b) | x.Cool l K h} := by
  simp only [Cool, _root_.Set.ofPred_forall]
  refine W.Stable.iInter fun j => W.Stable.iInter fun m => ?_
  exact test_stable (isTensor.isometry_right (S.beacon _ l))
    (preserves_ten.unary (.const _) .id) (shear (stride b j m)) _

lemma warm_stable (u K h : ℝ) :
    W.Stable {x : S.Sky (Labels b) | x.Warm u K h} := by
  simp only [Warm, _root_.Set.ofPred_forall]
  refine W.Stable.iInter fun j => W.Stable.iInter fun m => ?_
  exact test_stable (isTensor.isometry_left (S.beacon _ u))
    (preserves_ten.unary .id (.const _)) (shear (toggle b j m)) _

variable {l u K h K' h' : ℝ} {x : S.Sky (Labels b)}

lemma Cool.mono (hx : x.Cool l K h) (hk : K ≤ K') (hh : h' ≤ h) : x.Cool l K' h' :=
  fun j m => (hx j m).trans
    (mul_le_mul_of_nonneg_right (decay_mono hk (sub_le_sub_right hh _)) (Real.sqrt_nonneg _))

lemma Warm.mono (hx : x.Warm u K h) (hk : K ≤ K') (hh : h ≤ h') : x.Warm u K' h' :=
  fun j m => (hx j m).trans
    (mul_le_mul_of_nonneg_right (decay_mono hk (sub_le_sub_left hh _)) (Real.sqrt_nonneg _))

lemma coolCost_le (x y : S.Sky (Labels b)) (l : ℝ) (j : ℤ) (m : α → ZMod 2) :
    x.coolCost l j m ≤ y.coolCost l j m + 2 * dist x y := by
  let a := S.beacon (α → ZMod 2) l
  have h := dist_triangle4 (a.ten x) (a.ten y) ((a.ten y).perm (shear (stride b j m)))
    ((a.ten x).perm (shear (stride b j m)))
  rw [dist_perm, dist_ten_left, dist_ten_left, dist_comm y x] at h
  exact h.trans_eq (by unfold coolCost disp; dsimp only [a]; ring)

lemma warmCost_le (x y : S.Sky (Labels b)) (u : ℝ) (j : ℤ) (m : α → ZMod 2) :
    x.warmCost u j m ≤ y.warmCost u j m + 2 * dist x y := by
  let a := S.beacon (α → ZMod 2) u
  have h := dist_triangle4 (x.ten a) (y.ten a) ((y.ten a).perm (shear (toggle b j m)))
    ((x.ten a).perm (shear (toggle b j m)))
  rw [dist_perm, dist_ten_right, dist_ten_right, dist_comm y x] at h
  exact h.trans_eq (by unfold warmCost disp; dsimp only [a]; ring)

end Sky

namespace Ambient

variable {x : S.Ambient I α} {K h K' h' : ℝ}

lemma Cool.mono (hx : x.Cool K h) (hk : K ≤ K') (hh : h' ≤ h) : x.Cool K' h' :=
  fun b => (hx b).mono hk hh

lemma Warm.mono (hx : x.Warm K h) (hk : K ≤ K') (hh : h ≤ h') : x.Warm K' h' :=
  fun b => (hx b).mono hk hh

lemma mem_site (hx : x.Indoor) (hc : x.Cool K 0) (hw : x.Warm K 0) :
    x ∈ site S I α :=
  subset_closure ⟨hx,K,hc,hw⟩

end Ambient
end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
