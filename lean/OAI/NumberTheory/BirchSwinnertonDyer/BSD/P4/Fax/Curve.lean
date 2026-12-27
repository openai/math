module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Mark

/-!
# Curves of readings through one turn

To compose the pulse path passing through two edges, straighten at
the intermediate node. First we read a sagging curve by the fee-paying
transport. On straight input, we can also straighten such output,
and recover the curve itself by cancellation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}
variable {i j : W.I} {E : Cut Seam} {t : W.T}
open Postal
variable {K J d e : Cut ℝ} {c cut : ℝ}
variable [Subsingleton W.α]

/-- A grade-wise reading curve at stamp precision, free of sag. -/
def Curve (E : Cut Seam) (B : b.Lane) (x : (R.win n j t K).RowVals)
    (y : (R.win n i t J).RowVals) : Prop :=
  ∀ s k, s.E ≤ E → b.Mark n s k → ∀ r, B.ok r →
    Meet (y r) (x (r * b.run k)) (R.clip n i j t J s)

def Bend (E : Cut Seam) (B : b.Lane) (x : (R.win n j t K).RowVals)
    (g : (R.sag n i t d J).Reads) : Prop :=
  ∀ s k, s.E ≤ E → b.Mark n s k → ∀ r, B.ok r →
    Meet (g r) (x (r * b.run k)) (R.clip n i j (t + m.drift i d.val) (J+d) s)

variable [Nonempty W.α] {B : b.Lane}
  {x : (R.win n j t K).RowVals} {y : (R.win n i t J).RowVals}

lemma Bend.curve {g : (R.sag n i t d J).Reads} {f : (R.sag n j t e K).Reads}
    (h : Bend E B x g) (fr : Frequency b i j E t)
    (guard : Bridges m.p E (J+d) K)
    (st : Straight B f x) :
    ∃ y, Straight B g y ∧ Curve E B x y := by
  have dom : B.Dom g := by
    intro r hr
    apply (fr.drift d.val).zero
    intro s k le mark
    exact (h s k le mark _ (B.ann hr)).van_zero (st.zero (B.shift_ann hr k))
  have early r (hr : B.ok r) : (m.head_of_sag d J).see.go (g r) = 0 := by
    apply (fr.drift d.val).zero
    intro s k le mark
    have le' : d ≤ J+d := show d.val ≤ _ from le_add_of_nonneg_left J.2
    have u := (((m.head_of_sag d J).see.meet (g r)).symm.up (fr.route.clip_left le)).trans
      ((h s k le mark r hr).up (Reel.short le'))
    exact u.van (early_zero _ u.choose_spec.choose)
  obtain ⟨y,k⟩ := Straight.of_early dom early
  refine ⟨y,k,fun s u le mark r hr => ?_⟩
  obtain ⟨p,q⟩ := delay_clip (R := R) (n := n) fr.route le t J d 1
  have lt : J ≤ J+d := show J.val ≤ _ from le_add_of_nonneg_right d.2
  exact Meet.cancel p q (fr.route.clip_left le)
    ((fr.route.clip_right le guard).via (Reel.short lt))
    (((k.meet r hr).up (fr.route.clip_left le)).trans (h s u le mark _ hr))

lemma Curve.depth (h : Curve E B x y) (fr : Frequency b i j E t)
    {u v : Cut ℝ} (uJ : u ≤ J) (vK : v ≤ K)
    (guard : Bridges m.p E u v)
    (zero : ∀ r, B.ok r → (m.short vK).see.go (x r) = 0) :
    ∀ r, B.ok r → (m.short uJ).see.go (y r) = 0 := by
  intro r hr
  apply fr.zero
  intro s k le mark
  apply ((((m.short uJ).see.meet (y r)).symm.up (fr.route.clip_left le)).trans
    ((h s k le mark r hr).up (Reel.short uJ))).van
  exact Van.up ⟨_,zero _ (B.shift hr k)⟩ (fr.route.clip_right le guard)

/-- Two curves short at the rose-blue crossing location. -/
lemma Curve.cross (red : Curve E B x y) (fr : Frequency b i j E t)
    {D : Cut Seam} {H} {z : (R.win n i t H).RowVals}
    (blue : Curve D B z x)
    {a u : Cut ℝ} (cross : Cross b.forward E D a u)
    (aJ : a ≤ J) (uK : u ≤ K) (aH : a ≤ H)
    (r) (hr : B.ok r) :
    (m.short aJ).see.go (y r) = (m.short aH).see.go (z (r * b.turn)) := by
  apply fr.toLive.ext (fr.cross cross)
  rintro s le ⟨k,mark,v,kv,mv,arrive⟩
  have y' := ((m.short aJ).see.meet (y r)).up (fr.route.clip_left le)
  have z' := ((m.short aH).see.meet (z (r * b.turn))).up (fr.route.clip_left le)
  refine y'.symm.trans (((red s k le mark r hr).up (Reel.short aJ)).trans (Meet.trans ?_ z'))
  have t := blue v _ kv mv _ (B.shift hr k)
  rw [Matrix.mul_assoc, ← map_mul, mul_inv_rev, mul_inv_cancel_left] at t
  exact t.up ((Reel.short uK).via arrive)

variable {L H : Cut ℝ}

structure Whirl (b : m.Bind ℓ) (E D : Cut Seam) (K : Cut ℝ) (p : Pace L H J c) : Prop where
  cross : ∃ u ≤ K, Cross b.forward E D L u
  depth {u v : Cut ℝ} (hu : u ≤ J) (hv : v ≤ H) :
    c + u.val/2 ≤ v.val →
    ∃ w ≤ K, Bridges m.p E u w ∧ Bridges m.p D w v

lemma Whirl.rule {p : Pace L H J c} {D : Cut Seam} (tempo : Whirl b E D K p)
    (fr : Frequency b i j E t) (fd : Frequency b j i D t)
    {z : (R.win n i t H).Reads} {g : (R.sag n i t d J).Reads}
    (st : Straight B g y)
    (red : Curve E B x y) (blue : Curve D B z x) :
    Reel.Rule p 1 B z g := by
  have sag {u} (hu : u ≤ J) {r} (hr : B.ok r) :
      (m.sag_short d hu).see.go (g r) =
        (m.delay d le_rfl).see.go ((m.short hu).see.go (y r)) := by
    rw [← (st.meet r hr).as_go (m.delay d le_rfl).see,
      Node.Up.chain,Node.Up.chain]
  refine ⟨st.dom,fun r hr => ?_,?_⟩
  · obtain ⟨_,h,k⟩ := tempo.cross
    rw [sag p.span hr,red.cross fr blue k p.span h (p.span.trans p.give) r hr,
      Node.Up.chain,one_smul]
  · intro u v hu hv cost vanish r hr
    obtain ⟨_,hw,bw,bv⟩ := tempo.depth hu hv cost
    rw [sag hu hr,red.depth fr hu hw bw (blue.depth fd hw hv bv vanish) r hr,map_zero]

def Passage (R : Reel W b) (i j : W.I) (E : Cut Seam) (t : W.T)
    (e K : Cut ℝ) (c : ℝ) (d J : Cut ℝ) (cut : ℝ) : Prop :=
  ∀ x : (m.sag j t e K).col R (m.word j c), Wrote x →
    ∃ y : (m.sag i t d J).col R (m.word i cut), Wrote y ∧
      ∀ (n) (B : b.Lane) f, Straight B (recd (here n x)) f →
        ∃ g, Straight B (recd (here n y)) g ∧ Curve E B f g

lemma Whirl.roll {p : Pace L H J c} {D : Cut Seam} (tempo : Whirl b E D K p)
    (fr : Frequency b i j E t) (fd : Frequency b j i D t)
    {c' : ℝ} (red : Passage R i j E t e K c' d J cut)
    (blue : Passage R j i D t 0 H 0 e K c') :
    R.RollTo i t p cut := by
  refine ⟨d,1,one_ne_zero,fun z wz => ?_⟩
  obtain ⟨x,wx,first⟩ := blue _ ((m.delay 0 le_rfl).write wz)
  obtain ⟨y,wy,last⟩ := red _ wx
  refine ⟨y,wy,fun n B dom => ?_⟩
  obtain ⟨_,sx,h⟩ := first n B _ (Straight.delay 0 _ dom)
  obtain ⟨_,sy,k⟩ := last n B _ sx
  exact tempo.rule fr fd sy k h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
