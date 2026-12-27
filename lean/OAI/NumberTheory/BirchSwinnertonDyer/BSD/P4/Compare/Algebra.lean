module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Vertical


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Preadditive Limits
open BSD.P3.Paired BSD.P4.Rec

namespace BSD.P4.Compare

variable {C : Type*} [Category C] [Preadditive C]
variable {R : Stack C} {r : Reactor R} {V : Vertical r}

/-- A chain extension of residues across Betti expansion.
`t` is the output truncation, `s` the input stage. -/
structure Bridge (V : Vertical r) where
  G (t : ℝ) (i : ℤ) : V.B i ⟶ (R.slot t).term i
  expand {s} (h : V.start ≤ s) t i :
    V.inc s i ≫ G t i = V.F s i ≫ R.slide s t i
  project {s t} (h : s ≤ t) i :
    G t i ≫ R.slide t s i = G s i
  chain t i : G t i ≫ r.d t i = V.dB i ≫ G t (i+1)

namespace Bridge

attribute [reassoc] expand project chain

variable (B : Bridge V)

/-- Residue projection from the vertical quotient. -/
def π (t : ℝ) (i : ℤ) : V.slot.term i ⟶ (R.slot t).term i :=
  V.descend V.start (-B.G t i) (R.slide V.start t i)


@[reassoc]
lemma qB_π (t : ℝ) (i : ℤ) :
    V.qB i ≫ B.π t i = -B.G t i :=
  V.qB_descend le_rfl _ _ (by rw [comp_neg, neg_neg, expand _ le_rfl])

@[reassoc]
lemma qR_π (s t : ℝ) (i : ℤ) :
    V.qR s i ≫ B.π t i = R.slide s t i := by
  suffices hi : ∀ s, V.start ≤ s → V.qR s i ≫ B.π t i = R.slide s t i by
    rw [← V.slide_qR (le_max_left s V.start),assoc,hi _ (le_max_right ..),
      R.slide_comp ((min_le_left ..).trans (le_max_left ..))]
  intro a ha
  have he : B.π t i = V.descend a (-B.G t i) (R.slide a t i) := by
    rw [π,Vertical.descend,Vertical.descend,R.slide_id,id_comp,
      R.slide_comp ((min_le_left ..).trans ha)]
  rw [he,V.qR_descend ha]
  rw [comp_neg, neg_neg, expand _ ha]

@[reassoc]
lemma π_slide {s t} (h : s ≤ t) (i : ℤ) :
    B.π t i ≫ R.slide t s i = B.π s i := by
  apply V.ext
  · rw [qB_π_assoc, qB_π, neg_comp, project _ h]
  · rw [qR_π_assoc,qR_π,R.slide_comp ((min_le_right ..).trans h)]

@[reassoc]
lemma d_π (t : ℝ) (i : ℤ) :
    V.d i ≫ B.π t (i+1) = B.π t i ≫ r.d t i := by
  apply V.ext
  · rw [V.qB_d_assoc,qB_π,qB_π_assoc,neg_comp,comp_neg,chain]
  · rw [V.qR_d_assoc le_rfl,Vertical.dq,assoc,qR_π,qR_π_assoc,r.jump_slide V.base_le le_rfl]
    rfl

/-- Evaluating projection on a representative.
In particular a mark represented via `b` alone will be read via `−G`. -/
lemma rep_π {W : C} {s} (b : W ⟶ V.B 1) (a : W ⟶ (R.slot s).term 1) (t : ℝ) :
    (b ≫ V.qB 1 + a ≫ V.qR s 1) ≫ B.π t 1 =
      a ≫ R.slide s t 1 - b ≫ B.G t 1 := by
  rw [add_comp, assoc, assoc, qB_π, qR_π, comp_neg, add_comm, sub_eq_add_neg]

/-! ## Split kernel and high-frequency maps -/

def shear (i : ℤ) : V.P i ⟶ (R.slot V.start).term i :=
  (V.seg i).inr ≫ B.G V.start i

def frame (i : ℤ) : SumFrame (V.P i) ((R.slot V.start).term i) (V.slot.term i) :=
  ((V.rep i).swap.shear (B.shear i)).swap

lemma snd (i : ℤ) : (B.frame i).snd = B.π V.start i := by
  apply (V.rep i).hom_ext'
  · change _ ≫ ((V.rep i).snd - (V.rep i).fst ≫ _) = _
    simp [shear,π,Vertical.descend]
  · change _ ≫ ((V.rep i).snd - (V.rep i).fst ≫ _) = _
    simp [π,Vertical.descend]


def d (i : ℤ) : V.P i ⟶ V.P (i+1) :=
  (B.frame i).inl ≫ V.d i ≫ (B.frame (i+1)).fst

@[reassoc]
lemma d_inl (i : ℤ) :
    B.d i ≫ (B.frame (i+1)).inl = (B.frame i).inl ≫ V.d i := by
  apply (B.frame (i+1)).hom_ext
  · simp [d]
  · rw [assoc, SumFrame.inl_snd, comp_zero, assoc, snd, d_π, ← snd,
        SumFrame.inl_snd_assoc, zero_comp]

lemma sq (i : ℤ) : B.d i ≫ B.d (i+1) = 0 := by
  change _ ≫ (B.frame _).inl ≫ V.d (i+1) ≫ (B.frame _).fst = _
  rw [d_inl_assoc, V.sq_assoc, zero_comp, comp_zero]

/-- Betti residues in grades strictly above the starting stage. -/
def high (t : ℝ) (i : ℤ) : V.B i ⟶ (R.slot t).term i :=
  B.G t i - B.G V.start i ≫ R.slide V.start t i

/-- Port residues in the same grades. -/
def read (t : ℝ) (i : ℤ) : V.P i ⟶ (R.slot t).term i :=
  (V.seg i).inr ≫ B.high t i

lemma read_start (i : ℤ) : B.read V.start i = 0 := by simp [read,high]

lemma read_eq (t : ℝ) (i : ℤ) :
    B.read t i = -((B.frame i).inl ≫ B.π t i) := by
  change _ = -(((V.rep i).inl + B.shear i ≫ (V.rep i).inr) ≫ _)
  simp [shear,read,high,π,Vertical.descend,sub_eq_add_neg,add_comm]


@[reassoc]
lemma read_slide {s t} (h : s ≤ t) (i : ℤ) :
    B.read t i ≫ R.slide t s i = B.read s i := by
  simp only [read_eq, neg_comp, assoc, B.π_slide h]

@[reassoc]
lemma read_d (t : ℝ) (i : ℤ) :
    B.read t i ≫ r.d t i = B.d i ≫ B.read t (i+1) := by
  rw [read_eq,read_eq,neg_comp,comp_neg,d_inl_assoc,d_π,assoc]

/-! ## β is a chain map

It is enough to check this at a high enough stage, modulo its compact
expansions. Indeed, when there is no residue in high grades on
the representatives, map those representatives into the vertical
quotient by adding the starting residue correction. Then the residue
class of the compact term is exactly the corresponding commutator. -/

def put (i : ℤ) : V.B i ⟶ V.slot.term i :=
  V.qB i + B.G V.start i ≫ V.qR V.start i

@[reassoc]
lemma snd_put (i : ℤ) :
    (V.seg i).snd ≫ (B.frame i).inl = B.put i := by
  apply (V.seg i).hom_ext'
  · rw [SumFrame.inl_snd_assoc, zero_comp, V.seg_inc, put, comp_add, V.inc_qB,
      B.expand_assoc le_rfl]
    simp [V.qR_start]
  · rw [SumFrame.inr_snd_assoc, put, comp_add, V.inr_qB, V.qR_start, ← assoc]
    rfl


@[reassoc]
lemma snd_read (t : ℝ) (i : ℤ) :
    (V.seg i).snd ≫ B.read t i = B.high t i := by
  rw [read_eq, comp_neg, snd_put_assoc, put]
  simp [qB_π,qR_π,high,sub_eq_add_neg,add_comm]

lemma chain_of_high {W : C} {i : ℤ} (b : W ⟶ V.B i) (c : W ⟶ V.B (i+1))
    {s} (hs : V.start + R.gain ≤ s)
    (x : W ⟶ V.X s (i+1))
    (hx : x ≫ V.inc s (i+1) = b ≫ V.dB i - c)
    (hb : b ≫ B.high s i = 0)
    (hc : c ≫ B.high s (i+1) = 0) :
    b ≫ (V.seg i).snd ≫ B.d i = c ≫ (V.seg (i+1)).snd := by
  suffices e : b ≫ B.put i ≫ V.d i = c ≫ B.put (i+1) by
    rw [d,snd_put_assoc,reassoc_of% e, ← snd_put]
    simp
  rw [high,comp_sub,sub_eq_zero] at hb hc
  have h : V.start ≤ s := (le_add_of_nonneg_right R.gain_nonneg).trans hs
  have hF : x ≫ V.F s (i+1) =
      b ≫ B.G V.start i ≫ r.jump V.start s i -
      c ≫ B.G V.start (i+1) ≫ R.slide V.start s (i+1) := by
    rw [Reactor.jump, ← reassoc_of% hb, chain, ← hc, ← assoc b, ← sub_comp, ← hx,
        assoc, B.expand h, R.slide_id, comp_id]
  have hz : x ≫ V.inc s (i+1) ≫ V.qB (i+1) + x ≫ V.F s (i+1) ≫ V.qR s (i+1) = 0 := by
    simp [V.F_qR h]
  rw [reassoc_of% hx, reassoc_of% hF, sub_comp,sub_comp,sub_add_sub_comm,
      sub_eq_zero] at hz
  rw [put,put,add_comp,comp_add,assoc,V.qB_d,V.qR_d_at V.base_le hs]
  simpa [V.slide_qR h] using hz

end Bridge

/-- Terminology for one minus pivot. -/
def turn (K : Pair C ℤ) (i : ℤ) : End (K.R i) :=
  𝟙 _ - K.blocks.p i

@[reassoc]
lemma turn_comm {K L : Pair C ℤ} (f : K ⟶ L) (i : ℤ) :
    turn K i ≫ f.f i = f.f i ≫ turn L i := by
  change (𝟙 _ - K.blocks.p i) ≫ _ = _ ≫ (𝟙 _ - L.blocks.p i)
  simp [f.comm.p]

@[reassoc]
lemma turn_pow_comm {K L : Pair C ℤ} (f : K ⟶ L) (i : ℤ) (k : ℕ) :
    ((turn K i) ^ k) ≫ f.f i = f.f i ≫ ((turn L i) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, assoc, ih, turn_comm_assoc]

/-- Pairs of lanes summing into prescribed terms. -/
structure Seats (P : ℤ → C) where
  lane : ℤ → C
  sum (i : ℤ) : SumFrame (lane (i-1)) (lane i) (P i)

abbrev Seats.slots {P : ℤ → C} (S : Seats P) : Slots C where
  lane := S.lane
  sum i := (S.sum i).bin

abbrev seats (X : Slots C) : Seats X.term where
  lane := X.lane
  sum i := (X.sum i).fixed

namespace Bridge

variable (B : Bridge V) (S : Seats V.P)

@[instance_reducible]
def kernel : Pair C ℤ := S.slots.pair B.d B.sq

lemma kernel_d (i : ℤ) : (B.kernel S).blocks.d S.slots.sum i = B.d i :=
  Slots.pair_d ..


def gapMap (t : ℝ) (g : ∀ i, S.lane i ⟶ (R.slot t).lane i)
    (e : ∀ i, S.slots.dia (R.slot t) g i = B.read t i) :
    B.kernel S ⟶ r.pair t where
  f := g
  comm := by
    rw [inter_iff _ _ _ S.slots.sum (R.slot t).sum]
    intro i
    rw [kernel_d,r.pair_d]
    simpa only [← e] using! B.read_d t i

/-- If the high grades are lane-diagonal step readings, powers have a gap
growing by at least one per iteration. -/
lemma gap {t} (ht : V.start ≤ t) (g : ∀ i, S.lane i ⟶ (R.slot t).lane i)
    (e : ∀ i, S.slots.dia (R.slot t) g i = B.read t i)
    (i : ℤ) (k : ℕ) (h : t ≤ V.start + k) :
    (turn (B.kernel S) i ^ k) ≫ g i = 0 := by
  refine (turn_pow_comm (B.gapMap S t g e) i k).trans ?_
  suffices ∀ a ≤ t, a ≤ V.start + k →
      (g i ≫ (r.turn t i ^ k)) ≫ R.move t a i = 0 by
    simpa only [R.move_id,comp_id] using! this t le_rfl h
  clear h
  induction k with
  | zero =>
    intro a ha h
    simp at h
    have z : B.read t i ≫ R.slide t a i = 0 := by
      rw [← R.slide_comp ((min_le_right ..).trans h), B.read_slide_assoc ht,
          B.read_start, zero_comp]
    rw [← e,Stack.slide,Slots.dia_dia] at z
    simpa using! (S.slots.sum i).inr ≫= z =≫ ((R.slot a).sum i).snd
  | succ k ih =>
    intro a ha h
    rw [pow_succ',End.mul_def, ← assoc, assoc]
    have l : a - 1 ≤ a := sub_le_self _ zero_le_one
    apply r.turn_gap_zero l (by linarith only) ha
    apply ih _ (l.trans ha)
    rw [sub_le_iff_le_add,add_assoc]
    simpa using h

end Bridge
end BSD.P4.Compare

end OAI.NumberTheory.BirchSwinnertonDyer
