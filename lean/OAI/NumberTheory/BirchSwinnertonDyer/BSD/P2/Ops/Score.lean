module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Dime


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Compression MvPolynomial

variable {I K : Type} [Fintype K] {P : K → Pencil} {z : Ribbon}

structure Correction (P : K → Pencil) where
  lhs : Twist P
  rhs : Twist P
  clears : lhs.Clears rhs

/-- Additional letter names on a single axis. -/
inductive Verse (P : K → Pencil) where
  | principal (x : TSec P) (r : ℚ≥0)
  | unit (c : Correction P) (inverse : Bool)
  | residual (a : Chord P) (j : Fin a.m)

def Verse.shift : Verse P → Box (Option K)
  | .principal x r => x.box r
  | .unit .. => 0
  | .residual a j => a.sharp j

structure Prelude (P : K → Pencil) (I : Type) (z : Ribbon) where
  base : Presentation (Coord I K)
  tone : Signal z base
  quiet (j) : base.Relates {j} (X (tone.signal j 0)) 1

namespace Prelude
variable (p : Prelude P I z)

abbrev Letter := p.base.Letter ⊕ (I × Verse P)

abbrev Poly := MvPolynomial p.Letter ℚ

def shift : p.Letter → Box (Coord I K) :=
  Sum.elim p.base.shift fun x => onAxis x.1 x.2.shift

def soft : Set p.Letter :=
  Sum.elim (· ∈ p.tone.soft) (fun _ => True)

def old : p.base.Letter ↪ p.Letter :=
  ⟨Sum.inl,Sum.inl_injective⟩

variable (i : I)

def verse (v : Verse P) : p.Poly := X (.inr (i,v))
def prin (x : TSec P) (r : ℚ≥0) := p.verse i (.principal x r)

def signal (j : Coord I K) (x : Extent z (slotKind j)) : p.Poly :=
  X (p.old (p.tone.signal j x))

inductive Law : p.Poly → p.Poly → Prop where
  | clear (c : Correction P) :
      Law (c.lhs.mult (p.prin i)) (c.rhs.mult (p.prin i) * p.verse i (.unit c false))
  | unit (c : Correction P) :
      Law (p.verse i (.unit c false) * p.verse i (.unit c true)) 1
  | add (a : Chord P) :
      Law (p.prin i a.x a.r)
        (∑ j, p.prin i a.u (a.left j) * p.prin i a.v (a.right j) * p.verse i (.residual a j))
  | zero (x) : Law (p.prin i x 0) 1
  | scalar {b : Qbar} (hb : IsIntegral ℤ b) (h0 : b ≠ 0) (r : ℚ≥0) :
      Law (p.prin i (.scalar P hb h0) r) (p.signal (i,none) (.ordinary ((r:ℝ) • Pole.growth b)))
  | monomial (x y : K → ℕ) (r) (s : Finset K) (hs : ∀ k ∉ s, x k = 0) :
      Law (p.prin i (.monomial P x y) r)
        (∏ k ∈ s, p.signal (i,some k)
          (.bar ((r:ℝ) * (P k).deg * x k) ((r:ℝ) * (P k).deg * x k)))

structure Line where
  axis : I
  lhs : p.Poly
  rhs : p.Poly
  law : p.Law axis lhs rhs

open Classical

abbrev score : Presentation (Coord I K) where
  Letter := p.Letter
  shift := p.shift
  EqIdx := p.base.EqIdx ⊕ p.Line
  uses := Sum.elim (fun e => (p.base.uses e).map p.old) (fun e => e.lhs.vars ∪ e.rhs.vars)
  rel := Sum.elim (fun e => rename p.old (p.base.rel e)) (fun e => e.lhs - e.rhs)
  vars := by
    rintro (e|e)
    · change (rename _ _).vars ⊆ _
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_vars_rename _ _ hx
      exact Finset.mem_map.mpr ⟨_,p.base.vars _ hb,rfl⟩
    · change (e.lhs - e.rhs).vars ⊆ _
      rw [sub_eq_add_neg]
      exact (vars_add_subset _ _).trans (by simp)

def soloRing : Subsemiring p.Poly where
  carrier := {f | ∀ l ∈ f.vars, l ∈ p.soft ∧ p.score.Live (axis i) l}
  zero_mem' _ h := by simp at h
  one_mem' _ h := by simp at h
  add_mem' a b _ h := (Finset.mem_union.mp (vars_add_subset _ _ h)).elim (a _) (b _)
  mul_mem' a b _ h := (Finset.mem_union.mp (vars_mul _ _ h)).elim (a _) (b _)

lemma verse_solo (v) : p.verse i v ∈ p.soloRing i := by
  intro l h
  simp [verse] at h
  subst l
  refine ⟨trivial,fun j hj => onAxis_other fun e => hj (mem_axis.mpr e)⟩

lemma signal_solo (k x) : p.signal (i,k) x ∈ p.soloRing i := by
  intro l h
  simp [signal] at h
  subst l
  exact ⟨p.tone.soft_signal ..,p.tone.arithmetic.live_signal (mem_axis.mpr rfl) x⟩

lemma twist_solo (t : Twist P) : t.mult (p.prin i) ∈ p.soloRing i := by
  induction t using Twist.induction with
  | zero => simp
  | step t x r ih =>
    rw [Twist.mult_add,Twist.mult_twist]
    exact mul_mem ih (p.verse_solo i _)

lemma Law.solo {p : Prelude P I z} {i x y} (h : p.Law i x y) :
    x ∈ p.soloRing i ∧ y ∈ p.soloRing i := by
  cases h with
  | clear => exact ⟨p.twist_solo i _, mul_mem (p.twist_solo i _) (p.verse_solo i _)⟩
  | unit => exact ⟨mul_mem (p.verse_solo i _) (p.verse_solo i _), one_mem _⟩
  | add => exact ⟨p.verse_solo i _, sum_mem fun _ _ => mul_mem
      (mul_mem (p.verse_solo i _) (p.verse_solo i _)) (p.verse_solo i _)⟩
  | zero => exact ⟨p.verse_solo i _, one_mem _⟩
  | scalar => exact ⟨p.verse_solo i _, p.signal_solo i _ _⟩
  | monomial => exact ⟨p.verse_solo i _, prod_mem fun _ _ => p.signal_solo i _ _⟩

lemma used {e : p.Line} {l : p.Letter} (h : l ∈ p.score.uses (.inr e)) :
    l ∈ p.soft ∧ p.score.Live (axis e.axis) l :=
  (Finset.mem_union.mp h).elim (e.law.solo.1 _) (e.law.solo.2 _)

lemma relates {i x y} (h : p.Law i x y) : p.score.Relates (axis i) x y :=
  ⟨.inr ⟨i,x,y,h⟩,fun _ h => (p.used h).2,rfl⟩


variable {D : Finset (Coord I K)}

lemma old_live {e} (h : p.base.EqLive D e) :
    p.score.EqLive D (.inl e) := by
  intro l hl
  obtain ⟨_,hx,rfl⟩ := Finset.mem_map.mp hl
  exact h _ hx

lemma old_relates {x y} (h : p.base.Relates D x y) :
    p.score.Relates D (rename p.old x) (rename p.old y) := by
  obtain ⟨e,h,eq⟩ := h
  exact ⟨.inl e,p.old_live h,by rw [← map_sub,← eq]; rfl⟩

def kanon : Signal z p.score where
  soft := p.soft
  signal j x := p.old (p.tone.signal j x)
  soft_signal _ _ := p.tone.soft_signal ..
  signal_center _ _ := by rw [p.tone.signal_center]
  shift_signal _ _ := p.tone.shift_signal ..
  relates_home i := by simpa using p.old_relates (p.quiet (i,none))
  relates_addition i x y := by
    obtain ⟨u,h,v,k,hu,hv,e,a⟩ := p.tone.relates_addition i x y
    exact ⟨p.old u,h,p.old v,k,hu,hv, by simpa using p.old_relates e,
      by simpa using p.old_relates a⟩
  relates_inverse i k t := by
    obtain ⟨u,h,hu,e⟩ := p.tone.relates_inverse i k t
    exact ⟨p.old u,h,hu,by simpa using p.old_relates e⟩

lemma silence (j) :
    p.score.Relates {j} (X (p.kanon.signal j 0)) 1 := by
  simpa using! p.old_relates (p.quiet j)

section
variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L]

def backward (m : Model p.score D A L) : Model p.base D A L where
  toBoard := m.toBoard
  eval := m.eval.comp (rename p.old).toRingHom
  eval_rel h := m.eval_rel (p.old_live h)
  bounds_X {l} h := by
    change m.Bounds (m.eval (rename p.old (X l))) _
    rw [rename_X]
    exact m.bounds_X (l:=p.old l) h

lemma dial_backward (m : Model p.score D A L) :
    p.tone.dial (p.backward m) = p.kanon.dial m := by
  dsimp only [Signal.dial, Arithmetic.dial, backward]
  congr 1
  funext j x
  change m.eval (rename p.old (X _)) = _
  rw [rename_X]; rfl

end

lemma unit_shift (c a) : p.score.shift (.inr (i,.unit c a)) = 0 := by
  change onAxis i 0 = _
  simp

lemma correction {t u : Twist P} (h : t.Clears u) :
    p.score.ModUnit (axis i) (t.mult (p.prin i)) (u.mult (p.prin i)) :=
  let c : Correction P := ⟨t,u,h⟩
  ⟨_,_,p.unit_shift i c false,p.unit_shift i c true,p.relates (.unit _),p.relates (.clear c)⟩

def letter (x : TSec P) (r : ℚ) : p.score.Letter :=
  .inr (i,.principal x r.toNNRat)

lemma tag (x : TSec P) (r : ℚ≥0) :
    X (p.letter i x r) = p.prin i x r := by
  simp [letter,prin,verse]

lemma fee (x : TSec P) (r : ℚ) :
    p.score.shift (p.letter i x r) =
      onAxis i (charge ((r:ℝ) * x.height) (x.widths r)) := by
  change onAxis i (x.box r.toNNRat) = _
  rcases le_total 0 r with hr|hr
  · lift r to ℚ≥0 using hr
    simp [TSec.box]
  rw [Rat.toNNRat_of_nonpos hr]
  have h : (r:ℝ) ≤ 0 := by exact_mod_cast hr
  congr 1
  funext k
  have e {w : ℝ} (hw : 0 ≤ w) : 0 = seg 0 (r*w) := by
    ext <;> simp [mul_nonpos_of_nonpos_of_nonneg h hw]
  cases k
  · simp [TSec.box]
    exact e x.height_nonneg
  · simp [TSec.box,TSec.widths]
    exact e (Nat.cast_nonneg _)

lemma melodic : Melodic p.score p.letter := by
  intro i σ u v e r hr n S hc
  lift r to ℚ≥0 using hr.le
  let a : Chord P := ⟨σ,u,v,e,r,hr,n,S,hc⟩
  refine ⟨fun j => .inr (i,.residual a j),?_,fun _ => rfl⟩
  have l (j) : (r:ℚ) * (S j).a = a.left j := by simp [a,Chord.left]
  have g (j) : (r:ℚ) * (S j).b = a.right j := by simp [a,Chord.right]
  simp_rw [l,g,p.tag]
  exact p.relates (.add a)

lemma mono_one (r) : p.score.Relates (axis i) (p.prin i 1 r) 1 := by
  simpa using p.relates (i:=i) (.monomial 0 0 r ∅ (by simp))

lemma mono_X (k r) : p.score.Relates (axis i)
    (p.prin i (.X P k) r)
    (p.signal (i,some k) (.bar ((r:ℝ) * (P k).deg) ((r:ℝ) * (P k).deg))) := by
  simpa [TSec.monomial_eq,Pi.single_apply] using p.relates (i:=i)
    (.monomial (Pi.single k 1) 0 r {k} (by simp [Pi.single_apply]))

lemma mono_Y (k r) : p.score.Relates (axis i) (p.prin i (.Y P k) r) 1 := by
  simpa [TSec.monomial_eq,Pi.single_apply] using p.relates (i:=i)
    (.monomial 0 (Pi.single k 1) r ∅ (by simp))

def teich : Teich p.score P where
  toArithmetic := p.kanon.arithmetic
  height := TSec.height
  height_nonneg := TSec.height_nonneg
  principal := p.letter
  shift_principal := p.fee
  relates_zero i σ := p.relates (.zero σ)
  relates_add i σ {r s} hr hs := by
    lift r to ℚ≥0 using hr
    lift s to ℚ≥0 using hs
    rw [← NNRat.coe_add, p.tag,p.tag,p.tag]
    simpa using p.correction i (.twist_add σ r s)
  relates_one i {r} hr := by
    lift r to ℚ≥0 using hr
    rw [p.tag]; exact p.mono_one i r
  relates_mul i σ υ {r} hr := by
    lift r to ℚ≥0 using hr
    rw [p.tag,p.tag,p.tag]
    simpa using p.correction i (.twist_mul σ υ r)
  relates_X i k {r} hr := by
    lift r to ℚ≥0 using hr
    rw [p.tag]
    push_cast
    exact p.mono_X i k r
  relates_Y i k {r} hr := by
    lift r to ℚ≥0 using hr
    rw [p.tag]; exact p.mono_Y i k r
  relates_scalar i {_} ha h0 {r} hr := by
    lift r to ℚ≥0 using hr
    rw [p.tag]
    push_cast
    exact p.relates (.scalar ha h0 r)
  relates_split := p.melodic.speech

lemma harmonic : p.teich.Harmonic := ⟨rfl,p.melodic⟩

end Prelude
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
