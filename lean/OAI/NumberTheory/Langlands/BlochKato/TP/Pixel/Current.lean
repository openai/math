module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Pass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Pitch

/-!
# Pixel: fee splits in either direction

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Studio Scale Real  Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open scoped Slices
variable {I : ℕ → Type}


open Light TimeGroup

variable {F G : Profile K} {p q : Seam K} {v : Place ℚ} {i j k : ℕ}

lemma rings_contact (h : Contact v F G) : Rings F G v := by
  obtain ⟨x,rfl,a,b,u,w,m⟩ := h
  rcases x.rational.period_nonneg.eq_or_lt with e|e
  · exact .inl e.symm
  have t := x.hasPeriod.mem_grid ⟨_,m⟩
  rw [grid_pos e] at t
  obtain ⟨k,t⟩ := t
  change _ = -a.1.toAdd + b.1.toAdd at t
  exact .inr ⟨_,_,u,w,-k,by simp only [Int.cast_neg,neg_mul,t]; ring⟩

lemma Rings.of_dual (h : Rings F.dual G.dual v) : Rings F G v := by
  apply Or.imp_right _ h
  rintro ⟨_,_,a,b,k,e⟩
  exact ⟨_,_,dual_pos a,dual_pos b,-k,by simp [← e]; ring⟩

lemma Rings.to_seam (h : Rings F G v) (f : Print p F) (g : Print q G) : Rings p q v := by
  simpa only [Rings,f.eqn,g.eqn] using h

lemma Dry.dual (h : Dry F G) : Dry F.dual G.dual :=
  fun _ a b => h _ (dual_pos a) (dual_pos b)


variable (R : Rates K) [R.Valid] {l : LieQuotient K} {a : ℝ}

def postage (l : LieQuotient K) (a : ℝ) :=
  2 * (max 1 (R.price l) * (a^2)^6 * (2*a*(2*a*a)) * 1)

def AirReceipt (p q : Seam K) (i j k : ℕ) (c : ℝ) (y : Pin) : Prop :=
  0 ≤ y ∧ Pin.width y ≤ c ∧
  Eligible (seam i j p) (seam i j q) (mark k (Pole.pin K y)) ∧
  ∀ x : PinPoint, y x ≠ 0 → Rings p q x.rational

lemma air_receipt (ij : i ≠ j) (f : Print p F) (g : Print q G)
    (u : Bound l a a 1 F) (w : Bound l a a 1 G) (d : Dry F G)
    (h : k = i ∨ k = j) :
    ∃ y : Pin, AirReceipt p q i j k (postage R l a) y := by
  rcases h with rfl|rfl
  · obtain ⟨_,n,b,c,t⟩ := dry_bill R u.dual w.dual d.dual
    exact ⟨_,n,t,by simpa [Seam.seam_flip] using eligible_bill ij.symm f.dual g.dual d.dual n b,
      fun x z => (rings_contact (c x z)).of_dual.to_seam f g⟩
  · have e : a ≤ 2*a*a := by nlinarith [u.one_le]
    obtain ⟨_,n,b,c,t⟩ := dry_bill R (u.mono le_rfl e le_rfl) (w.mono le_rfl e le_rfl) d
    exact ⟨_,n,t,eligible_bill ij f g d n b, fun x z => (rings_contact (c x z)).to_seam f g⟩


lemma postage_qp {x : RowSeq I ℝ} (h : RowQP x) :
    RowQP (fun n i => postage R l (x n i)) := by
  have t := (RowQP.const 2).mul h
  exact (RowQP.const 2).mul
    ((((RowQP.const _).mul ((h.pow 2).pow 6)).mul (t.mul (t.mul h))).mul RowQP.one)

include R in
lemma air {p q : HS I K}
    (ij : i ≠ j) (pos : 0 ≤ p) (pos' : 0 ≤ q)
    (s : p.Short) (s' : q.Short) (d : p.Apart q) (h : k = i ∨ k = j) :
    ∃ t : HP I K, t.IsPin ∧
      HEligible (seam i j p) (seam i j q) (mark k t) ∧
      ∀ᶠ n in uf.f, ∀ r (x : PinPoint), (reps t n r).1 x ≠ 0 →
        Rings (reps p n r : Seam K) (reps q n r : Seam K) x.rational := by
  obtain ⟨l,u,w⟩ := ((allow_print pos s).and (allow_print pos' s')).exists
  obtain ⟨A,u,w⟩ := (u.and w).exists
  let m n (r : I n) := AirReceipt (reps p n r) (reps q n r) i j k (postage R l (A n))
  let y n r := Classical.epsilon (m n r)

  have ok : ∀ᶠ n in uf.f, ∀ r, m n r (y n r) := by
    filter_upwards [u,w,d] with n u w d r
    obtain ⟨_,f,t⟩ := u r
    obtain ⟨_,g,v⟩ := w r
    refine Classical.epsilon_spec (air_receipt R ij f g t v ?_ h)
    intro z
    rw [f.eqn,g.eqn]
    intro a b
    apply not_le.mpr (zero_lt_one (α := ℝ))
    simpa using d r a.ne' b.ne'
  have fit : PoleFit (fun n r => Pole.pin K (y n r)) := by
    refine PoleFit.of_nonneg ?_
      ((postage_qp (l:=l) R A.rows).of_abs_le ?_)
    · filter_upwards [ok] with n h r
      exact (Pole.pin_nonneg _).mpr (h r).1
    · filter_upwards [ok] with n h r
      simpa [abs_of_nonneg (Pin.width_nonneg (h r).1)] using (h r).2.1
  refine ⟨HP.mk _ fit,?_,?_,?_⟩
  · ultra [ok] with n o r
    exact ⟨(Pole.pin_nonneg _).mpr (o r).1,rfl⟩
  · ultra [ok] with n o r
    exact (o r).2.2.1
  · filter_upwards [ok, ((draw _).eq (HP.draw_mk _ fit)).mp rfl] with n o e r
    rw [e]
    exact (o r).2.2.2

include R in
theorem voyageAPI [HaveSpray] : VoyageAPI K where
  pass := pass
  air a b c d e f _ := air R a b c d e f

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
