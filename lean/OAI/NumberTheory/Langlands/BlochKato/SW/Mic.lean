module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Factor
public import OAI.NumberTheory.Langlands.BlochKato.BlowUp

/-!
# Hearing raw signals

A row is vocal if it wires a reading row (on marker coordinates)
such that changes in signal + reading are hot. On rows supported
by cold columns, the factorization of response deficit maps these
vocal rows to matrices, the sounds heard by that response. This relation
is additive and channel-compatible. It is a function of signal alone
(where defined); indeed the zero signal makes the marker row itself
hot and forces silence.

A microphone has a row test for its signal and a cold column covering
the dual. Thus all microphone sounds are heard.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Probability.Langlands

open Cal _root_.Matrix Filter
open scoped ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} [NeZero n]
  {W : Wave B} {p : Nat.Primes} {m : Type} [Fintype m]

abbrev Wave.width (W : Wave B) (z : W.Ω p) := W.k z.1
abbrev RayNoise (W : Wave B) (p : Nat.Primes) (m : Type) :=
  Noise B (W.width (p:=p)) m

/-- Combined physical reading. -/
def listen (f : W.Song p)
    (v : WordMat B (W.width (p:=p)) (Sq n) m)
    (z : W.Ω p) (x : Packet B m (W.k z.1)) :=
  blowUp n (f z) *ᵥ x.1 + v z *ᵥ x.2

def Vocal (P : Panel B m) (w : W.Dot p) (t : RayNoise W p m) (b : ℝ)
    (j : Bool) (f : W.Song p) (U : Matrix (Sq n) m ℂ) : Prop :=
  ∃ v, P.Row (W.circuit w) (raw B j) v U ∧ Hot w.f t b (listen f v)

/-- `U` is the row after dividing by the clearing factor `c`. The column
may have another factor `s`. -/
structure Mic (P : Panel B m) (w : W.Dot p) (t : RayNoise W p m) (b : ℝ)
    (j : Bool) (f : W.Song p) (c : ℕ) (U : Matrix (Sq n) m ℂ) : Prop where
  row : Vocal P w t b j f ((c : ℝ) • U)
  col : ∃ v, ∃ s : ℝ, s ≠ 0 ∧
    P.Col (W.circuit w) (raw B j) v (s • Uᴴ) ∧ Cold w.f t b v

variable {P : Panel B m} {w : W.Dot p} {t : RayNoise W p m} {b : ℝ}
  {j : Bool} {f g : W.Song p} {U V : Matrix (Sq n) m ℂ}

namespace Vocal

lemma congr (h : Vocal P w t b j f U) (e : ∀ᶠ z in w.f, f z = g z) :
    Vocal P w t b j g U := by
  obtain ⟨v,h,k⟩ := h
  refine ⟨_, h, fun a ha => ?_⟩
  filter_upwards [e,k a ha] with z ez hz
  simpa only [listen, ez] using hz

lemma add (h : Vocal P w t b j f U) (e : Vocal P w t b j g V) :
    Vocal P w t b j (f + g) (U + V) := by
  obtain ⟨v,h,k⟩ := h
  obtain ⟨r,e,l⟩ := e
  refine ⟨_, h.add e, fun a ha => ?_⟩
  filter_upwards [k a ha,l a ha] with z hf hg x y
  have q (x) : listen (f + g) (fun z => v z + r z) z x =
      listen f v z x + listen g r z x := by
    rw [listen, Pi.add_apply, blowUp_add, add_mulVec, add_mulVec, add_add_add_comm]; rfl
  intro ne
  by_cases h : listen f v z x = listen f v z y
  · exact hg x y fun e => ne (by rw [q, q, h, e])
  · exact hf x y h

lemma mul (h : Vocal P w t b j f U) {A M j'} (k : Channel w j j' A M) :
    Vocal P w t b j' (fun z => A z * f z) (M * U) := by
  obtain ⟨v,h,e⟩ := h
  refine ⟨_, h.mul k, fun a ha => ?_⟩
  filter_upwards [e a ha] with z hf x y
  have q (x) : listen (fun z => A z * f z) (fun z => opPin (A z) * v z) z x =
      opPin (A z) *ᵥ listen f v z x := by
    rw [listen, listen, blowUp_mul, mulVec_add, mulVec_mulVec, mulVec_mulVec]; rfl
  exact fun ne => hf _ _ (fun e => ne (by rw [q, q, e]))

lemma neg (h : Vocal P w t b j f U) : Vocal P w t b j (-f) (-U) := by
  have c : Channel w j j (fun _ => -1) (-1) := by
    let C := W.circuit w
    exact C.congr (C.neg (C.id _)) (.of_forall fun z => by
      simp only [Pi.one_apply]
      rw [← neg_one_smul (W.word z) (1 : Matrix (Fin n) (Fin n) _),
        opPin_smul, opPin_one, neg_one_smul]) rfl
  simpa using! h.mul c

lemma sub (h : Vocal P w t b j f U) (e : Vocal P w t b j g V) :
    Vocal P w t b j (f - g) (U - V) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add e.neg

end Vocal

lemma Mic.fixed {Δ : Matrix m m ℂ} {c}
    (h : Mic P w t b j f c U) (A : Factor P (W.circuit w) t b Δ) :
    U * A.F = U := by
  obtain ⟨_,s,hs,h,k⟩ := h.col
  have e := A.fixes h k
  exact smul_right_injective _ hs (by simpa using e)

variable [DecidableEq m] {R : Herm m} {d : ℝ}

private lemma silent
    (l : Monitor P (W.circuit w) t R) (hd : 0 ≤ d)
    (A : Factor P (W.circuit w) t b (d • (b • 1 - R.val)))
    (h : Vocal P w t b j 0 U) (e : U * A.F = U) :
    U * A.L = 0 := by
  obtain ⟨v,h,hv⟩ := h
  have k := (l.hot h (b:=b) (by simpa [Hot,listen] using hv)).smul hd
  have g : ‖U * A.L‖^2 ≤ 0 := by
    rw [← tr_right_adj, ← A.cut_eq e e, ← neg_nonneg, ← tr_neg]
    have : (-cut U (d • (b • 1 - R.val)) U).PosSemidef := by
      rwa [← cut_neg_mid, ← smul_neg, neg_sub, cut_smul_mid]
    exact (Complex.nonneg_iff.mp this.trace_nonneg).1
  simpa using (sq_eq_zero_iff.mp (le_antisymm g (sq_nonneg _)))

/-- A response recorder at threshold b with scaled deficit Δ. -/
structure Plays (P : Panel B m) (w : W.Dot p) (t : RayNoise W p m)
    (b : ℝ) (Δ : Matrix m m ℂ) (A : Audio w m) (L : Matrix m m ℂ) : Prop where
  hear {j f c U} : Mic P w t b j f c U → A j f (c • (U * L))
  deficit {j f c U i g a V} :
    Mic P w t b j f c U → Mic P w t b i g a V → cut U Δ V = U * L * (V * L)ᴴ

theorem Monitor.audio
    (l : Monitor P (W.circuit w) t R) (hd : 0 ≤ d)
    (h : SoftTriangle w.f t) (hb : 0 ≤ b) :
    ∃ A L, Plays P w t b (d • (b • 1 - R.val)) A L := by
  obtain ⟨a⟩ := l.factor h hb hd
  let A : Audio w m := {
    plays := fun j f σ => ∃ X, Vocal P w t b j f X ∧ X * a.F = X ∧ X * a.L = σ
    congr := by
      rintro _ _ _ _ _ ⟨X,h,e,rfl⟩ he rfl; exact ⟨_,h.congr he,e,rfl⟩
    unique := by
      rintro j' _ _ _ ⟨X,h,e,rfl⟩ ⟨Y,i,q,rfl⟩
      rw [← sub_eq_zero, ← Matrix.sub_mul]
      apply silent l hd a (j:=j') (by simpa using h.sub i)
      rw [Matrix.sub_mul,e,q]
    sub := by
      rintro _ _ _ _ _ ⟨X,h,e,rfl⟩ ⟨Y,i,q,rfl⟩
      exact ⟨_,h.sub i,by rw [Matrix.sub_mul,e,q],Matrix.sub_mul ..⟩
    add := by
      rintro _ _ _ _ _ ⟨X,h,e,rfl⟩ ⟨Y,i,q,rfl⟩
      exact ⟨_,h.add i,by rw [Matrix.add_mul,e,q],Matrix.add_mul ..⟩
    mul := by
      rintro _ _ _ _ _ _ hc ⟨X,h,e,rfl⟩
      exact ⟨_,h.mul hc,by rw [Matrix.mul_assoc,e],Matrix.mul_assoc ..⟩
  }
  refine ⟨A,a.L,?_,fun h k => a.cut_eq (h.fixed a) (k.fixed a)⟩
  intro j f c U h
  exact ⟨_,h.row,by rw [Matrix.smul_mul, h.fixed a],by rw [Matrix.smul_mul, Nat.cast_smul_eq_nsmul]⟩

end OAI.NumberTheory.Langlands.BlochKato.SW
