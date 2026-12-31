module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalAPI
import OAI.NumberTheory.Langlands.SpliceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! Transfer compression -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Receiver

open LatticeModifications

open EN Compression

variable {I J Z : Type} {U : Ultrafilter I} {V : Ultrafilter J} [Nonempty Z]
variable {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
variable {M : Lab finiteKit} {D : ALab finiteKit}
variable {m : Msg ι B M} {d : Compression.Mark ι B D} {T : ℝ}
variable [FiniteAPI]

lemma stage {H : Geo finiteKit} {P : Pool H U} {S : Receiver.{0} P V Z}
    {w} {x : Z → State H D.lab}
    (ok : ∀ z, OK w m d T (x z)) (pass : S.Pass x)
    {s : Stage ι B} (hs : s.Valid m d) :
    S.Pass (fun z => s.input m d T (x z)) := by
  apply Pass.push
  refine S.both.mpr ⟨?_, S.steady _⟩
  obtain ⟨z⟩ := ‹Nonempty Z›
  have laws := FiniteAPI.covers (ok z).mark hs.covers
  obtain ⟨L,N,e,he⟩ := laws.chart
  have h : S.Pass (fun z => anchor H L T ⊗ₑ x z ⊗ₑ (0 : State H N)) :=
    S.both.mpr ⟨S.steady _, S.both.mpr ⟨pass,S.steady _⟩⟩
  exact (h.push e.symm).congr fun z => by
    rw [← laws.signal he (ok z).good (ok z).caps]
    simp

variable [ThermalNaturalAPI] [ActAPI]
variable {K : LabelKit} {G : Geo K} [Split G] {P : Pool G U} {S : Receiver.{0} P V Z}
variable {R : RateAtlas K}

omit [FiniteAPI] [ThermalNaturalAPI] [ActAPI] in
private lemma rel {a b ε : ℝ} (he : 0 < ε) : ∃ c > 0, c*a ≤ ε ∧ c*b ≤ ε := by
  have hp : 0 < 1 + |a| + |b| := by positivity
  exact ⟨_, div_pos he hp,
    (mul_le_mul_of_nonneg_left (show a ≤ 1 + |a| + |b| by
      linarith [le_abs_self a, abs_nonneg b]) (div_pos he hp).le).trans_eq
        (div_mul_cancel₀ _ hp.ne'),
    (mul_le_mul_of_nonneg_left (show b ≤ 1 + |a| + |b| by
      linarith [le_abs_self b, abs_nonneg a]) (div_pos he hp).le).trans_eq
        (div_mul_cancel₀ _ hp.ne')⟩

lemma compress_heard (sw : SwapBound G) (x : Z → R.Family G D.lab)
    (ok : ∀ z (v : PosReal), OK v.val m d T (x z v))
    (pass : ∀ v, (S.pull (R v)).Pass (fun z => x z v))
    (w : PosReal) {δ} (hc : ∀ z, cost m d T (x z w) ≤ δ) :
    (S.pull (R w)).Heard (fun z => compress m d T (x z w)) (1212 * T * δ) := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have h₀ := ok z₀ w
  rw [show (1212:ℝ) = 12 * (100+1) by norm_num]
  apply Spark.compressed sw h₀.nonneg
  intro ε he
  obtain ⟨c,hc',ha,hb⟩ := rel (a:=T*√w) (b:=T*w) he
  rw [← mul_assoc] at ha hb
  have trials := FiniteAPI.trials h₀.msg h₀.mark
  obtain ⟨η,hη,bound⟩ := trials.uniform hc'
  obtain ⟨t,ht,hf⟩ := trials.full hη
  have ok' z (v : PosReal) : OK v.val (t.msg m) (t.mark d) T (x z v) :=
    ⟨(ok z v).good, t.msg_valid h₀.msg, t.mark_valid h₀.mark, (ok z v).caps⟩
  have approx z := bound t ht (ok z w).good (ok z w).caps
  have act z : Activation T (t.input m d T (x z w)) :=
    ActAPI.activation _ _ ((FiniteAPI.stages (ok' z w) ht.valid).ready hf)
  have bound' z : deficit T (t.input m d T (x z w)) ≤ δ+ε := by
    apply le_trans (sub_le_iff_le_add'.mp ((le_abs_self _).trans (approx z).2.2))
    exact add_le_add (hc z) hb
  refine ⟨{
    A := _
    x := fun v z => t.input m d T (x z v)
    dir := fun _ => joint _ _ _ _
    anchor := anchor _ _ (2*T) ⊗ₑ anchor _ _ (T-2*T)
    fire := fun z => {
      atRate := fun v => (joint _ _ _ _).ray (t.input m d T (x z v)) (2*T)
      coherence := ?_
    }
    pass := fun v => stage (fun z => ok' z v) (pass v) ht.valid
    eq := fun _ _ => rfl
    nominal := _
    deficit := fun z => ⟨(act z).nonneg, bound' z⟩
    activation := ?_
    error := fun z => (dist_comm ..).trans_le ((approx z).1.trans ha)
  }⟩
  · intro a b r h
    change (R.splice G h).join _ _ = _
    rw [Splice.join_joint _ _ _ (mul_nonneg (by norm_num) h₀.nonneg),
      Splice.join_trial _ (ok z a) (ok z b) (ok z r).good ht]
    rw [← (x z).coherence h]
    rfl
  · intro z
    rw [dist_comm]
    have hT := h₀.nonneg
    apply le_trans (pow_le_pow_left₀ dist_nonneg
      ((act z).split (by linarith only [hT] : T ≤ 2*T)) 2)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hT (act z).nonneg), ← mul_assoc,
      show (10:ℝ)^2 = 100 by norm_num]
    exact mul_le_mul_of_nonneg_left (bound' z) (by positivity)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Receiver
