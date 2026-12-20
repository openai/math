module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Regular
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Chaining

/-! Chaining applies directly to block-admitted tuples. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon
open Real Polar Coh Sheet OAI.NumberTheory.HeckeWeil.AR

variable {ι : Type} {X : Type*} [ShiftLat X]

private lemma gap_sum (s : Finset ι) (hs : s.Nonempty) (x : ι → X) (y : X) :
    gap (s.sup' hs x) y ≤ ∑ i ∈ s, gap (x i) y := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, Finset.sum_cons]
    refine le_trans ?_ (add_le_add le_rfl ih)
    simpa using gap_sup_le (x a) (s.sup' hs x) y y

private lemma join_call (h : rate X = 1)
    (x : ι → X) {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty)
    (f : ι → ι) (hf : ∀ i, f i ∈ t) (v : ℝ) :
    len (s.sup' hs x) ≤ len (t.sup' ht x) + v + ∑ i ∈ s, call (x (f i)) (x i) v := by
  have e : len (t.sup' ht x) + v = len (shift (t.sup' ht x) v) := by rw [len_shift,h,one_mul]
  rw [e, ← sub_le_iff_le_add']
  exact (sub_le_gap _ _).trans ((gap_sum s hs x _).trans (Finset.sum_le_sum fun i _ =>
    gap_anti_right _ (shift_mono v (Finset.le_sup' x (hf i)))))

private lemma chain [Fintype ι] [Nonempty ι] {d : ℕ} (z : ι → Fin d → Tor)
    {C : Sheet} [C.Length] [C.Complete] (A : C.Ob) (ha : 0 < A.rk)
    (x : ι → C.NFlag) (hx : ∀ i, (x i).host = A) (hm : ∀ i, (x i).mean = 0)
    {B R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (hz : ∀ i j l, dist (z i l) (z j l) ≤ R/4) (hB : 0 ≤ B)
    (tail : ∀ (i j : ι) (r u : ℝ), 0 < r → 0 ≤ u → (∀ l, dist (z i l) (z j l) ≤ r) →
      (x j).call (x i) (B*√√r*u) ≤ B*√√r * exp (-u)) :
    (A.joinF Finset.univ x).mean ≤ 36*d*(B*√√R) := by
  refine Chain.bound_of_call z hd hR hz hB (fun s => (A.joinF s x).mean) ?_
    (fun i j => (x j).call (x i)) ?_ tail
  · intro i
    rw [← hm i, NFlag.mean_at A rfl,
      NFlag.valAt_joinF (Finset.singleton_nonempty _) (fun i _ => hx i),
      Finset.sup'_singleton, NFlag.mean_at A (hx i)]
  · intro s t hs ht f hf v _
    simp_rw [NFlag.mean_at A (NFlag.host_joinF ..), NFlag.call_at A (hx _)]
    rw [NFlag.valAt_joinF hs (fun i _ => hx i), NFlag.valAt_joinF ht (fun i _ => hx i)]
    exact join_call (NC.rate_one ha) _ hs ht f hf v

variable {W : Coh} [W.Zonal] {G : Type} [AddCommGroup G] {D d : ℕ} {σ : Type}

lemma Polar.Glows.dominate [BackAPI] [Fintype G] {p : Polar W G D σ}
    {q A b S} {x : (Fin d → G) → σ → Fl W} (hx : p.Glows q A b S x)
    {J w : ℝ} (hJ : 1 ≤ J) (hw : 1 ≤ w) (v : σ)
    (P : (Fin d → G) → Prop)
    (hd : ∀ g h, P g → P h →
      ∀ i, dist ((p.c v).val (g i)) ((p.c v).val (h i)) ≤ J / √w) :
    ∃ y : Fl W, W.TestF A y ∧ y.InCap (-1) 1 ∧ y.mean ≤ eta q J d b w ∧
      ∀ g ∈ S, P g → x g v ≤ y := by
  classical
  let ι := {g // g ∈ S ∧ P g}
  have vone : (1:ℝ) ≤ d := by exact_mod_cast hx.dpos
  by_cases hn : Nonempty ι
  swap
  · exact ⟨x 0 v,(hx.good 0).test v,(hx.good 0).small v,
      le_trans ((hx.good 0).mean v).le (eta_nonneg q vone hx.one),
      fun g hg hp => (hn ⟨⟨g,hg,hp⟩⟩).elim⟩
  let z (i : ι) := x i.val v
  have hz (i : ι) : (z i).host = W.H A := ((hx.good i.val).test v).host
  have hu := (Finset.univ_nonempty (α := ι))
  have hle (i : ι) := NFlag.le_joinF hu (fun i _ => hz i) (Finset.mem_univ i)
  refine ⟨(W.H A).joinF Finset.univ z, TestF.joinF hu (fun i _ => (hx.good i.val).test v),
    (NFlag.inCap_iff rfl).mpr ?_, ?_, fun g hg hp => hle ⟨g,hg,hp⟩⟩
  · have he i := (NFlag.inCap_iff (hz i)).mp ((hx.good i.val).small v)
    obtain ⟨i⟩ := hn
    exact ⟨(he i).1.trans (hle i),
      (NFlag.joinF_le hu (fun i _ => hz i) rfl).mpr (fun j _ => (he j).2)⟩
  · have : 0 < w := by linarith
    have : 0 < J := by linarith
    refine chain (fun i k => (p.c v).val (i.val k)) (W.H A) ?_ z hz
      (fun i => (hx.good i.val).mean v) hx.dpos (by positivity) ?_ ?_ ?_
    · rw [rk_H]; exact hx.reg.pos
    · intro i j k
      rw [show 4 * J / √w / 4 = J / √w by ring]
      exact hd _ _ i.property.2 j.property.2 k
    · have := scale_one q vone hx.one
      linarith
    · exact fun i j => hx.call v i.property.1 j.property.1

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
