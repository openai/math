module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignBaseGrade

/-!
# Wave symbol bounds and model regularity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section

variable {T : Set ℝ} {k n : ℕ} {I J E : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time jet, jointly continuous, on exterior frequencies. -/
structure SymChain (T : Set ℝ) (k : ℕ) (a : ℝ → ℕ → PS n → E) : Prop where
  cont (j : ℕ) (hj : j ≤ k) : ContinuousOn (fun x => a x.1 j x.2) (T ×ˢ freqExterior n)
  deriv (j : ℕ) (hj : j < k) :
    ∀ t ∈ T, ∀ z ∈ freqExterior n,
      HasDerivWithinAt (fun s => a s j z) (a t (j+1) z) T t

structure EntryChain (T : Set ℝ) (k : ℕ) (A : ℝ → ℕ → Op I J) : Prop where
  cont (j : ℕ) (hj : j ≤ k) : EntryContinuousOn T (fun t => A t j)
  deriv (j : ℕ) (hj : j < k) : EntryDerivOn T (fun t => A t j) (fun t => A t (j+1))

namespace SymChain

variable {a : ℝ → ℕ → PS n → E}

lemma map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : SymChain T k a) (L : E →L[ℝ] F) :
    SymChain T k (fun t j z => L (a t j z)) :=
  ⟨fun j hj => L.continuous.comp_continuousOn (h.cont j hj), fun j hj t ht z hz =>
    L.hasFDerivAt.comp_hasDerivWithinAt t (h.deriv j hj t ht z hz)⟩

protected lemma requant [Fintype I] [Fintype J] [RequantAPI]
    {a : ℝ → ℕ → MSym n I J} (ha : SymChain T k a) (hT : IsPreconnected T) :
    EntryChain T k (fun t j => requant (a t j)) :=
  ⟨fun j hj => entryContinuousOn_requant (ha.cont j hj),
    fun j hj => entryDerivOn_requant hT (ha.cont j hj.le) (ha.cont _ hj) (ha.deriv j hj)⟩

end SymChain

namespace EntryChain

variable {A B : ℝ → ℕ → Op I J}

protected lemma zero : EntryChain T k (fun _ _ => (0 : Op I J)) :=
  ⟨fun _ _ _ _ => continuousOn_const,
    fun _ _ _ _ _ _ => hasDerivWithinAt_const ..⟩

protected lemma add (ha : EntryChain T k A) (hb : EntryChain T k B) :
    EntryChain T k (fun t j => A t j + B t j) :=
  ⟨fun _ hj i l => (ha.cont _ hj i l).add (hb.cont _ hj i l), fun _ hj i l _ ht =>
    (ha.deriv _ hj i l _ ht).add (hb.deriv _ hj i l _ ht)⟩

protected lemma sum {ι : Type} {A : ι → ℝ → ℕ → Op I J} {s : Finset ι}
    (ha : ∀ i ∈ s, EntryChain T k (A i)) :
    EntryChain T k (fun t j => ∑ i ∈ s, A i t j) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (ha _ (Finset.mem_insert_self ..)).add (ih fun _ hi => ha _ (Finset.mem_insert_of_mem hi))

lemma comp_diag (ha : EntryChain T k A) (d : Arr I) :
    EntryChain T k (fun t j => A t j ∘ₗ diagOp d) where
  cont _ hj i l := by
    simp only [mat_comp_diagOp]
    exact (ha.cont _ hj i l).mul continuousOn_const
  deriv _ hj i l _ ht := by
    simp only [mat_comp_diagOp]
    exact (ha.deriv _ hj i l _ ht).mul_const _

lemma comp_vdiff {A : ℝ → ℕ → FOp n I J} (ha : EntryChain T k A) (i : Fin n) :
    EntryChain T k (fun t j => A t j ∘ₗ vdiffOp i) :=
  ha.comp_diag _

end EntryChain

lemma entryContinuous_of_bentry {A : ℝ → FOp n (Bool × I) (Bool × J)}
    (h : ∀ σ τ, EntryContinuousOn T (fun t => bentry (A t) σ τ)) :
    EntryContinuousOn T A := by
  rintro ⟨l,σ,j⟩ ⟨m,τ,i⟩
  simpa only [mat_bentry] using h σ τ (l,j) (m,i)

lemma entryDeriv_of_bentry {A B : ℝ → FOp n (Bool × I) (Bool × J)}
    (h : ∀ σ τ, EntryDerivOn T (fun t => bentry (A t) σ τ) (fun t => bentry (B t) σ τ)) :
    EntryDerivOn T A B := by
  rintro ⟨l,σ,j⟩ ⟨m,τ,i⟩
  simpa only [mat_bentry] using h σ τ (l,j) (m,i)

namespace WC

variable [Fintype I]

/-- Acceleration displacement and velocity blocks. -/
def modelA (w : WC n I) (m0 : MSym n I I) : FOp n I I :=
  disp rmult rmult w + requant (Complex.I • m0)

def modelB (w : WC n I) (m1 : MSym n I I) : FOp n I I :=
  velo rmult w + requant m1

lemma bentry_boostedModel (w : WC n I) (m0 m1 : MSym n I I) (i j : Bool) :
    bentry (w.boostedModel m0 m1) i j =
      if i then (if j then w.modelB m1 else w.modelA m0)
      else (if j then LinearMap.id else 0) := by
  rw [boostedModel, modelGen, bentry_add, bentry_accelBoost]
  cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte,
    bentry_gen_ff, bentry_gen_ft, bentry_gen_tf, bentry_gen_tt, add_zero, modelA, modelB]

variable [RequantAPI] {w : ℝ → ℕ → WC n I}
variable {a : ℝ → ℕ → MSym n I I}

private lemma chainProbe (hT : IsPreconnected T) (Q : Probe n I)
    (hw : SymChain T k (fun t j z => w t j z.1)) :
    EntryChain T k (fun t j => rmult (fun x => Q (w t j x))) :=
  (hw.map Q.toContinuousLinearMap).requant hT

lemma chainA (hT : IsPreconnected T) (hw : SymChain T k (fun t j z => w t j z.1))
    (ha : SymChain T k a) :
    EntryChain T k (fun t j => modelA (w t j) (a t j)) := by
  simp only [modelA, disp_term, term_apply]
  refine .add (.add (.add (.sum ?_) (.sum ?_)) (chainProbe hT _ hw)) ?_
  · exact fun i _ => .sum fun j _ => ((chainProbe hT _ hw).comp_vdiff i).comp_vdiff j
  · exact fun i _ => (chainProbe hT _ hw).comp_vdiff i
  · exact (ha.map (.lsmul ℝ ℂ Complex.I)).requant hT

lemma chainB (hT : IsPreconnected T) (hw : SymChain T k (fun t j z => w t j z.1))
    (ha : SymChain T k a) :
    EntryChain T k (fun t j => modelB (w t j) (a t j)) := by
  simp only [modelB, velo_term, term_apply, two_smul ℝ]
  refine .add (.add (.add (.sum ?_) (.sum ?_)) (chainProbe hT _ hw)) (ha.requant hT)
  all_goals exact fun i _ => (chainProbe hT _ hw).comp_vdiff i

end WC

end

section
variable {n k : ℕ} {I : Type} [Fintype I]
variable {b : Budget} {T : Hy (Set ℝ)}
variable {w : Hy (ℝ → ℕ → WC n I)}

lemma WaveJetOn.joint (h : WaveJetOn b k T w) (j : ℕ) (hj : j ≤ k+1) :
    Ev (ContinuousOn (fun x => w x.1 j x.2) (T ×ˢ univ)) := by
  have H (t : Hy ℝ) (ht : Ev (t ∈ T)) (x : Hy (V n)) :
      JetAt b 1 1 (w t j) x := by
    have hn : (n:ℝ) ≤ 4 := by exact_mod_cast (h.ok ht).base.dim
    exact ((h.ok ht).tor j hj).tor_jet (by push_cast; linarith) _
  have hd : Ev (∀ t ∈ T, Differentiable ℝ (w t j)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_forall.mpr fun x =>
      (H t ht x).cd.mono fun g => g.differentiableAt (by simp)
  obtain ⟨C, -, hp, he⟩ := b.uniform (fun x : ℝ × V n => x.1 ∈ T)
    (fun x => ‖fderiv ℝ (w x.1 j) x.2‖) (fun _ => 1) fun x ht =>
      (JetAt.fderiv (k := 0) (H _ ht x.2)).val
  filter_upwards [hd, hp, he, h.cont j hj] with i hd hp he hc
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _ ⟨C,hp.le⟩
    (fun t ht => (lipschitzWith_of_nnnorm_fderiv_le (hd t ht) fun x => ?_).lipschitzOnWith)
    (fun x _ => hc x)
  change ‖_‖ ≤ C
  simpa using he (t,x) ht

lemma ev_symChain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (ℝ → ℕ → PS n → E)}
    (hc : ∀ j ≤ k, Ev (ContinuousOn (fun x => a x.1 j x.2) (T ×ˢ freqExterior n)))
    (hd : ∀ j < k, Ev (∀ t ∈ T, ∀ z ∈ freqExterior n,
      HasDerivWithinAt (fun s => a s j z) (a t (j+1) z) T t)) :
    Ev (SymChain T k a) := by
  have h : Ev (∀ j ≤ k, ContinuousOn (fun x => a x.1 j x.2) (T ×ˢ freqExterior n)) :=
    (eventually_all_finite (finite_Iic k)).mpr hc
  have h' : Ev (∀ j < k, ∀ t ∈ T, ∀ z ∈ freqExterior n,
      HasDerivWithinAt (fun s => a s j z) (a t (j+1) z) T t) :=
    (eventually_all_finite (finite_Iio k)).mpr hd
  exact (h.and h').mono fun p => ⟨p.1,p.2⟩

lemma WaveJetOn.chain (h : WaveJetOn b k T w) :
    Ev (SymChain T (k+1) (fun t j z => w t j z.1)) :=
  ev_symChain
    (fun j hj => (h.joint j hj).mono fun g =>
      g.comp (continuousOn_fst.prodMk continuousOn_snd.fst) (fun _ hx => ⟨hx.1,trivial⟩))
    (fun j hj => (h.deriv j (by omega)).mono fun g t ht _ _ => g t ht _)

lemma ExtraJetOn.chain {m} {a : Hy (ℝ → ℕ → MSym n I I)}
    (h : ExtraJetOn b k m T a) :
    Ev (SymChain T (k+1) a) :=
  ev_symChain h.cont (fun j hj => h.deriv j (by omega))

variable {m0 m1 : Hy (ℝ → ℕ → MSym n I I)}

private lemma boosted_cont [RequantAPI]
    (hw : WaveJetOn b k T w)
    (h0 : ExtraJetOn b k 1 T m0) (h1 : ExtraJetOn b k 0 T m1) :
    Ev (EntryContinuousOn T (fun t => (w t 0).boostedModel (m0 t 0) (m1 t 0))) := by
  filter_upwards [hw.conn, hw.chain, h0.chain, h1.chain] with i hT hw h0 h1
  apply entryContinuous_of_bentry
  intro σ τ
  simp only [WC.bentry_boostedModel]
  cases σ <;> cases τ
  · exact fun _ _ => continuousOn_const
  · exact fun _ _ => continuousOn_const
  · exact (WC.chainA hT hw h0).cont 0 (by omega)
  · exact (WC.chainB hT hw h1).cont 0 (by omega)

end

section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {b : Budget} {f : Hy (V n → E)}

private lemma fullSpace (h : ∀ s : ℝ, f ≲g[b, torGauge (sob s)] 1) :
    Symb b 1 0 0 (fun z => f z.1) :=
  space_rawSym fun _ _ => ⟨_, h _, lt_add_one _⟩

private lemma finiteSpace (hn : n ≤ 4) (h : f ≲g[b, torGauge (sob 50000)] 1) :
    UnitGrade b 10000 0 (fun z => f z.1) := by
  have : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  exact tor_space h (by push_cast; linarith)

end

theorem signSymbolAPI [RequantAPI] [QuantBaseAPI] [QuantInputAPI] : SignSymbolAPI where
  cleanSpace hn hf := (finiteSpace hn hf).clean (by decide)
  symbSpace := fullSpace
  cleanD hw := hw.spaceGrade.D.clean (by decide)
  cleanH hw := hw.gradeH.clean (by decide)
  cleanHRpow hw r := (hw.gradeHpow r).clean (by decide)
  cleanP hw σ := (hw.gradeP σ).clean (by decide)
  cleanEnc hw s σ v := (hw.gradeEnc s σ v).clean (by decide)
  cleanDec hw s v σ := (hw.gradeDec s v σ).clean (by decide)
  cleanRayRate hw hw' σ := (hw.gradeRay (.of_tor hw.dim hw') σ).clean (by decide)
  cleanRate hw hw' s σ := (hw.gradeRate (.of_tor hw.dim hw') s σ).clean (by decide)
  cleanAddRate hw h0 h1 := hw.cleanAdd h0 h1
  quant_rmult hn hf := by
    have h := finiteSpace hn hf
    exact quant_requant_of_le h.exterior (δ := 0) (k := 10000)
      (by rw [sub_zero]; exact h.jet) le_rfl le_rfl (by norm_num) (by norm_num)
  quant_vmulOp hf _ hg := Quant.spaceMul (proxySym_classic (fullSpace hf)) hg
  cleanZero := UnitGrade.zero.clean le_rfl
  boostedModel_cont := boosted_cont

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
