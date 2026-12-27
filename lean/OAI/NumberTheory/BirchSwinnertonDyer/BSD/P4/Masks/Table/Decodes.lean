module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Density
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank

/-!
# Decoding a selector

Given recovery through slightly extended jets, one can solve the
masking problem exactly on most columns, at the same price. In contrast
to a literal approach ignoring unit-vector bounds this also makes a
certificate acceptable for repeated and spectator-preserving use.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table

open Filter P2 Module
open scoped Topology Classical

section

/-- Solve on most columns: lift masked readings. -/
private lemma solve_read {K X Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (loss : X →ₗ[K] X) (read mask : X →ₗ[K] Y)
    (detect : ∀ x, loss x = 0 → read x = 0 → x = 0) :
    ∃ U : Submodule K X,
      2 * finrank K X ≤ finrank K U + finrank K Y + finrank K (LinearMap.range loss) ∧
      ∀ x ∈ U, ∃ y, loss y = 0 ∧ read y = mask x := by
  let f := read.domRestrict (LinearMap.ker loss)
  have hf : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      fun x hx => Subtype.ext (detect x x.2 hx))
  let g := (LinearMap.range f).mkQ.comp mask
  refine ⟨LinearMap.ker g, ?_, ?_⟩
  · have := LinearMap.finrank_range_of_inj hf
    have := loss.finrank_range_add_finrank_ker
    have := g.finrank_range_add_finrank_ker
    have := (LinearMap.range f).finrank_quotient_add_finrank
    have := (LinearMap.range g).finrank_le
    omega
  · intro x hx
    obtain ⟨y,e⟩ := show mask x ∈ LinearMap.range f from (Submodule.Quotient.mk_eq_zero _).mp hx
    exact ⟨y,y.2,e⟩

variable {P : Pencil} {a : ℚ} {I : Type} [Fintype I] {K : Type} [NormedField K]
  {e : Qbar →+* K} {ε c δ : ℝ} {T : Table P a I}

private lemma inv_solve {k : ℕ} {R}
    (full : T.Full)
    (h : T.Inverse e δ k R) (bd : ∀ i r s, ‖R i r s‖ ≤ Real.exp (k * (c + δ)))
    (S : Set I) (hδ : 0 < δ)
    (dim : k * ((a : ℝ) + ((Fintype.card I : ℝ) + 1)*δ)
        ≤ (1 + ε) * Fintype.card (Col P a k))
    (growth : (Fintype.card I : ℝ) * Fintype.card (Col P a k) ≤ Real.exp (k * (ε-δ))) :
    ∃ U : Submodule K (Col P a k → K),
      DimGE U (1-ε) ∧
      ∀ x ∈ U, ‖x‖ ≤ 1 →
        ∃ y, ‖y‖ ≤ Real.exp (k * (c + ε)) ∧
          (∀ i ∈ S, JetZero P a e k (T.pt i) (T.dep i) (x-y)) ∧
          (∀ i ∉ S, JetZero P a e k (T.pt i) (T.dep i) y) := by
  let N := Fintype.card (Col P a k)
  let rows i := ⌊(k:ℝ) * (T.dep i + δ)⌋₊
  let f (i : I) := ((P.taylor (T.pt i) (P.power a k) (rows i)).map e).mulVecLin
  let L := ((∑ i, R i) - 1).mulVecLin
  have unpack x (hx : L x = 0) : (∑ i, (R i).mulVec x) = x := by
    simpa [L, Matrix.sub_mulVec, Matrix.sum_mulVec, sub_eq_zero] using hx
  have detect x (hx : L x = 0) (z : LinearMap.pi f x = 0) : x = 0 := by
    rw [← unpack x hx]
    exact Finset.sum_eq_zero fun i _ => h.kills i x (congrFun z i)
  obtain ⟨U,sz,sol⟩ := solve_read L _
    (LinearMap.pi fun i => if i ∈ S then f i else 0) detect
  refine ⟨U, ?_, fun x hx bx => ?_⟩
  · rw [finrank_pi, finrank_pi_fintype] at sz
    simp only [finrank_pi, Fintype.card_fin] at sz
    have sz' := (Nat.cast_le (α := ℝ)).mpr sz
    push_cast at sz'
    have loss : (finrank K (LinearMap.range L) : ℝ) ≤ δ * k := h.loss
    have : ∑ i, (rows i : ℝ) ≤ ∑ i, (k:ℝ) * (T.dep i + δ) := by
      refine Finset.sum_le_sum fun i _ => Nat.floor_le ?_
      have := full.dep_pos i
      positivity
    rw [← Finset.mul_sum, Finset.sum_add_distrib, full.total, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at this
    unfold DimGE
    linarith
  · obtain ⟨y,hy,eq⟩ := sol x hx
    have r i (hi : i ∈ S) : JetZero P a e k (T.pt i) (T.dep i + δ) (x-y) := by
      change f i _ = 0
      rw [map_sub, sub_eq_zero]
      symm
      simpa [hi] using congrFun eq i
    have s i (hi : i ∉ S) : JetZero P a e k (T.pt i) (T.dep i + δ) y := by
      change f i y = 0
      simpa [hi] using congrFun eq i
    refine ⟨y, ?_, fun i hi => jet_mono (by linarith) (r i hi),
      fun i hi => jet_mono (by linarith) (s i hi)⟩
    rw [← unpack y hy]
    let b := Real.exp (k * (c + δ))
    have hb : 0 < b := Real.exp_pos _
    have term i : ‖(R i).mulVec y‖ ≤ N * b := by
      by_cases hi : i ∈ S
      · have hz := h.kills i _ (r i hi)
        rw [Matrix.mulVec_sub, sub_eq_zero] at hz
        rw [← hz]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
        calc
          _ ≤ ∑ _l : Col P a k, b * 1 := norm_sum_le_of_le _ fun l _ =>
            (norm_mul_le ..).trans (mul_le_mul (bd i j l) ((norm_le_pi_norm x l).trans bx)
              (norm_nonneg _) hb.le)
          _ = _ := by simp [N]
      · rw [h.kills i y (s i hi), norm_zero]
        positivity
    calc
      _ ≤ ∑ _i : I, N * b := norm_sum_le_of_le _ fun i _ => term i
      _ = Fintype.card I * N * b := by simp [mul_assoc]
      _ ≤ Real.exp (k * (ε-δ)) * b := mul_le_mul_of_nonneg_right growth hb.le
      _ = _ := by dsimp [b]; rw [← Real.exp_add]; ring_nf

lemma selector {S : Set I}
    (h : ∀ q : ℚ, |q| < 1 → (T.perturb S q).Full ∧ (T.perturb S q).LocalRec e c) :
    T.SelectorOver e S c := by
  intro t ht ε hε
  have full := Full.density (fun q hq => (h q hq).1) ht
  have recov := LocalRec.density (fun q hq => (h q hq).2) ht
  let m : ℝ := Fintype.card I
  have ha : 0 < (a : ℝ) := by exact_mod_cast full.pos
  have hm : 0 < m + 1 := by dsimp [m]; positivity
  obtain ⟨δ,hδ,δs⟩ := exists_between (show 0 < min ε (ε*a / (m+1)) by positivity)
  obtain ⟨δε,z⟩ := lt_min_iff.mp δs
  have room : (a : ℝ) + (m+1)*δ < (1+ε)*a := by
    rw [lt_div_iff₀ hm] at z
    linarith
  have fact : Tendsto Nat.factorial atTop atTop :=
    tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  have card := P.tendsto_card_hMon full.pos.le fact
  have exp : Tendsto (fun n : ℕ => Real.exp (n.factorial * (ε-δ)) / n.factorial) atTop atTop := by
    have hd : 0 < ε - δ := by linarith
    refine (((Real.tendsto_exp_div_pow_atTop 1).comp
      ((tendsto_natCast_atTop_atTop.comp fact).atTop_mul_const hd)).atTop_mul_const hd).congr ?_
    intro n
    dsimp
    field_simp
  let M := m * a + 1
  filter_upwards [recov δ hδ, (card.const_mul (1+ε)).eventually (lt_mem_nhds room),
    (card.const_mul m).eventually (gt_mem_nhds (show m * a < M from lt_add_one _)),
    exp.eventually (eventually_ge_atTop M)]
  rintro n ⟨R,inv,bd⟩ lower upper grow
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  obtain ⟨U,sz,solve⟩ := inv_solve (ε := ε) full inv bd S hδ
    (by rw [mul_comm]; exact (lt_div_iff₀ hn).mp (by rw [mul_div_assoc]; exact lower) |>.le)
    (by
      rw [← div_le_div_iff_of_pos_right hn, mul_div_assoc]
      exact upper.le.trans grow)
  refine ⟨U,sz,fun x hx bx => ?_⟩
  obtain ⟨y,by',r,s⟩ := solve x hx bx
  refine ⟨y,by',fun i hi => ?_,fun i hi => ?_⟩
  · rw [← perturb_on T hi]
    exact r i hi
  · rw [← perturb_off T hi]
    exact s i hi

lemma Series.localFull [CompleteSpace K] {d : ℕ}
    (h : T.Series d (fun U => U.LocalRec e c)) (hc : 0 ≤ c)
    (x : AbsoluteValue Qbar ℝ) (he : ∀ z, ‖e z‖ = x z) :
    T.FullLocal x (d * c) := by
  obtain ⟨S,sep,all⟩ := h
  have first : T.Affordable x Set.univ 0 := by
    simpa using Affordable.compl (show T.Affordable x ∅ 0 from .empty)
  refine ⟨by positivity, fun i => ?_⟩
  simpa using sep.close first Affordable.inter
    (fun A hA => Affordable.selector e he hc (selector (all A hA))) i

end

variable {P : Pencil} {a : ℚ} {I : Type} [Fintype I] {T : Table P a I}

lemma Inverse.map {ε : ℝ} {k R} {K : Type} [Field K]
    (h : T.Inverse (RingHom.id Qbar) ε k R) (e : Qbar →+* K) :
    T.Inverse e ε k (fun i => (R i).map e) where
  loss := by
    have hl := h.loss
    rw [← Linear.rank_map _ e] at hl
    change ((e.mapMatrix ((∑ i, R i) - 1)).rank : ℝ) ≤ _ at hl
    rw [map_sub, map_sum, map_one] at hl
    exact hl
  kills i z hz := by
    let := e.toAlgebra
    funext j
    apply (Module.forall_dual_apply_eq_zero_iff Qbar _).mp
    intro φ
    have vec {D : Type} (A : Matrix D (Col P a k) Qbar) (l) :
        φ ((A.map e).mulVec z l) = A.mulVec (φ ∘ z) l := by
      simp only [Matrix.mulVec, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun s _ => φ.map_smul (A l s) (z s)
    rw [vec, h.kills]
    · rfl
    · funext l
      change (P.taylor (T.pt i) _ _).mulVec (φ ∘ z) l = 0
      rw [← vec, hz]
      exact map_zero φ

lemma Direct.localFull {d : ℕ} {F E q}
    (h : T.Direct d F E q) (hq : 0 ≤ q) (x : AbsPlace) :
    T.FullLocal x.abs (d * q (.inl x)) := by
  let e : Qbar →+* x.abs.Completion :=
    UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv x.abs).symm.toRingHom
  have he z : ‖e z‖ = x.abs z :=
    UniformSpace.Completion.norm_coe ((WithAbs.equiv x.abs).symm z)
  refine Series.localFull (K := x.abs.Completion) (e := e) ?_ (hq (.inl x)) _ he
  obtain ⟨S,sep,all⟩ := h
  refine ⟨S,sep,fun A hA t ht => ?_⟩
  obtain ⟨full,recov⟩ := all A hA t ht
  refine ⟨full,fun ε hε => ?_⟩
  filter_upwards [recov ε hε]
  rintro n ⟨R,inv,bd⟩
  refine ⟨_,inv.map e,fun i r s => ?_⟩
  rw [Matrix.map_apply, he]
  refine ((bd i r s).2 x).trans ?_
  gcongr
  split
  · exact le_rfl
  · exact hε.le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
