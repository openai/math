module
import OAI.NumberTheory.Langlands.FiniteRS.Tiny
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Upper
public import OAI.NumberTheory.Langlands.FiniteRS.RowPlus
public import OAI.NumberTheory.Langlands.FiniteRS.ClassicBridge

/-!
# Short tests

Row integrals using the upper-left GL(k) for any k no larger than
either rank. These saturate: they can all be taken with maximal k.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K] {n m k : ℕ}

def short (a : k ≤ n) (b : k ≤ m) (W : MGL n K → ℂ) (V : MGL m K → ℂ)
    (Φ : (Fin k → K) → ℂ) (s : ℂ) (g : MGL k K) : ℂ :=
  W (embedUL a g) * V (embedUL b g) * nu (s - n/2 - m/2) g * Φ (lastRow g)

def Short (ψ : AddCharacter K) (π : SmRep (MGL n K)) (τ : SmRep (MGL m K))
    (k : ℕ) (I : Mer) :=
  ∃ (a : k ≤ n) (b : k ≤ m), ∃ W ∈ Whittaker ψ π, ∃ V ∈ Whittaker ψ⁻¹ τ,
    ∃ Φ, IsLocalSB Φ ∧ ∃ χ : AddCharacter K,
    ∀ᶠ s in rightHalf, I s = ∫ g, short a b W V Φ s g ∂plus (dQ χ)


def Test (ψ : AddCharacter K) (π : SmRep (MGL n K)) (τ : SmRep (MGL m K)) (I : Mer) :=
  ∃ k, 0 < k ∧ Short ψ π τ k I

variable {ψ : AddCharacter K} {π : SmRep (MGL n K)} {τ : SmRep (MGL m K)} {I : Mer}
  {W : MGL n K → ℂ} {V : MGL m K → ℂ}

omit [IsUltrametricDist K] in
lemma Test.swap (h : Test ψ π τ I) : Test ψ⁻¹ τ π I := by
  obtain ⟨k,hk,a,b,W,w,V,v,Φ,p,χ,h⟩ := h
  refine ⟨k,hk,b,a,V,v,W,by rwa [inv_inv],Φ,p,χ,?_⟩
  rwa [show short b a V W Φ = short a b W V Φ by
    funext s g; rw [short,short,mul_comm (V _),sub_right_comm]]

omit [IsUltrametricDist K] in
lemma Test.hiso {n' m'} {π' : SmRep (MGL n' K)} {τ' : SmRep (MGL m' K)}
    (h : Test ψ π τ I) (i : HIso π π') (j : HIso τ τ') : Test ψ π' τ' I := by
  obtain rfl := i.rank
  obtain rfl := j.rank
  unfold Test Short
  simp_rw [← i.same.whittaker_eq, ← j.same.whittaker_eq]
  exact h


section
omit [MeasurableSpace K] [BorelSpace K] [IsUltrametricDist K] [LocalFld K]

private lemma wh_sub (a : k ≤ n) (w : W ∈ Whittaker ψ π) :
    ψ.IsWhittaker (W ∘ embedUL a) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a
  exact wh_ul (Whittaker_isWhittaker w)


private lemma fixed (a : k ≤ n) (w : W ∈ Whittaker ψ π) :
    ∀ᶠ t in nhds (1 : MGL k K), ∀ g, W (g * embedUL a t) = W g := by
  filter_upwards [((Whittaker_right_lc w).comp_continuous (continuous_embedUL a)).eventually_eq 1]
    with t ht g
  simpa using congrFun ht g
end

omit [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
lemma sub_nu (a : k ≤ n) (s) (g : MGL k K) : nu s (embedUL a g) = nu s g := by
  simp [nu_apply,detNorm]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma short_inv (a : k ≤ n) (b : k ≤ m)
    (w : W ∈ Whittaker ψ π) (v : V ∈ Whittaker ψ⁻¹ τ) (Φ) (s) :
    LeftInv (short a b W V Φ s) := by
  intro u hu g
  unfold short
  rw [lastRow_mul_of_mem_unip hu, map_mul (nu _), nu_unip _ hu,one_mul]
  congr 2
  exact (wh_sub a w).mul_inv (wh_sub b v) ⟨u,hu⟩ g


variable [CrossingInput]

private lemma absorbed (hψ : ψ ≠ 1) (a : k < n) (w : W ∈ Whittaker ψ π)
    {Φ} (p : IsLocalSB Φ) :
    ∃ V ∈ Whittaker ψ π, ∀ g, V (embedUL a.le g) = W (embedUL a.le g) * Φ (lastRow g) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = k+(d+1) := ⟨n-k-1,by omega⟩
  exact wh_row hψ w p


lemma Short.next (h : Short ψ π τ k I) (hψ : ψ ≠ 1) (a : k+1 ≤ n) (b : k+1 ≤ m) :
    Short ψ π τ (k+1) I := by
  obtain ⟨a',b',W,w,V,v,Φ,p,χ,hI⟩ := h
  obtain ⟨U,u,e⟩ := absorbed hψ a w p
  obtain ⟨t,r⟩ := exists_localRow (K:=K) (n:=k+1)
  obtain ⟨B,hB,supp⟩ := bump (vec χ) (r.ok.and (r.tends.eventually
    ((lc_dg.eventually_eq 1).and ((fixed a u).and (fixed b v)))))
  refine ⟨a,b,U,u,V,v,B,.inl ⟨hB.lc,hB.compact⟩,χ,?_⟩
  have ms : MeasurableSet (Function.support B) :=
    hB.lc.continuous.measurable (measurableSet_singleton _).compl
  filter_upwards [hI] with s hs
  have lc : IsLocallyConstant (short a b U V B s) :=
    ((((Whittaker_locallyConstant u).comp_continuous (continuous_embedUL a)).mul
      ((Whittaker_locallyConstant v).comp_continuous (continuous_embedUL b))).mul
      (lc_nu _)).mul (hB.lc.comp_continuous continuous_lastRow)
  rw [hs,row_factor χ r.meas ms (fun y hy => (supp y hy).1)
    lc.continuous.measurable (short_inv a b u v B s) B (short a' b' W V Φ s),
    hB.integral,one_mul]
  · intro g hg; rw [short,Function.notMem_support.mp hg,mul_zero]
  · exact fun _ => Function.notMem_support.mp
  · intro y hy g
    obtain ⟨⟨row,_⟩,hd,fu,fv⟩ := supp y hy
    rw [short,lastRow_mul_of_mem_mirab (embedUL_mem_mirab _ _ (by omega)),row]
    rw [map_mul,fu,embedUL_embedUL,e,map_mul,fv,embedUL_embedUL,map_mul,
      sub_nu, nu_dg _ (t y),hd,dg_one,zpow_zero,short]
    ring


private lemma Short.max (h : Short ψ π τ k I) (hψ : ψ ≠ 1) (a : m ≤ n) :
    Short ψ π τ m I := by
  have b : k ≤ m := by obtain ⟨_,b,_⟩ := h; exact b
  suffices ∀ j, k ≤ j → j ≤ m → Short ψ π τ j I from this m b le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => h
  | succ j _ ih => exact fun hj => (ih (by omega)).next hψ (hj.trans a) hj


variable {d : ℕ} {σ : SmRep (MGL (m+d) K)} {U : MGL (m+d) K → ℂ}
  {Φ : (Fin m → K) → ℂ} {x y : Irr K}

omit [CrossingInput] [IsUltrametricDist K] in
private lemma short_full (a : m ≤ m+d) (s : ℂ) (μ : Measure (MGL m K)) :
    ∫ g, short a le_rfl U V Φ s g ∂plus μ = ∫ g, primal U V Φ s g ∂μ := by
  rw [integral_plus]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [primal,show s-d/2 = m + (s - ((m+d : ℕ):ℂ)/2 - m/2) by push_cast; ring,
    nu_add,short,embedUL_refl]
  ring

lemma test_primal (hm : 0 < m) (hx : Standard σ x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (χ) (t : Tests ψ σ τ U V Φ) :
    Test ψ σ τ (primalZ (dQ χ) U V Φ) := by
  refine ⟨m,hm,Nat.le_add_right ..,le_rfl,U,t.hw,V,t.hw',Φ,t.sb,χ,?_⟩
  filter_upwards [primal_far hx hy hψ (dQ_measure χ) t] with s v
  rw [v.eq, short_full]


lemma saturate (hx : Standard σ x) (hy : Standard τ y) (hψ : ψ ≠ 1)
    (h : Test ψ σ τ I) {μ} (hμ : IsMeasure μ) :
    ∃ U V Φ, Tests ψ σ τ U V Φ ∧ primalZ μ U V Φ = I := by
  obtain ⟨_,_,sh⟩ := h
  obtain ⟨_,_,U,u,V,v,Φ,p,χ,hI⟩ := sh.max hψ (Nat.le_add_right ..)
  obtain ⟨c,_,hc⟩ := (dQ_measure χ).compare hμ
  have t : Tests ψ σ τ U V Φ := ⟨u,v,p⟩
  have tc : Tests ψ σ τ U V ((c:ℂ) • Φ) := ⟨u,v,p.smul_ultra _⟩
  refine ⟨_,_,_,tc,mer_ext right_neBot ?_⟩
  filter_upwards [hI,primal_far hx hy hψ hμ tc] with s e f
  rw [e,short_full,(hc _ (t.primal_lc s).continuous.measurable (t.primal_inv s)).integral_eq,
    f.eq]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp [primal,NNReal.smul_def,Complex.real_smul]
  ring


private lemma one_aux (hm : 0 < m) (h : m ≤ n) (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) : Test ψ π τ 1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨_,a⟩ := hx.line hψ
  obtain ⟨_,b⟩ := hy.line (inv_ne_one.mpr hψ)
  obtain ⟨_,_,_,t,e⟩ := primal_one hm hψ a.ne b.ne (dQ_measure ψ)
  exact e ▸ test_primal hm hx hy hψ ψ t

lemma test_one (hn : 0 < n) (hm : 0 < m) (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) : Test ψ π τ 1 := by
  rcases le_total m n with h|h
  · exact one_aux hm h hx hy hψ
  · simpa using (one_aux hn h hy hx (inv_ne_one.mpr hψ)).swap

end OAI.NumberTheory.Langlands.FiniteRS.GCD
