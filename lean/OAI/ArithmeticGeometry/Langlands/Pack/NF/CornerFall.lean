module

public import OAI.ArithmeticGeometry.Langlands.Pack.NF.DimProof
import OAI.ArithmeticGeometry.Langlands.Pack.NF.Frame.NumberThin
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Corner implication for integrality
-/

public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Pack.NF
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Real Filter Finset

variable {E K : Type} [Field E] [NumberField E] [NontriviallyNormedField K]
    {t : Seq E} {s : Seq K} {f : E →+* K}

private theorem cleared (f : E →+* K) (x : E) (D : ℝ)
    (h : ∀ i, log (coord x i).den ≤ D) :
    ∃ n : ℕ, 0 < n ∧ n ≤ exp (Fintype.card (Axis E) * D) ∧
      IsIntegral ℤ (n * f x) := by
  let d i := (coord x i).den
  refine ⟨∏ i, d i, prod_pos (fun i _ => (coord x i).den_pos), ?_, ?_⟩
  · rw [Nat.cast_prod, exp_nat_mul, ← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
    exact (log_le_iff_le_exp (by exact_mod_cast (coord x i).den_pos)).mp (h i)
  · have hi : IsIntegral ℤ (((∏ i, d i : ℕ):E) * x) :=
      (clear_iff _).mpr (fun i => dvd_prod_of_mem d (mem_univ i))
    have := hi.map f.toIntAlgHom
    rw [map_mul,map_natCast] at this
    exact this

variable [Ground K] [CharZero K]

theorem Realizes.tinyDen (r : Realizes f s t)
    (poly : Poly (B t)) (rule : Rule (B t))
    {S : Mask} (broad : Broad S) (frozen : Frozen t S) (corner : Corner s) :
    TinyDen s := by
  intro p ε εp
  apply Growth.atTopNat
  intro U _ un
  let T := tau p
  let k i := slow (T i)
  let R i := k i * T i
  have tp := stamp_pos p
  have ht : Huge (U.cls T) := by growth unfold [tau] [un,tp]
  have hk := slow_growth ht
  have even : U.cls T ≺ₙ U.cls R := by growth [ht,hk]

  obtain ⟨C,over⟩ := overhead f
  let g i := over.frame (2 * R i)
  let boxes i := (g i).box
  let m i := (boxes i).m
  let N i := ⌈exp (R i)⌉₊

  have rp := rank_one E
  have m_eq : ∀ᶠ i in U.f, m i = rank E * (2 * R i + 4*C) :=
    Eventually.of_forall fun _ => rfl
  have Rp : ∀ᶠ i in U.f, 0 ≤ 2 * R i := by growth [ht,hk]
  have ready : Pack.Ready U T boxes := by
    refine ⟨ht,Rp.mono (fun i h => (g i).valid h), ?_, ?_⟩
    · growth [m_eq,rp,even,ht]
    · change U.cls (fun _ => err E C) ≺ₙ U.cls m
      growth [m_eq,rp,even,ht]
  have mm : Moderate (U.cls k) (U.cls (fun i => m i / T i)) := by
    growth [ht,m_eq,hk]
  have cost : Negligible (U.cls k) (U.cls (fun i => √(T i)/m i)) := by
    growth [ht,hk,ready.time]
  have short : (∀ n : ℕ, ‖(n:K)‖ ≤ 1) ∨
      Negligible (U.cls T).exp (U.cls (fun i => ‖(g i).u‖ * N i)) := by
    refine or_iff_not_imp_left.mpr fun h => ?_
    have up := Eventually.of_forall (f := U.f) fun i => (g i).narrow.resolve_left h
    have pos := Eventually.of_forall (f := U.f) fun i => norm_nonneg (g i).u
    growth [up,pos,even,hk,ht]

  obtain ⟨d,δ,dp,δp,low⟩ := frozen
  obtain ⟨e,he⟩ := witness (at_large ht low)
  let exc i := e i ∪ masked Sᶜ (window (T i))
  have exc_ok : Negligible (U.cls k) (U.cls (fun i => mass (exc i))) := by
    have hi : ∀ᶠ i in U.f, 0 ≤ mass (exc i) ∧
        mass (exc i) ≤ exp (-δ*T i) + lossMass S (window (T i)) :=
      he.mono fun _ h => ⟨mass_nonneg _, (mass_union ..).trans (add_le_add h.1 le_rfl)⟩
    growth [hi,broad _ U T ht,hk,ht,δp]

  let H i := B t (T i+10)
  have lowH : U.cls H ≺ₙ U.cls R := by
    have ht' : Huge (U.cls fun i => T i + 10) := by growth [ht]
    have ks := slow_same ht (X := fun i => T i + 10)
      (Eventually.and (by growth [ht]) (by growth [ht]))
    growth [ht,hk,soft rule ht',ks]

  have i_pos : ∀ᶠ i in U.f, 0 < i := by growth [un]
  obtain ⟨fee,cheap,thin⟩ := corner _ U T boxes N (fun i => (g i).u) exc
    (fun i => √(T i)) (fun _ => p) id ready mm cost exc_ok short (by
    have err_le : ∀ᶠ i in U.f, err E C ≤ √(T i) := by growth [ht]
    have logn : ∀ᶠ i in U.f, log (N i) ≤ m i := by growth [ht,hk,m_eq,rp]
    have localfee : ∀ᶠ i in U.f, rank E * (12 + log d) ≤ √(T i) := by growth [ht]
    have room : ∀ᶠ i in U.f, R i + C + H i ≤ 2 * R i := by growth [lowH,hk,ht]
    have near : ∀ᶠ i in U.f,
        rank E * (12+B t (cutoff (T i))+rank E * B t (cutoff (T i))) ≤ √(T i) := by
      have cut : Huge (U.cls fun i => cutoff (T i)) := by growth unfold [cutoff] [ht]
      have hm := poly.moderate (fun _ => zero_le_one.trans (B_one _ _)) cut
      growth unfold [cutoff] [ht,hm]
    filter_upwards [Rp,i_pos,err_le,logn,near,localfee,room,he]
      with i hp ip erri n near lf room he
    refine ⟨erri, Nat.ceil_pos.mpr (exp_pos _), n, (g i).ne, (g i).norm_le hp,
      fun q hq => ?_, fun q hq qe => ?_, ip, rfl⟩
    · rw [← r q 1 one_pos]
      apply (g i).small_box hp
      have bound := B_ge t (band_range hq)
      refine le_trans ?_ near
      gcongr
    · have qs : q ∈ S := by
        by_contra h
        exact qe (mem_union_right _ (mem_masked.mpr ⟨hq,h⟩))
      have qi := he.2 q (mem_masked.mpr ⟨hq,qs⟩) (fun h => qe (mem_union_left _ h))
      rw [← r q 1 one_pos]
      exact (g i).small_short hp dp qi (exp_log (by positivity)).ge
        ((add_le_add le_rfl (B_ge _ (band_range hq))).trans room) lf)

  have lowfee : U.cls fee ≺ₙ U.cls T := by growth [mm,cheap,hk,ht,ready.time]
  let D i := fee i + (rank E * (4*C) + 2)
  have cap : ∀ᶠ i in U.f, Fintype.card (Axis E) * D i ≤ i*ε := by
    growth unfold [tau] [un,tp,lowfee,εp]
  have a₁ : ∀ᶠ i in U.f, rank E * H i ≤ 2 * R i := by growth [ht,hk,lowH]
  have a₂ : ∀ᶠ i in U.f, H i ≤ R i := by growth [ht,hk,lowH]
  have a₃ : ∀ᶠ i in U.f, R i ≤ 2 * R i-C := by growth [ht,hk]
  filter_upwards [thin,cap,i_pos,a₁,a₂,a₃] with i hi cost ip b₁ b₂ b₃
  change (boxes i).Thin _ _ (s p i) _ at hi
  rw [← r _ _ ip] at hi ⊢
  have bound : htE (t p i) ≤ H i := B_ge _ ⟨ip, le_add_of_nonneg_right (by norm_num)⟩
  obtain ⟨n,np,nc,int⟩ := cleared f (t p i) (D i) ((g i).thin_short
    ((mul_le_mul_of_nonneg_left bound (by positivity)).trans b₁) (bound.trans b₂) b₃ hi)
  exact ⟨n,np,nc.trans (exp_le_exp.mpr cost),int⟩

end OAI.ArithmeticGeometry.Langlands.Pack.NF
