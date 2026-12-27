module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.External
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Forward
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Many.Many
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.Lam
import Mathlib.MeasureTheory.Integral.Gamma

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

/-! Many-row pressure input via H. -/

namespace Press

open Gauss Gauss.Adapter Flat MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology


variable {d : Type}

private theorem cap_iff_price {K : Type} [Fintype K] (g : Game K ℚ)
    (s : ∀ k, g.D k → ℝ) (hs : ∀ x, g.score x = ∑ k, s k (x k))
    (p : TF (Point d) ℚ) (pos : K → Point d) (z : ℝ) :
    g.ScalarCap (val p) pos z ↔ p.price (H.Layout.legs pos s) g.entry ≤ z := by
  let L := H.Layout.legs pos s
  change _ ↔ p.price L _ ≤ z
  constructor
  · intro hc
    by_contra! he
    obtain ⟨N,_,_,S,_,hS,r,htot,_,hlt⟩ := p.exists_sector _ _ he
    let b := ∑ n, L.score (r.val n)
    let cut k (x : S) (n : N) := x.val n k
    let (k : K) : Fintype (Set.range (cut k)) := Fintype.ofFinite _
    let A : Grid K := fun k => slot (Set.range (cut k))
    let t : g.Sel N A := fun _ y => y.val
    have ht : g.Earn t b := by
      intro x
      apply le_of_eq
      simp only [hs,b,L,H.Layout.legs_score]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨y,h⟩ := (x k).property
      change _ = ∑ n, s k ((x k).val n)
      rw [←h]
      exact (htot (fun i => s k (i k)) (H.Format.Local.asep (p := pos k)
        (fun _ _ e => congrArg _ (e k rfl))) y.val y.property).symm
    have h := hc t ht
    rw [Game.scalarVal, val_eq, ←wbExp_coe, NNReal.coe_le_coe, wbExp.le_iff_le,
      Grid.fmt,Format.asH_pi] at h
    let f (y : S) : A.ix := fun k => ⟨_,y,rfl⟩
    apply hlt.not_ge
    rw [←p.eval_const]
    apply (p.eval_select (L := (H.Format.legs pos).layout b) (a := g.scalarTable t)
      f ?_ (fun _ => rfl) (fun _ _ => le_rfl)).trans
    · rw [p.eval_const]
      exact (add_le_add h le_rfl).trans (by rw [←WithBot.coe_add, sub_add_cancel])
    · exact fun _ _ _ e l h => Subtype.ext (funext fun i => e i l h)
  intro h I _ _ A t b ht
  rw [Game.scalarVal,val_eq, ←wbExp_coe, NNReal.coe_le_coe, wbExp.le_iff_le,
    Grid.fmt,Format.asH_pi]
  have c := p.price_select
    (L := H.Layout.pi fun _ : I => L)
    (a := fun w => ∏ i, g.entry (w i))
    (M := (H.Format.legs pos).layout b) (b := g.scalarTable t)
    (g.profile t)
    (fun _ _ _ e i l h => congrArg (fun u => t l u i) (e l h))
    (fun _ => rfl)
    (fun y _ => by simpa only [hs] using! ht y)
  rw [p.price_pi (a := fun _ => g.entry), Finset.sum_const,Finset.card_univ,
    p.price_eq_eval, p.eval_const] at c
  have := c.trans (nsmul_le_nsmul_right h _)
  rw [← EReal.coe_nsmul,nsmul_eq_mul,H.wbIncl_le_coe] at this
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := b)),
    ← WithBot.coe_add, sub_add_cancel]
  exact this

namespace Model

open H Bose

variable {J Item K : Type} (W : Board J Item)
  (leg : Item → K)

private def shrink (y : (W → ℕ) × (J →₀ ℕ)) : ∀ l, Menu W leg l
| none => y.2
| some _ => fun i => y.1 i

private lemma shrink_surj : Function.Surjective (shrink W leg) := by
  intro x
  refine ⟨(fun i => x (some _) ⟨i,rfl⟩,x none),?_⟩
  funext l
  cases l
  · rfl
  · funext i
    rcases i with ⟨i, rfl⟩
    rfl

variable (b : Item → ℝ) (pos : Option K → Point d) (T a : ℝ)
    [Fintype J] [Fintype K]

private def layout :=
  (Bose.taps T (fun i : W => (pos (some (leg i.val.2)),b i.val.2))).prod
    (Bose.rows T (fun _ : J => (pos none,a)))

private def table := entry (fun i : W => Many.form i.val.1) ()

private lemma shrink_entry (y) :
    (game W leg b T a).entry (shrink W leg y) = table W y := by
  have e (v : J → ℚ) : Many.form v () = lc MvPolynomial.X v := by
    simp [Many.form,lc]
  simp only [table,entry,e]
  refine congrArg (AddMonoidAlgebra.coeff · _) ?_
  exact Fintype.prod_fiberwise (fun i : W => leg i.val.2)
    (fun i => (lc MvPolynomial.X i.val.1)^y.1 i)

private lemma price (p : TF (Point d) ℚ) :
    p.price (Layout.legs pos (stat W leg b T a)) (game W leg b T a).entry =
      p.price (layout W leg b pos T a) (table W) := by
  let L := Layout.legs pos (stat W leg b T a)
  let M := layout W leg b pos T a
  let f := shrink W leg
  have agree c x y : L.fmt.agrees c (f x) (f y) ↔ M.fmt.agrees c x y := by
    exact ⟨fun h => ⟨fun i e => congrFun (h _ e) ⟨i,rfl⟩, fun j e =>
      congrArg (fun v : J →₀ ℕ => v j) (h none e)⟩, by
        rintro ⟨h,g⟩ (_|k) e
        · exact Finsupp.ext (fun j => g j e)
        · funext i; exact h i.val ((congrArg (fun k => pos (some k)) i.property).trans e)⟩
  have val x : (game W leg b T a).entry (f x) = table W x := shrink_entry ..
  have score x : L.score (f x) = M.score x := by
    have e : (∑ k, bonus b (f x (some k))) = ∑ i : W, b i.val.2 * x.1 i :=
      Fintype.sum_fiberwise (fun i : W => leg i.val.2) (fun i => b i.val.2 * x.1 i)
    simp only [L, M,layout,Layout.legs_score, ←score_stat,game,e,Layout.prod_score,
      taps_score,rows_score,row]
    simp only [f,shrink,Finsupp.degree_apply, Nat.cast_sum,Finsupp.sum]
    simp only [←Finset.mul_sum, div_mul_eq_mul_div, ←Finset.sum_div]; ring
  apply le_antisymm _ (p.price_select f (fun _ _ _ => (agree ..).mpr)
    (fun x => (val x).symm) (fun x _ => (score x).ge))
  choose g hg using (show Function.Surjective f from shrink_surj W leg)
  exact p.price_select g (fun _ _ _ h => (agree ..).mp (by rw [hg,hg]; exact h))
    (fun x => by rw [←val,hg])
    (fun x _ => show L.score x ≤ M.score (g x) by rw [←score,hg])

end Model

variable [Fintype d]

private def nu' (T : ℝ) : Measure (Plane d) :=
  (H.nu T).map chart.symm

private theorem realizes_pull {p : SVal d} (hp : Climate p) (P : Page d) :
    ((ofVal hp).pull (fun y => P.place (chart.symm y))).Realizes := by
  intro x y
  rw [← TF.pull_pull, TF.pull_dist, ← TF.width_pair,
      ofVal_width, planeDist, ← dist_chart]
  simp

private theorem emb : MeasurableEmbedding (chart (d := d)).symm :=
  chart.symm.toHomeomorph.measurableEmbedding

private theorem formula (p : SVal d) (hp : Climate p) (P : Page d)
    (T a : ℝ) (hT : 0 < T)
    {K J Item : Type} [Fintype K] [Fintype J] (W : Board J Item)
    (leg : Item → K) (pos : Option K → Point d) (ho : pos none = 0)
    (x : Item → Plane d) (b : Item → ℝ)
    (hx : ∀ i ∈ W, pos (some (leg i.2)) = P.place (x i.2))
    (hb : ∀ i ∈ W, b i.2 < a) (z : ℝ) :
    (Model.game W leg b T a).ScalarCap p pos z ↔
      (∫ y, H.Rank.bulk W Prod.fst (fun i => dot (x i.2) y + b i.2) a ∂nu' T) ≤ z := by
  let g (y : E d) := P.place (chart.symm y)
  let X i := chart (x i)
  let lx := H.Bose.taps T (fun i : W => (X i.val.2,b i.val.2))
  let ly := H.Bose.rows T (fun _ : J => ((0 : E d),a))
  have eq (i : W) : g (X i.val.2) = pos (some (leg i.val.2)) := by
    simpa [g,X] using (hx _ i.property).symm
  have e : (lx.prod ly).map g = Model.layout W leg b pos T a := by
    have : g 0 = pos none := by rw [ho]; simp only [g,map_zero]; exact P.place_axis 0
    simp only [lx,ly, H.Layout.map_prod,Model.layout]
    congr 1
    · simp [H.Bose.taps,H.Layout.legs,eq]
    · ext <;> simp [this]
  have inn i y : dot (x i) (chart.symm y) = ⟪X i,y⟫ := by
    simpa [dot,X] using (inner_chart (x i) (chart.symm y)).symm
  have h := (H.Many.formula (realizes_pull hp P) rfl hT W Prod.fst
    (fun i => (X i.2,b i.2)) hb).2
  rw [←val_ofVal hp, cap_iff_price _ _ (Model.score_stat W leg b T a)]
  erw [Model.price W leg b pos T a, ←e, ←TF.price_pull, Model.table, h,
    EReal.coe_le_coe_iff, nu',emb.integral_map]
  simp only [inn]
  rfl

private theorem mp : MeasurePreserving (chart (d := d)).symm :=
  volume_chart.symm chart.toHomeomorph.toMeasurableEquiv

open H.Frequency

private lemma rho_eq : rho (E d) = factorC d := by
  have dim : Module.finrank ℝ (E d) = Fintype.card d + 1 := by simp [E]; omega
  unfold rho factorC zed
  rw [dim, Module.finrank_self]
  generalize Fintype.card d = n
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((n+1 : ℕ) : ℝ)) (b:=1/2)
    (by norm_num) (by linarith) (by norm_num)
  simp only [Real.rpow_natCast,Real.rpow_two] at h
  rw [h]
  push_cast
  rw [show (n:ℝ)+1+1 = n+2 by ring, one_div (2:ℝ),
    Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), neg_div, Real.rpow_neg (by norm_num), inv_inv,
    add_div (n:ℝ) 1, Real.rpow_add (by positivity),div_inv_eq_mul,
    one_div (2:ℝ), show (Real.pi*2) ^ ((n:ℝ)/2) = Real.pi^((n:ℝ)/2) * 2^((n:ℝ)/2) from
      Real.mul_rpow (by positivity) (by norm_num),
    show (2:ℝ)^(((n:ℝ)+2)/2) = 2^((n:ℝ)/2)*2 by
      rw [add_div,Real.rpow_add (by norm_num)]
      norm_num]
  field_simp

private lemma cpos : 0 < factorC d := rho_eq (d:=d) ▸ rho_pos

private theorem map_lam :
    H.Lam.map (chart (d := d)).symm = ENNReal.ofReal (factorC d) • lam d := by
  rw [Lam_density_eq, rho_eq, lam, ← withDensity_smul _ (by unfold density; fun_prop)]
  ext s hs
  rw [emb.map_apply,withDensity_apply _ (emb.measurable hs),withDensity_apply _ hs]
  have dim : Module.finrank ℝ (E d) + 1 = Fintype.card d + 2 := by
    simp [E]; omega
  let f := ENNReal.ofReal (factorC d) • (fun x : Plane d => ENNReal.ofReal (density x))
  have h (x : E d) :
      ENNReal.ofReal (factorC d / ‖x‖ ^ (Module.finrank ℝ (E d) + 1)) = f (chart.symm x) := by
    rw [dim,div_eq_mul_inv,ENNReal.ofReal_mul cpos.le]
    simp [f,density, ← norm_chart]
  rw [funext h,mp.setLIntegral_comp_emb emb, Set.image_preimage_eq _ chart.symm.surjective]

/-- Many-row input, from `H.Many.formula`. -/
public theorem h_basis (d : Type) [Fintype d] : Nonempty (Basis d) := by
  have hc := cpos (d:=d)
  have e := map_lam (d:=d)
  have hz : Tendsto (chart (d := d)).symm (𝓝 0) (𝓝 0) := by
    simpa using chart.symm.continuous.tendsto (0 : E d)
  exact ⟨{
    nu := nu'
    pos := hc
    formula := formula
    ac := by
      intro T hT s hs
      rw [nu',emb.map_apply, ← compl_mem_ae_iff, H.ae_nu hT, compl_mem_ae_iff,
        mp.measure_preimage_emb emb, hs]
    integrable := by
      rintro T f hf h0 ⟨C,hC⟩
      rw [nu',emb.integrable_map_iff]
      apply H.integrable_nu_of T (hf.comp emb.measurable) (hz.eventually h0)
      let g := (chart (d := d)).symm.toContinuousLinearMap
      refine ⟨|C| * (1+‖g‖),fun x => ?_⟩
      rw [← Real.norm_eq_abs,mul_assoc]
      apply (hC (g x)).trans
      gcongr
      · exact le_abs_self C
      · nlinarith [g.le_opNorm x,norm_nonneg x,norm_nonneg g]
    lam_finite := by
      intro s hs
      have h : H.Lam.map chart.symm s < ⊤ := by
        rw [emb.map_apply]
        exact H.Lam_finite (hz hs)
      rw [e,Measure.smul_apply,smul_eq_mul] at h
      by_contra! k
      rw [top_le_iff.mp k, ENNReal.mul_top (by positivity)] at h
      exact lt_irrefl _ h
    converge := by
      intro f hf
      have g : Integrable (f ∘ chart.symm) H.Lam := by
        rw [← emb.integrable_map_iff,e]
        exact hf.smul_measure ENNReal.ofReal_ne_top
      have h := H.tendsto_nu g
      simp only [Function.comp_apply] at h
      rw [← emb.integral_map f,e, integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul] at h
      simpa only [nu',emb.integral_map]
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press
