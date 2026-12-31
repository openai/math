module

public import OAI.NumberTheory.Langlands.ED.Diagonal
public import OAI.NumberTheory.Langlands.ED.TowerPositive
import OAI.NumberTheory.Langlands.QCProd
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-! # Masking by a row pencil -/

namespace OAI.NumberTheory.Langlands.ED

open _root_.CategoryTheory AG Space QC LineData Division

variable [Curve] [OriginData] [LineData] [Division] [Realize]
  [FiberLaw] [Laws] [CurveLaw] [AmpleAPI]
  {d : Type} [Fintype d]

/-- Every nowhere vanishing section of a bundle divides a power of
each positive-width section. -/
public lemma factor_power (F : QC (TE d)) (hF : F.IsBundle)
    (i : (L (0 : Width d)).sheaf ⟶ F)
    (hi : ∀ A : CommAlgCat.{0} K0, [IsLocalRing A] → ∀ x : TE d A, Function.Injective (i.app x))
    (s : Division.Sec d) (hs : s.width.Positive) :
    ∃ n > 0, ∃ a, i ≫ a = realize (s^n).arr := by
  let v := QC.Sec.ofHom ((unitIso d).hom ≫ i)
  have hv (p) : p ∈ v.nonvanishing := by
    induction p using Pt.inductionField with
    | point _ x =>
      rw [v.point_mem_nonvanishing_bot hF]
      intro h
      have e := hi _ x (h.trans (i.app_zero x).symm)
      exact one_ne_zero ((appEquiv (unitIso d) x).injective (e.trans (map_zero _).symm))
  have := TE.qcSep d
  obtain ⟨B, j, hj, hr⟩ := positive_chart s hs
  let x := j.app (𝟙 B)
  obtain ⟨r, h⟩ := (v.away_mem_iff hF x).mp (fun _ => hv _)

  have h' (m) : r (i.app x m) = (unitIso d).inv.app x m := by
    let c : B := (unitIso d).inv.app x m
    have e : c • v.eval x = i.app x m := by
      change c • ((unitIso d).hom ≫ i).app x 1 = _
      rw [← Hom.app_smul, show c • (1:B) = c from mul_one _, QC.comp_app]
      unfold c; rw [QC.hom_inv_app]
    rw [← e, map_smul, h, smul_eq_mul, mul_one]
  obtain ⟨n, hn, a, e⟩ := (powers s).factor hj hr (L _).bund ⟨F, hF⟩ i (unitIso d).inv r h'
  refine ⟨n, hn, a ≫ (tensorLid _).hom, ?_⟩
  rw [← Category.assoc, e]
  exact QC.hom_ext fun _ y v => (app_section _ y v).symm

public lemma row_factor (s : Division.Sec d) (hs : s.width.Positive) (x : d → GaussRat) :
    ∃ n > 0, ∃ a b, Division.comp (sqS 0 x) a + Division.comp (sqT 0 x) b = (s^n).arr := by
  let K := L (0 + twice x)
  let i := pair (realize (sqS 0 x)) (realize (sqT 0 x))
  have hb : (K.sheaf.prod K.sheaf).IsBundle :=
    fun _ _ => (K.isLine.isBundle _).prod (K.isLine.isBundle _)
  have hi (A : CommAlgCat.{0} K0) [IsLocalRing A] (y : TE d A) : Function.Injective (i.app y) := by
    intro v w h
    rcases PencilCoords.basefree CurveLaw.basefree y 0 x with g|g
    · exact (bijective_app g).1 (congrArg Prod.fst h)
    · exact (bijective_app g).1 (congrArg Prod.snd h)
  obtain ⟨n, hn, g, e⟩ := factor_power _ hb i hi s hs
  obtain ⟨a, ha⟩ := realize.surjective (inl _ _ ≫ g)
  obtain ⟨b, hb⟩ := realize.surjective (inr _ _ ≫ g)
  refine ⟨n, hn, a, b, realize.injective ?_⟩
  rw [map_add, realize_comp, realize_comp, ← e, ha, hb, ← Category.assoc, ← Category.assoc,
    ← Preadditive.add_comp]
  congr 1
  refine QC.hom_ext fun _ y v => Prod.ext (add_zero _) (zero_add _)

open _root_.OAI.NumberTheory.Langlands.ED.Torsion
open scoped Matrix

public theorem maskLaw : MaskLaw where
  power := by
    rintro _ _ d _ W h _ ⟨a, rfl⟩ x
    let s : Division.Sec d := ⟨W, a⟩
    obtain ⟨n, hn, b, c, e⟩ := row_factor s h x
    refine ⟨n, hn, arEval b, ?_, arEval c, ?_, ?_⟩
    · simpa only [Division.Sec.w_pow, zero_add] using arEval_mem b
    · simpa only [Division.Sec.w_pow, zero_add] using arEval_mem c
    intro y
    have eq (n : ℕ) : arEval a y ^ n = secEval (s^n) y := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, ih, secEval_mul]; rfl
    rw [eq, secEval, ← e, map_add, TorsionLaws.eval_comp, TorsionLaws.eval_comp]
    simp only [sqS, sqT, sqArrow, arEval_castArrow, TorsionLaws.eval_tensor, TorsionLaws.eval_id,
      mul_one, Pi.add_apply, Pi.mul_apply, TorsionLaws.eval_pull, TorsionLaws.eval_s,
      TorsionLaws.eval_t]
    rw [mul_comm _ (arEval b y), mul_comm _ (arEval c y)]
    rfl

end OAI.NumberTheory.Langlands.ED
