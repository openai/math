module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.SecBase

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Dual
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.ProperSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.RegAPI


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open OAI.ArithmeticGeometry.FunctionField

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods MonObj MonoidalCategory CartesianMonoidalCategory

variable {B : Base} {G D : AGp (Sp B.K)} (hG : G.AbVar) (hD : D.AbVar)


private lemma chain {X Y Z T : Type} [Add X] [Add Y] [Add Z]
    (p : X → T) (q : Y → T) (r : Z → T) (i : Y ≃+ X) (j : Z ≃+ Y)
    (h : ∀ y, p (i y) = q y) (g : ∀ z, q (j z) = r z) :
    ∃ e : X ≃+ Z, ∀ x, r (e x) = p x := by
  refine ⟨i.symm.trans j.symm, fun x => ?_⟩
  rw [AddEquiv.trans_apply, ← g, AddEquiv.apply_symm_apply, ← h, AddEquiv.apply_symm_apply]

lemma exists_points : ∃ e : (av hG).points ≃+ G.ratPt, ∀ x,
    (e x).val.hom = x.toMul.left :=
  chain (X := (av hG).points) (Y := Sec G (𝟙 _)) (Z := G.ratPt)
    (fun x => x.toMul.left) Sec.hom (fun z => z.val.hom)
    Sec.pushOver Sec.ofRat (fun _ => rfl) Sec.ofRat_hom

def points := (exists_points hG).choose

lemma rank : (av hG).rank = BSD.rank B G :=
  (points hG).toIntLinearEquiv.finrank_eq

lemma torsion : Nat.card (av hG).tor = torOrd G.ratPt :=
  torOrd_congr (points hG)

lemma mw (c : BSD.Claim B G) : Module.Finite ℤ (av hG).points :=
  have := c.mw
  Module.Finite.equiv (points hG).toIntLinearEquiv.symm

variable (h : G.ratPt →+ D.ratPt →+ ℚ)

def height : (av hG).points →+ (av hD).points →+ ℝ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y =>
    Real.log B.p * (h (points hG x) (points hD y) : ℝ)) (by intros; simp [mul_add])) (by
    intros; ext; simp [mul_add])

lemma basis_iff {n : ℕ} (x : Fin n → (av hG).points) :
    BasisModTor (av hG) x ↔ BasisMod (fun i => points hG (x i)) := by
  change BasisMod x ↔ _
  refine ⟨fun hx => hx.map _, fun hx => ?_⟩
  simpa using hx.map (points hG).symm

lemma regulator_iff (r : ℝ) :
    Regulator (av hG) (av hD) (height hG hD h) r ↔ BSD.Regulator B G D h r := by
  unfold Regulator
  simp only [basis_iff]
  constructor
  · rintro ⟨x,y,p,q,rfl⟩
    exact ⟨_,_,_,p,q,rfl⟩
  · rintro ⟨n,x,y,p,q,d⟩
    have e : (av hG).rank = n := (rank hG).trans (p.finrank.trans (Fintype.card_fin n))
    subst n
    choose x' ex using fun i => (points hG).surjective (x i)
    choose y' ey using fun i => (points hD).surjective (y i)
    rw [← funext ex] at p d
    rw [← funext ey] at q d
    exact ⟨x',y',p,q,d⟩


lemma heads (x : G.ratPt) (y : D.ratPt) :
    (AGp.pairPt x y).val.hom ≫ pullback.fst G.alg.π D.alg.π = x.val.hom ∧
    (AGp.pairPt x y).val.hom ≫ pullback.snd G.alg.π D.alg.π = y.val.hom := by
  have f := SFT.fst_pairPt (G.rawEquiv _ x) (D.rawEquiv _ y)
  have g := SFT.snd_pairPt (G.rawEquiv _ x) (D.rawEquiv _ y)
  exact ⟨congrArg (fun p => p.val.hom) f, congrArg (fun p => p.val.hom) g⟩

lemma points_val (x : (av hG).points) : (points hG x).val.hom = x.toMul.left :=
  (exists_points hG).choose_spec x

lemma pair_eq (x : (av hG).points) (y : (av hD).points) :
    (AGp.pairPt (points hG x) (points hD y)).val.hom =
      (lift x.toMul y.toMul).left := by
  apply pullback.hom_ext (f := (av hG).obj.hom) (g := (av hD).obj.hom)
  · erw [Over.lift_left, pullback.lift_fst]
    exact (heads (points hG x) (points hD y)).1.trans (points_val hG x)
  · erw [Over.lift_left, pullback.lift_snd]
    exact (heads (points hG x) (points hD y)).2.trans (points_val hD y)

open Filter Topology

variable {L : G.Bi D}
variable (d : (curve B).Degrees picard)

private lemma sections [ProperHeights] {Y : Over (Spec (.of (curve B).K))}
    {L : picard.Pic Y.left} (m : Model Y L) (p : 𝟙_ _ ⟶ Y) :
    ∃! s, m.Extends p s := by
  have e : (p.left ≫ m.inclusion) ≫ m.obj.hom = B.η.hom := by
    rw [Category.assoc, m.generic.w, ← Category.assoc, Over.w]
    exact Category.id_comp _
  obtain ⟨s,⟨f,g⟩,u⟩ := ProperHeights.extend B _ m.proper _ e
  exact ⟨Over.homMk s f,g.symm,fun t a => Over.OverMorphism.ext (u _ ⟨t.w,a.symm⟩)⟩

private lemma limit_aux {H : ℕ → ℝ} {a C : ℝ}
    (e : ∀ n : ℕ, |H n - (n:ℝ)^2 * a| ≤ C) :
    Tendsto (fun n => H n / (n:ℝ)^2) atTop (𝓝 a) := by
  have lim : Tendsto (fun n : ℕ => C / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ lim)
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs, div_sub' (by positivity), abs_div, abs_of_pos (show 0 < (n:ℝ)^2 by positivity)]
  exact div_le_div_of_nonneg_right (e _) (by positivity)

def Normalized : Prop := ∀ L, d.degree L = Real.log B.p * (B.absDeg L : ℝ)

private lemma height_smul (x : (av hG).points) (y : (av hD).points) (n : ℕ) :
    (n : ℝ)^2 * height hG hD h x y =
      Real.log B.p * (h (points hG (n • x)) (points hD (n • y)) : ℝ) := by
  change _ = height hG hD h (n • x) (n • y)
  rw [map_nsmul, map_nsmul, AddMonoidHom.smul_apply, nsmul_eq_mul, nsmul_eq_mul, sq, _root_.mul_assoc]

lemma nt [ProperHeights] (nrm : Normalized d)
    (dual : G.IsDual D L) (H : IsHeight B G D L h) :
    NT d (av hG) (av hD) L (height hG hD h) where
  existence :=
    let ⟨M,p,i,F,hp,gen,ext⟩ := ProperHeights.model B G D L dual
    ⟨⟨Over.mk p,hp,i,gen,F,ext⟩⟩
  sections := sections
  limit m x y s extendsPt := by
    obtain ⟨C,c⟩ := ProperHeights.bound B G D L dual h H _ m.obj.hom m.proper
      m.inclusion m.generic m.line m.extension
    refine limit_aux (C := |Real.log B.p| * (C : ℝ)) fun n => ?_
    unfold OAI.ArithmeticGeometry.FunctionField.Model.height
    rw [nrm, height_smul, ← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have t := c (points hG (n • x)) (points hD (n • y)) (s n).left (s n).w
      (((extendsPt n).symm).trans (congrArg (· ≫ m.inclusion) (pair_eq ..).symm))
    exact_mod_cast t

lemma nt_unique {A D : AV (curve B).K} {F : picard.Pic (A.obj ⊗ D.obj).left}
    {j k : A.points →+ D.points →+ ℝ}
    (e : NT d A D F j) (g : NT d A D F k) : j = k := by
  refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => ?_
  obtain ⟨m⟩ := e.existence
  choose s hs using fun n : ℕ =>
    (e.sections m (lift (n • x).toMul (n • y).toMul)).exists
  exact tendsto_nhds_unique (e.limit m x y s hs) (g.limit m x y s hs)

lemma heights [ProperHeights] (nrm : Normalized d) (c : BSD.Claim B G)
    (dual : G.IsDual D L) :
    (av hG).rank = (av hD).rank ∧
    (∃! j, NT d (av hG) (av hD) L j) ∧
    ∀ j, NT d (av hG) (av hD) L j → ∃! r, Regulator (av hG) (av hD) j r := by
  have hc := c.heights D L dual
  obtain ⟨j,H⟩ := hc.height.exists
  have p := nt hG hD j d nrm dual H
  rw [rank, rank]
  refine ⟨hc.sameRank, ⟨_,p,fun _ e => nt_unique d e p⟩, fun _ e => ?_⟩
  rw [nt_unique d e p]
  simpa only [regulator_iff] using hc.regulator j H

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
