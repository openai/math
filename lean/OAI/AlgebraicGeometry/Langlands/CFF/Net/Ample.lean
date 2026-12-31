module

public import OAI.AlgebraicGeometry.Langlands.CFF.AGDegree
public import OAI.NumberTheory.Langlands.AG.AmpleDefs
import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame

/-! # Positivity of degree for ample lines -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space QC

namespace OAI.AlgebraicGeometry.Langlands.CFF.Net

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k} {X Y : Space k}
variable (x : Net D X) (L : QC.Line X)

/-- Underlying point. -/
def η : X.Pt := point x.gen ⊥

theorem const_of_affine (U : Subsp X) (h : IsAffine U.space)
    (hm : ∀ w, U.mem (x.loc w)) : x.Const := by
  obtain ⟨A,⟨e⟩⟩ := h
  let w : D.Places := Classical.arbitrary _
  have hg : U.mem x.gen := x.eq_loc w ▸ U.map (D.locGen w) (hm w)
  let z : A ⟶ D.Gen := e.inv.app ⟨_,hg⟩
  let l (v) : A ⟶ D.Loc v := e.inv.app ⟨_,hm v⟩
  have hval (a : A) (v) : (l v a : D.Generic) = z a := by
    have he : l v ≫ D.locGen v = z :=
      (e.inv.naturality _ _).symm.trans (congrArg _ (Subtype.ext (x.eq_loc v)))
    exact congrArg (fun φ : A ⟶ D.Gen => φ a) he
  let z₀ := l w ≫ D.locRes w
  have he : z₀ ≫ fromBase D.Gen = z := by
    ext a
    change algebraMap k D.Generic (D.residue w (l w a)) = z a
    obtain ⟨c,hc⟩ : ∃ c : k, algebraMap k D.Generic c = z a :=
      D.constant fun v => by rw [← hval a v]; exact (l v a).property
    have hl : l w a = algebraMap k (D.localRing w) c :=
      Subtype.ext ((hval a w).trans hc.symm)
    rw [hl, (D.residue w).commutes,Algebra.algebraMap_self_apply,hc]
  refine ⟨(e.hom.app z₀).val,?_⟩
  suffices U.space.map (fromBase D.Gen) (e.hom.app z₀) = ⟨_,hg⟩ from
    congrArg Subtype.val this
  erw [← e.hom.naturality]
  exact (congrArg e.hom.app he).trans (Space.hom_inv_app _ _)

theorem mem_nonvanishing (s : L.sheaf.Sec) :
    x.η ∈ s.nonvanishing ↔ s.eval x.gen ≠ 0 := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L x.gen
  rw [η, s.point_mem_nonvanishing_frame e, PrimeSpectrum.asIdeal_bot,
    Ideal.mem_bot]
  exact coeff_ne _

theorem order_sec_nonneg (s : L.sheaf.Sec) (w) :
    0 ≤ x.order L w (s.eval x.gen) :=
  (x.order_nonneg _ _ _).mpr ⟨_,s.naturality _ _⟩

variable (s : L.sheaf.Sec)

theorem order_sec_zero (h : s.eval x.gen ≠ 0) (w) :
    x.order L w (s.eval x.gen) = 0 ↔ s.away.mem (x.loc w) := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L (x.loc w)
  have hn : s.eval (x.loc w) ≠ 0 := by
    intro he
    apply h
    rw [← s.naturality _ (x.eq_loc w),he]
    exact QC.map_zero' _ _ _
  rw [← s.naturality _ (x.eq_loc w), x.order_loc _ _ e, s.away_mem_line,
    show (∃ d : L.Frame (x.loc w), _) = L.IsFrame (s.eval (x.loc w)) from rfl,
    QC.Line.isFrame_iff_coeff e]
  rw [show @IsUnit (D.Loc w) _ = @IsUnit (D.localRing w) _ from rfl, D.isUnit_iff]
  exact (and_iff_right ((coeff_ne e).mpr hn)).symm

theorem center_ne (w) :
    s.eval (x.center w) ≠ 0 ↔ s.away.mem (x.loc w) := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L (x.loc w)
  rw [center, ← s.naturality (D.locRes w) (x := x.loc w) rfl,
    ← coeff_ne (e.map (D.locRes w) rfl), e.coeff_map, s.away_mem_line]
  change D.residue w _ ≠ 0 ↔ L.IsFrame (s.eval (x.loc w))
  rw [QC.Line.isFrame_iff_coeff e, ← isUnit_iff_ne_zero, isUnit_map_iff]

theorem order_sec_le (h : s.eval x.gen ≠ 0) (w) :
    x.order L w (s.eval x.gen) ≤ x.deg L.cls := by
  rw [x.deg_cls L h]
  exact single_le_finsum w (x.order_finite _ _) (x.order_sec_nonneg L s)

theorem deg_nonneg (h : s.eval x.gen ≠ 0) : 0 ≤ x.deg L.cls := by
  rw [x.deg_cls L h]; exact finsum_nonneg (x.order_sec_nonneg L s)

theorem ample_nonneg (h : Ample L) : 0 ≤ x.deg L.cls := by
  obtain ⟨n,t,hn,ht,_⟩ := h.cover x.η
  have hd := x.deg_nonneg _ t ((x.mem_nonvanishing _ _).mp ht)
  rw [QC.Line.cls_pow,map_zsmul,zsmul_eq_mul] at hd
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hn : (0:ℚ) < n)).mp hd

theorem ample_pos (h : Ample L) (hx : ¬ x.Const) : 0 < x.deg L.cls := by
  obtain ⟨n,t,hn,ht,ha⟩ := h.cover x.η
  rw [x.mem_nonvanishing] at ht
  by_contra! hle
  have hd : x.deg (L.pow n).cls ≤ 0 := by
    rw [QC.Line.cls_pow,map_zsmul,zsmul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hn.le) hle
  exact hx (x.const_of_affine t.away ha fun w =>
    (x.order_sec_zero _ t ht w).mp
      (((x.order_sec_le _ t ht w).trans hd).antisymm (x.order_sec_nonneg _ t w)))

end OAI.AlgebraicGeometry.Langlands.CFF.Net
