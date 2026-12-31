module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Tile
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Table

/-!
# Tile period comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Tile p R} {K : Kit p ι}
variable {N : ℕ} {W : K.Wing} {F : Matrix K.Wide K.Wide R}

namespace Tile

open Filter

lemma Good.table_root (h : t.Good) (hu : 0 < t.u) (hw : W.Sound.{0})
    {a n : ℕ} (an : a ≤ n) :
    CongMat (t.Z ^ a)
      (t.U W.over * (tab W t.u n).map t.x)
      (t.P W.over * (W.table t.q a).map t.x) := by
  have cmp : CongMat (Zq p ^ a)
      (Upq W.over t.u t.q * tab W t.u n)
      (Jq p t.u t.q ^ K.n • W.table t.q a) :=
    CongMat.trans
      (CongMat.mul CongMat.refl (hw.thick hu (an.trans (cut_ge p t.u n))))
      (hw.frequency a hu h.uq)
  have both := CongMat.mul (CongMat.refl (A := Upq W.over t.q t.b)) cmp
  rw [← Matrix.mul_assoc, Upq_comp hw.upper.toBasic h.uq h.qb, Matrix.mul_smul,
      ← Matrix.smul_mul] at both
  have := both.map t.x
  rw [map_pow,Matrix.map_mul,Matrix.map_mul,mmap_smul,map_pow] at this
  rw [P,hw.n]
  exact this

lemma Good.table_leaf (h : t.Good) (hu : 0 < t.u) (hv : 0 < t.v) (hw : W.Sound.{0})
    (hm : t.Marked W.over N F) (a : ℕ) :
    ∀ᶠ n in atTop, CongMat (t.Z ^ a)
      (F.map (valR p R) * (tab W t.v n).map t.y)
      (t.Z ^ N • (W.table t.q a).map t.x) := by
  obtain ⟨d,r⟩ := h.sound.ratio_nat
  obtain ⟨M,hM,hF⟩ := hm.clears
  have hq := hu.trans_le h.uq
  have clean : t.T.Clean t.q := fun i hi => h.clean i (h.uq.trans hi)
  filter_upwards [eventually_ge_atTop (a+d)] with n hn
  have dv : t.T.Z^a ∣ t.T.Y ^ cut p t.q n :=
    dvd_trans (r a) (pow_dvd_pow _ (hn.trans (cut_ge p t.q n)))
  have dv' : t.Z ^ a ∣ t.T.yQ (Zq p ^ cut p t.q n) := by
    rw [← t.Z_pow,map_pow t.T.yQ,Zq,Test.yQ,extend_inc,← map_pow (valR p R)]
    exact map_dvd (valR p R) dv
  refine CongMat.trans
    (CongMat.mul CongMat.refl (((tab_frob hw.toFormal hv hq n).map t.T.yQ).mono dv')) ?_
  rw [← t.Z_pow, ← t.Z_pow,map_pow _ _ a]
  exact hw.compat _ h.sound clean hq hM.moves _ _ hF _ _ dv

theorem Good.table (h : t.Good) (hu : 0 < t.u) (hv : 0 < t.v) (hw : W.Sound.{0})
    (hm : t.Marked W.over N F) (a : ℕ) :
    ∀ᶠ n in atTop, CongMat (t.Z ^ a)
      (t.C W.over F * (tab W t.v n).map t.y)
      (t.Z ^ N • (t.U W.over * (tab W t.u n).map t.x)) := by
  filter_upwards [eventually_ge_atTop a, h.table_leaf hu hv hw hm a] with n hn leaf
  rw [C,Matrix.mul_assoc]
  refine CongMat.trans (CongMat.mul CongMat.refl leaf) ?_
  rw [Matrix.mul_smul]
  exact (h.table_root hu hw hn).symm.smul _

end Tile

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
