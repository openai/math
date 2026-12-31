module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Spark
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Maker

/-! # A symbolic marker award sparks -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Wall Collapse Lab

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  (Q : Counter S σ) (p : Regalia S.Panel)
  (u : S.Panel → σ → ℝ)

private def horiz (u : σ → ℝ) : Direction.DyePowder σ :=
  Euler.dir (Sum.elim (fun _ => 0) (rc u))

private def powder : Direction.DyePowder σ :=
  p.normal (fun i => horiz (u i)) (MvPolynomial.X (.inl ()))

private lemma horizontal (w : σ → ℝ) (v) :
    Q.dir.dye v (horiz w) = Q.desk.deriv (Q.hor w) := by
  rw [Direction.dye,horiz,Euler.pushDir_dir]
  change Euler.dir ((0 : ℂ) • rc v + Q.dir.old.lin (rc w)) = Euler.dir _
  rw [zero_smul,zero_add,Q.dir.old.real,Q.dir_old_vec]

private lemma dye_fee (e : Q.E) :
    Q.dir.dye (Q.desk.v e) (powder p u) = Q.npoly p u e := by
  rw [powder,← AlgHom.coe_toRingHom,Regalia.map_normal, Counter.npoly]
  simp [Function.comp_def,horizontal,Direction.dye_left]

  rfl

lemma spark_award {A : Ordnance S} {d : Dial S σ} (g : A.Award d)
    {n : ℕ+} (w : g.Valid n) (star : g.Star p u)
    {m : Brocade S} {c : m.Seal A.D} (t : m.Trade A c n) (a : A.Armed)
    {U} (pay : m.Prices c n U g.X g.fee)
    (hd : d.Valid) {H : σ → ℚ} (pos : ∀ i, 0 < H i) :
    Spark g.Q H g.s g.v := by
  have z : g.Q.desk.v 0 = 0 := by simp [Counter.v_apply]
  refine ⟨?_,w.eligible,g.w,⟨n,n.2,w.sum⟩,powder p u,?_,?_⟩
  · have : 0 < qr H := lt_of_le_of_ne
      (fun i => (Rat.cast_pos.mpr (pos i)).le)
      (fun e => (Rat.cast_pos.mpr (pos hd.nonempty.some)).ne (congrFun e hd.nonempty.some))
    obtain ⟨δ,hδ,l⟩ := Shape.Backs.compact m.aperture
      (isCompact_singleton (x := d.width (qr H))) (S := S)
      (by rintro x rfl; exact hd.valide this.le this.ne')
    have l' := (l _ rfl δ ⟨hδ.le,le_rfl⟩).smul (inv_pos.mpr hδ)
    rw [inv_mul_cancel₀ hδ.ne', ← map_smul] at l'
    have p0 := smul_pos (inv_pos.mpr hδ) this
    have := (t.award_live a g pay p0.le p0.ne' l').1
    exact ⟨_, one_smul ℝ (g.Q.desk.v g.v) ▸ this⟩
  · erw [← z,dye_fee]; exact star.win
  · erw [← z,dye_fee,dye_fee]; exact star.other

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

