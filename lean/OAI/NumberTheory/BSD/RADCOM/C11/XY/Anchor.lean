module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.PathRow
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Axes
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Exchange
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Direct
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Minimal

/-!
# From the abstract XY grid to a gauge family matching on axes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

lemma trivial_P {A : Type} [CommRing A] [Algebra KB A] {z : Spec KB A ⟶ M}
    (hz : Avoids z) (t : Γ) :
    C11EC.P (tor t) z = 0 := by
  rw [C11EC.P, (hz t).pull_theta, hz.finite.pull_theta]
  simp

variable {C : Sheet} [C.Linear KB] {W : C.Ob}

lemma trivial_torLine (p : Op W surf) (hz : ∀ i, Avoids (p.y ≫ axis i)) (a : Tor2) :
    (torLine a).pull p.y = 0 := by
  rw [pull_torLine,Psum]
  exact Finset.sum_eq_zero (fun i _ => trivial_P (hz i) (a i))

lemma actual_anchor (p : GaugeOp W (Fin 2)) (hz : ∀ i, Avoids (p.y ≫ axis i))
    (i : Fin 2) (t : Γ) (d : ℕ) :
    actual p (anchor i t) (dir i) (d • theta) = canon (p.y ≫ axis i) d := by
  have e :
      actual p (anchor i t) (dir i) (d • theta) =
        (d • theta).pull (fst _ _) +
        Psum (fst _ _ ≫ path (anchor i t) (dir i)) (snd _ _ ≫ p.y) :=
    pull_family _ _ _ _
  rw [e, Psum, Finset.sum_eq_single i]
  · rw [Category.assoc,along, Category.comp_id, Category.assoc, canon_formula (hz i).finite]
    rfl
  · intro j _ h
    rw [Category.assoc,across h,comp_tor,Category.assoc]
    simpa only [pull_P, comp_tor, Line.pull_zero] using
      congrArg (fun L => L.pull (snd M _)) (trivial_P (hz j) t)
  · simp

variable {b : ℕ} {U : Fin 2 → Γ → ℕ → Set (Γ → W.End)}
variable [CodeFacts] [PathFacts] [CubeLaw]

lemma anchor_member (p : GaugeOp W (Fin 2)) (hz : ∀ i, Avoids (p.y ≫ axis i))
    (base : ∀ a, p.base a = 1)
    (i : Fin 2) (t : Γ)
    {H : ℕ → Set (Γ → W.End)} (z : Root ecBase H)
    (hx : p.ax i = z.X) (hy : p.ay i = -z.Y)
    {d : ℕ} (hd : 1 ≤ d)
    (e : strip (fun r => p.gauge (pathT (anchor i t) (dir i) r)) (U i t d) = H d) (j) :
    (fun r => p.secMat (anchor i t) (dir i) (d • theta) d r j) ∈ U i t d := by
  have gg (n : ℕ) (hn : 1 ≤ n) : Generated (canon (p.y ≫ axis i) n) n := by
    rw [← actual_anchor p hz i t]
    simpa only [Int.toNat_natCast] using
      actual_generated p (anchor i t) (dir i) (twist_theta n) (by omega)
  obtain ⟨r,x,y⟩ := canon_root (hz i) gg
  have hh : p.act r.Y = z.Y := by rw [y,map_neg]; exact neg_eq_iff_eq_neg.mpr hy
  have mem :
      (fun s => coeffRow p (anchor i t) (dir i) (d • theta) d s j)
        ∈ canonCode (p.y ≫ axis i) d := by
    refine ⟨gen p (anchor i t) (dir i) (d • theta) d j, ?_, fun s => ?_⟩
    · rw [←actual_anchor p hz i t]
      exact (gen_spec p _ _ (twist_theta d) (by omega)).1 j
    · rw [gen_at p _ _ (twist_theta d) (by omega),base,one_mul]
  have h := r.normal.map_of_generator z.normal p.act r.mem r.at_zero
    (by rw [r.map_ν z p.act (by rw [x]; exact hx) hh]; exact z.mem) hd mem
  rw [←e] at h
  exact h

variable [C.Ab] [C.Length] [C.Ranked] [C.Linear ℂ] [C.Tower KB ℂ]
variable [Op.MinimalService]

lemma anchor_gauge (G : XY.Grid ecBase b (U 0) (U 1)) :
    ∃ p : GaugeOp W (Fin 2), p.Minimal ∧ p.Normalized ∧
      (∀ z, (∀ i t, Transfers b (U i t) (U i t) (fun _ => z)) → p.Comm z) ∧
      ∀ (i : Fin 2) (t : Γ) (d : ℕ), b ≤ d → 1 ≤ d → ∀ j,
        (fun r => p.secMat (anchor i t) (dir i) (d • theta) d r j) ∈ U i t d := by
  obtain ⟨z⟩ := G.recover
  obtain ⟨xx,xy,yx,yy⟩ := z.commute
  obtain ⟨p,m,x,y⟩ := Op.MinimalService.exists_op ![z.zh.X,z.zv.X]
    ![-z.zh.Y,-z.zv.Y] (by intro i; fin_cases i <;> simp [z.zh.cubic,z.zv.cubic])
    (by
      intro i j; fin_cases i <;> fin_cases j
      exact Commute.refl _
      exact xx
      exact xx.symm
      exact Commute.refl _)
    (by
      intro i j; fin_cases i <;> fin_cases j
      exact z.zh.comm.neg_right
      exact xy.neg_right
      exact yx.symm.neg_right
      exact z.zv.comm.neg_right)
    (by
      intro i j; fin_cases i <;> fin_cases j
      exact Commute.refl _
      exact yy.neg_left.neg_right
      exact yy.symm.neg_left.neg_right
      exact Commute.refl _)
  have := direct W
  have hz (i) : Avoids (p.y ≫ axis i) := by
    refine avoids_of_diff (m.finite i) (fun t ht => m.reflects _ ?_)
    rw [map_sub,p.act.commutes, ← Op.ax,x]
    fin_cases i
    exact z.zh.avoid ht
    exact z.zv.avoid ht
  let q : GaugeOp W (Fin 2) :=
    { toOp := p
      base := fun _ => 1
      base_spec := fun a => by rw [Spot.LFrame,trivial_torLine p hz]; exact Line.Frame.one
      gauge := fun a => z.tau (a 0) (a 1) }
  refine ⟨q,m,⟨rfl,z.based⟩,fun g h => ?_,fun i t d hd hpos j => ?_⟩
  · obtain ⟨hs,⟨ha,hb⟩,hc,hd⟩ := z.central g (h 0) (h 1)
    refine ⟨m.centralizes (fun i => ?_) (fun i => ?_),fun a => hs _ _⟩
    · rw [x]; fin_cases i
      exact ha
      exact hc
    · rw [y]; fin_cases i
      exact hb.neg_right
      exact hd.neg_right
  · fin_cases i
    · refine anchor_member q hz (fun _ => rfl) 0 t z.zh
        (congrFun x 0) (congrFun y 0) hpos ?_ j
      simp_rw [hor]; exact z.row hd t
    · refine anchor_member q hz (fun _ => rfl) 1 t z.zv
        (congrFun x 1) (congrFun y 1) hpos ?_ j
      simp_rw [vert]; exact z.col hd t

end OAI.NumberTheory.BSD.RADCOM.C11.XY
