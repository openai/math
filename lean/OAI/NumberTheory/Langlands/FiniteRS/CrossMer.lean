module

public import OAI.NumberTheory.Langlands.FiniteRS.Crossing
public import OAI.NumberTheory.Langlands.FiniteRS.EqualOps
import OAI.NumberTheory.Langlands.FiniteRS.CrossDiagram
import OAI.NumberTheory.Langlands.FiniteRS.CompareCross
import OAI.NumberTheory.Langlands.FiniteRS.CrossMul
import OAI.NumberTheory.Langlands.BZ.ProductTwist
import OAI.NumberTheory.Langlands.SmRep.TwistBasic

/-! # Meromorphic crossMericient of generic classes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open RepresentationTheory.Langlands

open Filter _root_.MeasureTheory BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K}
  {x y : Irr K}

/-- Meromorphic crossMericient is detected on any actual crossing. -/
def Evaluates (ψ : AddCharacter K) (x y : Irr K) (F : Mer) : Prop :=
  ∀ ⦃a b n : ℕ⦄ (h : a+b=n) ⦃π : SmRep (MGL a K)⦄ ⦃σ : SmRep (MGL b K)⦄,
    Generic ψ π → Generic ψ σ → Irr.ofRep π = x → Irr.ofRep σ = y.dual →
    ∀ᶠ s in goodLeft, ∀ c, Crossing h ψ (positive π s) (negative σ s) c → F s = c

/-- Meromorphic crossMericient for generic classes. Extended by 1 if a rank is zero. -/
def crossMer (ψ : AddCharacter K) (x y : Irr K) : MerUnits :=
  if x.rank * y.rank = 0 then 1 else Classical.epsilon fun f => Evaluates ψ x y f.val

lemma crossMer_zero (h : x.rank * y.rank = 0) : crossMer ψ x y = 1 := ite_eq_left h

variable [CrossingInput] {F G : Mer}


omit [MeasurableSpace K] [BorelSpace K] in
private lemma Generic.dia_class {a} {π : SmRep (MGL a K)} (g : Generic ψ π) :
    Irr.ofRep (FiniteRS.dia π) = (Irr.ofRep π).dual := by
  rw [Irr.dual_ofRep g.irred]
  exact (Irr.ofRep_eq_ofRep_iff g.dia.irred g.dual.irred).mpr
    ((GK.Theory.dual_isIso g.irred g.adm).trans (theta_diagram _)).symm

lemma Evaluates.flip (e : Evaluates ψ⁻¹ y x F) : Evaluates ψ x y F := by
  intro _ _ _ h _ _ gp gs xp xs
  filter_upwards [e (rev h) gs.dia gp.dia
    (by rw [gs.dia_class,xs,Irr.dual_dual]) (by rw [gp.dia_class,xp])]
    with _ k _ hc
  exact k _ hc.shift_reverse

lemma ratio_evaluates {m d} {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}
    (hm : 0 < m) (gp : Generic ψ π) (gt : Generic ψ⁻¹ τ) :
    Evaluates ψ (Irr.ofRep π) (Irr.ofRep τ)
      (Mer.const (central τ (-1)) * ratio ψ π τ) := by
  intro a b n h π' σ gp' gs xp xs
  have ha : a = m+d := congrArg Irr.rank xp
  have hb : b = m := by simpa using congrArg Irr.rank xs
  subst a; subst b
  rw [Irr.dual_ofRep gt.irred] at xs
  rw [ratio_iso ψ ((Irr.ofRep_eq_ofRep_iff gp'.irred gp.irred).mp xp).symm
    (SmRep.IsIso.refl τ)]

  filter_upwards [compare_crossing h hm gp' gt gs
    ((Irr.ofRep_eq_ofRep_iff gs.irred gt.dual.irred).mp xs)] with s k c hc
  rw [Mer.const_mul_apply,k c hc, ← mul_assoc,sign_self,one_mul]

variable (hc : ψ ≠ 1) (hx : x.Generic) (hy : y.Generic)
include hc hx hy

private lemma Evaluates.detect (e : Evaluates ψ x y F) (e' : Evaluates ψ x y G) :
    F ≠ 0 ∧ F = G := by
  have gp := generic_rep hx hc rfl
  have gs := generic_rep hy.dual hc rfl
  have h : ∀ᶠ s in goodLeft, F s ≠ 0 ∧ F s = G s := by
    filter_upwards [(eventually_crossing rfl gp gs).filter_mono good_left,
      e rfl gp gs (Irr.ofRep_repAt ..) (Irr.ofRep_repAt ..),
      e' rfl gp gs (Irr.ofRep_repAt ..) (Irr.ofRep_repAt ..)]
      with s k f g
    obtain ⟨_,a⟩ := k
    rw [f _ a,g _ a]
    exact ⟨a.ne,rfl⟩
  refine ⟨?_,good_ext (h.mono fun _ => And.right)⟩
  obtain ⟨s,a,_⟩ := h.exists
  rintro rfl
  exact a (by simp)

private lemma exists_evaluates_ge (py : 0 < y.rank) (h : y.rank ≤ x.rank) :
    ∃ F, Evaluates ψ x y F := by
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le h
  have e := ratio_evaluates py (generic_rep hx hc h) (generic_rep hy (inv_ne_one.mpr hc) rfl)
  rw [Irr.ofRep_repAt, Irr.ofRep_repAt] at e
  exact ⟨_,e⟩


lemma evaluates_crossMer (px : 0 < x.rank) (py : 0 < y.rank) :
    Evaluates ψ x y (crossMer ψ x y).val := by
  obtain ⟨F,e⟩ : ∃ F, Evaluates ψ x y F := by
    rcases le_total y.rank x.rank with h|h
    · exact exists_evaluates_ge hc hx hy py h
    · obtain ⟨_,e⟩ := exists_evaluates_ge (inv_ne_one.mpr hc) hy hx px h
      exact ⟨_,e.flip⟩
  rw [crossMer,ite_eq_right (Nat.mul_pos px py).ne']
  exact Classical.epsilon_spec (show ∃ f : MerUnits, Evaluates ψ x y f.val from
    ⟨MerUnits.ofMer F (e.detect hc hx hy e).1,e⟩)

lemma crossMer_flip : crossMer ψ x y = crossMer ψ⁻¹ y x := by
  rcases Nat.eq_zero_or_pos (x.rank * y.rank) with h|h
  · rw [crossMer_zero h,crossMer_zero ((mul_comm ..).trans h)]
  have px := Nat.pos_of_mul_pos_right h
  have py := Nat.pos_of_mul_pos_left h
  exact MerUnits.val_injective ((evaluates_crossMer hc hx hy px py).detect hc hx hy
    (evaluates_crossMer (inv_ne_one.mpr hc) hy hx py px).flip).2

omit hc hx hy

lemma crossMer_val {m d} {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}
    (hm : 0 < m) (gp : Generic ψ π) (gt : Generic ψ⁻¹ τ) :
    (crossMer ψ (Irr.ofRep π) (Irr.ofRep τ)).val =
      Mer.const (central τ (-1)) * ratio ψ π τ :=
  ((evaluates_crossMer gp.char gp.generic gt.generic
    (show 0 < m+d by omega) hm).detect gp.char gp.generic gt.generic (ratio_evaluates hm gp gt)).2


variable {a b d : ℕ} {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
  {ρ : SmRep (MGL d K)} {hab : a+b=d}

omit [CrossingInput] [MeasurableSpace K] [BorelSpace K] in
lemma lift_together {i : ρ.Hom (lowerProdAt hab π τ)} (hi : i ≠ 0) (s : ℂ) :
    ∃ j : (positive ρ s).Hom (lowerProdAt hab (positive π s) (positive τ s)), j ≠ 0 := by
  let χ := LocalChar.normPow K ((s-1)/2)
  obtain ⟨e⟩ := twist_prodAt (rev hab) τ π χ
  refine ⟨e.toHom.comp (i.twist _),fun h => hi ?_⟩
  ext v
  have k := congrArg (fun j => j v) h
  change e (i v) = 0 at k
  exact e.injective (k.trans (map_zero e).symm)

lemma crossMer_test (ga : Generic ψ π) (pa : 0 < a) (gy : y.Generic) (py : 0 < y.rank) :
    ∀ᶠ s in goodLeft, Crossing rfl ψ (positive π s) (negative y.dual.rep s)
      (crossMer ψ (Irr.ofRep π) y s) := by
  have gs := generic_rep gy.dual ga.char rfl
  filter_upwards [(eventually_crossing rfl ga gs).filter_mono good_left,
    evaluates_crossMer ga.char ga.generic gy pa py rfl ga gs rfl (Irr.ofRep_repAt ..)]
    with s h e
  obtain ⟨c,k⟩ := h
  rw [show crossMer ψ (Irr.ofRep π) y s = c from e _ k]
  exact k


lemma crossMer_mul (ga : Generic ψ π) (gb : Generic ψ τ) (gd : Generic ψ ρ)
    (pa : 0 < a) (pb : 0 < b) (gy : y.Generic)
    {i : ρ.Hom (lowerProdAt hab π τ)} (hi : i ≠ 0) :
    crossMer ψ (Irr.ofRep ρ) y = crossMer ψ (Irr.ofRep π) y * crossMer ψ (Irr.ofRep τ) y := by
  rcases Nat.eq_zero_or_pos y.rank with h|py
  · rw [crossMer_zero, crossMer_zero, crossMer_zero,mul_one] <;> rw [h,mul_zero]
  apply MerUnits.val_injective
  rw [map_mul]
  apply good_ext
  filter_upwards [crossMer_test ga pa gy py,crossMer_test gb pb gy py,
    crossMer_test gd (by omega) gy py, good_reg (crossMer ψ (Irr.ofRep π) y).val,
    good_reg (crossMer ψ (Irr.ofRep τ) y).val] with s a b d p q
  rw [Mer.mul_apply_reg p q]
  obtain ⟨_,j⟩ := lift_together hi s
  exact d.mul a b j

end OAI.NumberTheory.Langlands.FiniteRS
