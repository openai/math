module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Trek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Fare


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory P2 Probe Vol Real

variable {R : Realization} {D E : R.Rect}

theorem Lens.lo (l : Lens R D) : l.pair.slope.lo = 1 - l.v/l.u := by
  have u := l.pos.trans l.lt
  change min ((l.u-l.v)/(l.u-0)) 1 = _
  rw [sub_zero,sub_div,div_self u.ne']
  exact min_eq_left (sub_le_self _ (div_nonneg l.pos.le u.le))

private theorem idle {A : Finset ℝ} (h : Disjoint D.live (A : Set ℝ)) :
    Idle A D :=
  fun _ hi => not_not.mp fun g => Set.disjoint_left.mp h g hi

/-- The simultaneous quantitative assembly theorem, allowing paths
even between different rectangles. The price C and positive slope floor
are uniform in multipliers and probes/pullbacks, depending only on
path shape and number of active axes. -/
theorem Trek.journey [R.World] (p : Trek R D E) (n : ℕ) :
    ∃ C, 0 < C ∧ ∀ (A : Finset ℝ), A.card = n → Disjoint p.axes (A : Set ℝ) →
      ∀ ⦃U⦄ ⦃f : RealMove R U D E⦄, p.Runs f →
        ∃ B : Band, ∃ g : Op R A U D E, B.slope.lo = p.floor ∧ Uniform C B g ∧ Traces f g := by
  induction p with
  | inc h =>
    simp only [axes,floor,Runs]
    refine ⟨_,zero_lt_one,?_⟩
    rintro A _ _ U _ rfl
    exact ⟨1,_,rfl,uniform_ascend _ _ h,traces_ascend U h h (.refl _ _)⟩
  | @proj i D E F h =>
    simp only [axes,floor,Runs,Set.disjoint_insert_left,Finset.mem_coe]
    have := D.volume_nonneg
    refine ⟨D.volume + 1,by positivity,?_⟩
    rintro A _ ⟨off,d⟩ U _ rfl
    have p : Fork A i D E F := ⟨h,off⟩
    exact ⟨1,_,rfl,p.uniform U (idle d),p.traces U⟩
  | @mask D l =>
    simp only [axes,floor,Runs,Set.disjoint_insert_left,Finset.mem_coe]
    obtain ⟨C,hc,k⟩ := Scene.uniform l.pair D n
    refine ⟨C,hc,?_⟩
    rintro A ha ⟨off,d⟩ U _ ⟨m,rfl⟩
    have s : Scene R l.d A D := ⟨off,l.here,idle d⟩
    rw [m.represents_real.unique m.represents_formula]
    refine ⟨l.pair.band ⊤, _,l.lo,k A ha _ s ?_ ?_, m.traces_formula s⟩
    · rw [s.stage_top]
      simpa [Lens.pair,Contact.strictPair] using m.high_u
    · intro u; exact_mod_cast m.small u
  | thenDo _ _ ih jh =>
    obtain ⟨C,hc,k⟩ := ih
    obtain ⟨C',hc',k'⟩ := jh
    simp only [axes,floor,Runs,Set.disjoint_union_left]
    refine ⟨4*(C+C'),by positivity,?_⟩
    rintro A ha ⟨d,d'⟩ U _ ⟨_,_,r,r',rfl⟩
    obtain ⟨_,_,e,h,t⟩ := k A ha d r
    obtain ⟨_,_,e',h',t'⟩ := k' A ha d' r'
    refine ⟨_,_,?_,h.comp h' hc.le hc'.le,t.comp t'⟩
    rw [← e,← e']
    rfl

theorem Trek.assembly_impl [R.World] (p : Trek R .base .base)
    (A : Finset ℝ) (ha : Disjoint p.axes (pad A)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃U⦄ ⦃g : RealOp R U⦄, p.Runs g →
      ∀ (n : ℕ) {V} (a : V ⟶ U),
      ∃ D, ∃ b : D ⟶ V,
        R.sat.loss b ≤ ENNReal.ofReal (Real.exp (-n)) ∧
        ∃ (ι : Type) (_ : Fintype ι) (f : ι → RealOp R D) (t : ι → Test R A D),
        g.res (b ≫ a) = ∑ j, f j ∧
        (Fintype.card ι : ℝ) ≤ Real.exp (C*(1+n)) ∧
        ∀ j, ((t j).band.Thin (Real.exp (-n))) ∧
          p.floor ≤ (t j).band.slope.lo ∧
          ((R.sat.over D).map R.W.incl ≫ (f j).hom =
            (t j).nom ≫ (R.sat.over D).map R.W.incl) ∧
          ∀ h : ℝ, 0 ≤ h →
            ocost (f j) (C*(1+h)) ≤ ENNReal.ofReal (Real.exp (-h)) := by
  obtain ⟨C,hc,next⟩ := p.journey (pad A).card
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < p.floor / 100 by linarith [p.floor_pos])
  refine ⟨C*(1+k),by positivity,fun U g hg n V a => ?_⟩
  obtain ⟨B,w,e,u,tr⟩ := next (pad A) rfl ha hg
  obtain ⟨D,b,r,_,ι,inst,B',w',sum,card,j⟩ := (u.step.res a).step.refine (k+n) (by positivity)
  have lo i : p.floor ≤ (B' i).slope.lo := e.ge.trans (j i).2.2.1.slope.1
  have nar i : (B' i).Narrow := by
    refine Band.narrow_of_short _ ((j i).2.2.2.1.trans_lt
      (lt_of_le_of_lt ?_ (hk.trans_le ?_)))
    · rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by positivity)]
      linarith [add_one_le_exp ((k:ℝ)+n)]
    · linarith [lo i]
  let t i : Test R A D := ⟨_,nar i,_,(j i).2.1⟩
  have idle : Idle (pad A) (.base : R.Rect) := fun _ _ => rfl
  choose f traces price using fun i => (j i).1.step.active (idle.matched idle _)
  refine ⟨D,b,r.trans (decay_anti (by simp)),ι,inst,f,t,?_,?_,fun i =>
    ⟨(j i).2.2.2.mono (exp_le_exp.mpr (by simp)),lo i,Traces.nom (t:=t i) (traces i),
      fun h hh => ?_⟩⟩
  · refine (tr.res _).unique ?_
    rw [overMap_comp_map,sum]
    exact traces_sum _ traces
  · exact card.trans (exp_le_exp.mpr (by apply sub_nonneg.mp; ring_nf; positivity))
  · refine le_trans (ocost_mono _ ?_) (price i (v:=0) le_rfl
      (by rw [roof_base,Box.volume_base,exp_zero]) h hh)
    apply sub_nonneg.mp; ring_nf; positivity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
