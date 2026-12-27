module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Vista
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLog

/-!
# Smooth logarithmic forms

Raw forms on the interior, generated locally over a boundary point
by ambient smooth forms and logarithmic poles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

/-- Interior logarithmic differential of a function on ambient algebraic points. -/
def hook (f : K.X.space.All → ℂ) : (K.air r).Form :=
  (K.air r).dLog (fun y => f (K.sky r y))

/-- A smooth logarithmic form at `x`. -/
inductive Spiral (x : K.X.space.pt r) : (K.air r).Form → Prop where
  | plain {a} (ha : (K.dome r).Good a x) : Spiral x (K.float r a)
  | add {a b} : Spiral x a → Spiral x b → Spiral x (a+b)
  | left {f a} (hf : K.D.Clears f ⟨r,x⟩) : Spiral x a → Spiral x (K.hook r f * a)
  | congr {a b} : Spiral x a → K.Twins r x a b → Spiral x b

variable {f : K.X.space.All → ℂ}

theorem deg_hook (f) : (K.air r).Deg 1 (K.hook r f) := (K.air r).deg_dLog _

theorem odd_hook (f) : (K.air r).odd (K.hook r f) = -K.hook r f := by
  rw [(K.air r).odd_of_deg (K.deg_hook r f)]
  simp

theorem above_hook (hf : K.D.Clears f ⟨r,x⟩) :
    K.Above r (K.hook r f) x := by
  filter_upwards [K.sky_hol r hf.algAt,K.sky_nz r hf] with _ h n
  exact h.smooth.good_dLog n

theorem d_hook (hf : K.D.Clears f ⟨r,x⟩) :
    K.Twins r x ((K.air r).d (K.hook r f)) 0 := by
  filter_upwards [K.sky_hol r hf.algAt,K.sky_nz r hf] with _ h n
  exact h.smooth.d_dLog n

theorem spiral_zero (x) : K.Spiral r x 0 :=
  map_zero (K.float r) ▸ Spiral.plain (K.dome r).good_zero

theorem spiral_one (x) : K.Spiral r x 1 :=
  map_one (K.float r) ▸ Spiral.plain (K.dome r).good_one

theorem spiral_hook (hf : K.D.Clears f ⟨r,x⟩) : K.Spiral r x (K.hook r f) := by
  rw [← mul_one (K.hook r f)]
  exact (K.spiral_one r x).left hf

namespace Spiral

variable {K r} {a b : (K.air r).Form}

theorem above (h : K.Spiral r x a) : K.Above r a x := by
  induction h with
  | plain ha => exact K.above_float r ha
  | add _ _ ih ik => exact ih.add ik
  | left hf _ ih => exact (K.above_hook r hf).mul ih
  | congr _ e ih => exact ih.congr e

theorem persist (h : K.Spiral r x a) : ∀ᶠ z in 𝓝 x, K.Spiral r z a := by
  induction h with
  | plain ha => exact ha.eventually.mono fun _ => plain
  | add _ _ ih ik => filter_upwards [ih,ik] with _ a b using a.add b
  | left hf _ ih =>
    filter_upwards [ih,(Sch.All.continuous_mk r).tendsto x |>.eventually hf.eventually]
      with _ a b using a.left b
  | congr _ e ih => filter_upwards [ih,e.persist] with _ a b using a.congr b

theorem smul (h : K.Spiral r x a) (z : ℂ) : K.Spiral r x (z • a) := by
  induction h with
  | plain ha => rw [← map_smul]; exact plain (ha.smul z)
  | add _ _ ih ik => rw [smul_add]; exact ih.add ik
  | left hf _ ih => rw [← mul_smul_comm]; exact ih.left hf
  | congr _ e ih => exact ih.congr (e.smul z)

theorem neg (h : K.Spiral r x a) : K.Spiral r x (-a) :=
  neg_one_smul ℂ a ▸ h.smul (-1)

theorem sub (h : K.Spiral r x a) (g : K.Spiral r x b) : K.Spiral r x (a-b) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem sum {I : Type*} {s : Finset I} {v : I → (K.air r).Form}
    (h : ∀ i ∈ s, K.Spiral r x (v i)) :
    K.Spiral r x (∑ i ∈ s, v i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (K.spiral_zero ..) h

theorem float_mul (h : K.Spiral r x a) {c} (hc : (K.dome r).Good c x) :
    K.Spiral r x (K.float r c * a) := by
  induction h generalizing c with
  | plain ha => rw [← map_mul]; exact plain (hc.mul ha)
  | add _ _ ih ik => rw [mul_add]; exact (ih hc).add (ik hc)
  | @left f a hf _ ih =>
    rw [← mul_assoc,(K.air r).mul_of _ (K.deg_hook r f), mul_assoc]
    unfold float
    rw [← Stage.pull_odd]
    exact (ih hc.odd).left hf
  | congr _ e ih => exact (ih hc).congr ((Stage.Twins.refl _).mul e)

theorem mul (h : K.Spiral r x a) (g : K.Spiral r x b) : K.Spiral r x (a*b) := by
  induction h with
  | plain ha => exact g.float_mul ha
  | add _ _ ih ik => rw [add_mul]; exact ih.add ik
  | left hf _ ih => rw [mul_assoc]; exact ih.left hf
  | congr _ e ih => exact ih.congr (e.mul (.refl _))

theorem odd (h : K.Spiral r x a) : K.Spiral r x ((K.air r).odd a) := by
  induction h with
  | plain ha => unfold float; rw [← Stage.pull_odd]; exact plain ha.odd
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | left hf _ ih => rw [map_mul,K.odd_hook,neg_mul]; exact (ih.left hf).neg
  | congr _ e ih => exact ih.congr e.odd

theorem part (h : K.Spiral r x a) (i) : K.Spiral r x ((K.air r).part i a) := by
  induction h generalizing i with
  | plain ha => unfold float; rw [← Stage.pull_part]; exact plain (ha.part i)
  | add _ _ ih ik => rw [map_add]; exact (ih i).add (ik i)
  | @left f a hf _ ih =>
    rw [(K.deg_hook r f).part_mul]
    exact (ih _).left hf
  | congr _ e ih => exact (ih i).congr (e.part i)

theorem d (h : K.Spiral r x a) : K.Spiral r x ((K.air r).d a) := by
  induction h with
  | plain ha => exact (plain ha.d).congr (K.d_float r ha).symm
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | @left f a hf ha ih =>
    refine (ih.left hf).neg.congr (Stage.Twins.symm ?_)
    refine ((K.above_hook r hf).d_mul ha.above).trans ?_
    rw [K.odd_hook, neg_mul]
    exact (((K.d_hook r hf).mul (.refl _)).add (.refl _)).trans
      (by rw [zero_mul,zero_add]; exact .refl _)
  | congr _ e ih => exact ih.congr e.d

end Spiral

variable {K} in
theorem pull_hook (u : K ⟶ L) {f} (hf : L.D.Clears f ⟨r,u.roof r x⟩) :
    K.Twins r x (u.innerPull r (L.hook r f))
      (K.hook r (f ∘ u.outer.hom.allApp)) := by
  filter_upwards [(u.tendsto r x).eventually (L.sky_hol r hf.algAt)] with y hy
  unfold Hom.innerPull hook
  rw [(u.gust_smooth r y).pull_dLog hy.smooth]
  simp_rw [u.sky]; rfl

variable {K r} in
theorem Spiral.pull (u : K ⟶ L) {a}
    (h : L.Spiral r (u.roof r x) a) : K.Spiral r x (u.innerPull r a) := by
  induction h with
  | plain ha => rw [← u.float_pull]; exact plain (ha.pull (u.roof_smooth r x))
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | @left f a hf _ ih =>
    rw [map_mul]
    have hc : K.D.Clears (f ∘ u.outer.hom.allApp) ⟨r,x⟩ :=
      Boundary.Clears.pull hf (u.mapsTo.reaches _)
    exact (ih.left hc).congr ((pull_hook r u hf).symm.mul (.refl _))
  | congr _ e ih => exact ih.congr (u.twins r e)

theorem spiral_interior {a} : K.Spiral r (K.rise r y) a ↔ (K.air r).Good a y := by
  refine ⟨fun h => h.above.here,fun h => ?_⟩
  obtain ⟨_,e⟩ := K.rise_localIso r y
  exact (Spiral.plain (e.good_inv_iff.mpr h)).congr
    ((Stage.twins_here (K.rise_open r).isEmbedding y).mpr (e.agree_left _))

variable {K r} in
theorem Spiral.extend_zero {a} (h : K.Spiral r x a) :
    ∃ b, (K.dome r).Good b x ∧ K.Twins r x (K.float r b) ((K.air r).part 0 a) := by
  induction h with
  | plain ha =>
    unfold float; rw [← Stage.pull_part]; exact ⟨_,ha.part _,.refl _⟩
  | add _ _ ih ik =>
    obtain ⟨b,hb,e⟩ := ih
    obtain ⟨c,hc,f⟩ := ik
    exact ⟨_,hb.add hc, by rw [map_add,map_add]; exact e.add f⟩
  | @left f a _ _ _ =>
    refine ⟨0,(K.dome r).good_zero,?_⟩
    rw [map_zero,(K.deg_hook r f).part_mul,(K.air r).total.nonneg (by decide),mul_zero]
    exact .refl _
  | congr _ e ih =>
    obtain ⟨b,hb,t⟩ := ih
    exact ⟨_,hb,t.trans (e.part _)⟩

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
