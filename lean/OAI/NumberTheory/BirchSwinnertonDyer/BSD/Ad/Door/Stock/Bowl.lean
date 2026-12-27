module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.VisitCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Line.Arena
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Remit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Sap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Depth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.Filling
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Meromorphic services on the marking surface

On a filling of the arena for the marking-kernel,
regular functions evaluated at markings descend and extend meromorphically.
Auxiliary poles for finite palettes need only one finite divisor per stock.

Instead of cusp formulas, we use that lifts of an ordinary location
give **all** sheets: away from this finite collection the reciprocal
of the centered coordinate is regular by removability.
Thus the coordinate is meromorphic; for the rest we can use
the ordinary pole lemma for Bark.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock
open RS Laurent Filter _root_.Topology Topology Common.TruncPath

variable {B : Latch} {t : Tip B.U} (S : Stock B t)

lemma hol_eval (s u) : HolAt (fun v => S.eval v s) u := by
  have hr : ÉtAt (road u) 0 :=
    ((Line.ét_z _).comp_étAt_iff ((road_motion u).self_of_nhds).1).mp
      ((ét_add_left _ _).congr ((road_motion u).mono fun _ h => h.2.symm))
  rw [← road_zero u, ← hr.holAt_comp_iff, holAt_complex]
  exact (S.road_bud u).analytic s

def bowl : (Line.arena t.base).Filling S.mon.ker :=
  (Arena.exists_filling ..).some

abbrev Row := Loop t.base ⧸ S.mon.ker

def serve (x : S.bowl.X) : S.X.S →+* ℂ :=
  S.eval (Function.invFun S.bowl.proj x)

lemma serve_proj (u) : S.serve (S.bowl.proj u) = S.eval u := by
  obtain ⟨g,hg,e⟩ := S.bowl.proj_eq.mp
    (Function.invFun_eq (f:=S.bowl.proj) ⟨u,rfl⟩).symm
  rw [serve,← e]
  apply RingHom.ext
  intro s
  rw [S.eval_smul,MonoidHom.mem_ker.mp hg,inv_one,S.deck_one]

lemma hol_serve (s u) : HolAt (fun x => S.serve x s) (S.bowl.proj u) := by
  rw [← (S.bowl.ét_proj _).holAt_comp_iff]
  simpa only [Function.comp_def, S.serve_proj] using S.hol_eval s u

abbrev y (x) := S.serve x S.X.z

lemma y_proj (u) : S.y (S.bowl.proj u) = Line.z u := by
  rw [y,S.serve_proj,S.eval_z]

private lemma eventually_proj (x) : ∀ᶠ z in 𝓝[≠] x, z ∈ Set.range S.bowl.proj :=
  nhdsNE_le_cofinite _ S.bowl.finite_ends

private lemma seats {u v : Univ t.base} (h : Line.z u = Line.z v) :
    ∃ i : S.Row, S.bowl.proj (i.out • u) = S.bowl.proj v := by
  obtain ⟨g,rfl⟩ := Line.z_eq.mp h
  let i : S.Row := ↑g
  exact ⟨i,S.bowl.proj_eq.mpr ⟨g / i.out, QuotientGroup.eq_iff_div_mem.mp
    (by simp [i]), by rw [div_eq_mul_inv, mul_smul,inv_smul_smul]⟩⟩

private lemma clearance (u) {x}
    (hx : ∀ i : S.Row, S.bowl.proj (i.out • u) ≠ x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝[≠] x, r ≤ ‖S.y z - Line.z u‖ := by
  have hr : Tendsto (road u) (𝓝 0) (𝓝 u) := by
    simpa [road_zero] using (road_motion u).self_of_nhds.1.tendsto
  have h : ∀ᶠ p in 𝓝 ((0:ℂ),x), (p.2 ∈ Set.range S.bowl.proj) →
      S.y p.2 - Line.z u ≠ p.1 := by
    have tf : ContinuousAt Prod.fst ((0:ℂ),x) := continuousAt_fst
    have hs (i : S.Row) :
        ∀ᶠ p in 𝓝 ((0:ℂ),x), S.bowl.proj (i.out • road u p.1) ≠ p.2 :=
      ((S.bowl.continuous_proj.continuousAt.tendsto.comp
        ((Line.ét_smul i.out _).continuousAt.tendsto.comp
          (hr.comp tf.tendsto))).prodMk_nhds continuousAt_snd)
        (isClosed_diagonal.isOpen_compl.mem_nhds (hx i))
    filter_upwards [eventually_all.mpr hs,
      tf.tendsto.eventually (road_motion u)] with ⟨p,z⟩ he hp
    rintro ⟨v,rfl⟩ hb
    obtain ⟨i,hi⟩ := S.seats (u:=road u p) (v:=v) (by
      dsimp at hp hb
      rw [S.y_proj] at hb
      rw [hp.2,← hb]; abel)
    exact he i hi
  rw [nhds_prod_eq] at h
  obtain ⟨t,ht,s,hs,h⟩ := mem_prod_iff.mp h
  obtain ⟨r,hr,htr⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨r,hr,?_⟩
  filter_upwards [S.eventually_proj x, nhdsWithin_le_nhds hs] with z hz hz'
  exact le_of_not_gt fun hn => h (a := (S.y z - Line.z u,z))
    ⟨htr (mem_ball_zero_iff.mpr hn),hz'⟩ hz rfl

private lemma removable {X : Type} [TopologicalSpace X] [Surface X]
    {x : X} {f : X → ℂ} {r : ℝ}
    (h : ∀ᶠ y in 𝓝[≠] x, HolAt f y ∧ ‖f y‖ ≤ r) :
    Depth x 0 f := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  rw [depth_chart c hc, ← depth_complex]
  obtain ⟨s,hs,he⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (((c.tendstoNE hc).eventually h).and
      (nhdsWithin_le_nhds (c.open_source.mem_nhds hc)))
  have ha := Complex.differentiableOn_update_limUnder_of_bddAbove
    (f := f ∘ c) hs (fun z hz =>
      (holAt_complex.mp ((he hz).1.1.comp (c.holAt (he hz).2))).differentiableAt.differentiableWithinAt)
    ⟨r,by rintro _ ⟨z,hz,rfl⟩; exact (he hz).1.2⟩
  exact (holAt_complex.mpr (ha.analyticAt hs)).depth.congr
    (eventually_mem_nhdsWithin.mono fun z hz => Function.update_of_ne hz _ _)

lemma depth_reciprocal (u) {x}
    (hx : ∀ i : S.Row, S.bowl.proj (i.out • u) ≠ x) :
    Depth x 0 (fun z => (S.y z - Line.z u)⁻¹) := by
  obtain ⟨r,hr,h⟩ := S.clearance u hx
  apply removable (r:=r⁻¹)
  filter_upwards [S.eventually_proj x,h] with z hz h'
  obtain ⟨v,rfl⟩ := hz
  refine ⟨((S.hol_serve _ v).sub holAt_const).inv
    (norm_pos_iff.mp (hr.trans_le h')), ?_⟩
  rw [norm_inv]; gcongr

private lemma mer_y (x) : Mer x S.y := by
  by_cases hx : x ∈ Set.range S.bowl.proj
  · obtain ⟨u,rfl⟩ := hx
    exact (S.hol_serve _ u).mer
  · let u : Univ t.base := Classical.ofNonempty
    have h := S.depth_reciprocal u (fun _ e => hx ⟨_,e⟩)
    simpa [Pi.inv_def, Pi.add_def] using h.mer.inv.add (mer_const (Line.z u))

private lemma mer (s x) : Mer x (fun y => S.serve y s) := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  rw [mer_chart c hc]
  apply S.X.meromorphic_leaf _ _ _ ((mer_chart c hc).mp (S.mer_y _))
  · filter_upwards [(c.tendstoNE hc).eventually (S.eventually_proj _),
      nhdsWithin_le_nhds (c.open_source.mem_nhds hc)] with z hz hz'
    refine holAt_complex.mp (HolAt.comp (g:=fun y => S.serve y s) ?_ (c.holAt hz'))
    obtain ⟨u,hu⟩ := hz
    rw [← hu]
    exact S.hol_serve _ u
  · intro k
    simp only [serve,S.eval_C]
    exact .const ..

/-- Allowed auxiliary poles, simultaneously for a palette of regular functions. -/
theorem divisor {p : Set S.X.S} (hp : p.Finite) :
    ∃ d : S.bowl.X → ℕ, (Function.support d).Finite ∧
      ∀ x, ∀ s ∈ p, Depth x (-(d x : ℤ)) (fun y => S.serve y s) := by
  have h (x : S.bowl.X) :
      ∃ n : ℕ, (n ≠ 0 → x ∉ Set.range S.bowl.proj) ∧
        ∀ s ∈ p, Depth x (-(n:ℤ)) (fun y => S.serve y s) := by
    by_cases hx : x ∈ Set.range S.bowl.proj
    · obtain ⟨u,rfl⟩ := hx
      exact ⟨0,by simp, fun s _ => by simpa using (S.hol_serve s u).depth⟩
    apply Eventually.exists (f:=atTop)
    refine (Eventually.of_forall fun _ _ => hx).and (hp.eventually_all.mpr fun s _ => ?_)
    obtain ⟨i,hi⟩ := S.mer s x
    filter_upwards [eventually_ge_atTop (-i).toNat] with n hn
    exact hi.weaken (by omega)
  choose d hd ht using h
  exact ⟨d,S.bowl.finite_ends.subset (fun _ => hd _),ht⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock
