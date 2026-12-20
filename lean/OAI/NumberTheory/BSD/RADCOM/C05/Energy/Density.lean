module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Shadow

/-!
# Approximating admissible flags in graph

`Deg.Adm.approx`: every admissible flag is approximated in metric **and
in degree** by simple regular flags. In fact the approximants can use
only cuts of the original flag (plus endpoints). No growth, closedness,
or algebraic laws beyond regularity of endpoints and degree zero at
bottom.

Instead of meshes: restrict to the chain of regular cuts of the flag x,
plus endpoints. Any scalar functional φ applied to degree gives a
*modular* scalar degree there! Thus on simple regular flags the degree
is affine on chords. Consider the set

    { (degree of y, b) : y simple regular, b ≤ -dist(x,y)^2 / 2 }.

It is convex. We show (degree of x, 0) is in the closure. By
Hahn–Banach separation it suffices to have, for high enough penalty c,

    sup φ(degree of y) - c * dist(x,y)^2 / 2 ≥ φ(degree of x).

By absorbing the positive scalar and completing the square, this is
the comparison of energy with objective at x, for a scalar degree
charged by x (`EBase.obj_le_energy`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L]

/-- Compare with the objective at the center of a penalty. -/
lemma EBase.fd_le_of_penalty {d : Deg L ℝ} (h : d.EBase)
    {x : F L} (hx : d.Adm x) {u : ℝ}
    (hu : ∀ y, d.FinReg y → d.fd y - dist x y ^ 2 / 2 ≤ u) :
    d.fd x ≤ u := by
  have he {y : F L} (hy : d.Adm y) :
      (d.charge x 1).obj y = d.fd y - dist x y ^ 2 / 2 + size x ^ 2 / 2 := by
    rw [obj, hy.fd_charge, smul_eq_mul, dist_sq_eq]
    ring
  have hb : (d.charge x 1).energy ≤ ((u + size x ^ 2 / 2 : ℝ) : EReal) := by
    refine energy_le_coe_iff.mpr (fun y hy => ?_)
    rw [he (h.adm hy)]
    exact add_le_add (hu y hy) le_rfl
  have hi := ((h.charge x zero_le_one).obj_le_energy (hx.charge x 1)).trans hb
  rw [EReal.coe_le_coe_iff, he hx, dist_self] at hi
  linarith only [hi]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {d : Deg L V} {x : F L}

section

variable (h : ∀ φ : V →L[ℝ] ℝ, (d.map φ).EBase)

private def hyp (d : Deg L V) (x : F L) : Set (V × ℝ) :=
  {p | ∃ y, d.FinReg y ∧ p.1 = d.fd y ∧ p.2 ≤ -(dist x y ^ 2 / 2)}

include h

-- also need d.deg_bot for integrability; follows by dual separating,
-- keep explicit primitive assumption.
variable (hb : d.deg ⊥ = 0)
include hb

private lemma convex_hyp (x : F L) : Convex ℝ (hyp d x) := by
  rintro p ⟨y,hy,hpy,hp⟩ q ⟨z,hz,hqz,hq⟩ a b ha hb' hab
  have hae : a = 1-b := by linarith only [hab]
  let t : I := ⟨b,hb', by linarith only [ha,hab]⟩
  have hw : d.FinReg (chord y z t) := (h 0).finReg_chord hy hz t
  refine ⟨_, hw, ?_, ?_⟩
  · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hpy, hqz]
    have hle (φ : V →L[ℝ] ℝ) :
        φ (a • d.fd y + b • d.fd z) ≤ φ (d.fd (chord y z t)) := by
      rw [map_add, map_smul, map_smul, ← (hy.adm_of_bot hb).fd_map,
        ← (hz.adm_of_bot hb).fd_map, ← (hw.adm_of_bot hb).fd_map, hae]
      exact (h φ).le_fd_chord hy hz t
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun φ => (hle φ).antisymm ?_
    exact neg_le_neg_iff.mp (hle (-φ))
  · have hc := cn y z t x
    change _ ≤ (1-b) * _ + b * _ - (1-b) * b * _ at hc
    rw [← hae] at hc
    change a*p.2 + b*q.2 ≤ _
    linarith only [hc, mul_le_mul_of_nonneg_left hp ha,
      mul_le_mul_of_nonneg_left hq hb', show 0 ≤ a*b*dist y z ^ 2 by positivity]

private lemma closure_hyp (hx : d.Adm x) : (d.fd x, 0) ∈ closure (hyp d x) := by
  by_contra hbad
  obtain ⟨g,u,hg,hx'⟩ := geometric_hahn_banach_closed_point
    (convex_hyp h hb x).closure isClosed_closure hbad
  let c := g (0,1)
  let C := max c 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let φ := C⁻¹ • g.comp (ContinuousLinearMap.inl ℝ V ℝ)
  have hφ (v : V) : φ v = g (v,0) / C := by rw [div_eq_inv_mul]; rfl
  have hx'' : u / C < (d.map φ).fd x := by
    rw [hx.fd_map, hφ]
    exact div_lt_div_of_pos_right hx' hC
  refine not_lt_of_ge ((h φ).fd_le_of_penalty (hx.map φ) ?_) hx''
  intro y hy
  let r := dist x y ^ 2 / 2
  have hi : (d.fd y, 0) - r • ((0,1) : V × ℝ) ∈ hyp d x := by
    refine ⟨y,hy,?_,?_⟩ <;> simp [r]
  have hgi := hg _ (subset_closure hi)
  rw [map_sub, map_smul, smul_eq_mul] at hgi
  have hle : g (d.fd y,0) - r * C ≤ u :=
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (show c ≤ C from le_max_left _ _) (by dsimp [r]; positivity))).trans hgi.le
  replace hy : d.FinReg y := hy
  rw [(hy.adm_of_bot hb).fd_map, hφ, div_sub' hC.ne', mul_comm C]
  exact div_le_div_of_nonneg_right hle hC.le

private lemma approx_chain (hx : d.Adm x) :
    ∃ y : ℕ → F L, (∀ n, d.FinReg (y n)) ∧ Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun n => d.fd (y n)) atTop (𝓝 (d.fd x)) := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp (closure_hyp h hb hx)
  change ∀ n, ∃ _, _ at hp
  choose y hy he hle using hp
  refine ⟨y,hy,?_,ht.fst_nhds.congr (fun n => he n)⟩
  have ht' : Tendsto (fun n => √(-2 * (p n).2)) atTop (𝓝 0) := by
    simpa using (ht.snd_nhds.const_mul (-2)).sqrt
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht'
  rw [dist_comm]
  exact Real.le_sqrt_of_sq_le (by linarith only [hle n])

end

/-- Approximation on the original chain, even using only cuts with thresholds
in a prescribed conull set, plus endpoints. -/
lemma Adm.approx_cuts (hx : d.Adm x) (hbot : d.Reg ⊥) (htop : d.Reg ⊤)
    (hb : d.deg ⊥ = 0) {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    ∃ y : ℕ → F L,
      (∀ n t, cut (y n) t = ⊥ ∨ cut (y n) t = ⊤ ∨ ∃ r, P r ∧ cut (y n) t = cut x r) ∧
      (∀ n, d.FinReg (y n)) ∧ Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun n => d.fd (y n)) atTop (𝓝 (d.fd x)) := by
  let D (U : L) := U = ⊥ ∨ U = ⊤ ∨ ∃ r, P r ∧ U = cut x r
  have chain {U V} (hu : D U) (hv : D V) : U ≤ V ∨ V ≤ U := by
    rcases hu with rfl|rfl|⟨r,-,rfl⟩
    · exact .inl bot_le
    · exact .inr le_top
    rcases hv with rfl|rfl|⟨s,-,rfl⟩
    · exact .inr bot_le
    · exact .inl le_top
    exact (le_total s r).imp (fun h => antitone_cut x h) (fun h => antitone_cut x h)
  let e := d.restrict D
  have ha : e.Adm x := ⟨by
    filter_upwards [hx.ae,hP] with t hr hp
    exact ⟨hr,.inr (.inr ⟨t,hp,rfl⟩)⟩, hx.integrable⟩
  have hbase (φ : V →L[ℝ] ℝ) : (e.map φ).EBase := {
    bot := ⟨hbot, .inl rfl⟩
    top := ⟨htop, .inr (.inl rfl)⟩
    deg_bot := (congrArg φ hb).trans (map_zero φ)
    inf := by
      intro u v hu hv
      rcases chain hu.2 hv.2 with huv|hvu
      · rwa [inf_eq_left.mpr huv]
      · rwa [inf_eq_right.mpr hvu]
    sup := by
      intro u v hu hv
      rcases chain hu.2 hv.2 with huv|hvu
      · rwa [sup_eq_right.mpr huv]
      · rwa [sup_eq_left.mpr hvu]
    supermod := by
      intro u v hu hv
      rcases chain hu.2 hv.2 with huv|hvu
      · rw [inf_eq_left.mpr huv, sup_eq_right.mpr huv]
      · rw [inf_eq_right.mpr hvu, sup_eq_left.mpr hvu, add_comm]
  }
  obtain ⟨y,hy,ht,hd⟩ := approx_chain hbase hb ha
  exact ⟨y, fun n t => ((hy n).reg t).2,
    fun n => (hy n).transfer (fun _ h => h.1), ht, hd⟩

lemma Adm.approx (hx : d.Adm x) (hbot : d.Reg ⊥) (htop : d.Reg ⊤) (hb : d.deg ⊥ = 0) :
    ∃ y : ℕ → F L, (∀ n, d.FinReg (y n)) ∧ Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun n => d.fd (y n)) atTop (𝓝 (d.fd x)) := by
  obtain ⟨y,-,hy⟩ := hx.approx_cuts hbot htop hb (P := fun _ => True) (.of_forall fun _ => trivial)
  exact ⟨y,hy⟩

lemma EBase.approx [LE V] (h : d.EBase) (hx : d.Adm x) :
    ∃ y : ℕ → F L, (∀ n, d.FinReg (y n)) ∧ Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun n => d.fd (y n)) atTop (𝓝 (d.fd x)) :=
  hx.approx h.bot h.top h.deg_bot

end OAI.NumberTheory.BSD.RADCOM.Deg
