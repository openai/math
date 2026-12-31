module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Wedge.Compact.FarTrace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Geom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ProjectionFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto

/-!
# Unit round cuts from the compact trace

By the DN state-metric relation in the interior and passage to the limit, our
compact trace reads off:
* the angular velocity of P generators (`P` here the past-flow sky);
* an orthonormal frame for section metrics.

In particular angular velocity extends C¹ through the past endpoint, and section
metrics approach round. Now use `Transport`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Wedge.Compact

set_option autoImplicit false

open Extensions

open Set _root_.Filter Topology
open DN
open DN.Geom hiding sky rate
open PastFlow hiding Here
open scoped Accelerate FastAdditive

def edge (p : ℝ) (s : Spin) : Shell := ((u p,0),s)

def frame (Δ : Label → State) (p : ℝ) (s : Spin) :=
  Mat.one 2 + p • horiz (Δ (p,s))

structure EdgeRead (g : X 4 → Mat 4) (Δ : Label → State) (p : ℝ) (s : Spin) : Prop where
  shift :
    drift (edge p s) (g (project (edge p s))) = p^5 • bh (Δ (p,s))
  ortho :
    (celestial g (edge p s)).pull (frame Δ p s).tp = Mat.one 2

variable {g : X 4 → Mat 4} {G d : ℝ} {e : Exterior} {v r δ : DN.Field}
  {Δ : Label → State} {p : ℝ} {s : Spin}

lemma here (hp : p ∈ I) (hs : ‖s‖ = 1) : Here (edge p s) := ⟨neg hp, hs⟩

lemma shift_horiz (t : Tracks G d v e r δ) (hp : p ∈ I) (s n) :
    let x := args n (p,s)
    let y := point G x
    bh (v y) = bh (r y) + p^5 • bh (p^5 • δ x) ∧
    horiz (v y) = horiz (r y) + p • horiz (p^5 • δ x) := by
  intro x y
  have D' : D x = (p^4)⁻¹ := D_eq hp _ _
  have w' : w x = p^6 := w_eq hp _ _
  constructor
  · funext i
    have h := congrArg (fun z => bh z i) (t.plus x)
    simp [bh, b, field, compress, factor, z, cyl, scale, iz.p, D', w'] at h ⊢
    have ne := hp.1.ne'
    field_simp at h
    linear_combination h
  · funext i j
    have h := congrArg (fun z => horiz z i j) (t.plus x)
    simp [horiz, E, field, compress, factor, z, cyl, scale, iz.p, w'] at h ⊢
    linear_combination h

lemma reference (hr : e.Model r) (hp : p ∈ I) (hs : ‖s‖ = 1)
    {y : ℋ Shell} (hy : Cv y (edge p s)) :
    Cv (bh (r y)) 0 ∧ Cv (horiz (r y)) (Mat.one 2) := by
  have mem : edge p s ∈ tube e.shape := by
    refine ⟨Or.inl (Or.inr ⟨le_add_of_le_of_nonneg (u_lt hp).le hr.width_pos.le, ?_⟩), hs⟩
    simp [edge, hr.width_pos.le]
  have reg := hr.sol.smooth _ mem
  obtain ⟨hb, he⟩ := hr.normalized _ mem rfl
  have hb' : bh (r (edge p s)) = 0 := by funext i; simp [bh,hb]
  rw [← hb', ← he]
  exact ⟨hy.post (bh_reg reg).continuousAt, hy.post (screen_joint reg).continuousAt⟩

lemma read (t : Tracks G d v e r δ) (tr : Trace δ Δ)
    (pack : Pack G d v) (m : Matches v g (strip G d)) (reg : PastFlow.Here g)
    (hp : p ∈ I) (hs : ‖s‖ = 1) : EdgeRead g Δ p s := by
  let y : ℋ Shell := point G (args Cur.n (p,s))
  have q := here hp hs
  have met := (reg (x := project (edge p s)) (mul_zero (u p)) (q.u.trans_lt (u_lt hp))).met
  have hy : Cv y (edge p s) :=
    Cv.congr_ev ((cv_const.prodMk_nhds (row_cv G p)).prodMk_nhds cv_const)
      (Ev.all (point_eq hp hs G Cur.n).symm)
  have pt : Ev (Point y (g (project y)) (v y)) := by
    evt []
    have mem := point_mem pack.margin.1 hp (nz hs) G Cur.n
    obtain ⟨a,pa,h⟩ := pack.det
    refine ⟨⟨?_,mem.2⟩, pa.trans_le (h _ mem), m _ mem⟩
    rw [show y = _ from point_eq hp hs G Cur.n]
    exact neg hp
  obtain ⟨hb,he⟩ := reference t.model hp hs hy
  have lim := tr.limit hp hs
  constructor
  · have lim := lim.post (bh_reg (n := 1) contDiffAt_id).continuousAt
    refine tendsto_nhds_unique (hy.post (q.drift_reg met).continuousAt) ?_
    rw [← zero_add (p^5 • _)]
    exact Cv.congr_ev (hb.add (cv_const.smul lim)) (pt.mono fun h =>
      ((shift_horiz t hp s Cur.n).1.symm.trans h.shift_eq))
  · have lim := lim.post (screen_joint (n := 1) contDiffAt_id).continuousAt
    have fr : Cv (horiz (v y)) (frame Δ p s) :=
      Cv.congr_ev (he.add (cv_const.smul lim)) (Ev.all (shift_horiz t hp s Cur.n).2.symm)
    exact tendsto_nhds_unique ((hy.post (q.cel_reg met.reg).continuousAt).pull_vc fr.tp)
      (cv_const.congr_ev (pt.mono fun h => h.section_ortho.symm))

def columns (s : Spin) := Geom.sky (0, s)

lemma columns_reg (s : Spin) : CAt 1 columns s :=
  (sky_reg _).comp s (contDiffAt_const.prodMk contDiffAt_id)

lemma angle {x} (q : Here x) (h) :
    fderiv ℝ Opt.dir (project x) (Opt.f (project x) h • Opt.N (project x) h)
      = (Geom.sky x).mv (drift x h) := by
  let v := Opt.f (project x) h • Opt.N (project x) h
  let w := (bg x).inv.mv v
  have eq : drift x h = ![w 2, w 3] := by
    change iota.tp.mv w = _
    funext i; fin_cases i <;> simp [Mat.mv, Mat.tp, iota, Fin.sum_univ_succ]
  change fderiv ℝ Opt.dir _ v = _
  rw [eq, ← show (bg x).mv w = v from Mat.mv_inv_mv q.bg_det v, bg_mv,
    map_add, map_add, map_smul, map_smul, Opt.dir_L q.ret_neg, Opt.dir_U q.ret_neg,
    Opt.dir_A q.ret_neg (q.sky_tan _)]
  simp

variable (tr : Trace δ Δ)
  (rd : ∀ ⦃p s⦄, p ∈ I → ‖s‖ = 1 → EdgeRead g Δ p s)

include tr rd

lemma spin_eq (hp : p < 1) (hs : ‖s‖ = 1) {m} (hm : theta s = ang m) :
    (sky g).spin p m = (4 : ℝ) • (columns s).mv (bh (Δ (p,s))) := by
  unfold Sky.spin Sky.V Sky.lapse
  rw [← hm]
  change fderiv ℝ Opt.dir (project (edge p s))
    ((rate p * Opt.f (project (edge p s)) (g (project (edge p s)))) •
      Opt.N (project (edge p s)) (g (project (edge p s)))) = _
  rw [mul_smul, map_smul, rate]
  split
  next pos =>
    have i : p ∈ I := ⟨pos,hp⟩
    rw [angle (here i hs), (rd i hs).shift, Mat.mv_smul, smul_smul,
      div_mul_cancel₀ _ (pow_ne_zero _ pos.ne')]
    rfl
  next np =>
    have hb : bh 0 = 0 := rfl
    rw [tr.zero _ ⟨hp,nz hs⟩ (not_lt.mp np), hb, Mat.mv_zero, smul_zero, zero_smul]

lemma spin_reg {m} (hm : m ≠ 0) : CAt 1 (Function.uncurry (sky g).spin) (0,m) := by
  obtain ⟨σ,hσ,loc⟩ := theta_local hm
  have hs := loc.self_of_nhds.1
  have r : CAt 1 (fun x : ℝ × X 3 => σ x.2) (0,m) := (hσ.lower le_top).chain contDiffAt_snd
  have z := tr.smooth (0,σ m) ⟨zero_lt_one,nz hs⟩
  refine CAt.congr ((CAt.const (4 : ℝ)).smul
    (((columns_reg _).chain r).mv (bh_reg (z.chain (f := fun x : ℝ × _ => (x.1,σ x.2))
      (contDiffAt_fst.prodMk r))))) ?_
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds zero_lt_one),
    continuousAt_snd.eventually loc] with y hy ly
  exact spin_eq tr rd hy ly.1 ly.2

omit tr rd in
lemma solve_pull {G A : Mat 2} (h : G.pull A = Mat.one 2) :
    (Mat.one 2).pull A.inv = G := by
  have ne : A.det ≠ 0 := by
    intro e
    have := congrArg Mat.det h
    simp [e] at this
  rw [← h, Mat.pull_inv_cancel _ ne]

lemma celestial_cv {p : ℋ ℝ} {q : ℋ Spin} {s}
    (hp : Cv p 0) (hq : Cv q s) (hs : ‖s‖ = 1)
    (m : Ev (p ∈ I ∧ ‖q‖ = 1)) :
    Cv (celestial g (edge p q)) (Mat.one 2) := by
  have z := tr.smooth (0,s) ⟨zero_lt_one,nz hs⟩
  have hz := Cv.post (hp.prodMk_nhds hq) (screen_joint z).continuousAt
  have fr : Cv (frame Δ p q) (Mat.one 2) := by
    simpa only [zero_smul, add_zero] using! (cv_const (a := Mat.one 2)).add (hp.smul hz)
  have b := (cv_const (a := Mat.one 2)).pull_vc (fr.tp.mat_inv (by simp))
  rw [Mat.tp_one, Mat.inv_one, Mat.pull_one] at b
  exact Cv.congr_ev b (m.mono fun h => solve_pull (rd h.1 h.2).ortho)

omit tr rd in
lemma dot_cv {d} {u v : ℋ (X d)} {a b} (hu : Cv u a) (hv : Cv v b) :
    Cv (u ⬝ᵥ v) (a ⬝ᵥ b) :=
  Cv.post (hu.prodMk_nhds hv) (continuous_fst.dotProduct continuous_snd).continuousAt

omit tr rd in
lemma sect_angular (hp : p ∈ I) (hs : ‖s‖ = 1)
    {n v w} (hn : theta s = n) (hv : n ⬝ᵥ v = 0) (hw : n ⬝ᵥ w = 0) :
    let x := (sky g).point p n
    let a := (columns s).tp.mv v
    let b := (columns s).tp.mv w
    a ⬝ᵥ b = v ⬝ᵥ w ∧
    a ⬝ᵥ (celestial g (edge p s)).mv b = Opt.sect x (g x) v w := by
  subst n
  intro x a b
  have q := here hp hs
  have da : (Geom.sky (edge p s)).mv a = v := q.sky_full (by rw [q.θ]; exact hv)
  have db : (Geom.sky (edge p s)).mv b = w := q.sky_full (by rw [q.θ]; exact hw)
  constructor
  · rw [← q.sky_dot, da, db]
  · rw [← Mat.bil_eq_dot, celestial, ← sect_sky, da, db]; rfl

lemma asymp : Asymptotic g := by
  refine ⟨spin_reg tr rd, ?_⟩
  intro p n v w m a b hp ip hn hv hw h
  have hm := hn.mem_closed (isClosed_shell _) (h.mono fun j => j.1)
  obtain ⟨σ,r,loc⟩ := theta_local (ne_zero_of_mem_shell hm)
  have near := hn.ev loc
  have hσ := hn.post r.continuousAt
  have cel := celestial_cv tr rd hp hσ loc.self_of_nhds.1 (ip.and (near.mono fun k => k.1))
  have col := hσ.post (columns_reg _).continuousAt
  have c := dot_cv (col.tp.mv hv) (col.tp.mv hw)
  have d := dot_cv (col.tp.mv hv) (cel.mv (col.tp.mv hw))
  have eq := ((ip.and h).and near).mono fun h =>
    sect_angular (g := g) h.1.1 h.2.1 (h.2.2.trans (ang_of_mem h.1.2.1)) h.1.2.2.1 h.1.2.2.2
  obtain ⟨e₁,e₂⟩ := Ev.and_iff.mp eq
  rw [Mat.one_mv, tendsto_nhds_unique (c.congr_ev e₁) (dot_cv hv hw)] at d
  exact d.congr_ev e₂

omit tr rd in
public theorem round (pack : Pack G d v) (m : Matches v g (strip G d))
    (reg : PastFlow.Here g) : RoundCuts g := by
  obtain ⟨_, _, _, t⟩ := pack.tracks
  obtain ⟨_, tr⟩ := trace pack.margin.1 t
  exact PastFlow.round (asymp tr (fun _ _ => read t tr pack m reg)) reg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Wedge.Compact
