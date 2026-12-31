module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLiftAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedgerAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic

-- internal

/-!
# Intertwining estimates at approximate vacuum data

Short local estimates in price units, for smooth waves (also useful
for branch calculations). We need only scales at a single point.
Transfer to exact differential identities on the reduced jet ring.

For example `Neat.c_wave`: if the linearized metric wave equation
holds through tolerance m, then so does the constraint wave equation
for the linearized constraint. And `Neat.x_wave` goes from an approximate
gauge-generator wave to a linearized metric wave with small constraint.

* `Neat.reduce`: vacuum and intertwining at the cut.
  We also need a square-scale m'
  in order to use physical intertwining identities.
* `logFactor`: such a scale on jets (then can transfer to the cut).
  We only assume a compatibility on z (to negligible); then z on jets is closed.
* `Neat.translate`: the smallness estimate for the original fields is
  exactly vanishing in the cut.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen

set_option autoImplicit false

@[expose] public def curlZ (fr : Frozen) (x : X 4) : Mat 4 :=
  fun i j => pd i (Raw.z ∘ fr.a) x j - pd j (Raw.z ∘ fr.a) x i

/-- Approximate vacuum: constraints, reduced equations etc. hold
through tolerance m at price slope d. -/
public structure Neat (K : Scale) (d m : ℝ) (fr : ℋ Frozen) (g : ℋ TenF)
    (x : ℋ (X 4)) : Prop where
  tolerance : m ≤ 0
  metric : K.Sym d 0 g x
  aux : K.Sym d d fr.a x
  lam : K.Sym d (m + 2*d) fr.lam x
  f : K.Sym d (m + 2*d) fr.f x
  det : K.Lo 0 (tensor g x).det
  time : K.Lo 0 ((tensor g x).inv 0 0)
  closed (w : List (Fin 4)) : K.Negl (pds w fr.curlZ x)
  equation : K.Sym d (m + 2*d) (fr.F g) x
  constraint : K.Sym d (m + d) (fr.C g) x

variable {K : Scale} {d m a : ℝ} {fr : ℋ Frozen} {g h : ℋ TenF}
variable {v : ℋ VecF} {x : ℋ (X 4)}

-- begin internal

namespace Neat
section
variable {R : Type} [CommRing R] [Algebra ℚ R] (D : Diff (Fin 4) R)

private def Intertwines (x : Sheet R) : Prop :=
  (∀ h, x.linF D (Sheet.wave h) = 0 → x.cAux D (x.linC D (Sheet.wave h)) = 0) ∧
  (∀ v, x.xAux D v = 0 → x.linF D (Sheet.wave (x.J D v)) = 0 ∧
    x.linC D (Sheet.wave (x.J D v)) = 0)

private theorem scaled_intertwines (x : Sheet R) (g : x.Good) (p : x.Vacuum D)
    {m n} (s : x.Scaled D m n) : Intertwines D x := by
  have t := x.exact_inp D
  have l : ∀ i, D i x.lam = 2 * x.z i * x.lam := fun _ => by rw [p.lam, mul_zero, D.zero]
  constructor
  · intro h e
    unfold Sheet.linF at e
    unfold Sheet.linC
    rw [Sheet.wave_inp] at e ⊢
    exact t.cAux_linC g.inv s.inp g.mul p.F p.C p.f l e
  · intro v e
    constructor
    · unfold Sheet.linF
      rw [Sheet.wave_inp]
      exact t.linF_J g.inv s.inp g.mul p.F p.C p.f l e
    · rw [g.linC_J s, e]
      funext i
      simp [Raw.mv]

end

open Scale

private theorem curl (n : Neat K d m fr g x) {s : Sheet K.J4} (l : Lift K x fr g s) :
    K.diff4.IsClosed s.z := by
  have r : K.RJ x (Raw.z ∘ fr.a) s.z := fun i => l.jet (.a (.z i))
  have p i j : K.HasJet x (fun y => Complex.ofReal (fr.curlZ y i j))
      (K.diff4 i (s.z j) - K.diff4 j (s.z i)) := by
    simp only [curlZ, Complex.ofReal_sub]
    exact (r.pd i j).sub (r.pd j i)
  have c : UCAt ⊤ fr.curlZ x := UCAt.pi fun i => UCAt.pi fun j =>
    (p i j).uc.clm Complex.reCLM
  intro i j
  let a : Mat 4 →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj j : X 4 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Mat 4 →L[ℝ] X 4))
  refine sub_eq_zero.mp ((p i j).unique ((HasJet.zero_iff (p i j).uc).mpr fun w b => ?_))
  have u := Bd.of_dom ((n.closed w b).dom.clm a)
  exact u.congr ((c _ le_top).mono fun h => (pds_clm a w h).symm)

private theorem price {ι : Type} [Fintype ι] {f : ℋ (X 4 → ι → ℝ)} (h : K.Sym d a f x) :
    (K.jetWorth d).vec a (K.jetR4 x f) :=
  (RJ.of_sym h).sym_iff.mp h

private theorem translate {R : Type} [CommRing R] [Algebra ℚ R]
    {D : Diff (Fin 4) R} {P : RateLink d K.diff4 D} {ι : Type} [Fintype ι]
    {f : ℋ (X 4 → ι → ℝ)} {z : ι → K.J4} {y : ι → R}
    (c : (K.jetWorth d).Cut m P) (j : K.RJ x f z) (r : P.vec a z y) :
    K.Sym d (a+m) f x ↔ y = 0 :=
  j.sym_iff.trans (c.small_vec r)

private theorem reduce (n : Neat K d m fr g x) :
    ∃ s : Sheet K.J4, Lift K x fr g s ∧
      ∃ R : Type, ∃ _ : CommRing R, ∃ _ : Algebra ℚ R,
      ∃ D : Diff (Fin 4) R, ∃ P : RateLink d K.diff4 D, ∃ t : Sheet R,
      (K.jetWorth d).Cut m P ∧ P.Fields s t ∧ Intertwines D t := by
  let s : Sheet K.J4 := K.jetR4 x (fr.sheet g)
  have lam : K.Sym d (m+2*d) (fun y (_ : Unit) => fr.lam y) x := Gauge.Sym.pi fun _ => n.lam
  have l : Lift K x fr g s := by
    refine Lift.of_sheet ?_ n.det.not_negl n.time.not_negl
    intro i
    cases i with
    | g i => exact RJ.of_sym n.metric i
    | a i => exact RJ.of_sym n.aux i
    | lam => exact RJ.of_sym lam ()
    | f i => exact RJ.of_sym n.f i
  have pl : (K.jetWorth d).pay (2*d+m) s.lam := by rw [add_comm]; exact price lam ()
  have pf : (K.jetWorth d).vec (2*d+m) s.f := by rw [add_comm]; exact price n.f
  have b : Sheet.Budget (K.jetWorth d) d 0 s :=
    ⟨price n.metric, by rw [zero_add]; exact price n.aux,
      pl.mono (by simpa using n.tolerance), pf.mono (by simpa using n.tolerance)⟩
  obtain ⟨R, _, _, D, P, c⟩ := K.jetCut (ι := Fin 4) d n.tolerance
  obtain ⟨t, F, G⟩ := c.fields (l.funded b n.det n.time)
  have v : t.Vacuum D :=
    ⟨(c.small F.lam).mp pl, (c.small_vec F.f).mp pf,
      (translate c l.F F.F).mp (by rw [add_comm]; exact n.equation),
      (translate c l.C F.C).mp (by rw [add_comm]; exact n.constraint)⟩
  obtain ⟨_, _, u, grad, p, q⟩ := logFactor (n.curl l) (fun i => price n.aux (.z i))
  obtain ⟨_, p⟩ := c.domain.mp p
  obtain ⟨_, q⟩ := c.domain.mp q
  exact ⟨s, l, R, _, _, D, P, t, c, F,
    scaled_intertwines D t G v (c.single.scaled F ⟨u, grad⟩ p q)⟩

end Neat

-- end internal

public section
namespace Neat
open Scale

theorem linC (n : Neat K d m fr g x) (s : K.Sym d a h x) :
    K.Sym d (a + d) (fr.linC g h) x := /-impl-/ by
  obtain ⟨_, l, _, _, _, _, _, _, c, F, t⟩ := n.reduce
  obtain ⟨q, r⟩ := c.repr (price s)
  have j := RJ.of_sym s
  exact (l.linC j).sym_iff.mpr (c.cost_vec (F.linC r.wave))

theorem J (n : Neat K d m fr g x) (s : K.Sym d a v x) :
    K.Sym d (a + d) (fr.J g v) x := /-impl-/ by
  obtain ⟨_, l, _, _, _, _, _, _, c, F, t⟩ := n.reduce
  obtain ⟨q, r⟩ := c.repr (price s)
  have j := RJ.of_sym s
  exact (l.J j).sym_iff.mpr (c.cost_vec (F.J r))

theorem c_wave (n : Neat K d m fr g x) (s : K.Sym d a h x)
    (wave : K.Sym d (a + m + 2*d) (fr.linF g h) x) :
    K.Sym d (a + m + 3*d) (fr.cF g (fr.linC g h)) x := /-impl-/ by
  obtain ⟨_, l, _, _, _, _, _, _, c, F, t⟩ := n.reduce
  obtain ⟨q, r⟩ := c.repr (price s)
  have j := RJ.of_sym s
  rw [add_right_comm] at wave
  rw [show a+m+3*d = a+d+2*d+m by ring]
  have p := t.1 q ((translate c (l.linF j) (F.linF r.wave)).mp wave)
  exact (translate c (l.cF (l.linC j)) (F.cAux (F.linC r.wave))).mpr p

theorem x_wave (n : Neat K d m fr g x) (s : K.Sym d a v x)
    (wave : K.Sym d (a + m + 2*d) (fr.xF g v) x) :
    K.Sym d (a + m + 3*d) (fr.linF g (fr.J g v)) x ∧
    K.Sym d (a + m + 2*d) (fr.linC g (fr.J g v)) x := /-impl-/ by
  obtain ⟨_, l, _, _, _, _, _, _, c, F, t⟩ := n.reduce
  obtain ⟨q, r⟩ := c.repr (price s)
  have j := RJ.of_sym s
  rw [add_right_comm] at wave
  rw [show a+m+3*d = a+d+2*d+m by ring,
    show a+m+2*d = a+d+d+m by ring]
  obtain ⟨p, p'⟩ := t.2 q ((translate c (l.xF j) (F.xAux r)).mp wave)
  exact ⟨(translate c (l.linF (l.J j)) (F.linF (F.J r).wave)).mpr p,
    (translate c (l.linC (l.J j)) (F.linC (F.J r).wave)).mpr p'⟩

end Neat
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen
