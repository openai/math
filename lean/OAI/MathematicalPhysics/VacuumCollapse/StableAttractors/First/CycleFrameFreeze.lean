module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveFreeze
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.ReductionAnchor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear

/-!
# Continuity of frame operators

For the topology of convergence on punctured-space windows, the
equations and linearizations are continuous losing two derivatives.
Assume temporal throughout and symmetry for metric variations.

Main results: `Gear.Freeze.err`, `derr`, `response` at the end.
Take the local operators one by one; package the `Frost`/ `Thaws`
convergence with global regularity on punctured space and representation
conditions. Regularity comes for free by applying the same convergence
lemma to constant sequences.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped Accelerate FastAdditive FastGear

open Red Filter Topology
variable {n : ℕ∞} {g h f : ℋ Met} {g₀ h₀ f₀ : Met}
  {b : ℋ Br} {b₀ : Br} {l m : ℋ GasDir} {l₀ m₀ : GasDir}

namespace Gear.Freeze

variable {d : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

public theorem of_frost {u : ℋ (X d → Y)} {u₀ : X d → Y}
    (h : Frost n u u₀) (H : Ev (let v : X d → Y := u; Frost n v v))
    (hz : Ev (u 0 = 0)) (hz₀ : u₀ 0 = 0) :
    Freeze n u u₀ :=
  ⟨by evt [H, hz]; exact ⟨hz, frost_const.mp H⟩,
   ⟨hz₀, fun x hx => (h x hx _ tendsto_const_nhds).reg⟩,
   fun _ => h⟩

public theorem br (hb : Freeze n b b₀) : Thaws n b b₀ :=
  (pack_frost (hb.reg.mono fun h => h.1) hb.reg₀.1).mp (hb.tap ())

public theorem dir (hl : Freeze n l l₀) : Thaws n l l₀ :=
  (pack_frost (hl.reg.mono fun h => h.1) hl.reg₀.1).mp (hl.tap ())

public theorem packed {w : ℕ} {u : ℋ (X d → X 3 → ℝ)} {u₀ : X d → X 3 → ℝ}
    (h : Thaws n u u₀) (H : Ev (let v : X d → X 3 → ℝ := u; Thaws n v v))
    (hr : Ev (RepGas w u)) (hr₀ : RepGas w u₀) :
    Freeze n (pack u) (pack u₀) := by
  have frost := (pack_frost hr hr₀).mpr h
  have reg : Ev (Gear.C n (pack u)) := by
    evt [hr, H]
    exact hr.glaze.mp (thaws_const.mp H)
  exact ⟨reg, hr₀.glaze.mp fun x p hx hp =>
    (h x p hx hp _ _ tendsto_const_nhds tendsto_const_nhds).reg, fun _ => frost⟩

public theorem of_br (h : Thaws n b b₀) (H : Ev (let v : Br := b; Thaws n v v))
    (hr : Ev (RepGas 4 b)) (hr₀ : RepGas 4 b₀) : Freeze n b b₀ :=
  let a := packed h H hr hr₀
  ⟨by evt [a.reg, hr] with j k; exact ⟨k, j.2⟩, ⟨hr₀, a.reg₀.2⟩, fun _ => a.frost⟩

public theorem of_dir (h : Thaws n l l₀) (H : Ev (let v : GasDir := l; Thaws n v v))
    (hr : Ev (RepGas 2 l)) (hr₀ : RepGas 2 l₀) : Freeze n l l₀ :=
  let a := packed h H hr hr₀
  ⟨by evt [a.reg, hr] with j k; exact ⟨k, j.2⟩, ⟨hr₀, a.reg₀.2⟩, fun _ => a.frost⟩

public theorem cv_field {u : ℋ (X d → Y)} {u₀ : X d → Y}
    (h : Freeze n u u₀) : Cv u u₀ := by
  apply tendsto_pi_nhds.mpr; intro x
  by_cases hx : x = 0
  · subst x; rw [h.reg₀.1]
    exact tendsto_const_nhds.congr' (h.reg.mono fun a => a.1.symm)
  exact (h.frost _ hx _ tendsto_const_nhds).val

private theorem cv_gas {w : ℕ} {u : ℋ (X d → X 3 → ℝ)} {u₀ : X d → X 3 → ℝ}
    (h : Thaws n u u₀) (hr : Ev (RepGas w u)) (hr₀ : RepGas w u₀) :
    Cv u u₀ := by
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun p => ?_
  by_cases hx : x = 0
  · subst x; rw [hr₀.zeroX]
    exact tendsto_const_nhds.congr' (hr.mono fun a => (a.zeroX _).symm)
  by_cases hp : p = 0
  · subst p; rw [hr₀.zeroP]
    exact tendsto_const_nhds.congr' (hr.mono fun a => (a.zeroP _).symm)
  exact (h _ _ hx hp _ _ tendsto_const_nhds tendsto_const_nhds).val

public theorem cv_dir (hl : Freeze n l l₀) : Cv l l₀ :=
  cv_gas hl.dir (hl.reg.mono fun h => h.1) hl.reg₀.1

public theorem cv_br (hb : Freeze n b b₀) : Cv b b₀ :=
  cv_gas hb.br (hb.reg.mono fun h => h.1) hb.reg₀.1

public theorem D (hg : Freeze (n+1) g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀)
    (hf : Freeze (n+1) f f₀) :
    Freeze n (Red.D g f) (Red.D g₀ f₀) := by
  refine of_frost (hg.frost.D ht₀ hf.frost) ?_ ?_ D_zero
  · evt [hg.reg, ht, hf.reg] with a t c
    exact a.freeze.frost.D t c.freeze.frost
  · evt []; exact D_zero

public theorem dD (hg : Freeze (n+1) g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀)
    (hh : Freeze (n+1) h h₀) (hf : Freeze n f f₀) :
    Freeze n (Red.dD g h f) (Red.dD g₀ h₀ f₀) := by
  refine of_frost (hg.frost.dD ht₀ hh.frost hf.frost) ?_ ?_ dD_zero
  · evt [hg.reg, ht, hh.reg, hf.reg] with a t c e
    exact a.freeze.frost.dD t c.freeze.frost e.freeze.frost
  · evt []; exact dD_zero

public theorem C (hf : Freeze (n+1) f f₀) : Freeze n (Red.C f) (Red.C f₀) := by
  refine of_frost hf.frost.C ?_ ?_ C_zero
  · evt [hf.reg] with a; exact a.freeze.frost.C
  · evt []; exact C_zero

public theorem Z (hg : Freeze (n+1) g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀)
    {u : ℋ Vec} {u₀ : Vec} (hu : Freeze (n+1) u u₀) :
    Freeze n (Red.Z g u) (Red.Z g₀ u₀) := by
  refine of_frost (hg.frost.Z ht₀ hu.frost) ?_ ?_ (Z_zero _)
  · evt [hg.reg, ht, hu.reg] with a t c
    exact a.freeze.frost.Z t c.freeze.frost
  · evt []; exact Z_zero _

public theorem mom (hg : Freeze n g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀)
    (hb : Freeze n b b₀) :
    Freeze n (Red.mom g b) (Red.mom g₀ b₀) := by
  refine of_frost (hb.br.mom hg.frost ht₀) ?_ ?_ (RepGas.mom_zero hb.reg₀.1)
  · evt [hg.reg, ht, hb.reg] with a t c
    exact c.freeze.br.mom a.freeze.frost t
  · evt [hb.reg] with c; exact RepGas.mom_zero c.1

public theorem dmom (hg : Freeze n g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀)
    (hh : Freeze n h h₀) (hb : Freeze n b b₀) :
    Freeze n (Red.dmom g h b) (Red.dmom g₀ h₀ b₀) := by
  refine of_frost (hb.br.dmom hg.frost ht₀ hh.frost) ?_ ?_ (RepGas.dmom_zero hb.reg₀.1)
  · evt [hg.reg, ht, hb.reg, hh.reg] with a t c e
    exact c.freeze.br.dmom a.freeze.frost t e.freeze.frost
  · evt [hb.reg] with c; exact RepGas.dmom_zero c.1

public theorem tr (hg : Freeze (n+1) g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀)
    (hb : Freeze (n+1) b b₀) :
    Freeze n (Red.tr g b) (Red.tr g₀ b₀) := by
  refine of_br (hb.br.tr hg.frost ht₀) ?_ ?_ (RepGas.tr hb.reg₀.1)
  · evt [hg.reg, ht, hb.reg] with a t c
    exact c.freeze.br.tr a.freeze.frost t
  · evt [hb.reg] with c; exact RepGas.tr c.1

public theorem dtr (hg : Freeze (n+1) g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀)
    (hh : Freeze (n+1) h h₀) (hb : Freeze (n+1) b b₀) :
    Freeze n (Red.dtr g h b) (Red.dtr g₀ h₀ b₀) := by
  refine of_br (hb.br.dtr hg.frost ht₀ hh.frost) ?_ ?_ (RepGas.dtr hb.reg₀.1)
  · evt [hg.reg, ht, hb.reg, hh.reg] with a t c e
    exact c.freeze.br.dtr a.freeze.frost t e.freeze.frost
  · evt [hb.reg] with c; exact RepGas.dtr c.1

public theorem initial (hb : Freeze n b b₀) :
    Freeze n (pack (Red.initial b)) (pack (Red.initial b₀)) := by
  refine packed hb.br.initial ?_ ?_ (RepGas.initial hb.reg₀.1)
  · evt [hb.reg] with c; exact c.freeze.br.initial
  · evt [hb.reg] with c; exact RepGas.initial c.1

private theorem thaws_pair (hl : Thaws n l l₀) (hm : Thaws n m m₀) :
    Thaws n (l*m) (l₀*m₀) :=
  fun x p hx hp u v hu hv =>
    (hl x p hx hp u v hu hv).mul (hm x p hx hp u v hu hv)

public theorem pair (hl : Freeze n l l₀) (hm : Freeze n m m₀) :
    Freeze n (pack (l*m)) (pack (l₀*m₀)) := by
  refine packed (thaws_pair hl.dir hm.dir) ?_ ?_ (RepGas.mul hl.reg₀.1 hm.reg₀.1)
  · evt [hl.reg, hm.reg] with a c; exact thaws_pair a.freeze.dir c.freeze.dir
  · evt [hl.reg, hm.reg] with a c; exact RepGas.mul a.1 c.1

end Gear.Freeze

namespace Red

public theorem Frost.atx (hg : Frost (n+2) g g₀) :
    Frost n (Tay.atx g) (Tay.atx g₀) := by
  intro x hx y hy
  refine CvJet.pi ?_
  rintro ⟨d, i, j⟩
  have h : n + d.word.length ≤ n+2 := by
    gcongr
    cases d <;> simp [Tay.Dr.word]
  have hl : CAt n (fun x : X 4 => len x ^ d.word.length) x :=
    (contDiffAt_len hx).pow _
  exact (CvJet.fixed hl hy).smul ((((hg x hx y hy).pds _ h).apply i).apply j)

section
variable {g h : Met}

public theorem Temp.gearMetric (ht : Temp g) (hg : Gear.C n g) {x : X 4} (hx : x ≠ 0) :
    MetricAt n g x :=
  ⟨hg.2 x hx, (eventually_ne_nhds hx).mono (fun y hy => (ht y hy).lorentz.symm),
    (ht x hx).lorentz.det⟩

public theorem Temp.atx_det (ht : Temp g) {x : X 4} (hx : x ≠ 0) :
    (Tay.met (Tay.atx g x)).det ≠ 0 := by
  rw [Tay.atx, Tay.met_jet (ht x hx).lorentz.symm]
  exact (ht x hx).lorentz.det

private theorem E_fn (hg : Gear.C 2 g) (ht : Temp g) :
    E g = Tay.E ∘ Tay.atx g :=
  funext fun _ => E_atx (ht.gearMetric hg)

private theorem dE_fn (hg : Gear.C 2 g) (ht : Temp g) (hh : Gear.C 2 h) (hs : h.Symm) :
    dE g h = Function.uncurry Tay.dE ∘ (fun x => (Tay.atx g x, Tay.atx h x)) :=
  funext fun x => dE_atx (ht.gearMetric hg) (hh.2 x) (fun _ => .of_forall hs)

public theorem E_zero : E g 0 = 0 := by simp [E, dens]

public theorem dE_zero : dE g h 0 = 0 := by simp [dE, E_zero, pd]

public theorem E_symm (hg : Gear.C 2 g) (ht : Temp g) : (E g).Symm := by
  rw [E_fn hg ht]
  exact fun x => (Tay.sym_eq_iff _).mp (Tay.sym_E _)

public theorem dE_symm (hg : Gear.C 2 g) (ht : Temp g)
    (hh : Gear.C 2 h) (hs : h.Symm) : (dE g h).Symm := by
  rw [dE_fn hg ht hh hs]
  exact fun x => (Tay.sym_eq_iff _).mp (Tay.sym_dE _ _)

end

public theorem pack_launch_sub {a b : GasDir} : pack (a-b) = pack a - pack b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ b, pack_add, pack_smul, neg_one_smul, ← sub_eq_add_neg]

end Red

namespace Gear.Freeze

private theorem two : (2 : ℕ∞) ≤ n+2 := le_add_self

private theorem E_aux (hg : Freeze (n+2) g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀) :
    Frost n (E g) (E g₀) := by
  rw [E_fn (hg.reg₀.lower two) ht₀]
  intro x hx y hy
  refine ((hg.frost.atx x hx y hy).smooth
    ((Tay.E_smooth (ht₀.atx_det hx)).lower le_top)).congr ?_ .rfl
  evt [hg.reg, ht] with a t
  rw [E_fn (a.lower two) t]

private theorem dE_aux (hg : Freeze (n+2) g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀)
    (hh : Freeze (n+2) h h₀) (hs : Ev h.Symm) (hs₀ : h₀.Symm) :
    Frost n (dE g h) (dE g₀ h₀) := by
  rw [dE_fn (hg.reg₀.lower two) ht₀ (hh.reg₀.lower two) hs₀]
  intro x hx y hy
  refine (((hg.frost.atx x hx y hy).prodMk (hh.frost.atx x hx y hy)).smooth
    ((Tay.dE_smooth (ht₀.atx_det hx) _).lower le_top)).congr ?_ .rfl
  evt [hg.reg, ht, hh.reg, hs] with a t c s
  rw [dE_fn (a.lower two) t (c.lower two) s]

public theorem E (hg : Freeze (n+2) g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀) :
    Freeze n (Red.E g) (Red.E g₀) := by
  refine of_frost (hg.E_aux ht ht₀) ?_ ?_ E_zero
  · evt [hg.reg, ht] with a t
    exact a.freeze.E_aux (Ev.const_iff.mpr t) t
  · evt []; exact E_zero

public theorem dE (hg : Freeze (n+2) g g₀) (ht : Ev (Temp g)) (ht₀ : Temp g₀)
    (hh : Freeze (n+2) h h₀) (hs : Ev h.Symm) (hs₀ : h₀.Symm) :
    Freeze n (Red.dE g h) (Red.dE g₀ h₀) := by
  refine of_frost (hg.dE_aux ht ht₀ hh hs hs₀) ?_ ?_ dE_zero
  · evt [hg.reg, ht, hh.reg, hs] with a t c s
    exact a.freeze.dE_aux (Ev.const_iff.mpr t) t c.freeze (Ev.const_iff.mpr s) s
  · evt []; exact dE_zero

variable {u v : ℋ Frame} {u₀ v₀ : Frame}

private theorem one : n+1 ≤ n+2 := by gcongr; decide
private theorem zero : n ≤ n+2 := le_self_add

public theorem metric (hu : Freeze n u u₀) : Freeze n u.g u₀.g := hu.fst.fst

public theorem beta (hu : Freeze n u u₀) : Freeze n u.β u₀.β := hu.fst.snd.fst

public theorem stress (hu : Freeze n u u₀) : Freeze n u.S u₀.S := hu.fst.snd.snd.snd

public theorem gauge (hu : Freeze n u u₀) : Freeze n u.a u₀.a := hu.fst.snd.snd.fst

public theorem bright (hu : Freeze n u u₀) : Freeze n u.b u₀.b := hu.snd

/-- Local convergence includes pointwise convergence. -/
public theorem cv_frame (hu : Freeze n u u₀) : Cv u u₀ := by
  simp only [Cv, Prod.tendsto_iff]
  exact ⟨⟨hu.metric.cv_field, hu.beta.cv_dir,
          hu.gauge.cv_field, hu.stress.cv_field⟩, hu.bright.cv_br⟩

public theorem err (hu : Freeze (n+2) u u₀) (ht : Ev (Temp u.g)) (ht₀ : Temp u₀.g) :
    Freeze n u.err u₀.err := by
  have U := hu.lower one
  have u' := hu.lower zero
  simp only [Frame.err, pack_launch_sub]
  apply prod (((hu.metric.E ht ht₀).sub (u'.metric.mom ht ht₀ u'.bright)).sub u'.stress)
  apply prod (U.metric.C.sub u'.gauge)
  apply prod (U.metric.D ht ht₀ U.stress)
  apply prod (U.metric.tr ht ht₀ U.bright)
  exact u'.bright.initial.sub (u'.beta.pair u'.beta)

public theorem derr (hu : Freeze (n+2) u u₀) (ht : Ev (Temp u.g)) (ht₀ : Temp u₀.g)
    (hv : Freeze (n+2) v v₀) (hs : Ev v.g.Symm) (hs₀ : v₀.g.Symm) :
    Freeze n (u.derr v) (u₀.derr v₀) := by
  have U := hu.lower one
  have V := hv.lower one
  have u' := hu.lower zero
  have v' := hv.lower zero
  have mom := (u'.metric.dmom ht ht₀ v'.metric u'.bright).add (u'.metric.mom ht ht₀ v'.bright)
  simp only [Frame.derr, pack_launch_sub, two_mul]
  apply prod (((hu.metric.dE ht ht₀ hv.metric hs hs₀).sub mom).sub v'.stress)
  apply prod (V.metric.C.sub v'.gauge)
  apply prod ((U.metric.dD ht ht₀ V.metric u'.stress).add (U.metric.D ht ht₀ V.stress))
  apply prod ((U.metric.dtr ht ht₀ V.metric U.bright).add (U.metric.tr ht ht₀ V.bright))
  exact v'.bright.initial.sub ((u'.beta.add u'.beta).pair v'.beta)

public theorem response (hu : Freeze (n+2) u u₀) (ht : Ev (Temp u.g)) (ht₀ : Temp u₀.g)
    (hg : Freeze (n+1) g g₀) (hgt : Ev (Temp g)) (hgt₀ : Temp g₀)
    (hv : Freeze (n+2) v v₀) (hs : Ev v.g.Symm) (hs₀ : v₀.g.Symm) :
    Freeze n (u.response g v) (u₀.response g₀ v₀) := by
  have he := hu.derr ht ht₀ hv hs hs₀
  have hz : Freeze (n+1) (u.derr v).2.1 (u₀.derr v₀).2.1 := by
    have w : Freeze (n+1+1) v.g v₀.g := by rw [add_assoc]; exact hv.metric
    exact w.C.sub (hv.gauge.lower one)
  exact (he.fst.add (hg.Z hgt hgt₀ hz)).prod he.snd.snd

end Gear.Freeze

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
