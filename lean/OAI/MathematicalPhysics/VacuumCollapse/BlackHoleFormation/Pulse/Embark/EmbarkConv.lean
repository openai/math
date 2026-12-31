module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.EmbarkBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.API
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPScriStability

/-!
# Corner convergence consequences

Restrict the power-pulled fields to scri and read the geometric trace.
This gives ordinary strong convergence of the shear in a neighborhood
of the cut, and of the charges on the cut, with small loss of order
for the latter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark

set_option autoImplicit false
public section

open SmoothBranching SmoothBranching.Extensions
open scoped AP.Reg

open _root_.Set _root_.Filter AP AP.Scri
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {k : ℕ} {a r r' : ℝ} {e : Embark} {E : ℕ → Embark}

lemma Conv.trace (h : Conv k a E e) :
    StrongNear k atTop (fun i y => (E i).u (here y)) (fun y => e.u (here y))
      {p | p.1 = a ∧ p.2 ≠ 0} := by
  obtain ⟨m, hm, -, ht⟩ := h.corner
  intro p hp
  have hc : ContinuousAt here p := contDiff_here (k := 0) |>.continuous.continuousAt
  refine (hc.eventually (ht _ ⟨hp.1, rfl, hp.2⟩)).mono fun y hy => ?_
  have hd := (contDiff_here.contDiffAt (x := y)).tendsCAt.andThen hy
  have hmy (z) : Pt.power m (here z) = here z :=
    Prod.ext (Prod.ext rfl (zero_pow hm.ne')) rfl
  simpa only [Function.comp_apply, hmy] using hd

lemma Good.read (h : e.Good k a r)
    {p : Sky} (hv : p.1 ∈ band a r) (hu : p.2 ≠ 0) :
    (e.u (here p)).t 2 = e.S p := by
  rw [here, h.bottom hv hu]
  rfl

lemma Conv.shear {m n : ℕ} (h : Conv k a E e)
    (he : e.Good m a r) (hE : ∀ᶠ i in atTop, (E i).Good n a r') :
    StrongNear k atTop (fun i => (E i).S) e.S {p | p.1 = a ∧ p.2 ≠ 0} := by
  intro p hp
  obtain ⟨_, h'⟩ := hE.exists
  have hw : ∀ᶠ q : Sky in 𝓝 p, q.1 ∈ band a r ∧ q.1 ∈ band a r' ∧ q.2 ≠ 0 :=
    (continuousAt_fst.eventually (hp.1.symm ▸ band_mem_nhds he.width)).and
      ((continuousAt_fst.eventually (hp.1.symm ▸ band_mem_nhds h'.width)).and
        (continuousAt_snd.eventually_ne hp.2))
  filter_upwards [h.trace _ hp, hw.eventually_nhds] with q hq hnear
  have hc : ContDiffAt ℝ k (fun x : State => x.t 2) (e.u (here q)) := by ap_reg
  exact (hq.andThen hc.tendsCAt).congr
    ((hE.prod_mk hnear).mono fun _ h => h.1.read h.2.2.1 h.2.2.2)
    (hnear.mono fun _ h => he.read h.1 h.2.2)

lemma Good.unemit_eq (h : e.Good k a r) {q} (hq : q ≠ 0) :
    unemit 1 level e.S (a, q) (e.u (here (a, q))) = e.inlet.bill q := by
  rw [here, h.bottom (band_mem h.width.le) hq, broadcast_self, unemit_emit]

lemma Conv.bill {m n : ℕ} (h : Conv k a E e)
    (he : e.Good m a r) (hE : ∀ᶠ i in atTop, (E i).Good n a r')
    {l : ℕ} (hl : l + 2 ≤ k) {q} (hq : q ≠ 0) :
    TendsCAt l atTop (fun i => (E i).inlet.bill) e.inlet.bill q := by
  have hl' : (l : ℕ∞ω) + 2 ≤ k := by exact_mod_cast hl
  let p := (a, q)
  have hbot := ((h.trace p ⟨rfl, hq⟩).self_of_nhds).of_le
    ((le_self_add.trans hl') : (l : ℕ∞ω) ≤ k)
  have hs := ((h.shear he hE p ⟨rfl, hq⟩).self_of_nhds).of_le hl'
  rw [show (l : ℕ∞ω) + 2 = (l : ℕ∞ω) + 1 + 1 by rw [add_assoc]; rfl] at hs
  have hu := TendsCAt.scri_unemit (k := (l : ℕ∞ω)) (z := a) (p := p)
    (e := fun _ _ => 1) (e₀ := fun _ => 1)
    (L := fun _ x => level x.2) (L₀ := fun x => level x.2)
    (contDiffAt_snd.tendsCAt.andThen hs) contDiffAt_const.tendsCAt hq
    (show tilt level p ≠ 0 from by rw [tilt_level]; simp) contDiffAt_const.tendsCAt
    (contDiffAt_snd.tendsCAt.andThen hbot)
  have hi : ContDiffAt ℝ l (fun q => (a, a, q)) q :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  exact (hi.tendsCAt.andThen hu).congr
    ((hE.prod_mk (eventually_ne_nhds hq)).mono fun _ h => h.1.unemit_eq h.2)
    ((eventually_ne_nhds hq).mono fun _ h => he.unemit_eq h)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark
