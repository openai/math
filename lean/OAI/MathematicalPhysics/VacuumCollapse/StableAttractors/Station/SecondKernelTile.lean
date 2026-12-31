module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRank
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Trip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelEvolution -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Repeat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralQuasi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Moll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-!
# Kernel compatibility under period repetition

For [V] J, also I1.6. Repeating a period an integer number of
times simply replaces the unstable action by a power; all the
responses, dark spaces, and rank tests of `Rank` are preserved.

The unstable subspace is unchanged. The retarded orbit is
literally unchanged: the defining property of the choice
is the same. Even for continued solutions (defined by their
full sequence of period seeds) we prove this, by uniqueness
on the coarser grid and invariance of finer reads under agreement
on the cylinder.

`Spool` implements the compatibility results; `Tiles` is the API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

noncomputable section

open Beat
variable {c : Source.Config}

/-- Compatibility across a given identification of unstable spaces. -/
public structure Tiles (s : Station c) (R : ℝ) (n : ℕ) (e : s.U ≃L[ℝ] (s.tile n).U) : Prop where
  act (b) : (s.tile n).orbit.act (e b) = e ((s.orbit.act ^ n) b)
  C {p} : s.Inlet R p → ∀ b, (s.tile n).C p (e b) = s.C p b
  B {p} : s.Outlet R p → (s.tile n).B p = e (s.B p)
  K {p q} : s.Outlet R p → s.Inlet R q → (s.tile n).K p q = s.K p q
  inDark (b) : e b ∈ (s.tile n).inDark R ↔ b ∈ s.inDark R
  outDark (v : s.U →L[ℝ] ℝ) :
    v.comp e.symm.toContinuousLinearMap ∈ (s.tile n).outDark R ↔ v ∈ s.outDark R
  pbh : (s.tile n).PBH R ↔ s.PBH R
  backward (v : s.U →L[ℝ] ℝ) :
    (s.tile n).backward (v.comp e.symm.toContinuousLinearMap) = s.backward v
  forwardEq (b) : (s.tile n).forward (e b) = s.forward b

-- begin internal

namespace Spool

open scoped Accelerate FastAdditive
open Set Filter Kernel Aug Beat Weak Veil

variable [c.Ready] {s : Station c} {R : ℝ}
variable {n : ℕ} (hs : s.Good) (hn : 0 < n)
include hs hn

local notation "u" => s.tile n
local notation "p" => s.orbit
local notation "q" => Station.orbit u

/-! ## Unchanged unstable subspace, powered action -/

lemma proj : outerProj ((q).mono (work c)) 1 = outerProj ((p).mono (work c)) 1 := by
  rw [hs.tile_mono hn work_working]
  simpa only [one_pow] using (hs.host.mono_quasi work_working).outerProj_pow hn

lemma subspace : (p).Unstable = (q).Unstable := by
  unfold Play.Unstable
  rw [proj hs hn]

def iso : (p).Unstable ≃L[ℝ] (q).Unstable := ContinuousLinearEquiv.ofEq _ _ (subspace hs hn)
local notation "e" => iso hs hn

section
omit hs hn [c.Ready]
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma val_ofEq {V W : Submodule ℝ A} (h : V = W) (b : V) :
    (ContinuousLinearEquiv.ofEq _ _ h b).val = b.val := rfl

lemma pow_aux (a : A ≃L[ℝ] A) (b : B ≃L[ℝ] B) (g : A → B)
    (h : ∀ x, b (g x) = g (a x)) (i : ℤ) (x) :
    (b ^ i) (g x) = g ((a ^ i) x) := by
  induction i using Int.induction_on with
  | zero => rw [ZEcho.zero, ZEcho.zero]
  | succ _ ih => rw [ZEcho.succ, ih, h, ZEcho.succ]
  | pred _ ih =>
    apply b.injective
    rwa [h, ← ZEcho.succ, ← ZEcho.succ, sub_add_cancel]

end

lemma val (b) : (e b).val = b.val := val_ofEq (subspace hs hn) b

lemma take (x) : (q).take x = e ((p).take x) := by
  apply Subtype.ext
  rw [val, (hs.tile hn).host.take_val, hs.host.take_val, proj hs hn]

lemma act (b) : (q).act (e b) = e (((p).act ^ n) b) := by
  apply Subtype.ext
  rw [val, (hs.tile hn).host.act_val, hs.host.act_pow_val, val, hs.tile_mono hn work_working]

lemma power (i : ℤ) (b) : ((q).act ^ i) (e b) = e (((p).act ^ (n * i : ℤ)) b) := by
  simp only [zpow_mul, zpow_natCast]
  exact pow_aux ((p).act ^ n) (q).act (e) (act hs hn) i b

/-! ## Same notions of a run, same continuation of unstable data -/

variable {x y : Run c ℝ}
omit hs hn [c.Ready] in
lemma same {I} : (q).Same I x y ↔ (p).Same I x y :=
  ⟨fun h => ⟨h.slots, h.g⟩, fun h => ⟨h.slots, h.g⟩⟩

lemma run (f) :
    (q).IsRun (.ofForce f) x ↔ (p).IsRun (.ofForce f) x := by
  constructor
  · rintro ⟨h, _, ha⟩
    have hl := (hs.tile_lin_iff hn).mp h
    rw [hs.tile_linSnap hn] at ha
    exact ⟨hl, hl.reg, ha⟩
  · rintro ⟨h, _, ha⟩
    have hl := (hs.tile_lin_iff hn).mpr h
    rw [← hs.tile_linSnap hn] at ha
    exact ⟨hl, hl.reg, ha⟩

lemma ret (f) : (q).ret f = (p).ret f := by
  simp only [Play.ret, run hs hn, same]

/- `Color` fixes all the seam reads. The finer color implies
the coarser one immediately, since a coarse seam is also a fine seam.
The other direction uses uniqueness from coarse seam data: any two
runs of this color agree on the domain; then if one has the finer
color, both do. Thus the choice of run (by epsilon) is unchanged. -/

def Color (a : Play c) (b : a.Unstable) (x : Run c ℝ) :=
  a.IsRun 0 x ∧ ∀ i : ℤ, a.linState 0 x (i * a.L) = ((a.act ^ i) b).val.val

omit hs hn in
lemma color {a : Play c} (ha : a.Host) {b} :
    Color a b x ↔ a.IsRun 0 x ∧ a.Same univ (a.continued b) x := by
  constructor
  · rintro ⟨h, r⟩
    refine ⟨h, ha.continued_unique h.lin fun i => ?_⟩
    rw [← r]
    exact ha.reads_work (f := 0) h _
  · rintro ⟨h, he⟩
    have hc := ha.dynamics.continued b
    exact ⟨h, fun i => ha.reads_encode (k := work c) five_work <|
      ha.reads_past hc.reg h.reg (he.mono (subset_univ _)) (ha.reads_continued b i)⟩

omit hs hn [c.Ready] in
lemma time (i : ℤ) : i * (q).L = ((n*i : ℤ) : ℝ) * (p).L := by
  change i * ((n : ℝ) * (p).L) = _
  push_cast; ring

lemma state (x) : (q).linState 0 x = (p).linState 0 x := hs.tile_linState hn 0 x

lemma carries {b} (h : Color p b x) : Color q (e b) x := by
  refine ⟨(run hs hn 0).mpr h.1, fun i => ?_⟩
  rw [power, val, time, state hs hn]
  exact h.2 _

lemma continued (b) : (q).continued (e b) = (p).continued b := by
  have hp := hs.host
  have hq := (hs.tile hn).host
  have he := ((color hq).mp (carries hs hn (hp.continued_spec b))).2
  apply congrArg Classical.epsilon
  funext x
  exact propext ⟨fun h => (color hp).mpr
    ⟨(run hs hn 0).mp h.1, same.mp (he.symm.trans ((color hq).mp h).2)⟩,
    carries hs hn⟩

lemma forward (b) : (u).forward (e b) = s.forward b := by
  unfold Station.forward unstableField
  rw [continued]
  rfl

/-! ## Retarded response and its eventual coefficient -/

lemma read (a f) : (q).retReading f a = (p).retReading f a := by
  unfold Play.retReading
  rw [ret hs hn]
  rfl

lemma K (a b) : (u).K a b = s.K a b := by
  simp only [Station.K, voice, read hs hn]
  rfl

lemma seam (x) (i : ℤ) : (q).seamU x i = e ((p).seamU x (n*i)) := by
  simp only [Play.seamU, Play.part, take hs hn, time, state hs hn]

lemma retU {f} (hf : Transient c f) : (q).retU f = e ((p).retU f) := by
  apply (hs.tile hn).host.retU_eq hf
  have ht := tendsto_id.const_mul_atTop' (show (0 : ℤ) < n by exact_mod_cast hn)
  filter_upwards [ht.eventually (hs.host.seam_eventually hf)] with i hi
  simpa only [seam hs hn, ret hs hn, power, id_eq] using congrArg (e) hi

/-! ## The adjoint fields themselves are preserved -/

def extend : (s.U →L[ℝ] ℝ) ≃L[ℝ] ((u).U →L[ℝ] ℝ) :=
  (e).arrowCongr (.refl ℝ ℝ)

variable (v : s.U →L[ℝ] ℝ)
local notation "V" => extend hs hn v

lemma pair (b) : V (e b) = v b := by
  change v ((e).symm (e b)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

lemma back [Tick] (z : Pt) (i) : V ((u).back z i) = v (s.back z i) := by
  let f : ER.TenF := fun y => Pi.single i (mtest s.clear Tick.n z y)
  have hf : Test s.clear f := (test_mtest ..).clm (ContinuousLinearMap.single ℝ (fun _ => ℝ) i)
  change V ((q).retU (s.labForce f)) = v ((p).retU (s.labForce f))
  simp only [retU hs hn (hs.lab_transient hf), pair]

lemma adj [Tick] : (u).adjointField V = s.adjointField v := by
  funext z
  simp only [adjointField, back]
  rfl

lemma backward : (u).backward V = s.backward v := by
  simp only [Station.backward, adj]
  rfl

lemma field [Tick] : Listener.field (s := u) (some V) 0 = Listener.field (s := s) (some v) 0 :=
  funext fun z => funext fun i => back hs hn v z i

open Junction

lemma pinned [Tick] (a) (t) :
    pin (s := u) (some V) 0 a t = pin (s := s) (some v) 0 a t := by
  simp only [pin, field]
  rfl

/-! ## Excitation B, readout C, PBH -/

variable (hl : s.Lobby R) {a : Port}
include hl

lemma B (ha : s.Outlet R a) : (u).B a = e (s.B a) := by
  have h := hs.tile hn
  have l := hl.tile hs hn
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun w => ?_
  obtain ⟨f, rfl⟩ := (extend hs hn).surjective w
  have t := B_pin h l (extend hs hn f) ((hs.outlet_tile _ hn).mpr ha) 0
  simp only [pinned] at t
  simp only [pair]
  exact tendsto_nhds_unique t (B_pin hs hl f ha 0)

lemma C (ha : s.Inlet R a) (b) : (u).C a (e b) = s.C a b := by
  have ha' := Console.inlet (hs.tile hn) (hl.tile hs hn) ((hs.inlet_tile _ hn).mpr ha)
  simp only [ha'.C_apply, continued, (Console.inlet hs hl ha).C_apply]
  rfl

omit hl in
lemma hush (f) : Repeat.Hush u R f ↔ Repeat.Hush s R f := by
  simp only [Repeat.Hush, hs.ordinary_tile n hn]

lemma input (b) : e b ∈ (u).inDark R ↔ b ∈ s.inDark R := by
  simp only [Repeat.hush_in (hs.tile hn) (hl.tile hs hn), Repeat.hush_in hs hl, hush hs hn]
  exact Repeat.hush_congr hs hl fun a ha => C hs hn hl ha.1 b

lemma output : V ∈ (u).outDark R ↔ v ∈ s.outDark R := by
  simp only [Repeat.hush_out (hs.tile hn) (hl.tile hs hn), Repeat.hush_out hs hl, hush hs hn]
  refine Repeat.hush_congr hs hl fun a ha => ?_
  simp only [Function.comp_apply, B hs hn hl ha.2, pair]

omit hs hn hl [c.Ready] in
lemma bot {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {X : Submodule ℝ A} {Y : Submodule ℝ B} (f : A ≃L[ℝ] B)
    (h : ∀ x, f x ∈ Y ↔ x ∈ X) : Y = ⊥ ↔ X = ⊥ := by
  simp only [Submodule.ext_iff, Submodule.mem_bot]
  rw [f.surjective.forall, ← map_zero f]
  simp only [h, f.injective.eq_iff]

lemma pbh : (u).PBH R ↔ s.PBH R := by
  refine and_congr (bot e (input hs hn hl)) ?_
  exact bot (A := s.U →L[ℝ] ℝ) (B := (u).U →L[ℝ] ℝ) (extend hs hn) (fun v => output hs hn v hl)

end Spool

-- end internal

public theorem Good.tiles [c.Ready] {s : Station c} {R : ℝ}
    (h : s.Good) (hl : s.Lobby R) {n : ℕ} (hn : 0 < n) :
    ∃ e, s.Tiles R n e := /-impl-/
  ⟨Spool.iso h hn,
    { act := Spool.act h hn
      C := Spool.C h hn hl
      B := Spool.B h hn hl
      K := fun _ _ => Spool.K h hn _ _
      inDark := Spool.input h hn hl
      outDark := fun v => Spool.output h hn v hl
      pbh := Spool.pbh h hn hl
      backward := Spool.backward h hn
      forwardEq := Spool.forward h hn }⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
