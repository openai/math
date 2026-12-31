module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep.GlobalPClosedPrepDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep.GlobalPClosedSeams -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFWeak -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPEllipticBackground -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFPrepAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyData -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Bundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Simultaneous preparation, with scaling and smooth density

Principal theorem: `ClosedPrep.prepare`. Continues `Seams`.

* Assembly (`Stage`, `asm`, `system`, `identity_lam`).
* Joint estimates, in units big-O(ρ²) outside, big-O(ρ) inside
  (`Stage.Scale`, `Scale.remainder`).
* Correction (`PatchSol`, `small_patch`, `prepared`).
* Transfer to the physical statement with scaling.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep

set_option autoImplicit false
open Filter Topology
open scoped Accelerate FastAdditive

-- begin internal

open Set Global Global.HK

namespace EndData
open AFWeight

lemma from_af {d : AFData} (hs : d.Smooth) (hm : 0 < d.mass) :
    ∃ B : EndData, decode B.v = d.data := by
  obtain ⟨hm', he⟩ := encode_weak hs
  obtain ⟨R⟩ := weak_right_inverse hs hm
  have hp : Positive d.data := (hs 0).pos
  refine ⟨⟨encode d.data, fun j => ⟨?_, ?_⟩, hp.encode_pos, he, R⟩, hp.dec_enc⟩
  · rw [←weak_x]
    exact hm' j
  · exact Sym.sub ⟨fun x => (hp.encode_pos x).symm, fun x =>
      symm_encK (hp x).symm ((hs 0).symm x)⟩ .flat

end EndData

/-!
## Spatial configuration and global assembly
-/

section Assembly

open Atlas

variable {M : Atlas 3} {c : Chart 3 M}

/-- Backgrounds and gluing centers, fixed through the argument. -/
structure Stage (M : Atlas 3) (n : ℕ) where
  closed : M.Closed
  base : Background M
  ends : Fin n → EndData
  c : Fin n → Chart 3 M
  r : ℝ
  pos : 0 < r
  patch : ∀ i, Patch M (c i) (Metric.ball 0 r)
  center : ∀ i, (ecoord M (c i) base.u).1 0 = Mat.one 3
  apart : ∀ i j, i ≠ j → Disjoint (c i).dom (c j).dom

variable {n : ℕ}

lemma affine_metric (h : M.ClosedConn) (hc : c ∈ M.charts)
    {U s : Set (X 3)} (hs : IsOpen s) {z : X 3} {A : Mat 3} (ha : A.det ≠ 0)
    (hm : ∀ x ∈ s, z + A.mv x ∈ c.box ∩ U) :
    ∃ b ∈ M.charts, b.box = s ∧ (∀ p ∈ b.dom, p ∈ c.dom ∧ c.coord p ∈ U) ∧
      ∀ g x, x ∈ s → b.metric g x = (c.metric g (z + A.mv x)).pull A := by
  obtain ⟨b, hb, hbox, hp, hj⟩ := affineChart h hc z ha hs (fun x hx => (hm x hx).1)
  subst s
  refine ⟨b, hb, rfl, fun p hpb => ?_, fun g x hx => ?_⟩
  · have hx := h.maps hb hpb
    have hy := (hm _ hx).1
    rw [← h.left hb hpb, hp _ hx, h.right hc hy]
    exact ⟨h.into hc hy, (hm _ hx).2⟩
  · unfold Chart.metric
    rw [hj _ (h.into hb hx), Mat.inv_mm, Mat.inv_inv ha, Mat.pull_mm, hp _ hx]

lemma stage_exists (h : M.ClosedConn) (B : Background M) (D : Fin n → EndData) :
    ∃ s : Stage M n, s.ends = D := by
  obtain ⟨p, _⟩ := h.connected.nonempty
  let c := M.chart p
  have hc : c ∈ M.charts := h.chart p
  let e := (infinite_of_mem_nhds _ (h.box hc (h.maps hc (h.dom p)))).natEmbedding _
  let z (i : Fin n) := (e i).val
  have inj : Function.Injective z := fun _ _ he => Fin.ext (e.injective (Subtype.ext he))
  have hz (i) : z i ∈ c.box := (e i).property
  obtain ⟨U, hu, hd⟩ := (finite_range z).t2_separation
  let g := (decode B.u).1
  have gp (i) : (c.metric g (z i)).PosDef := B.positive.decode_pos.metric_pos h.toClosed hc (hz i)
  let A (i) := (c.metric g (z i)).chol.inv
  have ha (i) : (A i).det ≠ 0 := by
    unfold A
    rw [Mat.det_inv]
    exact inv_ne_zero (gp i).det_chol_pos.ne'
  have hm : ∀ᶠ x in 𝓝 0, ∀ i, z i + (A i).mv x ∈ c.box ∩ U (z i) := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun x => z i + (A i).clm x) (𝓝 0) (𝓝 (z i)) := by
      have h0 := (A i).clm.continuous.tendsto 0
      rw [map_zero] at h0
      simpa only [add_zero] using h0.const_add (z i)
    exact ht (inter_mem (h.box hc (hz i)) ((hu _).2.mem_nhds (hu _).1))
  obtain ⟨r, hr, hm'⟩ := Metric.mem_nhds_iff.mp hm
  choose b hb hbox hsub hmet using fun i => affine_metric h hc Metric.isOpen_ball (ha i)
    (z := z i) (U := U (z i)) (fun x hx => hm' hx i)
  refine ⟨⟨h.toClosed, B, D, b, r/2, half_pos hr, fun i => ⟨Region.ball _ (half_pos hr), hb i, ?_⟩,
    fun i => ?_, fun i j hn => ?_⟩, rfl⟩
  · rw [hbox, closure_ball _ (half_pos hr).ne']
    exact Metric.closedBall_subset_ball (half_lt_self hr)
  · have h0 := Metric.mem_ball_self (x := (0 : X 3)) hr
    rw [B.positive.ecoord_H h.toClosed (hb i) (by rwa [hbox]), hmet i _ _ h0,
      Mat.mv_zero, add_zero, (gp i).pull_chol_inv]
    simp [encH]
  · exact disjoint_left.mpr fun p hi hj =>
      disjoint_left.mp (hd (mem_range_self i) (mem_range_self j) (inj.ne hn))
        (hsub i p hi).2 (hsub j p hj).2

lemma ePhi_congr (h : M.Closed) {p : M} {v w : CData M}
    (he : ∀ᶠ q in 𝓝 p, val q v = val q w) (lam : ℝ) :
    ePhi M lam v p = ePhi M lam w p := by
  let c := M.chart p
  have ht : Tendsto c.pt (𝓝 (c.coord p)) (𝓝 p) := by
    have hc := h.chart p
    have ht := (h.nhds_pt hc (h.maps hc (h.dom p))).tendsto
    rwa [h.left hc (h.dom p)] at ht
  simp only [ePhi]
  refine congrArg _ (eq_phi _ ?_)
  filter_upwards [ht.eventually he] with x hx
  exact Prod.ext (congrArg (M.density2Bundle.jac c _) (val_fst hx))
    (congrArg (M.contra2Bundle.jac c _) (val_snd hx))

namespace Stage

variable (s : Stage M n)

lemma chart (i) : s.c i ∈ M.charts := (s.patch i).chart

def Off (p : M) : Prop := ∀ i, p ∉ (s.c i).dom

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : M.Bundle V}
  {p : M} {i : Fin n}

lemma coord_slot (hB : B.Good) {x} (hx : x ∈ (s.c i).box)
    (u : Fin n → X 3 → V) :
    B.coord (s.c i) (∑ j, B.paste (s.c j) (u j)) x = u i x := by
  rw [Bundle.coord_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · exact hB.coord_paste (s.chart i) _ hx
  · intro j _ hj
    have hn := disjoint_left.mp (s.apart i j hj.symm) (s.closed.into (s.chart i) hx)
    rw [Bundle.coord, B.paste_of_notMem hn, map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma zero_off (hp : s.Off p) (u : Fin n → X 3 → V) :
    (∑ j, B.paste (s.c j) (u j)) p = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun j _ => B.paste_of_notMem (hp j) _)

lemma zero_near (hB : B.Good) (hp : s.Off p) {u : X 3 → V}
    (hu : ∀ x, x ∉ Metric.ball 0 s.r → u x = 0) :
    ∀ᶠ q in 𝓝 p, B.paste (s.c i) u q = 0 := by
  have hs : Function.support u ⊆ closure (Metric.ball 0 s.r) :=
    fun x hx => subset_closure (by_contra fun hn => hx (hu x hn))
  have ht := hB.tsupport_paste (s.chart i) (s.patch i).compact (s.patch i).cl hs
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro hc
  obtain ⟨x, hx, rfl⟩ := ht hc
  exact hp i (s.closed.into (s.chart i) ((s.patch i).cl hx))

lemma spatial_ext (hB : B.Good) {f g : M → V}
    (hi : ∀ j, EqOn (B.coord (s.c j) f) (B.coord (s.c j) g) (s.c j).box)
    (ho : ∀ q, s.Off q → f q = g q) : f = g := by
  funext q
  by_cases h : ∃ j, q ∈ (s.c j).dom
  · obtain ⟨j, hj⟩ := h
    have hc := s.chart j
    rw [←hB.ijac_coord hc hj f, ←hB.ijac_coord hc hj g, hi j (s.closed.maps hc hj)]
  · exact ho q (not_exists.mp h)

end

end Stage

abbrev Changes (M : Atlas 3) (n : ℕ) := CData M × (Fin n → Fields)
abbrev Loads (M : Atlas 3) (n : ℕ) := (M → Y) × (Fin n → X 3 → Y)

namespace Stage

variable (s : Stage M n) (k : Knobs)

def extData (x : Changes M n) := s.base.u + x.1

def atCenter (x : Changes M n) (i) := ecoord M (s.c i) (s.extData x)

def pocket (x : Changes M n) (i) := k.indent (s.atCenter x i)

/-- Actual HK variables (assembly); the system will control their constraints. -/
def asm (x : Changes M n) :=
  s.extData x + ∑ i, ePaste M (s.c i) (k.addin (s.ends i) (x.2 i))

/-- Source assembly, with the same cutoffs. -/
def asrc (y : Loads M n) :=
  y.1 + ∑ i, (yBundle M).paste (s.c i) (k.addsrc (y.2 i))

def seams (x : Changes M n) :=
  ∑ i, (yBundle M).paste (s.c i) (k.edge (s.ends i) (s.atCenter x i) (x.2 i))

/-- Coupled equations, cosmological parameter zero. -/
def system (x : Changes M n) : Loads M n :=
  (ePhi M 0 (s.extData x) + s.seams k x,
    fun i => (s.ends i).eqn (x.2 i) (s.pocket k x i))

def linMap (x : Changes M n) : Loads M n :=
  (s.base.D x.1, fun i => (s.ends i).D (x.2 i))

def solver (y : Loads M n) : Changes M n :=
  (s.base.solver y.1, fun i => (s.ends i).solver (y.2 i))

def rem (x : Changes M n) : Loads M n :=
  (s.base.rem x.1 + s.seams k x,
    fun i => (s.ends i).rem (x.2 i) (s.pocket k x i))

def cos (x : Changes M n) : Loads M n := (eCosmo M (s.asm k x), 0)

def remLam (lam : ℝ) (x : Changes M n) := s.rem k x + lam • s.cos k x

lemma lin_zero : s.linMap 0 = 0 :=
  Prod.ext s.base.D_zero (funext fun i => (s.ends i).D_zero)

lemma asrc_add (y z : Loads M n) : s.asrc k (y+z) = s.asrc k y + s.asrc k z := by
  simp only [asrc, Prod.fst_add, Prod.snd_add, Pi.add_apply, Knobs.addsrc_add,
    Bundle.paste_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

lemma asrc_left (f : M → Y) : s.asrc k (f, 0) = f := by
  simp [asrc, Knobs.addsrc_zero, Bundle.paste_zero]

variable (x : Changes M n) {i : Fin n} {y : X 3}

lemma asm_left (v : CData M) : s.asm k (x + (v, 0)) = s.asm k x + v := by
  simp only [asm, extData, Prod.snd_add, add_zero, Prod.fst_add]
  abel

lemma system_def : s.linMap x + s.rem k x = s.system k x := by
  simp only [linMap, rem, system, Background.rem, EndData.rem, extData, Prod.mk_add_mk]
  exact Prod.ext (by simp [← add_assoc]) (funext fun _ => by simp)

lemma coord_asm (hy : y ∈ (s.c i).box) :
    val y (ecoord M (s.c i) (s.asm k x)) =
      val y (s.atCenter x i + k.addin (s.ends i) (x.2 i)) := by
  rw [asm, ecoord_add, atCenter, map_add, map_add]
  congr 1
  simp only [val, ecoord, Prod.fst_sum, Prod.snd_sum, LinearMap.coe_mk, AddHom.coe_mk]
  exact Prod.ext
    (s.coord_slot s.closed.dens2 hy (fun j => (k.addin _ _).1))
    (s.coord_slot s.closed.contra2 hy (fun j => (k.addin _ _).2))

lemma coord_load (hy : y ∈ (s.c i).box) :
    (yBundle M).coord (s.c i) (s.asrc k (s.system k x)) y =
      (yBundle M).coord (s.c i) (ePhi M 0 (s.extData x)) y +
        k.edge (s.ends i) (s.atCenter x i) (x.2 i) y +
        k.addsrc ((s.ends i).eqn (x.2 i) (s.pocket k x i)) y := by
  simp only [asrc, system, seams, Bundle.coord_add, Pi.add_apply, s.coord_slot s.closed.y hy]

lemma off_load {p : M} (hp : s.Off p) :
    s.asrc k (s.system k x) p = ePhi M 0 (s.extData x) p := by
  simp only [asrc, system, seams, Pi.add_apply, s.zero_off hp, add_zero]

lemma off_asm (hk : k.Fits s.r) {p : M} (hp : s.Off p) :
    ∀ᶠ q in 𝓝 p, val q (s.asm k x) = val q (s.extData x) := by
  let u (i) := k.addin (s.ends i) (x.2 i)
  have h : ∀ᶠ q in 𝓝 p, ∀ i, val q (ePaste M (s.c i) (u i)) = 0 := by
    refine eventually_all.mpr fun i => ?_
    have hz y (hy : y ∉ Metric.ball 0 s.r) : val y (u i) = 0 :=
      k.addin_off _ _ (k.off_disk hk hy)
    have h1 := s.zero_near (i := i) s.closed.dens2 hp (u := (u i).1)
      (fun y hy => congrArg Prod.fst (hz y hy))
    have h2 := s.zero_near (i := i) s.closed.contra2 hp (u := (u i).2)
      (fun y hy => congrArg Prod.snd (hz y hy))
    filter_upwards [h1, h2] with _ h1 h2 using Prod.ext h1 h2
  filter_upwards [h] with q hq
  rw [asm, map_add, map_sum, Finset.sum_eq_zero (fun i _ => hq i), add_zero]

lemma read (hk : k.Fits s.r) (i) (hy : y ∈ disk) :
    val y (dilate k.t (ecoord M (s.c i) (s.asm k x))) =
      val y ((s.ends i).whole (x.2 i) (s.pocket k x i)) := by
  rw [pocket, ← k.read_disk (s.ends i) _ _ hy]
  exact val_dil _ (s.coord_asm k x ((s.patch i).sub (k.fits_t hk hy)))

structure Good : Prop where
  fits : k.Fits s.r
  extPos : Positive (s.extData x)
  pocketGood : ∀ i, (s.ends i).Good (x.2 i) (s.pocket k x i)

lemma asm_pos (hg : s.Good k x) (hs : Sym (s.asm k x)) : Positive (s.asm k x) := by
  intro p
  by_cases h : ∃ i, p ∈ (s.c i).dom
  · obtain ⟨i, hi⟩ := h
    have hc := s.chart i
    have hy := s.closed.maps hc hi
    have hp : ((s.atCenter x i).1 ((s.c i).coord p)).PosDef :=
      s.closed.densForm.pos_coord hc hy hg.extPos
    have he := val_fst (s.coord_asm k x hy)
    rw [← s.closed.densForm.pos_at hc hi, ← ecoord_fst, he]
    apply k.safe_at _ _ _ (hg.pocketGood i) hp
    rw [←he]
    exact s.closed.densForm.symm_coord hs.H
  · rw [val_fst ((s.off_asm k x hg.fits (not_exists.mp h)).self_of_nhds)]
    exact hg.extPos p

lemma identity (hk : k.Fits s.r) (he : Sound M (s.extData x)) (ha : Sound M (s.asm k x)) :
    ePhi M 0 (s.asm k x) = s.asrc k (s.system k x) := by
  refine s.spatial_ext s.closed.y (fun i y hy => ?_) (fun p hp => ?_)
  · have hc := s.chart i
    rw [s.coord_load k x hy, ha.coord s.closed _ hc hy, he.coord s.closed _ hc hy,
      eq_phi _ ((eventually_mem_set.mpr (s.closed.box hc hy)).mono fun _ => s.coord_asm k x)]
    exact k.seam ..
  · rw [s.off_load k x hp]
    exact ePhi_congr s.closed (s.off_asm k x hk hp) _

lemma identity_lam (lam : ℝ) (hk : k.Fits s.r)
    (he : Sound M (s.extData x)) (ha : Sound M (s.asm k x)) :
    ePhi M lam (s.asm k x) = s.asrc k (s.linMap x + s.remLam k lam x) := by
  rw [phi_lambda, s.identity k x hk he ha, remLam, ← add_assoc, s.system_def,
    s.asrc_add, cos, Prod.smul_mk, smul_zero, s.asrc_left]

end Stage
end Assembly

/-!
## Preparing exterior solutions by weakly coupled corrections
-/

section Correction

open Atlas

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] {S : RawSpace E} {τ : ℋ ℝ} {f : ℋ (Bool → E)}

abbrev joint (S : RawSpace E) (T : RawSpace F) (k : Knobs) :=
  (S.rescale (inv_pos.mpr k.δpos)).prod (T.rescale (inv_pos.mpr k.pos))

lemma Bound.unresc {r} (hr : 0 < r)
    (hf : Bound τ (S.rescale (inv_pos.mpr hr)) 1 f) : Bound τ S 1 f :=
  ((inUnits hr).mp hf).trans (.const _)

lemma localLip_left (S : RawSpace E) (T : RawSpace F) (k : Knobs)
    {x} (hx : S.Has x) :
    LocalLip S (joint S T k) (fun y => (y, 0)) x := by
  refine localLip_of_bound hx fun _ _ h _ =>
    Bound.prod ((Bound.inUnits k.δpos).mpr (h.trans ?_)) (.const .zero)
  refine Gauge.Dom.of_const (C := k.δ⁻¹) (.all fun [_] => ?_)
  rw [norm_one, mul_one, abs_of_pos k.δpos, inv_mul_cancel₀ k.δpos.ne']

end

/-- Locus for transfer. We will be able to find a whole HK-neighborhood
within this locus (even for rough, not-necessarily-exact HK variables). -/
def ready (M : Atlas 3) (j : ℕ) (lam : ℝ) (P : CData M → Prop) : Set (CData M) :=
  {w | Positive w ∧ P w ∧ (ePhi M lam w = 0 →
    ∃ᶠ z in near (outside M j) w, All (outside M) j z ∧ ePhi M lam z = 0)}

namespace Stage
open ClosedPrep.Extensions
variable {M : Atlas 3} {n : ℕ} (s : Stage M n) {j : ℕ}

/-- Joint change space: measure exterior perturbations in units ρ², pocket
perturbations in units ρ. -/
abbrev xs (_s : Stage M n) (k : Knobs) (j : ℕ) : RawSpace (Changes M n) :=
  joint (outside M j) ((inside j).pi (Fin n)) k

abbrev ys (_s : Stage M n) (k : Knobs) (j : ℕ) : RawSpace (Loads M n) :=
  joint (source M j) ((target j).pi (Fin n)) k

lemma complete (k) (hj : 1200 ≤ j) : (s.ys k j).Complete := by
  have := source_complete s.closed (show 5 ≤ j by omega)
  have := target_complete (show 8 ≤ j by omega)
  infer_instance

lemma sep (k) (j : ℕ) : (s.ys k j).Sep := by
  have := source_sep s.closed j
  have := target_sep j
  infer_instance

lemma ri (hj : 1200 ≤ j) :
    ∃ K > 0, ∀ k, RightInv (s.xs k) (s.ys k) j K s.linMap s.solver := by
  obtain ⟨A, hA⟩ := s.base.ri s.closed hj
  choose B hB using fun a => (s.ends a).ri (show 22 ≤ j by omega)
  obtain ⟨L, hL⟩ := (finite_range B).bddAbove
  have hp := lt_max_of_lt_left (c := L) hA.pos
  refine ⟨_, hp, fun k => ?_⟩
  exact ((hA.weaken (le_max_left ..)).rescale (inv_pos.mpr k.δpos)).prod
    ((RightInv.pi hp fun a => (hB a).weaken
        ((hL (mem_range_self a)).trans (le_max_right ..))).rescale (inv_pos.mpr k.pos))

section
variable {s} {k : Knobs} {x : Changes M n}

lemma asm_lip (hj : 1200 ≤ j) (hk : k.Fits s.r) (hx : (s.xs k j).Has x) :
    LocalLip (s.xs k j) (outside M j) (s.asm k) x := by
  refine localLip_of_bound hx fun _ _ h _ => ?_
  refine ((Bound.std _ _ (s.base.mem hj)).add (h.fst.unresc k.δpos)).add (Bound.sum fun i => ?_)
  have hi := (h.snd.unresc k.pos).proj i
  exact (hi.addin (by omega) k _).epaste s.closed (s.patch i)
    (fun b => (hi.bd b).has.mono fun hp => k.addin_sym _ _ hp.2)
    (fun _ => .all fun _ hy => k.addin_off _ _ (k.off_disk hk hy))

lemma Good.ext_sound (hg : s.Good k x) (hj : 1200 ≤ j) (hx : (s.xs k j).Has x) :
    Sound M (s.extData x) :=
  ⟨regular (by omega) ((outside M j).add (s.base.mem hj) hx.1), hg.extPos⟩

lemma Good.sound (hg : s.Good k x) (hj : 1200 ≤ j) (hx : (s.xs k j).Has x) :
    Sound M (s.asm k x) := by
  have ha := (asm_lip hj hg.fits hx).mem
  exact ⟨regular (by omega) ha, s.asm_pos k x hg ha.2⟩

lemma Good.identity (hg : s.Good k x) (hj : 1200 ≤ j) (hx : (s.xs k j).Has x)
    (lam : ℝ) :
    ePhi M lam (s.asm k x) = s.asrc k (s.linMap x + s.remLam k lam x) :=
  s.identity_lam k x lam hg.fits (hg.ext_sound hj hx) (hg.sound hj hx)

lemma Good.cos_lip (hg : s.Good k x) (hj : 1200 ≤ j) (hx : (s.xs k j).Has x)
    {q} (hq : q ≤ j+2) :
    LocalLip (s.xs k j) (s.ys k q) (s.cos k) x := by
  have ha := asm_lip hj hg.fits hx
  have hc := (cosmo_lip s.closed (by omega) ha.mem (hg.sound hj hx).pos hq).comp ha
  exact (localLip_left _ _ k hc.mem).comp (f := fun y => eCosmo M (s.asm k y)) hc

end

/-- The simultaneous unit-disk tests, in exterior variables. -/
def Matches (k : Knobs) (j : ℕ) (ε : ℝ) (v : CData M) : Prop :=
  ∀ i, ∃ w, (coordX j disk).Bd ε (decode w - decode (s.ends i).v) ∧
    ∀ y ∈ disk, val y (dilate k.t (ecoord M (s.c i) v)) = val y w

section
variable {τ : ℋ ℝ}

/-- Configuration for the key estimates. Includes both fixed and limiting knobs. -/
structure Scale (s : Stage M n) (τ : ℋ ℝ) (j : ℕ) (k : ℋ Knobs)
    (x : ℋ (Bool → Changes M n)) : Prop where
  level : 1200 ≤ j
  fits : Ev (k.Fits s.r)
  pair : Bound τ (s.xs k j) 1 x

namespace Scale
variable {s} {k : ℋ Knobs} {x : ℋ (Bool → Changes M n)}
  (h : s.Scale τ j k x)
include h

lemma high : 13 ≤ j := le_trans (by decide) h.level

lemma ex : Bound τ (outside M j) k.δ (fun b => (x b).1) :=
  ((Bound.inUnits k.δpos).mp h.pair.fst).right

lemma pocket (a) : Bound τ (inside j) k.ρ (fun b => (x b).2 a) :=
  ((Bound.inUnits k.pos).mp h.pair.snd).right.proj a

omit h in
lemma rho_dom : ordinary.Dom k.ρ 1 :=
  dom_of_bounds (.all ⟨k.pos.le, k.le_one⟩)

lemma view (a) :
    Bound τ (coordX j (Metric.ball 0 16)) k.δ
      (fun b => k.view (s.atCenter (x b) a) - flat) := by
  have := h.high
  refine Bound.view s.pos (by omega)
    ((Bound.std _ _ (s.base.mem h.level)).out s.closed (s.patch a)) (s.center a) ?_ h.fits
  refine (h.ex.out s.closed (s.patch a)).congr (fun b => .all fun [_] => ?_)
  rw [atCenter, extData, ecoord_add, add_sub_cancel_left]

lemma indent (a) :
    Bound τ (slow j) k.δ
      (fun b => s.pocket k (x b) a) :=
  (h.view a).indent ((by decide : 6 ≤ 13).trans h.high)

variable (hg : ∀ b, Ev <| s.Good k (x b))

include hg in
lemma right (a) :
    Bound τ (target (j+1)) k.δ
      (fun b => (s.rem k (x b)).2 a) :=
  (s.ends a).rem_bound h.high (h.pocket a) (h.indent a)
    rho_dom (fun b => (hg b).mono fun hx => hx.pocketGood a)

include hg in
lemma seams :
    Bound τ (source M (j+1)) (k.price j)
      (fun b => s.seams k (x b)) := by
  unfold source
  rw [show j+1-2=j-1 by omega]
  refine Bound.sum fun a => ?_
  have hp := (h.pocket a).trans rho_dom
  have := h.high
  refine ((h.view a).edge (by omega) (s.ends a) hp
    (fun b => (hg b).mono fun hx => hx.pocketGood a)).bpaste s.closed.y (s.patch a) ?_
  exact fun _ => h.fits.mono fun hk _ hy => k.edge_off _ _ _ (k.off_disk hk hy)

variable (ht : Cv k.ρ 0)
include ht

omit h in
lemma tends : Cv k.δ 0 := by
  simpa using! ht.pow 2

lemma good (b) : Ev (s.Good k (x b)) := by
  have := h.high
  have he : Follows (s.extData (x b)) (near (outside M j) s.base.u) := by
    simpa only [add_zero] using!
      (near_const (x := s.base.u)).near_add ((h.ex.bd b).near_zero (tends ht))
  have hp := he.ev (sound_near s.closed (by omega) (s.base.mem h.level) s.base.positive)
  have ha : Ev (∀ a, (s.ends a).Good ((x b).2 a) (s.pocket k (x b) a)) :=
    eventually_all.mpr fun a => (s.ends a).good_eventually (by omega) (h.pocket a) (h.indent a) ht b
  evt [hp, ha, h.fits] with hp ha hk
  exact ⟨hk, hp.pos, ha⟩

lemma matched {ε : ℝ} (hε : 0 < ε) (b) : Ev (s.Matches k j ε (s.asm k (x b))) := by
  have := h.high
  refine eventually_all.mpr fun a => ?_
  have ha := (s.ends a).close_eventually (disk_region.high (by omega))
    (h.pocket a) (h.indent a) ht hε b
  exact (h.fits.and ha).mono fun hh => ⟨_, hh.2, fun _ => s.read _ _ hh.1 a⟩

/-- In joint units the coupled error is uniformly small: each component gains
one power of ρ over its own target scale. -/
lemma remainder (hp : ordinary.Dom (k.price j) (k.δ * k.ρ)) :
    Bound τ (s.ys k j) k.ρ (fun b => s.rem k (x b)) := by
  have hg := h.good ht
  refine Bound.prod ((Bound.inUnits k.δpos).mpr ?_) ((Bound.inUnits k.pos).mpr ?_)
  · refine Bound.blow
      (((s.base.rem_bound s.closed h.level h.ex (tends ht)).trans ?_).add
        ((h.seams hg).trans hp)) (by omega)
    refine Gauge.Dom.mul_left ?_ _
    simpa only [Knobs.δ, pow_two, mul_one] using (rho_dom (k := k)).mul_left k.ρ
  · refine Bound.pi fun a => ?_
    exact ((h.right hg a).wmono (by omega) le_rfl).rate (.all (pow_two _))

end Scale
end

lemma Good.rem_gain {s : Stage M n} {k x} (hg : s.Good k x)
    (hj : 1200 ≤ j) (hx : (s.xs k j).Has x) :
    (s.ys k (j+1)).Has (s.rem k x) := by
  have h : s.Scale 0 j k (fun _ => x) :=
    ⟨hj, .all hg.fits, Bound.std _ _ hx⟩
  have hu := h.seams (fun _ => .all hg)
  have ho := s.base.rem_gain s.closed hj hx.1 hg.extPos
  exact ⟨(source M (j+1)).add ho (hu.bd false).has_std,
    fun a => ((h.right (fun _ => .all hg) a).bd false).has_std⟩

/-- A smooth correction patch containing a smooth exact solution. -/
structure PatchSol (k : Knobs) (j : ℕ) (ε lam : ℝ) where
  K : ℝ
  A : Set (Changes M n)
  x : Changes M n
  level : 1200 ≤ j
  ri : RightInv (s.xs k) (s.ys k) j K s.linMap s.solver
  pert : Perturb (s.xs k) (s.ys k) j K (s.remLam k lam) A
  smooth : All (s.xs k) j x
  sol : s.linMap x + s.remLam k lam x = 0
  neigh : A ∈ near (s.xs k j) x
  good : ∀ y ∈ A, s.Good k y ∧ s.Matches k j ε (s.asm k y)

lemma small_patch (hj : 1200 ≤ j) {ε} (hε : 0 < ε) :
    ∃ k, k.Fits s.r ∧ ∀ᶠ lam in 𝓝 (0 : ℝ), Nonempty (s.PatchSol k j ε lam) := by
  obtain ⟨K, hK, ri⟩ := s.ri hj
  obtain ⟨k, ht, hp⟩ := Knobs.schedule j
  have hd : Cv (k.δ * 16) 0 := by simpa using! (Scale.tends ht).mul_const 16
  have fits : Ev (k.Fits s.r) := hd.eventually (ge_mem_nhds s.pos)
  have hg : Ev (∀ x, (s.xs k j).Bd 1 x → s.Good k x ∧ s.Matches k j ε (s.asm k x)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have h : s.Scale 0 j k (fun _ => x) := ⟨hj, fits, .const (.of_bd hx)⟩
    exact (h.good ht false).and (h.matched ht hε false)
  have ex := extract (S := s.xs k j) (T := s.ys k j) (f := s.rem k)
    (show 0 < 1/4/K by positivity) ht (fun _ _ hx => Scale.remainder ⟨hj, fits, hx⟩ ht hp)
  refine Ev.const_iff.mp ?_
  evt [fits, hg, ex] with hk good he
  obtain ⟨lip, small⟩ := he
  refine ⟨k, hk, ?_⟩
  have := s.complete k hj
  have := s.sep k j
  have step := patches (ri k) s.lin_zero lip small
    (fun x hx q hq => (good _ hx).1.rem_gain (hj.trans hq))
    (Z := s.cos k)
    (fun x hx => (good _ hx).1.cos_lip hj hx.has (by omega))
    (fun x hx q hq hmem => ((good _ hx).1.cos_lip (hj.trans hq) hmem (by omega)).mem)
  filter_upwards [step] with lam hl
  obtain ⟨A, hsub, hpert, x, hx, hA, sol⟩ := hl
  exact ⟨⟨K, A, x, hj, ri _, hpert, hx, sol, hA, fun _ hy => good _ (hsub hy)⟩⟩

namespace PatchSol
variable {s} {k : Knobs} {ε lam : ℝ} (P : s.PatchSol k j ε lam)

lemma self_mem : P.x ∈ P.A := self_of_near P.neigh

def v := s.asm k P.x

def lift (w) := P.x + (w - P.v, 0)

lemma assemble (w) : s.asm k (P.lift w) = w := by
  rw [lift, asm_left, v, add_sub_cancel]

lemma lift_self : P.lift P.v = P.x := by
  rw [lift, sub_self, Prod.mk_zero_zero, add_zero]

variable {z : Changes M n} {w : CData M}

lemma has (hz : z ∈ P.A) : (s.xs k j).Has z := P.pert.lip.dom hz

lemma asmSmooth (hz : z ∈ P.A) (hall : All (s.xs k) j z) :
    All (outside M) j (s.asm k z) :=
  fun _ hq => (asm_lip (P.level.trans hq) (P.good z hz).1.fits (hall _ hq)).mem

lemma vSmooth : All (outside M) j P.v := P.asmSmooth P.self_mem P.smooth

lemma liftSmooth (hw : All (outside M) j w) : All (s.xs k) j (P.lift w) := by
  refine P.smooth.add ?_
  intro q hq
  exact ⟨(outside M q).sub (hw q hq) (P.vSmooth q hq), (RawSpace.zero _)⟩

lemma lift_tendsto (hw : (outside M j).Has w) :
    Tendsto P.lift (near (outside M j) w) (near (s.xs k j) (P.lift w)) :=
  near_const.near_add ((localLip_left _ _ k
    ((outside M j).sub hw P.vSmooth.base)).tendsto.comp (tendsto_id.near_sub near_const))

lemma valid_lift (hw : P.lift w ∈ P.A) :
    (outside M j).Has w ∧ Positive w ∧ s.Matches k j ε w := by
  obtain ⟨hg, hm⟩ := P.good _ hw
  rw [← P.assemble w]
  exact ⟨(asm_lip P.level hg.fits (P.has hw)).mem, (hg.sound P.level (P.has hw)).pos, hm⟩

lemma id (hz : z ∈ P.A) :
    ePhi M lam (s.asm k z) = s.asrc k (s.linMap z + s.remLam k lam z) :=
  (P.good _ hz).1.identity P.level (P.has hz) lam

lemma exact_v : ePhi M lam P.v = 0 := by
  rw [v, P.id P.self_mem, P.sol]
  exact s.asrc_left k 0

/-- A nearby exact solution need not lift to a zero of the coupled system!
For smooth approximation, correct by feeding the *actual* small physical defect
to just the exterior load, rather than asking for the coupled system to vanish. -/
lemma dense (hw : P.A ∈ near (s.xs k j) (P.lift w)) (hex : ePhi M lam w = 0) :
    ∃ᶠ w' in near (outside M j) w, All (outside M) j w' ∧ ePhi M lam w' = 0 := by
  have := s.complete k P.level
  have := s.sep k j
  have hj : 5 ≤ j := (by decide : 5 ≤ 1200).trans P.level
  have hw' := self_of_near hw
  obtain ⟨hm, hp, _⟩ := P.valid_lift hw'
  have ht := P.lift_tendsto hm
  let b (v : CData M) : Loads M n := (- ePhi M lam v, 0)
  have hb : Tendsto b (near (outside M j) w) (near (s.ys k j) 0) := by
    have ht' := (ePhi_lip s.closed hj hm hp lam).tendsto.near_neg
    rw [hex, neg_zero] at ht'
    exact (localLip_left _ _ k (source M j).zero).tendsto.comp ht'
  have ha := (asm_lip P.level (P.good _ hw').1.fits (P.has hw')).tendsto
  rw [P.assemble] at ha
  intro hno
  have hc := eventually_correct P.ri hw (N := fun _ => s.remLam k lam)
    (.of_forall fun _ => P.pert) ht hb ((eventually_mem_set.mpr hw).and (ha.eventually hno))
  apply outside_dense s.closed hm
  filter_upwards [hc, ht.eventually (eventually_mem_set.mpr hw)] with v₁ step ha₁ hall
  have hp₁ := (P.valid_lift ha₁).2.1
  have hb₁ : All (s.ys k) j (b v₁) := by
    intro q hq
    exact ⟨(source M q).neg (ePhi_lip s.closed (hj.trans hq) (hall q hq) hp₁ lam).mem,
      RawSpace.zero _⟩
  obtain ⟨z, hz, ⟨hzA, no⟩, eqz⟩ := step (P.liftSmooth hall) hb₁
  apply no
  refine ⟨P.asmSmooth hzA hz, ?_⟩
  rw [P.id hzA, eqz, asrc_add, ← P.id ha₁, P.assemble,
    show s.asrc k (b v₁) = _ from s.asrc_left k _, add_neg_cancel]

end PatchSol

theorem prepared (hj : 1200 ≤ j) {ε} (hε : 0 < ε) :
    ∃ k : Knobs, k.Fits s.r ∧ ∀ᶠ lam in 𝓝 (0 : ℝ),
      ∃ v, All (outside M) j v ∧ ePhi M lam v = 0 ∧
        ready M j lam (s.Matches k j ε) ∈ near (outside M j) v := by
  obtain ⟨k, hk, h⟩ := s.small_patch hj hε
  refine ⟨k, hk, h.mono ?_⟩
  rintro lam ⟨P⟩
  refine ⟨P.v, P.vSmooth, P.exact_v, ?_⟩
  have ht := P.lift_tendsto P.vSmooth.base
  rw [P.lift_self] at ht
  filter_upwards [ht.eventually (eventually_near_near P.neigh)] with w hw
  obtain ⟨_, hp, hm⟩ := P.valid_lift (self_of_near hw)
  exact ⟨hp, hm, P.dense hw⟩

end Stage
end Correction

/-!
## Concluding simultaneous preparation
-/

section Conclusion

open Atlas CData

variable {M : Atlas 3} {J : ℕ} {Λ : ℝ} {v d : CData M}

structure Solution (M : Atlas 3) (Λ : ℝ) (J : ℕ) (v : CData M) : Prop where
  mem : (outside M J).Has v
  pos : Positive v
  exact_ : ePhi M Λ v = 0

lemma valid_pos (h : M.Closed) (hd : Valid M Λ J d) : Positive d :=
  fun p => hd.pos p (h.mem p)

lemma valid_mem (h : M.Closed) (hd : Valid M Λ J d) : (physical M J).Has d := by
  refine ⟨⟨hd.hreg, ?_⟩, ⟨fun p => (valid_pos h hd p).symm, fun p => hd.symm p (h.mem p)⟩⟩
  have := hd.kreg
  rw [← Nat.cast_one (R := ℕ∞), ← ENat.natCast_sub] at this
  exact this

lemma encoded (h : M.Closed) (hj : 5 ≤ J) (hd : Valid M Λ J d) :
    Solution M Λ J (encode d) := by
  have hp := valid_pos h hd
  have hm := (encode_lip h hj (valid_mem h hd) hp).mem
  have hs : Sound M (encode d) := ⟨regular hj hm, hp.encode_pos⟩
  refine ⟨hm, hs.pos, (hs.zero_iff h Λ).mpr ?_⟩
  rw [hp.dec_enc]
  exact hd.constraints

lemma Solution.decoded (hy : Solution M Λ J v) (h : M.Closed) (hj : 5 ≤ J) :
    Valid M Λ J (decode v) := by
  have hm := (decode_lip h hj hy.mem hy.pos).mem
  have hs : Sound M v := ⟨regular hj hy.mem, hy.pos⟩
  refine ⟨fun p _ => hy.pos.decode_pos p, fun p _ => hm.2.2 p, hm.1.1, ?_,
    (hs.zero_iff h Λ).mp hy.exact_⟩
  rw [← Nat.cast_one (R := ℕ∞), ← ENat.natCast_sub]
  exact hm.1.2

lemma top_valid (h : M.Closed) (hd : Valid M Λ J d)
    (ha : All (physical M) J d) : Valid M Λ ⊤ d := by
  have hu : ∀ j, (physical M j).Has d :=
    fun j => pair_lower (ha _ (le_max_left J j)) (le_max_right ..)
  have hp : M.cov2Bundle.IsC ⊤ d.1 := Bundle.isC_top_iff.mpr fun j => (hu j).1.1
  have hq : M.cov2Bundle.IsC ⊤ d.2 := Bundle.isC_top_iff.mpr fun j => (hu (j+1)).1.2
  refine ⟨hd.pos, hd.symm, ?_, ?_, hd.constraints⟩
  · exact fun c hc x hx => (eventually_mem_set.mpr (h.box hc hx)).mono (hp c hc)
  · exact fun c hc x hx => (eventually_mem_set.mpr (h.box hc hx)).mono (hq c hc)

lemma scale_lip (r : ℝ) (hd : (physical M J).Has d) :
    LocalLip (physical M J) (physical M J) (scale r) d := by
  refine localLip_of_bound hd fun _ _ h _ => .withSym
    (((h.unsym.fst.smul (r^2)).trans (.const _)).prod
      ((h.unsym.snd.smul r).trans (.const _))) ?_
  exact fun c => (h.bd c).has.mono fun hh =>
    ⟨fun x => (hh.2.H x).smul _, fun x => (hh.2.K x).smul _⟩

lemma eventual_close (h : M.Closed) (d : CData M) (ts) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in near (physical M J) d, Close M J ts ε d y := by
  apply (eventually_all_finset ts).mpr
  intro t _
  have hc := t.compact.isClosed.closure_eq
  have cost := coord_cost h.cov2 t.mem (hc.symm ▸ t.compact) (hc.symm ▸ t.sub)
  obtain ⟨A, hA, ha⟩ := cost J
  obtain ⟨B, hB, hb⟩ := cost (J-1)
  have hp := add_pos hA hB
  let r := (ε/2)/(A+B)
  have hr : 0 < r := div_pos (half_pos hε) hp
  filter_upwards [eventually_bd (physical M J) d hr] with y hy
  have h₀ : ((M.cov2Bundle.raw J).prod (M.cov2Bundle.raw (J-1))).Bd r (y-d) :=
    ⟨hy.has.1, hy.le⟩
  apply lt_of_le_of_lt (add_le_add (ha _ h₀.fst.has).le (hb _ h₀.snd.has).le)
  have h₁ := add_le_add (mul_le_mul_of_nonneg_left h₀.fst.le hA.le)
    (mul_le_mul_of_nonneg_left h₀.snd.le hB.le)
  rw [← add_mul, mul_div_cancel₀ _ hp.ne'] at h₁
  exact h₁.trans_lt (half_lt_self hε)

lemma tests (h : M.Closed) (hd : Valid M Λ J d) {p : CData M → Prop}
    (hp : ∀ᶠ y in near (physical M J) d, p y) :
    ∃ ts, ∃ ε > 0, ∀ y, Valid M Λ J y → Close M J ts ε d y → p y := by
  classical
  obtain ⟨r, hr, ha⟩ := eventually_near.mp hp
  let make (t : M.Tile) : Test M := ⟨t.c, t.chart, t.K, t.compact, t.sub⟩
  have hc : 0 < (M.tiles.card : ℝ) + 1 := by positivity
  have hε := div_pos hr hc
  refine ⟨M.tiles.image make, _, hε, fun y hy hcl =>
    ha _ ⟨(physical M J).sub (valid_mem h hy) (valid_mem h hd), ?_⟩⟩
  change M.cov2Bundle.hNorm J (y-d).1 + M.cov2Bundle.hNorm (J-1) (y-d).2 ≤ r
  rw [Bundle.hNorm, Bundle.hNorm, ← Finset.sum_add_distrib]
  apply (Finset.sum_le_sum (fun t ht => (hcl (make t) (Finset.mem_image_of_mem _ ht)).le)).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le).trans
  rw [mul_div_cancel₀ _ hc.ne']

def back (r : ℝ) (v : CData M) : CData M := (decode v).scale r

def into (r : ℝ) (d : CData M) : CData M := encode (d.scale r⁻¹)

variable {r : ℝ}

lemma cancelInto (h : M.Closed) (hr : 0 < r) (hd : Valid M Λ J d) :
    back r (into r d) = d := by
  rw [back, into, (valid_pos h (hd.scale_inv hr)).dec_enc, scale_scale,
    mul_inv_cancel₀ hr.ne', scale_one]

lemma cancelBack (hr : 0 < r) (hv : Positive v) : into r (back r v) = v := by
  rw [into, back, scale_inv _ hr.ne', hv.enc_dec]

lemma continuousInto (h : M.Closed) (hj : 5 ≤ J) (hr : 0 < r) (hd : Valid M Λ J d) :
    Tendsto (into r) (near (physical M J) d) (near (outside M J) (into r d)) :=
  (encode_lip h hj (valid_mem h (hd.scale_inv hr))
    (valid_pos h (hd.scale_inv hr))).tendsto.comp (scale_lip r⁻¹ (valid_mem h hd)).tendsto

lemma valid_back (hr : 0 < r) {J : ℕ∞} (hd : Valid M (r^2*Λ) J (decode v)) :
    Valid M Λ J (back r v) := by
  have := hd.scale hr
  rw [mul_comm _ Λ, mul_div_cancel_right₀ _ (pow_ne_zero 2 hr.ne')] at this
  exact this

/-- Transfer a patch of semilinear solutions to a basin in geometric data. -/
lemma transfer (h : M.Closed) (hj : 5 ≤ J) (hr : 0 < r)
    (hm : (outside M J).Has v) (he : ePhi M (r^2*Λ) v = 0)
    {P : CData M → Prop}
    (hp : ready M J (r^2*Λ) P ∈ near (outside M J) v) :
    ∃ U, Basin M Λ J U ∧ ∀ d ∈ U, ∃ w, Solution M (r^2*Λ) J w ∧ P w ∧ back r w = d := by
  let A := ready M J (r^2*Λ) P
  let F := {w : CData M | Solution M (r^2*Λ) J w ∧ A ∈ near (outside M J) w}
  have valid (w : CData M) (hw : w ∈ F) : Valid M Λ J (back r w) :=
    valid_back hr (hw.1.decoded h hj)
  refine ⟨back r '' F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨_, v, ⟨⟨hm, (self_of_near hp).1, he⟩, hp⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact valid w hw
  · rintro _ ⟨w, hw, rfl⟩
    have ht := continuousInto h hj hr (valid w hw)
    rw [cancelBack hr hw.1.pos] at ht
    obtain ⟨ts, ε, hε, hcl⟩ := tests h (valid w hw) (ht.eventually (eventually_near_near hw.2))
    refine ⟨ts, ε, hε, fun d hd hc => ⟨into r d, ?_, cancelInto h hr hd⟩⟩
    exact ⟨encoded h hj (hd.scale_inv hr), hcl d hd hc⟩
  · rintro _ ⟨w, hw, rfl⟩ ts ε hε
    have hwA : w ∈ A := self_of_near hw.2
    have freq := hwA.2.2 hw.1.exact_
    have hl := decode_lip h hj hw.1.mem hw.1.pos
    have ht : Tendsto (back r) _ _ := (scale_lip r hl.mem).tendsto.comp hl.tendsto
    obtain ⟨z, ⟨hz, he⟩, hzA, hzc⟩ := (freq.and_eventually ((eventually_near_near hw.2).and
      (ht.eventually (eventual_close h _ ts hε)))).exists
    have hzmem : z ∈ A := self_of_near hzA
    have hs : Solution M (r^2*Λ) J z := ⟨hz.base, hzmem.1, he⟩
    refine ⟨_, ⟨z, ⟨hs, hzA⟩, rfl⟩, valid_back hr (top_valid h (hs.decoded h hj) ?_), hzc⟩
    exact fun q hq => (decode_lip h (hj.trans hq) (hz q hq) hs.pos).mem
  · rintro _ ⟨w, hw, rfl⟩
    have : w ∈ A := self_of_near hw.2
    exact ⟨w, hw.1, this.2.1, rfl⟩

local notation "unitDisk" => (AFData.ball 1)

lemma unit_sub : unitDisk ⊆ disk :=
  fun x hx => lt_of_le_of_lt (show len x ≤ 1 from hx) (show (1 : ℝ) < 2 by norm_num)

lemma unit_compact : IsCompact unitDisk :=
  disk_region.compact.of_isClosed_subset (isClosed_le continuous_len continuous_const)
    (unit_sub.trans subset_closure)

lemma unit_restrict {f g : Fields} {ε}
    (hf : (coordX J disk).Bd ε f) (he : ∀ x ∈ disk, val x f = val x g) :
    (coordX J unitDisk).Bd ε g := by
  have h₁ : (sob J disk).Bd ((sob J disk).size f.1) f.1 := ⟨hf.has.1, le_rfl⟩
  have h₂ : (sob (J-1) disk).Bd ((sob (J-1) disk).size f.2) f.2 := ⟨hf.has.2, le_rfl⟩
  exact ((sob_restrict (sob_eq h₁ fun _ hx => val_fst (he _ hx)) unit_sub).prod
    (sob_restrict (sob_eq h₂ fun _ hx => val_snd (he _ hx)) unit_sub)).mono hf.le

lemma ref_mem {D} (h : AFData.IsRef J D) : (coordX J unitDisk).Has D.data := by
  obtain ⟨r, hr, hg, hk⟩ := h.collar
  have hs : unitDisk ⊆ AFData.ball r := fun _ hx => le_trans hx hr.le
  exact ⟨hg.mono hs, hk.mono hs⟩

lemma match_ball (h : M.Closed) {e : Chart 3 M} (he : e ∈ M.charts)
    (hs : unitDisk ⊆ e.box) (hd : Valid M Λ J d)
    {D} (hr : AFData.IsRef J D) {a : Fields} {ε}
    (hgap : (coordX J unitDisk).size (a - D.data) < ε / 2)
    (hc : (coordX J unitDisk).Bd (ε / 2) (ocoord M e d - a)) :
    MatchBall J Λ ε D.data (ocoord M e d) := by
  obtain ⟨⟨hg, hk⟩, sym⟩ := valid_mem h hd
  have hm : (coordX J unitDisk).Has (ocoord M e d) :=
    ⟨(bHas hg).hOn he unit_compact hs, (bHas hk).hOn he unit_compact hs⟩
  have ev := fun x (hx : x ∈ unitDisk) => eventually_mem_set.mpr (h.box he (hs hx))
  refine ⟨?_, ?_, hm.1, hm.2, fun _ hx => hg e he _ (hs hx), fun _ hx => hk e he _ (hs hx), ?_, ?_⟩
  · exact fun _ hx => (ev _ hx).mono fun _ => (valid_pos h hd).metric_pos h he
  · exact fun _ _ => .of_forall fun _ => h.covForm.symm_coord sym.K
  · exact fun _ hx => (ev _ hx).mono (hd.constraints e he)
  · let S := coordX J unitDisk
    change S.size (ocoord M e d - D.data) < ε
    have ha : S.Has a := by simpa using S.sub hm hc.has
    rw [← sub_add_sub_cancel (ocoord M e d) a D.data]
    exact (S.add_le hc.has (S.sub ha (ref_mem hr))).trans_lt
      ((add_lt_add_of_le_of_lt hc.le hgap).trans_eq (add_halves ε))

lemma rescale_chart (e : Chart 3 M) (c : ℝ) (d : CData M) :
    rescale e c d = ocoord M e (d.scale c⁻¹) := by
  simp only [rescale, ocoord, fst_scale, snd_scale, Chart.metric_smul]

variable {n : ℕ}

/-- Chart for reading out the preparation result on the unit disk. -/
structure Seat (s : Stage M n) (k : Knobs) (i : Fin n) where
  e : Chart 3 M
  chart : e ∈ M.charts
  box : disk ⊆ e.box
  sub : e.dom ⊆ (s.c i).dom
  metric : ∀ g x, x ∈ disk → e.metric g x = k.t ^ 2 • (s.c i).metric g (k.t • x)

variable {s : Stage M n} {k : Knobs}

lemma seat (h : M.ClosedConn) (hk : k.Fits s.r) (i) : Nonempty (Seat s k i) := by
  have hd : (k.t • Mat.one 3).det ≠ 0 := by simp [k.tpos.ne']
  obtain ⟨e, he, hbox, hsub, hm⟩ := affine_metric h (s.chart i) disk_region.open_ hd
    (U := univ) (z := 0) (by
      intro x hx
      simp only [inter_univ, Mat.smul_mv, Mat.one_mv, zero_add]
      exact (s.patch i).sub (k.fits_t hk hx))
  refine ⟨e, he, hbox.ge, fun _ hp => (hsub _ hp).1, ?_⟩
  intro g x hx
  simp [hm g x hx, Mat.pull, smul_smul, sq]

lemma decK_smul (a : ℝ) (H K : Mat 3) : decK H (a • K) = a • decK H K := by
  simp only [decK, Mat.smul_mm, Mat.mm_smul, Mat.trace_smul, smul_sub, smul_smul, mul_div_assoc]

variable {i : Fin n}

lemma Seat.read (b : Seat s k i) (hk : k.Fits s.r) (hr : 0 < r) (hv : Positive v)
    {x} (hx : x ∈ disk) :
    val x (ocoord M b.e ((back r v).scale (r*k.t)⁻¹)) =
      val x (decode (dilate k.t (ecoord M (s.c i) v))) := by
  rw [back, scale_scale, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  have hy := (s.patch i).sub (k.fits_t hk hx)
  refine Prod.ext ?_ ?_
  · change b.e.metric (k.t⁻¹^2 • _) _ = decH _
    rw [Chart.metric_smul, Pi.smul_apply, b.metric _ _ hx, smul_smul, ← mul_pow,
      inv_mul_cancel₀ k.tpos.ne', one_pow, one_smul]
    exact hv.metric_decodeH s.closed (s.chart i) hy
  · change b.e.metric (k.t⁻¹ • _) _ = decK _ (k.t • _)
    rw [Chart.metric_smul, Pi.smul_apply, b.metric _ _ hx, smul_smul, sq,
      inv_mul_cancel_left₀ k.tpos.ne', hv.metric_decodeK s.closed (s.chart i) hy, decK_smul]
    rfl

lemma Seat.matchBall (b : Seat s k i) (hk : k.Fits s.r) (hj : 5 ≤ J) (hr : 0 < r)
    (hv : Solution M (r^2*Λ) J v) {ε} (hm : s.Matches k J (ε/2) v)
    {D} (hd : AFData.IsRef J D)
    (hgap : (coordX J unitDisk).size (decode (s.ends i).v - D.data) < ε / 2) :
    MatchBall J ((r*k.t)^2*Λ) ε D.data (rescale b.e (r*k.t) (back r v)) := by
  rw [rescale_chart]
  apply match_ball s.closed b.chart (unit_sub.trans b.box)
    ((valid_back hr (hv.decoded s.closed hj)).scale_inv (mul_pos hr k.tpos)) hd hgap
  obtain ⟨w, hw, he⟩ := hm i
  refine unit_restrict hw ?_
  intro x hx
  rw [map_sub, map_sub, b.read hk hr hv.pos hx, val_decode (he x hx)]

lemma chooseEnds {D} (hd : AFData.IsRef J D) (hj : 1200 ≤ J) {ε} (hε : 0 < ε) :
    ∃ B : EndData, (coordX J unitDisk).size (decode B.v - D.data) < ε := by
  obtain ⟨d, hs, hm, hg⟩ := AFData.smooth_of_ref hj hd hε
  obtain ⟨B, hB⟩ := EndData.from_af hs (hm.trans_gt hd.mass_pos)
  refine ⟨B, ?_⟩
  rw [hB]
  exact hg

end Conclusion

-- end internal

/-- Simultaneous preparation for Theorem C, including density and scaling. -/
public theorem prepare {J : ℕ} (hJ : 1200 ≤ J) {M : Atlas 3} (hM : M.ClosedConn)
    (Λ : ℝ) {n : ℕ} (refs : Fin n → AFData) (hr : ∀ i, AFData.IsRef J (refs i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (e : Fin n → Chart 3 M) (U : Set (CData M)),
      0 < c ∧ |c ^ 2 * Λ| < ε ∧ (∀ i, e i ∈ M.charts) ∧
      (∀ i, AFData.ball 1 ⊆ (e i).box) ∧
      (∀ i j, i ≠ j → Disjoint (e i).dom (e j).dom) ∧
      CData.Basin M Λ J U ∧
      ∀ d ∈ U, ∀ i, MatchBall J (c ^ 2 * Λ) ε (refs i).data (rescale (e i) c d) := /-impl-/ by
  have hj : 5 ≤ J := by omega
  choose B hB using fun i => chooseEnds (hr i) hJ (half_pos hε)
  obtain ⟨s, hs⟩ := stage_exists hM (background hM).some B
  rw [← hs] at hB
  obtain ⟨k, hk, h⟩ := s.prepared hJ (half_pos hε)
  let b (i) := (seat hM hk i).some
  have ht0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr0 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have ht : Tendsto (fun r : ℝ => r^2*Λ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht0.pow 2).mul_const Λ
  have ht' : Tendsto (fun r : ℝ => |(r*k.t)^2*Λ|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((ht0.mul_const k.t).pow 2).mul_const Λ).abs
  obtain ⟨r, ⟨rpos, hsmall⟩, v, hv, he, hp⟩ :=
    ((hr0.and (ht'.eventually (gt_mem_nhds hε))).and (ht.eventually h)).exists
  obtain ⟨U, hU, hback⟩ := transfer s.closed hj rpos hv.base he hp
  refine ⟨r*k.t, fun i => (b i).e, U, mul_pos rpos k.tpos, hsmall,
    fun i => (b i).chart, fun i => unit_sub.trans (b i).box,
    fun i j hne => (s.apart _ _ hne).mono (b i).sub (b j).sub, hU, ?_⟩
  intro d hd i
  obtain ⟨w, hw, hm, rfl⟩ := hback _ hd
  exact (b i).matchBall hk hj rpos hw hm (hr i) (hB i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep
