module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Strings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Score -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs

-- internal

/-!
# The parallel remainder

Under vacuum and the ray equation, wherever the phase is fiber-linear
we have a natural gauge (given by minus that coefficient), and after
applying this the metric variation is conformal with factor of parallel
gradient (`Dark.Tuned.parallel`).

We use Beat.Score even for this ordinary distributional argument. Take
a *constant* cube, get all the identities in the beat algebra, then
just read off the conclusion. In particular:

* From equations in that algebra for the gauge remainder, we get
  `Dark.Parallel` (`parallel_of`).
* From the phase equation we get conformality (see
  `Shell.Scan.conformal`), first in phase space. It descends
  to spacetime because the pullback is injective and we can read the
  scalar from a trace (`Hom.factor_back`).
* From gauge invariance and vacuum we get parallel gradient.

We also provide a trivial version (`Dark.parallel_zero`) on regions
where gauge and variation both vanish (no vacuum assumption here).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak ER
open Veil (Pt)

variable {u : Dark} {z : Z} {x : Pt}

open scoped Accelerate FastAdditive

-- begin internal

variable {K : Scale}

theorem scale_exists : Nonempty Scale := ⟨Ep.K⟩

def Step.some (K : Scale) : Step K where
  δ := K.val ^ (-K.val)
  ok := ⟨Ev.all (by intro; exact Real.rpow_pos_of_pos K.pos _),
    fun _ c _ => (K.large (-c)).mono fun h => by
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos K.pos _).le]
      exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (neg_le.mp h)⟩

section
variable {S : Set ST} {g u' : M4 (A K S)} {W : M4 (A K S)} {V : V4 (A K S)} {f : 𝒲 VecF}
  (hg : ∀ a b, Tells (fun x => phys u.g x a b) (g a b))
  (hi : ∀ a b, Tells (fun x => (phys u.g x).inv a b) (u' a b))
  (hw : ∀ a b, Hears (fun x => phys u.w x a b) (W a b))
  (hv : ∀ a, Hears (fun x => f x a) (V a))
  (ht : ∀ᶠ x in 𝓝ˢ S, TemporalAt ⊤ u.G x)

include hg in
lemma tells_d_phys (i a b) :
    Tells (fun x => pd i (phys u.g) x a b) (d i (g a b)) := by
  have e := Tx.pd_m (fun a b => (hg a b).tx (.some K)) i a b
  exact e.corner none none

include hv in
lemma hears_d_vec (i a) :
    Hears (fun x => pd i f x a) (d i (V a)) := by
  have e := Rx.pd_v (fun a => (hv a).rx (.some K)) i a
  exact e.corner none none

include hg hi in
lemma tells_chr (a b c) :
    Tells (fun x => christ (phys u.g) x a b c) (d.christ g u' a b c) := by
  simp only [christ, Diff.christ, by2]
  have d := tells_d_phys hg
  exact Tells.sum fun i =>
    ((hi a i).mul (((d b c i).add (d c b i)).sub (d i b c))).mul (.rat _)

include hg hv ht in
lemma hears_lie (a b) :
    Hears (fun x => phys (JPhys logScale u.g f) x a b) (d.lie V g a b) := by
  have h : Hears (fun x => lie f (phys u.g) x a b) (d.lie V g a b) := by
    unfold lie Diff.lie
    have v := hears_d_vec hv
    exact Hears.sum fun i =>
      (((hv i).mul_right (tells_d_phys hg i a b)).add
        ((v a i).mul_right (hg i b))).add ((v b i).mul_right (hg a i))
  refine h.congr fun x hx => (h.reg x hx).eq ?_
  filter_upwards [ht.filter_mono (nhds_le_nhdsSet hx)] with _ t
  intro
  rw [← JPhys_eq_lie ((cAt_tensor_iff.mp t.smooth).lower le_top) log_reg]

def gapFactor {R : Type} [CommRing R] [Algebra ℚ R] (D : Diff i4 R) (g u w : M4 R) (V : V4 R) :=
  algebraMap ℚ R (1/4) * Diff.trace u (w - D.lie V g)

include hg hi hw hv ht

lemma hears_error : Hears (u.scaleError f) (gapFactor d g u' W V) := by
  have e : ∀ [Tick], u.scaleError f = fun x => algebraMap ℚ ℝ (1/4) *
      ∑ i, ∑ j, (phys u.g x).inv i j *
        (phys u.w x i j - phys (JPhys logScale u.g f) x i j) := by
    intro
    funext x
    rw [phys_inv, phys_eq, phys_eq]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, ← mul_assoc,
      mul_right_comm (size x)⁻¹ _ (size x), inv_mul_cancel₀ size_ne, one_mul]
    rw [Dark.scaleError, div_eq_mul_inv, mul_comm]
    simp only [map_inv₀, map_ofNat, one_div]
    rfl
  simp only [e, gapFactor, Diff.trace, Pi.sub_apply]
  exact (Hears.sum fun i => Hears.sum fun j =>
    ((hw i j).sub (hears_lie hg hv ht i j)).mul_left (hi i j)).mul_left (.rat _)

omit hg hi hw hv ht in
lemma unscale {r s : 𝒲 TenF}
    (h : ∀ a b, WEq (fun y => phys r y a b) (fun y => phys s y a b) x) : WEq r s x := by
  have k : WEq (fun y => size y • r y) (fun y => size y • s y) x :=
    wEq_each.mpr fun i => Sym2.inductionOn i h
  simpa only [Pi.inv_apply, smul_smul, inv_mul_cancel₀ size_ne, one_smul] using
    k.smul (Eventually.of_forall fun _ => size_reg.inv size_ne)

lemma parallel_of (hx : x ∈ S)
    (c : W - d.lie V g = gapFactor d g u' W V • g)
    (p : d.hess g u' (gapFactor d g u' W V) = 0) :
    u.Parallel x f := by
  have e := hears_error hg hi hw hv ht
  have j := hears_lie hg hv ht
  refine ⟨(unscale fun a b => ((j a b).reg x hx).refl).left, e.reg x hx, ?_, ?_⟩
  · refine unscale fun a b => ?_
    have t := ((hw a b).eq ((j a b).add (e.mul_right (hg a b)))).mp
      (congrFun (congrFun (sub_eq_iff_eq_add'.mp c) a) b) x hx
    simpa only [phys_eq, tensor, unpack, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
      mul_left_comm] using t
  · refine wEq_each.mpr fun i => wEq_each.mpr fun k => ?_
    have a : Hears (fun y => hess (phys u.g) (u.scaleError f) y i k)
        (d.hess g u' (gapFactor d g u' W V) i k) := by
      unfold hess Diff.hess Diff.nabla1
      exact ((e.d k).d i).sub (.sum fun l => (e.d l).mul_left (tells_chr hg hi l i k))
    exact (a.eq .zero).mp (congrFun (congrFun p i) k) x hx
end

section
variable {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
  {D : Diff i4 R} {D' : Diff i4 B} {m : GPair R} {w : M4 R} {r : R →+* B}

lemma Hom.factor_back (hr : Hom D D' r) (inj : Function.Injective r) {V} {a : B}
    (h : mmap r w - D'.lie (vmap r V) (mmap r m.g) = a • mmap r m.g) :
    w - D.lie V m.g = gapFactor D m.g m.u w V • m.g := by
  rw [← hr.lie] at h
  have e : r (gapFactor D m.g m.u w V) = a := by
    simpa [gapFactor, Diff.trace] using coeff_trace (m := m.map r) h
  funext i j
  apply inj
  simpa [e] using congrFun (congrFun h i) j
end

lemma Dark.Vac.near (h : u.Vac x) : ∀ᶠ t in 𝓝 x, u.Vac t := by
  filter_upwards [h.value.eventually_nhds, h.variation.near] with _ a b using ⟨a, b⟩

lemma fixed_signal (h : u.Reads z) (g : u.Vac z.1) (K : Scale) (δ) :
    Signal u K δ (fun _ _ => u) z where
  metric := (Bound.near K (h.temporal.mono fun _ t => cAt_tensor_iff.mp t.smooth)).mono fun _ r =>
    .const (r.cap zero_le_one).poly
  field := (WBound.near K h.field).mono fun _ e => .const e.1
  transform := (WBound.near K h.transform).mono fun _ e => .const e.1
  same := ⟨_, h.near, Ev.all (fun _ e => ⟨rfl, e.field.refl, e.transform.refl⟩)⟩
  readings := ⟨_, h.near, Ev.all (fun _ e _ _ => e)⟩
  vacuum := ⟨_, g.near, Ev.all (fun _ e _ _ => e)⟩

variable {S : Set ST} {P : Set Z} {f : 𝒲 VecF}

lemma fixed_parallel (r : Above P S) (surj : Set.SurjOn Prod.fst P S)
    {b : GPair (A K S)} {w : M4 (A K S)}
    (bg : Background u b w) (st : Sol d b w) (hf : WOn f S)
    {s : Shell (A K P)} {y : A K P}
    (g : b.map (air r) = s.toGPair)
    (hy : Hears u.y y) (q : ∀ i, Tells (fun z => z.q u.G i) (s.q i))
    (law : s.Laws d) (sc : s.Scan d (mmap (air r) w) y)
    (e : WEqOn u.y (qX u.g f) P) (hx : x ∈ S) : u.Parallel x f := by
  let V i := hear K S (fun x => f x i)
  have v i : Hears (fun x => f x i) (V i) := hears _ (fun _ h => (hf _ h).clm (.proj _))
  have eq : s.q ⬝ᵥ vmap (air r) V = y :=
    (hy.congr e).unique (Hears.sum (fun i => ((v i).air r).mul_left (q i))) |>.symm
  obtain ⟨_, h⟩ := sc.conformal law (st.map (hom_air r)).sym
    (fun _ _ i => air_ground r i _) ⟨fun _ i => air_ground r i _, eq⟩
  rw [← g] at h
  have c := (hom_air r).factor_back (inj_air r surj) h
  have st' := st.gauge (-V)
  rw [lie_neg, ← sub_eq_add_neg, c] at st'
  exact parallel_of bg.g bg.inv bg.field v bg.temp hx c st'.conformal

-- end internal

variable {v : 𝒲 VecF}

public lemma Dark.Tuned.parallel (h : u.Tuned z v) (hu : u.Valid z) (hv : u.Vac z.1) :
    u.Parallel z.1 v := /-impl-/ by
  obtain ⟨K⟩ := scale_exists
  let l := Step.some K
  have sig := fixed_signal hu.toReads hv K l.δ
  obtain ⟨m, w, p⟩ := Sounded.projects (l := l) (S := {z.1}) (by rintro _ rfl; exact ⟨_, sig⟩)
  let r := above_singleton z
  obtain ⟨s, y, t⟩ := p.tracks r (by rintro _ rfl; exact sig)
  refine fixed_parallel r ?_ p.base (p.sol.map (hom_jb d)) ?_ ?_ t.hears_y t.tells_q
    (t.laws.map (hom_jb d)) (t.scan.map (hom_jb d)) ?_ rfl
  · rintro _ rfl; exact ⟨_, rfl, rfl⟩
  · rintro _ rfl; exact h.valid
  · rw [Shell.map_metric, ← t.metric p r]
    exact GPair.ext rfl
  · rintro _ rfl; exact h.eqn

public lemma Dark.parallel_zero (hg : ∀ᶠ x' in 𝓝 x, TemporalAt ⊤ u.G x')
    (hu : WEq u.w 0 x) (hv : WEq v 0 x) :
    u.Parallel x v ∧ WEq (u.scaleError v) 0 x := /-impl-/ by
  obtain ⟨K⟩ := scale_exists
  let g a b := tell K {x} (fun y => phys u.g y a b)
  let m a b := tell K {x} (fun y => (phys u.g y).inv a b)
  rw [← nhdsSet_singleton] at hg
  have h := hg.mono fun _ => phys_metric
  have hg' a b : Tells (fun y => phys u.g y a b) (g a b) :=
    tells _ (h.mono fun _ j => contDiffAt_pi.mp (contDiffAt_pi.mp j.reg a) b)
  have hi a b : Tells (fun y => (phys u.g y).inv a b) (m a b) :=
    tells _ (h.mono fun _ j => contDiffAt_pi.mp
      (contDiffAt_pi.mp (j.reg.matInv j.det) a) b)
  have w a b : Hears (fun y => phys u.w y a b) ((0 : M4 (A K {x})) a b) := by
    apply Hears.zero.congr
    rintro _ rfl
    have t := hu.symm.smul (Eventually.of_forall fun _ => size_reg)
    simp only [Pi.zero_apply, smul_zero] at t
    exact t.clm (leaf a b)
  have vv a : Hears (fun y => v y a) ((0 : V4 (A K {x})) a) := by
    apply Hears.zero.congr
    rintro _ rfl
    exact hv.symm.clm (.proj _)

  have e : gapFactor d g m 0 0 = 0 := by simp [gapFactor, lie_zero, Diff.trace]
  refine ⟨parallel_of hg' hi w vv hg rfl (by simp [lie_zero, e]) ?_,
    ((hears_error hg' hi w vv hg).eq .zero).mp e x rfl⟩
  funext i j
  simp [e, Diff.hess, Diff.nabla1, Diff.zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
