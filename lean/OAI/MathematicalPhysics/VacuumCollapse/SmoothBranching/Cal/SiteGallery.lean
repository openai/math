module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteIntro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Port geometry under continuation

* A compactness criterion for meetings of beams, even modulo echoes;
  near-pairs clearance.
* Clearance for a beam grows cheaper as we increase the period.
* By a repetition we obtain a **gallery** of ports sufficient to fire
  at every intended ray segment. See Hc3.3.
* We can keep this gallery in nearby moves of the program.
* A small reserved set (`Web`) can keep the base port condition available
  even when the dirt needn't be nonincreasing, as when building a laser.
* Addendum: red winding through such moves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Geometry Bichar Ultra
open scoped Topology MeasureTheory Matrix.Norms.Elementwise

/-! ## Clearance -/

/-- Clearance through the stage between two beams, modulo nonzero echoes.
Same convention as `ClearX`. -/
def Separated (r : ℝ) (s : Shell) (z : V 4) (p : V 3) (z' : V 4) (p' : V 3) : Prop :=
  ∀ ⦃k : ℤ⦄ ⦃x : V 4⦄, ReachX r s z p x →
    ReachX r s z' p' (Real.exp (-(k * s.P)) • x) → k = 0

namespace Separated

variable {r : ℝ} {s : Shell} {z z' : V 4} {p p' : V 3}

lemma symm (h : Separated r s z p z' p') : Separated r s z' p' z p := by
  intro k x h' h''
  apply neg_eq_zero.mp
  apply h h''
  simpa only [smul_smul, ← Real.exp_add, Int.cast_neg, neg_mul, neg_neg, add_neg_cancel,
    Real.exp_zero, one_smul]

lemma self_iff : Separated r s z p z p ↔ ClearX r s z p := .rfl

variable [SiteCore] [BeamAPI]

lemma chamber {φ : Farm} (h : Separated r s z p z' p') (hs : Header φ r s)
    (hz : Sight φ s z p) (hz' : Sight φ s z' p') {k : ℤ} {y : V 4}
    (a : ReachI s z p y) (b : ReachI s z' p' (y + tx (k * s.P) 0)) :
    k = 0 := by
  apply h ((hs.beams.visionX hz).chamber.mp a).1
  have hey : Cyl.ofI (y + tx (k * s.P) 0) = Real.exp (-(k * s.P)) • Cyl.ofI y := by
    simpa [Cyl.Ch.sgn] using Cyl.place_shift .i y (k * s.P)
  rw [← hey]
  exact ((hs.beams.visionX hz').chamber.mp b).1

end Separated

/-! ## Meetings -/

/-- Matching of asymptotic labels after the given number of periods. -/
def Grazes (s : Shell) (a b : V 4 × V 3) (k : ℤ) : Prop :=
  s.sheet.labelAt s.i (a.1 0) (sp a.1, a.2) 0 =
    s.sheet.labelAt s.i (b.1 0) (sp b.1, b.2) (k * s.P)

lemma Grazes.refl (s : Shell) (a : V 4 × V 3) : Grazes s a a 0 := by simp [Grazes]

structure Grazing (φ : Farm) (s : Shell) : Prop where
  iff (a b : V 4 × V 3) (k : ℤ) (t : ℝ) :
    Grazes s a b k ↔
      s.sheet.labelAt s.i (a.1 0) (sp a.1, a.2) t =
      s.sheet.labelAt s.i (b.1 0) (sp b.1, b.2) (t + k * s.P)
  self {a : V 4 × V 3} {k : ℤ} : Beam φ s a.1 a.2 → Grazes s a a k → k = 0

namespace Grazing

variable {φ : Farm} {s : Shell} (h : Grazing φ s) {a b c : V 4 × V 3} {k m : ℤ}
include h

lemma symm (hk : Grazes s a b k) : Grazes s b a (-k) := by
  have he := (h.iff a b k ((-k : ℤ) * s.P)).mp hk
  simpa [Grazes] using he.symm

lemma trans (hk : Grazes s a b k) (hm : Grazes s b c m) :
    Grazes s a c (k+m) := by
  rw [Grazes, Int.cast_add, add_mul]
  exact Eq.trans hk ((h.iff ..).mp hm)

lemma unique (ha : Beam φ s a.1 a.2) (hk : Grazes s a b k) (hm : Grazes s a b m) :
    k = m :=
  sub_eq_zero.mp (h.self ha (h.trans hk (h.symm hm)))

end Grazing

def jointI (s : Shell) (a b : V 4 × V 3) (k : ℤ) : Set (V 4) :=
  {y | ReachI s a.1 a.2 y ∧ ReachI s b.1 b.2 (y + tx (k * s.P) 0)}

def jointX (r : ℝ) (s : Shell) (a b : V 4 × V 3) (k : ℤ) : Set (V 4) :=
  {x | ReachX r s a.1 a.2 x ∧ ReachX r s b.1 b.2 (Real.exp (-(k * s.P)) • x)}

/-- Compactness even around asymptotic grazes for the echo index;
off grazes also for the meeting point. -/
structure JointLimit (r : ℝ) (s : Hy Shell) (a b : Hy (V 4 × V 3))
    (s₀ : Shell) (a₀ b₀ : V 4 × V 3) : Prop where
  grazes {k : Hy ℤ} :
    Ev (Grazes s a b k) → ∃ m : ℤ, Ev (k = m) ∧ Grazes s₀ a₀ b₀ m
  i {k : Hy ℤ} {y : Hy (V 4)} :
    Ev (y ∈ jointI s a b k) → ∃ m : ℤ, Ev (k = m) ∧
      (Grazes s₀ a₀ b₀ m ∨ ∃ y₀ ∈ jointI s₀ a₀ b₀ m, Near (𝓝 y₀) y)
  x {k : Hy ℤ} {x : Hy (V 4)} :
    Ev (x ∈ jointX r s a b k) → ∃ m : ℤ, Ev (k = m) ∧
      (Grazes s₀ a₀ b₀ m ∨ ∃ x₀ ∈ jointX r s₀ a₀ b₀ m, Near (𝓝 x₀) x)

/-! ## Protecting a beam -/

/-- Part of the beam in the closed tube. -/
def ink (φ : Farm) (s : Shell) (z : V 4) (p : V 3) : Set (V 4) :=
  {y | ReachI s z p y ∧ rad (sp y) ≤ φ.rho}

/-- No limiting dirt on a set. -/
def Reserves (s : Hy Shell) (W : Set (V 4)) : Prop :=
  ∀ x ∈ W, ∀ y : Hy (V 4), Near (𝓝 x) y → Ev (y ∉ s.dirty)

namespace Reserves

variable {s : Hy Shell} {W W' : Set (V 4)}

lemma subset (h : Reserves s W) (hsub : W' ⊆ W) : Reserves s W' :=
  fun x hx => h x (hsub hx)

lemma of_disjoint {s₀ : Shell} (he : Ev (s.dirty ⊆ s₀.dirty)) (hd : Disjoint W s₀.dirty) :
    Reserves s W := by
  intro x hx y hy
  have hn : x ∉ s₀.dirty := disjoint_left.mp hd hx
  filter_upwards [he, hy.ev (s₀.isClosed_dirty.isOpen_compl.eventually_mem hn)] with i hi hnot
  exact fun h => hnot (hi h)

end Reserves

/-- Behavioral stability for a header limit. -/
structure PortLimit (φ : Farm) (r : ℝ) (s : Hy Shell) (s₀ : Shell) : Prop where
  sight {z₀ p₀} {z : Hy (V 4)} {p : Hy (V 3)} :
    Sight φ s₀ z₀ p₀ → Reserves s (ink φ s₀ z₀ p₀) →
    Near (𝓝 z₀) z → Near (𝓝 p₀) p → Ev (rad (sp z) ≤ φ.rho) →
    Ev (Sight φ s z p)
  beam {z₀ p₀} {z : Hy (V 4)} {p : Hy (V 3)} :
    Beam φ s₀ z₀ p₀ → Ev (Sight φ s z p) →
    Near (𝓝 z₀) z → Near (𝓝 p₀) p →
    Ev (Beam φ s z p)
  joints {a₀ b₀ : V 4 × V 3} {a b : Hy (V 4 × V 3)} :
    Beam φ s₀ a₀.1 a₀.2 → Beam φ s₀ b₀.1 b₀.2 →
    Near (𝓝 a₀) a → Near (𝓝 b₀) b →
    Ev (Sight φ s a.1 a.2) → Ev (Sight φ s b.1 b.2) →
    JointLimit r s a b s₀ a₀ b₀
  grazing : Grazing φ s₀

namespace PortLimit

variable {φ : Farm} {r : ℝ} {s : Hy Shell} {s₀ : Shell} (h : PortLimit φ r s s₀)
    {z₀ : V 4} {p₀ : V 3} {z z' : Hy (V 4)} {p p' : Hy (V 3)}
include h

lemma meeting {k : Hy ℤ} {x : Hy (V 4)}
    (hb : Beam φ s₀ z₀ p₀)
    (hz : Near (𝓝 z₀) z) (hp : Near (𝓝 p₀) p) (hw : Ev (Sight φ s z p))
    (hz' : Near (𝓝 z₀) z') (hp' : Near (𝓝 p₀) p') (hw' : Ev (Sight φ s z' p'))
    (hk : Ev (k ≠ 0))
    (hx : Ev (ReachX r s z p x))
    (hx' : Ev (ReachX r s z' p' (Real.exp (-(k * s.P)) • x))) :
    ∃ (k₀ : ℤ) (x₀ : V 4), k₀ ≠ 0 ∧ Ev (k = k₀) ∧ Near (𝓝 x₀) x ∧
      ReachX r s₀ z₀ p₀ x₀ ∧ ReachX r s₀ z₀ p₀ (Real.exp (-(k₀ * s₀.P)) • x₀) := by
  have hj : JointLimit r s (z,p) (z',p') s₀ (z₀,p₀) (z₀,p₀) :=
    h.joints hb hb (hz.tendsto.prodMk_nhds hp.tendsto)
      (hz'.tendsto.prodMk_nhds hp'.tendsto) hw hw'
  obtain ⟨m, he, hm⟩ := hj.x (k := k) (x := x) (hx.and hx')
  have hn : m ≠ 0 := ev_const.mp ((he.and hk).mono fun h => h.1 ▸ h.2)
  obtain ⟨x₀, hx₀, hx⟩ := hm.resolve_left fun hg => hn (h.grazing.self hb hg)
  exact ⟨m, x₀, hn, he, hx, hx₀⟩

lemma separated (hb : Beam φ s₀ z₀ p₀) (hc : ClearX r s₀ z₀ p₀)
    (hz : Near (𝓝 z₀) z) (hp : Near (𝓝 p₀) p) (hw : Ev (Sight φ s z p))
    (hz' : Near (𝓝 z₀) z') (hp' : Near (𝓝 p₀) p') (hw' : Ev (Sight φ s z' p')) :
    Ev (Separated r s z p z' p') := by
  refine ev_forall.mpr fun k => ev_forall.mpr fun x => ?_
  refine ev_imp.mpr fun hx => ev_imp.mpr fun hx' => ?_
  by_contra hk
  obtain ⟨k₀, x₀, hk₀, _, _, h₁, h₂⟩ :=
    h.meeting hb hz hp hw hz' hp' hw' (ev_not.mpr hk) hx hx'
  exact hk₀ (hc h₁ h₂)

lemma clear (hb : Beam φ s₀ z₀ p₀) (hc : ClearX r s₀ z₀ p₀)
    (hz : Near (𝓝 z₀) z) (hp : Near (𝓝 p₀) p) (hw : Ev (Sight φ s z p)) :
    Ev (ClearX r s z p) :=
  h.separated hb hc hz hp hw hz hp hw

lemma port (h₀ : rad (sp z₀) < φ.rho) (hb : Sight φ s₀ z₀ p₀)
    (hr : Reserves s (ink φ s₀ z₀ p₀)) (hz : Near (𝓝 z₀) z) : Ev (Port φ s z) := by
  have ht : Ev (rad (sp z) < φ.rho) :=
    (hz.map ((continuous_rad.comp (spCLM 3).continuous).tendsto _)).ev (gt_mem_nhds h₀)
  refine (ht.and (h.sight hb hr hz tendsto_const_nhds (ht.mono fun hx => hx.le))).mono
    fun hx => ⟨hx.1, p₀, hx.2⟩

end PortLimit

/-- Witness at one port. -/
def Strings (φ : Farm) (s : Shell) (W : Set (V 4)) (z : V 4) : Prop :=
  rad (sp z) < φ.rho ∧ ∃ p, Sight φ s z p ∧ ink φ s z p ⊆ W

/-- A thin web protecting some port rays. -/
structure Web (φ : Farm) (c : Code.Circuit) (s : Shell) (π : Hb.Program)
    (W : Set (V 4)) : Prop where
  closed : IsClosed W
  periodic : Function.Periodic (· ∈ W) (tx s.P 0)
  tube : ∀ z ∈ W, rad (sp z) ≤ φ.rho
  clean : Disjoint W s.dirty
  thin : μH[2] W = 0
  bridge : ∀ i ∈ c.nodes, ∃ t, Strings φ s W (π.bridgePoint s.i i t)
  link : ∀ l ∈ c.links, Strings φ s W (π.event (.link l))

namespace Web

variable {φ : Farm} {c : Code.Circuit} {s₀ : Shell} {π₀ : Hb.Program}
    {W : Set (V 4)} (h : Web φ c s₀ π₀ W)
include h

lemma keeps_hits {r : ℝ} {s : Hy Shell} {π : Hy Hb.Program}
    (ht : PortLimit φ r s s₀) (hr : Reserves s W)
    (hb : ∀ i ∈ c.nodes, ∀ t,
      Near (𝓝 (π₀.bridgePoint s₀.i i t)) (π.bridgePoint s.i i t))
    (hl : ∀ l ∈ c.links, Near (𝓝 (π₀.event (.link l))) (π.event (.link l))) :
    Ev (Hits φ c s π) := by
  have b : Ev (∀ i ∈ c.nodes, ∃ t, Port φ s (π.bridgePoint s.i i t)) := by
    refine (eventually_all_finset c.nodes).mpr fun i hi => ?_
    obtain ⟨t, hm, p, hs, he⟩ := h.bridge i hi
    exact (ht.port hm hs (hr.subset he) (hb i hi t)).mono fun hx => ⟨t, hx⟩
  have l : Ev (∀ l ∈ c.links, Port φ s (π.event (.link l))) := by
    refine (eventually_all_finset c.links).mpr fun l hl' => ?_
    obtain ⟨hm, p, hs, he⟩ := h.link l hl'
    exact ht.port hm hs (hr.subset he) (hl l hl')
  exact (b.and l).mono fun h' => ⟨h'.1, h'.2⟩

lemma transfer {r : ℝ} {s : Hy Shell} {π : Hy Hb.Program} {U : Set (V 4)}
    (ht : PortLimit φ r s s₀) (hr : Reserves s W)
    (hπ : Near (𝓝 π₀) π)
    (hU : ∀ i ∈ c.nodes, ∀ t, Through s₀.i U 0 (π₀.bridge i) t)
    (hl : Lite uf (fun _ => s.i) s₀.i U) :
    Ev (Hits φ c s π) := by
  obtain ⟨hk, hb, ha, -⟩ := Hb.Program.tendsto_iff.mp hπ
  refine h.keeps_hits ht hr ?_ ?_
  · intro i hi t
    have ht' := (hl.flow (0, π₀.bridge i, t) (hU i hi t)).tendsto
    have hr' := ht'.comp (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds
      ((hb i).prodMk_nhds tendsto_const_nhds)))
    exact ((txCLE 3).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hr'.fst_nhds)
  · intro l _
    exact ((txCLE 3).continuous.tendsto _).comp
      ((hk (.linkTime l)).prodMk_nhds (ha (.link l)).fst_nhds)

end Web

class PortAPI [SiteCore] : Prop where
  ports {φ : Farm} {r : ℝ} {s : Hy Shell} {c ci ce : Hy Corr} {s₀ : Shell} :
    HeaderLimit φ r s c ci ce s₀ → PortLimit φ r s s₀
  web {φ : Farm} {r : ℝ} {s : Shell} {c : Code.Circuit} {π : Hb.Program} :
    Hits φ c s π → Header φ r s → ∃ W, Web φ c s π W

namespace HeaderLimit
export PortAPI (ports)
end HeaderLimit

namespace Hits
export PortAPI (web)
end Hits

namespace Header

variable [SiteCore] [HeaderWeak] [PortAPI]
    {φ : Farm} {r : ℝ} {s₀ : Shell} (h : Header φ r s₀)
    {z : V 4} {p : V 3}
include h

lemma grazing : Grazing φ s₀ :=
  (h.strongLimit h.coated.strong_const).ports.grazing

/-- One neighborhood gives clearance between rays, even during a strong move. -/
lemma strong_separated {ι : Type} {l : Filter ι} {s : ι → Shell}
    (ht : StrongShell φ l s s₀) (hb : Beam φ s₀ z p) (hc : ClearX r s₀ z p) :
    ∃ U ∈ 𝓝 (z, p), ∀ᶠ i in l, ∀ x ∈ U, ∀ y ∈ U,
      Sight φ (s i) x.1 x.2 → Sight φ (s i) y.1 y.2 →
      Separated r (s i) x.1 x.2 y.1 y.2 := by
  obtain ⟨L, _, hl, ht⟩ := ht.coarsen.exists
  let P (i : ι) (x y : V 4 × V 3) := Sight φ (s i) x.1 x.2 → Sight φ (s i) y.1 y.2 →
    Separated r (s i) x.1 x.2 y.1 y.2
  have he : ∀ᶠ w in L ×ˢ (𝓝 (z, p) ×ˢ 𝓝 (z, p)), P w.1 w.2.1 w.2.2 := by
    refine eventually_iff_near.mpr fun w hw => ev_imp.mpr fun h₁ => ev_imp.mpr fun h₂ => ?_
    have h₀ := (h.strongLimit (ht.reindex hw.tendsto.fst)).ports
    have a := hw.tendsto.snd.fst
    have b := hw.tendsto.snd.snd
    exact h₀.separated hb hc a.fst_nhds a.snd_nhds h₁ b.fst_nhds b.snd_nhds h₂
  obtain ⟨I, hI, A, hA, hIA⟩ := mem_prod_iff.mp he
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp hA
  refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
  filter_upwards [hl hI] with i hi x hx y hy
  exact hIA (a := (i, x, y)) ⟨hi, hUV ⟨hx.1, hy.2⟩⟩

lemma separated_nhds (hb : Beam φ s₀ z p) (hc : ClearX r s₀ z p) :
    ∃ U ∈ 𝓝 (z, p), ∀ x ∈ U, ∀ y ∈ U,
      Sight φ s₀ x.1 x.2 → Sight φ s₀ y.1 y.2 →
      Separated r s₀ x.1 x.2 y.1 y.2 := by
  obtain ⟨U, hU, hw⟩ := h.strong_separated (l := pure ()) h.coated.strong_const hb hc
  exact ⟨U, hU, eventually_pure.mp hw⟩

end Header

/-! ## Uniform control for meetings -/

/-- Upper continuity with compact bounds away from grazes.
`I k`, `U k` can be arbitrary open supersets of the corresponding meeting
sets at the center. -/
structure JointControl (r : ℝ) (s : Shell) (a b : V 4 × V 3)
    (s₀ : Shell) (a₀ b₀ : V 4 × V 3) (I U : ℤ → Set (V 4)) (N : ℕ) : Prop where
  grazes {k} : Grazes s a b k → k.natAbs ≤ N ∧ Grazes s₀ a₀ b₀ k
  i {k y} : y ∈ jointI s a b k →
    k.natAbs ≤ N ∧ (¬ Grazes s₀ a₀ b₀ k → y ∈ I k ∧ ‖y‖ ≤ N)
  x {k x} : x ∈ jointX r s a b k →
    k.natAbs ≤ N ∧ (¬ Grazes s₀ a₀ b₀ k → x ∈ U k ∧ ‖x‖ ≤ N)

private theorem JointLimit.control {r : ℝ} {s : Hy Shell} {a b : Hy (V 4 × V 3)}
    {s₀ : Shell} {a₀ b₀ : V 4 × V 3} (h : JointLimit r s a b s₀ a₀ b₀)
    {I U : ℤ → Set (V 4)}
    (hi : ∀ k, jointI s₀ a₀ b₀ k ⊆ interior (I k))
    (hu : ∀ k, jointX r s₀ a₀ b₀ k ⊆ interior (U k))
    {N : Hy ℕ} (hn : Near atTop N) : Ev (JointControl r s a b s₀ a₀ b₀ I U N) := by
  have aux {k : Hy ℤ} {y : Hy (V 4)} {W K : ℤ → Set (V 4)}
      (hw : ∀ m, K m ⊆ interior (W m))
      (hl : ∃ m : ℤ, Ev (k = m) ∧
        (Grazes s₀ a₀ b₀ m ∨ ∃ y₀ ∈ K m, Near (𝓝 y₀) y)) :
      Ev (k.natAbs ≤ N ∧ (¬ Grazes s₀ a₀ b₀ k → y ∈ W k ∧ ‖y‖ ≤ N)) := by
    obtain ⟨m, hm, hg⟩ := hl
    refine (hm.and (near_atTop.mp hn m.natAbs)).mp ?_
    rcases hg with hg|⟨y₀, hy, ht⟩
    · exact Ev.of_forall fun h => by rw [h.1]; exact ⟨h.2, fun hng => (hng hg).elim⟩
    obtain ⟨n, hn'⟩ := exists_nat_gt ‖y₀‖
    have hlt : Ev (‖y‖ < n) := ht.tendsto.norm.eventually (gt_mem_nhds hn')
    have hmem : Ev (y ∈ W m) := ht.tendsto.eventually (mem_interior_iff_mem_nhds.mp (hw m hy))
    exact ((near_atTop.mp hn n).and (hlt.and hmem)).mono fun ⟨hn, hl, hw⟩ h => by
      rw [h.1]; exact ⟨h.2, fun _ => ⟨hw, hl.le.trans (Nat.cast_le.mpr hn)⟩⟩
  refine Ev.mp ?_ (Ev.mp ?_ (Ev.mp ?_ (Ev.of_forall JointControl.mk)))
  · exact ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hx => aux hu (h.x hx)
  · exact ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hy => aux hi (h.i hy)
  · refine ev_forall.mpr fun k => ev_imp.mpr fun hg => ?_
    obtain ⟨m, he, hg⟩ := h.grazes hg
    exact (he.and (near_atTop.mp hn m.natAbs)).mono fun ⟨he, hn⟩ => by rw [he]; exact ⟨hn,hg⟩

namespace Header

variable [SiteCore] [HeaderWeak] [PortAPI]
    {φ : Farm} {r : ℝ} {s₀ : Shell} {a₀ b₀ : V 4 × V 3}
    {I U : ℤ → Set (V 4)}
    (h : Header φ r s₀)
    (ha : Beam φ s₀ a₀.1 a₀.2) (hb : Beam φ s₀ b₀.1 b₀.2)
    (hi : ∀ k, jointI s₀ a₀ b₀ k ⊆ interior (I k))
    (hu : ∀ k, jointX r s₀ a₀ b₀ k ⊆ interior (U k))
include h ha hb hi hu

lemma strong_joints {ι : Type} {l : Filter ι} {s : ι → Shell} (ht : StrongShell φ l s s₀) :
    ∃ N, ∃ A ∈ 𝓝 a₀, ∃ B ∈ 𝓝 b₀, ∀ᶠ i in l, ∀ a ∈ A, ∀ b ∈ B,
      Sight φ (s i) a.1 a.2 → Sight φ (s i) b.1 b.2 →
      JointControl r (s i) a b s₀ a₀ b₀ I U N := by
  obtain ⟨L, _, hl, ht⟩ := ht.coarsen.exists
  let P N i (a b : V 4 × V 3) := Sight φ (s i) a.1 a.2 → Sight φ (s i) b.1 b.2 →
    JointControl r (s i) a b s₀ a₀ b₀ I U N
  have hv : ∀ᶠ w in atTop ×ˢ (L ×ˢ (𝓝 a₀ ×ˢ 𝓝 b₀)), P w.1 w.2.1 w.2.2.1 w.2.2.2 := by
    refine eventually_iff_near.mpr fun w hw => ev_imp.mpr fun h₁ => ev_imp.mpr fun h₂ => ?_
    have hii := (h.strongLimit (ht.reindex hw.tendsto.snd.fst)).ports
    exact (hii.joints ha hb hw.tendsto.snd.snd.fst hw.tendsto.snd.snd.snd h₁ h₂).control
      hi hu hw.tendsto.fst
  obtain ⟨N, hv⟩ := hv.curry.exists
  obtain ⟨C, hC, S, hS, hv⟩ := mem_prod_iff.mp hv
  obtain ⟨A, hA, B, hB, hS⟩ := mem_prod_iff.mp hS
  refine ⟨N, A, hA, B, hB, ?_⟩
  filter_upwards [hl hC] with i hi a ha b hb
  exact hv (a := (i,a,b)) ⟨hi, hS ⟨ha,hb⟩⟩

lemma joints : ∃ N, ∃ A ∈ 𝓝 a₀, ∃ B ∈ 𝓝 b₀, ∀ a ∈ A, ∀ b ∈ B,
    Sight φ s₀ a.1 a.2 → Sight φ s₀ b.1 b.2 →
    JointControl r s₀ a b s₀ a₀ b₀ I U N := by
  simpa only [eventually_pure] using
    h.strong_joints ha hb hi hu (l := pure ()) h.coated.strong_const

end Header

/-! ## Upgrade to gallery -/

/-- Subset of site properties needed for port coverage. -/
structure Display [SiteCore] (env : Env) (laser : Bool) (s : Site) : Prop where
  header : Header env.farm (cap laser) s.shell
  dag : Hb.DAG env.circuit s.P Sector.R s.i s.shell.sheet s.program.bridge

class GalleryAPI [SiteCore] : Prop where
  bridge {env : Env} {laser : Bool} {s : Site} {G : Gallery} :
    Grand env laser s G → Display env laser s → ∀ i ∈ env.circuit.nodes,
    ∃ t p, (s.program.bridgePoint s.i i t, p) ∈ G
  tail {env : Env} {laser : Bool} {s : Site} {G : Gallery} :
    Grand env laser s G → Display env laser s → ∀ i ∈ env.circuit.nodes,
    ∀ {w : Hb.End} {t e}, Hb.EndsAt s.i w (s.program.bridge i) t e →
      ∃ᶠ u in w.limit, ∃ k : ℤ, ∃ p,
        (tx u (ray s.i t e u).1 + tx (k * s.P) 0, p) ∈ G
  upgrade {env : Env} {laser : Bool} {s : Site} :
    Display env laser s → Hits env.farm env.circuit s.shell s.program →
    ∀ᶠ n : ℕ in atTop, ∃ G, Grand env laser (s.rep n) G
  rep {env : Env} {laser : Bool} {s : Site} {G : Gallery} {n : ℕ} :
    Grand env laser s G → Display env laser s → 0 < n →
    Grand env laser (s.rep n) (G.more s.P n)
  strong {ι : Type} {l : Filter ι}
    {env : Env} {laser : Bool} {s : ι → Site} {s₀ : Site} {G : Gallery} :
    Grand env laser s₀ G → Display env laser s₀ →
    (∀ᶠ i in l, Display env laser (s i)) →
    StrongShell env.farm l (fun i => (s i).shell) s₀.shell →
    (∀ᶠ i in l, (s i).shell.dirty ⊆ s₀.shell.dirty) →
    Tendsto (fun i => (s i).program) l (𝓝 s₀.program) →
    ∀ᶠ i in l, Grand env laser (s i) G

namespace Grand
export GalleryAPI (bridge tail rep strong)
end Grand

namespace Display
export GalleryAPI (upgrade)
end Display

namespace SiteGood

variable [SiteCore] [SiteData] [SiteAssets]
    {env : Env} {laser : Bool} {s : Site} (h : SiteGood env laser s)
include h

lemma display : Display env laser s := ⟨h.header, h.dag⟩

lemma upgrade [GalleryAPI] : ∀ᶠ n : ℕ in atTop, ∃ G, Grand env laser (s.rep n) G :=
  h.display.upgrade h.hits

end SiteGood

/-! ## Addendum: winding through weak moves

Here fill-in away from sharp nodes is not needed; high convergence of
some agreeing metric must be checked only at red.
-/

variable {φ : Farm} {r : ℝ} {s₀ : Shell}

lemma tends_redPoint {ι : Type*} {l : Filter ι} {s : ι → Shell} {n : ℕ}
    (ht : TendsCOn n l (fun i => (s i).red) s₀.red univ) :
    TendsCOn n l (fun i => (s i).redPoint) s₀.redPoint univ := by
  have hc : ContDiff ℝ n (fun x : ℝ × Phase => txCLE 3 (x.1, x.2.1)) :=
    (txCLE 3).contDiff.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  intro t ht'
  exact (contDiffAt_id.tendsCAt.prodMk (ht t ht')).andThen hc.contDiffAt.tendsCAt

lemma WindLaw.via' [WindLaw] {ι : Type} {l : Filter ι} {s : ι → Shell} {g : ι → Met}
    (hs : ∀ t, Sliced (s₀.i (s₀.redPoint t)))
    (ht : ∀ t, TendsCAt 2 l g s₀.i (s₀.redPoint t))
    (he : ∀ᶠ i in l, ∀ t, g i =ᶠ[𝓝 ((s i).redPoint t)] (s i).i)
    (hp : TendsCOn 0 l (fun i => (s i).redPoint) s₀.redPoint univ)
    (hm : ∀ᶠ i in l, (s i).P = s₀.P)
    (hw : s₀.Winds) :
    ∀ᶠ i in l, (s i).Winds := by
  have ht : TendsCOn 2 l g s₀.i (range s₀.redPoint) := by rintro _ ⟨t,rfl⟩; exact ht t
  obtain ⟨L, _, hle, ht, hp, he, hm⟩ :=
    (ht.coarsen.and (hp.coarsen.and (he.coarsen.and hm.coarsen))).exists
  exact (WindLaw.via hs (fun t => ht _ ⟨t,rfl⟩) he hp hm hw).filter_mono hle

variable [SiteCore] [HeaderFace]

lemma Header.redPoint_band (h : Header φ r s₀) (t : ℝ) :
    rad (sp (s₀.redPoint t)) ∈ Ioo 0.0995 0.104 := by
  rw [Shell.redPoint, sp_tx, Shell.red, h.setting.valid.rad_phase]
  exact h.front.band _ _

lemma Header.redPoint_sliced (h : Header φ r s₀) (t : ℝ) :
    Sliced (s₀.i (s₀.redPoint t)) :=
  h.base.sliced_i ((h.redPoint_band t).2.le.trans (by norm_num))

lemma HeaderLimit.winds [WindLaw] {s : Hy Shell} {c ci ce : Hy Corr} {g : Hy Met}
    (h : HeaderLimit φ r s c ci ce s₀)
    (ht : ∀ t, TendsCAt 2 uf @g s₀.i (s₀.redPoint t))
    (he : Ev (∀ t, g =ᶠ[𝓝 (s.redPoint t)] s.i)) (hw : s₀.Winds) :
    Ev s.Winds :=
  WindLaw.via' h.seed.redPoint_sliced ht he (tends_redPoint (n := 0) h.red)
    (h.same.mono fun e => by rw [Shell.P, e]) hw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
