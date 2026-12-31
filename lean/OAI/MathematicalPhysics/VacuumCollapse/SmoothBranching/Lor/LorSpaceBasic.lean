module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd

/-!
# Locality lemmas for Lorentzian regions

See `Space` for geometry
(topology and regularity) and `Vacuum` for vacuum.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

variable {M N : Mfd 4}

/-- Constant metric rescaling. Use with positive r. -/
def scale (g : Lor M) (r : ℝ) : Lor M :=
  ⟨fun x => (g.cone x).scale r⟩

instance : Inhabited (Lor M) := ⟨⟨default⟩⟩

theorem ext {g g' : Lor M} (h : g.cone = g'.cone) : g = g' := by
  cases g; cases g'
  exact congrArg mk h

@[simp]
theorem reverse_reverse (g : Lor M) : g.reverse.reverse = g := by
  refine ext (funext fun x => Cone.ext rfl (funext fun v => ?_))
  exact congrArg (g.time x) (neg_neg v)

variable {g g' : Lor M} {U U' : Set M} {k k' : ℕ∞ω} {x : M}

theorem inChart_congr {e : OpenPartialHomeomorph M (V 4)} {z : V 4}
    (h : g.cone (e.symm z) = g'.cone (e.symm z)) :
    (g.inChart e).cone z = (g'.inChart e).cone z :=
  congrArg (fun c => c.pull (jac (flat 4) M e.symm z)) h

theorem inChart_congr_apply {e : OpenPartialHomeomorph M (V 4)}
    (hx : x ∈ e.source) (h : g.cone x = g'.cone x) :
    (g.inChart e).cone (e x) = (g'.inChart e).cone (e x) :=
  inChart_congr (by rw [e.left_inv hx, h])

theorem inChart_mat_congr {e : OpenPartialHomeomorph M (V 4)} {z : V 4}
    (h : g.mat (e.symm z) = g'.mat (e.symm z)) :
    (g.inChart e).mat z = (g'.inChart e).mat z :=
  congrArg (fun a => pull a (jac (flat 4) M e.symm z)) h

/-! ## Continuous metric -/

theorem GoodOn.mono (hg : g.GoodOn U) (h : U' ⊆ U) : g.GoodOn U' where
  good _ hx := hg.good _ (h hx)
  cont x hx p hp := (hg.cont x (h hx) p hp).mono h

theorem GoodOn.congr (hg : g.GoodOn U) (h : EqOn g'.cone g.cone U) : g'.GoodOn U where
  good _ hx := h hx ▸ hg.good _ hx
  cont x hx p hp := by
    apply (hg.cont x hx p hp).congr_of_eventuallyEq _ (inChart_congr_apply hp (h hx))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((M.chart p).open_source.mem_nhds hp)] with y hy hy'
    exact inChart_congr_apply hy' (h hy)

/-- Continuous metric gluing criterion. -/
theorem goodOn_of_locally
    (h : ∀ x ∈ U, ∃ V ∈ 𝓝[U] x, g.GoodOn V) :
    g.GoodOn U where
  good x hx := by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact hV.good x (mem_of_mem_nhdsWithin hx hxV)
  cont x hx p hp := by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact (hV.cont x (mem_of_mem_nhdsWithin hx hxV) p hp).mono_of_mem_nhdsWithin hxV

/-! ## Regular metric -/

theorem Regular.mono (hg : g.Regular k U) (hU : IsOpen U') (h : U' ⊆ U) : g.Regular k U' where
  toGoodOn := hg.toGoodOn.mono h
  isOpen := hU
  reg₂ := hg.reg₂
  reg := hg.reg.mono h
  smooth _ hx := hg.smooth _ (h hx)

theorem Regular.of_le (hg : g.Regular k U) (hk : k' ≤ k) : g.Regular k' U where
  toGoodOn := hg.toGoodOn
  isOpen := hg.isOpen
  reg₂ := hg.reg₂
  reg := hg.reg.of_le (add_le_add_left hk _)
  smooth x hx p hp := (hg.smooth x hx p hp).of_le hk

theorem Regular.two (hg : g.Regular ∞ U) : g.Regular 2 U := hg.of_le (by decide)

theorem Regular.regAt (hg : g.Regular k U) (hx : x ∈ U) :
    CdAt M M (k + 1) id x :=
  hg.reg.cdAt (hg.isOpen.mem_nhds hx)

theorem Regular.congr_mat (hg : g.Regular k U) (hg' : g'.GoodOn U)
    (h : EqOn g'.mat g.mat U) : g'.Regular k U where
  toGoodOn := hg'
  isOpen := hg.isOpen
  reg₂ := hg.reg₂
  reg := hg.reg
  smooth x hx p hp := by
    apply (hg.smooth x hx p hp).congr_of_eventuallyEq
    have he : Tendsto (M.chart p).symm (𝓝 (M.chart p x)) (𝓝 x) := by
      simpa only [(M.chart p).left_inv hp] using
        ((M.chart p).continuousAt_symm ((M.chart p).map_source hp)).tendsto
    filter_upwards [he.eventually (hg.isOpen.eventually_mem hx)] with _ hy
    exact inChart_mat_congr (h hy)

theorem Regular.congr (hg : g.Regular k U) (h : EqOn g'.cone g.cone U) : g'.Regular k U :=
  hg.congr_mat (hg.toGoodOn.congr h) fun _ hx => congrArg Cone.g (h hx)

theorem regular_of_locally (hr : Reg M 2) (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ g.Regular k V) :
    g.Regular k U where
  toGoodOn := goodOn_of_locally fun x hx => by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.isOpen.mem_nhds hxV), hV.toGoodOn⟩
  isOpen := hU
  reg₂ := hr
  reg x hx := by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact (hV.regAt hxV).cdWithinAt
  smooth x hx := by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact hV.smooth x hxV

/-! ## Local isometries and embeddings -/

variable {h : Lor N} {W W' : Set N} {f : M → N}

theorem LocalIso.mono (hf : g.LocalIso h k U W f) (hU : IsOpen U') (hs : U' ⊆ U)
    (hm : MapsTo f U' W') : g.LocalIso h k U' W' f where
  isOpen := hU
  mapsTo := hm
  cd := hf.cd.mono hs
  cone _ hx := hf.cone _ (hs hx)
  det _ hx := hf.det _ (hs hx)

theorem IsoEmb.mono (hf : g.IsoEmb h k U W f) (hU : IsOpen U') (hs : U' ⊆ U)
    (hm : MapsTo f U' W') : g.IsoEmb h k U' W' f :=
  ⟨hf.toLocalIso.mono hU hs hm, hf.injOn.mono hs⟩

theorem LocalIso.restrict (hf : g.LocalIso h k U W f) (hU : IsOpen U') (hs : U' ⊆ U) :
    g.LocalIso h k U' W f :=
  hf.mono hU hs (hf.mapsTo.mono_left hs)

theorem LocalIso.maps (hf : g.LocalIso h k U W f) (hm : MapsTo f U W') :
    g.LocalIso h k U W' f :=
  hf.mono hf.isOpen Subset.rfl hm

theorem LocalIso.of_le (hf : g.LocalIso h k U W f) (hk : k' ≤ k) : g.LocalIso h k' U W f :=
  { hf with cd := hf.cd.of_le (add_le_add_left hk _) }

theorem LocalIso.two (hf : g.LocalIso h ∞ U W f) : g.LocalIso h 2 U W f := hf.of_le (by decide)

theorem IsoEmb.restrict (hf : g.IsoEmb h k U W f) (hU : IsOpen U') (hs : U' ⊆ U) :
    g.IsoEmb h k U' W f :=
  hf.mono hU hs (hf.mapsTo.mono_left hs)

theorem IsoEmb.maps (hf : g.IsoEmb h k U W f) (hm : MapsTo f U W') :
    g.IsoEmb h k U W' f :=
  hf.mono hf.isOpen Subset.rfl hm

theorem IsoEmb.of_le (hf : g.IsoEmb h k U W f) (hk : k' ≤ k) : g.IsoEmb h k' U W f :=
  ⟨hf.toLocalIso.of_le hk, hf.injOn⟩

theorem IsoEmb.two (hf : g.IsoEmb h ∞ U W f) : g.IsoEmb h 2 U W f := hf.of_le (by decide)

theorem LocalIso.cdAt (hf : g.LocalIso h k U W f) (hx : x ∈ U) :
    CdAt M N (k + 1) f x :=
  hf.cd.cdAt (hf.isOpen.mem_nhds hx)

theorem LocalIso.continuousAt (hf : g.LocalIso h k U W f) (hx : x ∈ U) :
    ContinuousAt f x :=
  (hf.cdAt hx).continuousAt

theorem LocalIso.continuousOn (hf : g.LocalIso h k U W f) : ContinuousOn f U :=
  hf.cd.continuousOn

theorem LocalIso.mat (hf : g.LocalIso h k U W f) (hx : x ∈ U) :
    pull (h.mat (f x)) (jac M N f x) = g.mat x :=
  congrArg Cone.g (hf.cone _ hx)

theorem LocalIso.time_iff (hf : g.LocalIso h k U W f) (hx : x ∈ U) {v : V 4} :
    h.time (f x) (jac M N f x *ᵥ v) ↔ g.time x v :=
  eq_iff_iff.mp (congrArg (fun c => c.time v) (hf.cone _ hx))

theorem localIso_pullback (hU : IsOpen U) (hm : MapsTo f U W)
    (hc : CdOn M N (k + 1) f U) (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) :
    (h.pullback M f).LocalIso h k U W f :=
  ⟨hU, hm, hc, fun _ _ => rfl, hd⟩

theorem localIso_of_locally (hU : IsOpen U)
    (h' : ∀ x ∈ U, ∃ V, x ∈ V ∧ g.LocalIso h k V W f) :
    g.LocalIso h k U W f where
  isOpen := hU
  mapsTo x hx := by
    obtain ⟨V, hxV, hV⟩ := h' x hx
    exact hV.mapsTo hxV
  cd x hx := by
    obtain ⟨V, hxV, hV⟩ := h' x hx
    exact (hV.cdAt hxV).cdWithinAt
  cone x hx := by
    obtain ⟨V, hxV, hV⟩ := h' x hx
    exact hV.cone x hxV
  det x hx := by
    obtain ⟨V, hxV, hV⟩ := h' x hx
    exact hV.det x hxV

/-! ## Cone limits -/

variable {ι κ : Type*} {l : Filter ι} {G G' : ι → Lor M} {X X' : ι → M}

theorem ConeLimit.comp (hg : g.ConeLimit l G X x)
    {l' : Filter κ} {a : κ → ι} (ha : Tendsto a l' l) :
    g.ConeLimit l' (G ∘ a) (X ∘ a) x where
  good := hg.good
  eventually_good := ha.eventually hg.eventually_good
  base := hg.base.comp ha
  chart p hp := (hg.chart p hp).comp ha

theorem ConeLimit.mono (hg : g.ConeLimit l G X x) {l' : Filter ι} (h : l' ≤ l) :
    g.ConeLimit l' G X x :=
  hg.comp (tendsto_id.mono_left h)

theorem ConeLimit.congr (hg : g.ConeLimit l G X x) (h : g'.cone x = g.cone x)
    (h' : ∀ᶠ i in l, (G' i).cone (X i) = (G i).cone (X i)) :
    g'.ConeLimit l G' X x where
  good := h ▸ hg.good
  eventually_good := by
    filter_upwards [h', hg.eventually_good] with _ he hg
    exact he ▸ hg
  base := hg.base
  chart p hp := by
    rw [inChart_congr_apply hp h]
    apply (hg.chart p hp).congr'
    filter_upwards [h', hg.base.eventually ((M.chart p).open_source.eventually_mem hp)]
      with _ he hx
    exact inChart_congr_apply hx he.symm

theorem ConeLimit.congr_base (hg : g.ConeLimit l G X x) (h : X =ᶠ[l] X') :
    g.ConeLimit l G X' x where
  good := hg.good
  eventually_good := by
    filter_upwards [h, hg.eventually_good] with _ he hg
    exact he ▸ hg
  base := hg.base.congr' h
  chart p hp := by
    apply (hg.chart p hp).congr'
    filter_upwards [h] with i he
    rw [he]

theorem GoodOn.coneLimit (hg : g.GoodOn U) (hx : x ∈ U) (h : Tendsto X l (𝓝 x))
    (hX : ∀ᶠ i in l, X i ∈ U) : g.ConeLimit l (fun _ => g) X x where
  good := hg.good _ hx
  eventually_good := hX.mono fun _ => hg.good _
  base := h
  chart p hp := (hg.cont x hx p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, hX⟩)

theorem Regular.coneLimit (hg : g.Regular k U) (hx : x ∈ U) (h : Tendsto X l (𝓝 x)) :
    g.ConeLimit l (fun _ => g) X x :=
  hg.toGoodOn.coneLimit hx h (h.eventually (hg.isOpen.eventually_mem hx))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
