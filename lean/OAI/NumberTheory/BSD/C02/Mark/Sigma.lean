module

public import OAI.NumberTheory.BSD.C02.Mark.Soft

/-!
# Combining internal prices

The sigma ultrafilter is the Fubini ultrafilter on a dependent sum. Costs
first taken along each inner filter, then combined, agree with costs along
the sigma ultrafilter. This lets us combine inks (marked prices) including
all their universal properties. A sigma-limit at varying mark length is
sound; for sharpness we require length fixed along the outer ultrafilter.
-/

public noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C02

universe u v

variable {M : Type u} {I : M → Type v}

/-- Ultrafilter sum. -/
@[expose] def ufSigma (U : Ultrafilter M) (w : ∀ m, Ultrafilter (I m)) :
    Ultrafilter (Σ m, I m) :=
  U.bind (fun m => (w m).map (Sigma.mk m))

variable {U : Ultrafilter M} {w : ∀ m, Ultrafilter (I m)}

theorem eventually_ufSigma {P : (Σ m, I m) → Prop} :
    (∀ᶠ i in ufSigma U w, P i) ↔ ∀ᶠ m in U, ∀ᶠ i in w m, P ⟨m, i⟩ :=
  Iff.rfl

theorem tendsto_ufSigma {X : Type*} [TopologicalSpace X]
    {f : (Σ m, I m) → X} {g : M → X} {x : X}
    (hg : Tendsto g U (𝓝 x))
    (hf : ∀ᶠ m in U, Tendsto (fun i => f ⟨m, i⟩) (w m) (𝓝 (g m))) :
    Tendsto f (ufSigma U w) (𝓝 x) := by
  rw [tendsto_nhds]
  intro s hs hx
  change ∀ᶠ i in ufSigma U w, f i ∈ s
  rw [eventually_ufSigma]
  filter_upwards [hf, hg.eventually (hs.mem_nhds hx)] with m h h'
  exact h.eventually (hs.mem_nhds h')

theorem tendsto_of_ufSigma {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {f : (Σ m, I m) → X} {g : M → X} {x : X}
    (h : Tendsto f (ufSigma U w) (𝓝 x))
    (hf : ∀ᶠ m in U, Tendsto (fun i => f ⟨m, i⟩) (w m) (𝓝 (g m))) :
    Tendsto g U (𝓝 x) := by
  have ht : Tendsto g U (𝓝 (U.map g).lim) := (U.map g).le_nhds_lim
  rw [tendsto_nhds_unique h (tendsto_ufSigma ht hf)]
  exact ht

namespace Cost

def sigmaB (U : Ultrafilter M) (x : ∀ m, WithBot (Cost (w m))) :
    WithBot (Cost (ufSigma U w)) :=
  mkB (ufSigma U w) (fun i => reprB (x i.1) i.2)

private theorem sigmaB_mk_le {f g : ∀ m, I m → WithBot ℝ}
    (h : ∀ᶠ m in U, mkB (w m) (f m) ≤ mkB (w m) (g m)) :
    mkB (ufSigma U w) (fun i => f i.1 i.2) ≤ mkB (ufSigma U w) (fun i => g i.1 i.2) :=
  mkB_le_mkB.mpr fun ε he => eventually_ufSigma.mpr
    (h.mono fun _ hm => mkB_le_mkB.mp hm ε he)

theorem sigmaB_mkB (U : Ultrafilter M) (w : ∀ m, Ultrafilter (I m))
    (f : ∀ m, I m → WithBot ℝ) :
    sigmaB U (fun m => mkB (w m) (f m)) =
      mkB (ufSigma U w) (fun i => f i.1 i.2) := by
  unfold sigmaB
  exact le_antisymm
    (sigmaB_mk_le (.of_forall fun _ => (mkB_reprB _).le))
    (sigmaB_mk_le (.of_forall fun _ => (mkB_reprB _).ge))

theorem sigmaB_mono {x y : ∀ m, WithBot (Cost (w m))}
    (h : ∀ᶠ m in U, x m ≤ y m) :
    sigmaB U x ≤ sigmaB U y :=
  sigmaB_mk_le (f := fun m => reprB (x m)) (g := fun m => reprB (y m)) (by simpa using h)

theorem sigmaB_congr {x y : ∀ m, WithBot (Cost (w m))}
    (h : ∀ᶠ m in U, x m = y m) :
    sigmaB U x = sigmaB U y :=
  le_antisymm (sigmaB_mono (h.mono fun _ e => e.le)) (sigmaB_mono (h.mono fun _ e => e.ge))

@[simp]
theorem sigmaB_bot_iff {x : ∀ m, WithBot (Cost (w m))} :
    sigmaB U x = ⊥ ↔ ∀ᶠ m in U, x m = ⊥ := by
  rw [sigmaB, mkB_bot_iff, eventually_ufSigma]
  simp only [← mkB_bot_iff, mkB_reprB]

theorem tendsto_stB_sigmaB (U : Ultrafilter M) (x : ∀ m, WithBot (Cost (w m))) :
    Tendsto (fun m => stB (x m)) U (𝓝 (stB (sigmaB U x))) := by
  refine tendsto_of_ufSigma (tendsto_stB_mkB _ _) (.of_forall fun m => ?_)
  simpa using tendsto_stB_mkB (w m) (reprB (x m))

theorem sigmaB_add (U : Ultrafilter M) (x y : ∀ m, WithBot (Cost (w m))) :
    sigmaB U (fun m => x m + y m) = sigmaB U x + sigmaB U y := by
  have h := sigmaB_mkB U w (fun m i => reprB (x m) i + reprB (y m) i)
  simp only [mkB_add, mkB_reprB] at h
  exact h

private theorem sigmaB_map_smul (U : Ultrafilter M) (a : ℝ) (x : ∀ m, WithBot (Cost (w m))) :
    sigmaB U (fun m => WithBot.map (a • ·) (x m)) =
      WithBot.map (a • ·) (sigmaB U x) := by
  have h := sigmaB_mkB U w (fun m i => WithBot.map (a • ·) (reprB (x m) i))
  simp only [mkB_map_smul, mkB_reprB] at h
  exact h

theorem sigmaB_mixB (U : Ultrafilter M) (a b : ℝ) (x y : ∀ m, WithBot (Cost (w m))) :
    sigmaB U (fun m => mixB a b (x m) (y m)) =
      mixB a b (sigmaB U x) (sigmaB U y) := by
  have h := sigmaB_mkB U w (fun m i => mixB a b (reprB (x m) i) (reprB (y m) i))
  simp only [mkB_mixB, mkB_reprB] at h
  exact h

theorem sigmaB_soft2 (U : Ultrafilter M) {d : ∀ m, I m → ℝ}
    (hd : ∀ᶠ m in U, ∀ᶠ i in w m, 0 ≤ d m i)
    (x y : ∀ m, WithBot (Cost (w m))) :
    sigmaB U (fun m => soft2 (d m) (x m) (y m)) =
      soft2 (fun i => d i.1 i.2) (sigmaB U x) (sigmaB U y) := by
  have h := sigmaB_mkB U w (fun m i =>
    ExtendedRiemannHypothesis.soft (d m i) (fun b : Bool => if b then reprB (y m) i else reprB (x m) i))
  rw [mkB_soft2 (w := fun i => d i.1 i.2) (eventually_ufSigma.mpr hd)] at h
  refine Eq.trans (sigmaB_congr ?_) h
  filter_upwards [hd] with m hm
  rw [mkB_soft2 hm, mkB_reprB, mkB_reprB]

private def sigmaAux (U : Ultrafilter M) (x : ∀ m, Cost (w m)) : Cost (ufSigma U w) :=
  mk (ufSigma U w) (fun i => repr (x i.1) i.2)

private theorem sigmaAux_coe (U : Ultrafilter M) (x : ∀ m, Cost (w m)) :
    sigmaB U (fun m => (x m : WithBot (Cost (w m)))) = ↑(sigmaAux U x) := by
  have h := sigmaB_mkB U w (fun m i => ↑(repr (x m) i))
  simp only [mkB_coe, mk_repr] at h
  exact h

def sigma (U : Ultrafilter M) : (∀ m, Cost (w m)) →ₗ[ℝ] Cost (ufSigma U w) where
  toFun := sigmaAux U
  map_add' x y := by
    apply WithBot.coe_eq_coe.mp
    rw [WithBot.coe_add, ← sigmaAux_coe, ← sigmaAux_coe, ← sigmaAux_coe, ← sigmaB_add]
    simp only [Pi.add_apply, WithBot.coe_add]
  map_smul' a x := by
    apply WithBot.coe_eq_coe.mp
    change _ = WithBot.map (a • ·) (↑(sigmaAux U x) : WithBot (Cost (ufSigma U w)))
    rw [← sigmaAux_coe, ← sigmaAux_coe, ← sigmaB_map_smul]
    rfl

@[simp]
theorem sigmaB_coe (U : Ultrafilter M) (x : ∀ m, Cost (w m)) :
    sigmaB U (fun m => (x m : WithBot (Cost (w m)))) = ↑(sigma U x) :=
  sigmaAux_coe U x

theorem sigma_mk (U : Ultrafilter M) (w : ∀ m, Ultrafilter (I m))
    (f : ∀ m, I m → ℝ) :
    sigma U (fun m => mk (w m) (f m)) =
      mk (ufSigma U w) (fun i => f i.1 i.2) := by
  simpa using sigmaB_mkB U w (fun m i => ↑(f m i))

@[simp]
theorem sigma_real (U : Ultrafilter M) (w : ∀ m, Ultrafilter (I m)) (c : ℝ) :
    sigma U (fun m => real (w m) c) = real (ufSigma U w) c :=
  sigma_mk U w (fun _ _ => c)

theorem sigma_mono {x y : ∀ m, Cost (w m)}
    (h : ∀ᶠ m in U, x m ≤ y m) :
    sigma U x ≤ sigma U y := by
  rw [← WithBot.coe_le_coe, ← sigmaB_coe, ← sigmaB_coe]
  exact sigmaB_mono (h.mono fun _ p => WithBot.coe_le_coe.mpr p)

theorem sigma_congr {x y : ∀ m, Cost (w m)}
    (h : ∀ᶠ m in U, x m = y m) :
    sigma U x = sigma U y :=
  le_antisymm (sigma_mono (h.mono fun _ e => e.le)) (sigma_mono (h.mono fun _ e => e.ge))

theorem tendsto_st_sigma (U : Ultrafilter M) (x : ∀ m, Cost (w m)) :
    Tendsto (fun m => st (x m)) U (𝓝 (st (sigma U x))) := by
  simpa using tendsto_stB_sigmaB U (w := w) (fun m => ↑(x m))

theorem sigmaB_unbotD_zero (U : Ultrafilter M) (x : ∀ m, WithBot (Cost (w m))) :
    (sigmaB U x).unbotD 0 = sigma U (fun m => (x m).unbotD 0) := by
  by_cases h : ∀ᶠ m in U, x m = ⊥
  · rw [sigmaB_bot_iff.mpr h, WithBot.unbotD_bot]
    exact (map_zero (sigma U)).symm.trans (sigma_congr (h.mono fun m hm => by rw [hm]; rfl))
  · have e : sigmaB U x = sigmaB U (fun m => ↑((x m).unbotD 0)) := by
      apply sigmaB_congr
      filter_upwards [Ultrafilter.eventually_not.mpr h] with m hm
      cases ex : x m
      · contradiction
      · rfl
    rw [e, sigmaB_coe]
    rfl

end Cost

variable {K : Type} [Field K] {D : Catalog Arena2}

@[expose, implicit_reducible]
def Atmos.sigma (U : Ultrafilter M) (a : ∀ m, Atmos (I m) K) : Atmos (Σ m, I m) K where
  U := ufSigma U fun m => (a m).U
  tariff i := (a i.1).tariff i.2
  na i := (a i.1).na i.2

namespace Atmos

theorem sigma_weigh {a : ∀ m, Atmos (I m) K} {c : ℝ} {x : (Σ m, I m) → K}
    (h : ∀ᶠ m in U, (a m).Weigh (fun i => x ⟨m, i⟩) c) :
    (sigma U a).Weigh x c :=
  fun d hd => eventually_ufSigma.mpr (h.mono fun _ p => p d hd)

theorem sigma_air [CharZero K] {a : ∀ m, Atmos (I m) K}
    (h : ∀ᶠ m in U, (a m).Air) :
    (sigma U a).Air := by
  classical
  constructor
  · intro q
    exact sigma_weigh (h.mono fun m hm => Air.rat q)
  · intro s
    let x (m : M) : I m → Kˣ :=
      if _ : (a m).Air then (a m).token s else 1
    have hx : ∀ᶠ m in U, (a m).Rate (x m) s := h.mono fun m hm => by
      dsimp only [x]
      rw [dite_eq_left hm]
      exact (a m).rate_token s
    exact ⟨fun i => x i.1 i.2, sigma_weigh (hx.mono fun _ p => p.1),
      sigma_weigh (hx.mono fun _ p => p.2)⟩

end Atmos

@[expose, implicit_reducible]
def Canvas.sigma (U : Ultrafilter M) (C : ∀ m, Canvas (I m) K) :
    Canvas (Σ m, I m) K where
  toAtmos := Atmos.sigma U fun m => (C m).toAtmos
  price i := (C i.1).price i.2

namespace Ink

variable {C : ∀ m, Canvas (I m) K}

@[expose]
def sigma (U : Ultrafilter M) (p : ∀ m, Ink (C m) D) : Ink (Canvas.sigma U C) D where
  val T := Cost.sigmaB U fun m => (p m).val (T.pull (Sigma.mk m))

theorem sigma_val (U : Ultrafilter M) (p : ∀ m, Ink (C m) D)
    {R : Rack D} (T : Tile (Σ m, I m) K R) :
    (sigma U p).val T = Cost.sigmaB U (fun m => (p m).val (T.pull (Sigma.mk m))) := rfl

theorem sigma_fee (U : Ultrafilter M) (p : ∀ m, Ink (C m) D) (R : Rack D) :
    (sigma U p).fee R = Cost.sigma U (fun m => (p m).fee R) :=
  Cost.sigmaB_unbotD_zero U (fun m => (p m).val (Tile.wire _ K R))

theorem sigma_d (U : Ultrafilter M) (p : ∀ m, Ink (C m) D) (a : ℝ)
    {R : Rack D} (T : Tile (Σ m, I m) K R) :
    (sigma U p).d a T = Cost.sigmaB U (fun m => (p m).d a (T.pull (Sigma.mk m))) := by
  unfold d
  rw [Cost.sigmaB_add, Cost.sigmaB_coe, Cost.sigma_real]
  rfl

variable {p q : ∀ m, Ink (C m) D}

theorem sigma_mono (h : ∀ᶠ m in U, p m ≤ q m) : sigma U p ≤ sigma U q :=
  fun T => Cost.sigmaB_mono (h.mono fun m hm => hm (T.pull (Sigma.mk m)))

theorem sigma_cover {a : ℝ} (h : ∀ᶠ m in U, (p m).Cover (q m) a) :
    (sigma U p).Cover (sigma U q) a := by
  intro R T
  rw [sigma_d]
  exact Cost.sigmaB_mono (h.mono fun _ hm => hm _)

theorem sigma_orig (U : Ultrafilter M) (C : ∀ m, Canvas (I m) K) (D : Catalog Arena2) :
    sigma U (fun m => (C m).orig D) = (Canvas.sigma U C).orig D := by
  unfold sigma Canvas.orig
  congr 1
  funext R T
  exact Cost.sigmaB_mkB U _ (fun m => (C m).cashAt (T.pull (Sigma.mk m)))

theorem sigma_sound (h : ∀ᶠ m in U, (p m).Sound) :
    (sigma U p).Sound where
  eq_bot T := by
    rw [sigma_val, Cost.sigmaB_bot_iff]
    refine Iff.trans ?_ eventually_ufSigma.symm
    exact eventually_congr (h.mono fun _ hm => hm.eq_bot _)
  ordinary F t := by
    let f m i := (C m).score i (F ⟨m, i⟩) (t ⟨m, i⟩)
    rw [sigma_val]
    refine Eq.trans ?_ (Cost.sigmaB_mkB U _ f)
    apply Cost.sigmaB_congr
    exact h.mono fun m hm => hm.ordinary (fun i => F ⟨m, i⟩) (fun i => t ⟨m, i⟩)
  dom := by
    rw [← sigma_orig]
    exact sigma_mono (h.mono fun _ hm => hm.dom)
  prod T V := by
    rw [sigma_val, sigma_val, sigma_val, ← Cost.sigmaB_add]
    exact Cost.sigmaB_congr (h.mono fun m hm =>
      hm.prod (T.pull (Sigma.mk m)) (V.pull (Sigma.mk m)))
  via T e := by
    rw [sigma_val, sigma_val]
    exact Cost.sigmaB_congr (h.mono fun m hm => hm.via (T.pull (Sigma.mk m)) e)
  test ha hb hab c htest := by
    have hcost : Cost.sigma U (fun m => Cost.mk (C m).U (fun i => c ⟨m, i⟩)) =
        Cost.mk (Canvas.sigma U C).U c :=
      Cost.sigma_mk U _ (fun m i => c ⟨m, i⟩)
    rw [sigma_val, sigma_val, sigma_val, ← hcost, ← Cost.sigmaB_coe,
      ← Cost.sigmaB_mixB, ← Cost.sigmaB_add]
    apply Cost.sigmaB_mono
    filter_upwards [h, eventually_ufSigma.mp htest] with m hm h'
    exact hm.test ha hb hab _ h'

theorem sigma_sharp [HeckeWeil.T.WidthRules] {a : ℝ} (h : ∀ᶠ m in U, (p m).Sharp a) :
    (sigma U p).Sharp a where
  toSound := sigma_sound (h.mono fun _ hm => hm.toSound)
  pos := h.exists.choose_spec.pos
  control T e he := by
    rw [sigma_val, sigma_val]
    apply Cost.sigmaB_congr
    filter_upwards [h, eventually_ufSigma.mp he] with m hm he'
    exact hm.control (T.pull (Sigma.mk m)) (fun i => e ⟨m, i⟩) he'
  direct s hs F x y hd := by
    let d m (i : I m) := HeckeWeil.T.width (s ⟨m, i⟩)
    have hd0 : ∀ᶠ m in U, ∀ᶠ i in (C m).U, 0 ≤ d m i :=
      .of_forall fun _ => .of_forall fun _ => HeckeWeil.T.width_nonneg _
    rw [sigma_val, sigma_val, sigma_val]
    refine Eq.trans ?_ (Cost.sigmaB_soft2 U hd0 _ _)
    apply Cost.sigmaB_congr
    obtain ⟨B, hB⟩ := hs
    filter_upwards [h, eventually_ufSigma.mp hB, eventually_ufSigma.mp hd] with m hm hB' hd'
    exact hm.direct (fun i => s ⟨m, i⟩) ⟨B, hB'⟩ (fun i => F ⟨m, i⟩)
      (fun i => x ⟨m, i⟩) (fun i => y ⟨m, i⟩) hd'

end Ink
end OAI.NumberTheory.BSD.C02
