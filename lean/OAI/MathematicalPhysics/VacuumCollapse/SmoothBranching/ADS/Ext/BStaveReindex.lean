module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Reindexing stave laws

`Stocked` and `Against` are compatible with arbitrary reindexing of
scenario and spectator, as long as the coefficient classes support
the operation.

`Quality` is compatible with mild changes of spectator; here
`Mild` means regular with width 0 and with first derivative of price 0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section

open DSL ZoomCalc

/-! ## Reindexing for geometry factors -/

namespace Stave

section

variable {β β' V V' X Y : Type}

/-- Change scenario and spectator in a family (e.g. staves). -/
abbrev reindex (π : β' → V' → β × V) (f : β → V → X) (b : β') (v : V') : X :=
  f (π b v).1 (π b v).2

/-- Change scenario and spectator only (e.g. spacetime profiles). -/
abbrev reindexProfile (π : β' → V' → β × V) (f : β → V × X → Y)
    (b : β') (z : V' × X) : Y :=
  f (π b z.1).1 ((π b z.1).2, z.2)

/-- Profile classes support a reindexing operation. -/
abbrev Reindexes (π : β' → V' → β × V)
    (P : (β → V × X → Y) → Prop) (P' : (β' → V' × X → Y) → Prop) : Prop :=
  ∀ f, P f → P' (reindexProfile π f)

variable [Zoom] {π : β' → V' → β × V}

lemma Reindexes.admits {c : β → V → Chart K}
    {P : (β → V × K4 → KC) → Prop} {P' : (β' → V' × K4 → KC) → Prop}
    (h : Reindexes π P P') :
    Reindexes π (Chart.Admits c P) (Chart.Admits (reindex π c) P') := by
  intro Y₀ hY n
  obtain ⟨f, hf, hagree⟩ := hY n
  exact ⟨_, h f hf, fun b v a => hagree _ _ a⟩

lemma Reindexes.band {W : ℝ}
    {P : (β → V × X → KC) → Prop} {P' : (β' → V' × X → KC) → Prop}
    (h : Reindexes π P P') :
    Reindexes π (Band W P) (Band W P') :=
  fun _ hf => ⟨h _ hf.val, fun hξ => h _ (hf.phase hξ)⟩

end

end Stave

open Stave Wing

section

variable [Zoom] {β β' ρ ρ' : Type}
variable {A : (β → (ρ → K) × K4 → KC) → Prop} {A' : (β' → (ρ' → K) × K4 → KC) → Prop}
variable {r : Gear} {g : β → (ρ → K) → K4 → M4} {m : β → (ρ → K) → Mast} {H : ℝ}
  {c : β → (ρ → K) → Chart K} {u : β → (ρ → K) → K4 → K4}

namespace Wing

variable {f : β → (ρ → K) → Wing K}

theorem PoseStock.comp {z} (h : PoseStock A g f z) (π : β' → (ρ' → K) → β × (ρ → K))
    (hp : Reindexes π A A') :
    PoseStock A' (reindex π g) (reindex π f) z := by
  have ha : Reindexes π (Admits A f) (Admits A' (reindex π f)) := hp.admits
  exact {
    w i j := ha _ (h.w i j)
    pol i j := ha _ (h.pol i j)
    jac i j := ha _ (h.jac i j)
    jac_inv i j := ha _ (h.jac_inv i j)
    opt i := ha _ (h.opt i)
    opt_inv := ha _ h.opt_inv
    frame i j := ha _ (h.frame i j)
    frame_inv i j := ha _ (h.frame_inv i j)
    screen i j := ha _ (h.screen i j)
    screen_inv i j := ha _ (h.screen_inv i j)
    area := ha _ h.area
    area_inv := ha _ h.area_inv
    cq := ha _ h.cq
    quad t := ha _ (h.quad t)
  }

theorem Stocked.comp (h : Stocked A r g f) (π : β' → (ρ' → K) → β × (ρ → K))
    (hp : Reindexes π A A') :
    Stocked A' r (reindex π g) (reindex π f) := by
  have ha : Reindexes π (Admits A f) (Admits A' (reindex π f)) := hp.admits
  exact {
    leg := ha _ h.leg
    shine := ha.band _ h.shine
    canvas := ha.band _ h.canvas
    hinge := ha _ h.hinge
    q i j := ha _ (h.q i j)
    p i j := ha _ (h.p i j)
    theta v := ha _ (h.theta v)
    mesh i j := ha _ (h.mesh i j)
    mesh_inv i j := ha _ (h.mesh_inv i j)
    fine v := ha _ (h.fine v)
    u z v := ha _ (h.u z v)
    skew_fst z i := ha _ (h.skew_fst z i)
    skew_snd z := ha _ (h.skew_snd z)
    unskew_fst z i := ha _ (h.unskew_fst z i)
    unskew_snd z := ha _ (h.unskew_snd z)
    drift z := ha.band _ (h.drift z)
    pose hz := (h.pose hz).comp π hp
  }

theorem Against.comp (h : Against A r g f H c u) (π : β' → (ρ' → K) → β × (ρ → K))
    (hp : Reindexes π A A') :
    Against A' r (reindex π g) (reindex π f) H (reindex π c) (reindex π u) where
  low := h.low
  relative := h.relative
  probe n _ d hz hχ hs :=
    hp.admits _ (h.probe n d hz hχ hs)

end Wing

theorem Mast.Against.comp {s : β → (ρ → K) → Sail K} {ride}
    (h : Mast.Against A r s m H c u ride) (π : β' → (ρ' → K) → β × (ρ → K))
    (hp : Reindexes π A A') :
    Mast.Against A' r (reindex π s) (reindex π m) H (reindex π c)
      (reindex π u) (reindex π ride) where
  coeff := hp _ h.coeff
  decide := h.decide
  holds := h.holds
  twist hk := by
    obtain ⟨F, G, hF, hG, htw⟩ := h.twist hk
    exact ⟨_, _, hp F hF, hp G hG, fun _ _ _ _ hh => htw hh⟩
  low := h.low
  probe n _ d hχ hs := hp _ (h.probe n d hχ hs)

namespace Stave

variable {s : β → (ρ → K) → Stave K}

theorem Stocked.comp (h : Stocked A r g s m) (π : β' → (ρ' → K) → β × (ρ → K))
    (hp : Reindexes π A A') :
    Stocked A' r (reindex π g) (reindex π s) (reindex π m) where
  nominal i j := hp _ (h.nominal i j)
  nominal_inv i j := hp _ (h.nominal_inv i j)
  vol := hp _ h.vol
  vol_inv := hp _ h.vol_inv
  wing e := (h.wing e).comp π hp
  mast := hp.band _ h.mast
  freq n i := hp _ (h.freq n i)
  symbol_inv n := hp _ (h.symbol_inv n)

theorem Against.comp (h : Against A r g s m H c u) (π : β' → (ρ' → K) → β × (ρ → K))
    (hp : Reindexes π A A') :
    Against A' r (reindex π g) (reindex π s) (reindex π m) H (reindex π c) (reindex π u) where
  wing e := (h.wing e).comp π hp
  mast := let ⟨_, hm⟩ := h.mast; ⟨_, hm.comp π hp⟩

variable {B : (β → (ρ → K) × K4 → KC) → Prop}

theorem Stocked.mono (h : Stocked A r g s m) (hp : ∀ f, A f → B f) :
    Stocked B r g s m :=
  h.comp Prod.mk hp

theorem Against.mono (h : Against A r g s m H c u) (hp : ∀ f, A f → B f) :
    Against B r g s m H c u :=
  h.comp Prod.mk hp

end Stave

end

/-! ## Reindexing for quality -/

variable [Zoom]

namespace Stave

variable {A B C R S T : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Reps A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Reps B S]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Reps C T]

/-- Width 0, derivative of price 0 (on all directions of price 0).
For instance a projection or translation. -/
structure Mild (π : A → B) : Prop where
  uniform : UniformZ 0 π
  dif (x) {v} : Price 0 v → Price 0 (difZ π x v)

namespace Mild

lemma id [PriceGroup A] : Mild (fun x : A => x) :=
  ⟨.id, fun _ _ h => by rwa [difZ_id]⟩

lemma const [PriceGroup B] (b : B) : Mild (fun _ : A => b) :=
  ⟨.const _, fun _ _ _ => by rw [difZ_const]; exact .zero⟩

variable [ArcTheory] [Cart A] [Cart B] [Cart C]
  {π : A → B} {p w : ℝ}

theorem maps_disc (h : Mild π) (hw : 0 ≤ w) (x : A) :
    Set.MapsTo π (disc w x) (disc w (π x)) := by
  intro y hy
  have hx := (h.uniform.mono' hw).hol x
  have := hx.high_sub_of_difZ (fun z _ _ => h.dif z) hy mem_disc_self hy
  rwa [zero_add] at this

section
variable {X Y : Type} [Arcs X]

theorem pre [Reps X Y] {f : B → X} (h : Mild π) (hw : 0 ≤ w) (hf : UniformZ w f) :
    UniformZ w (fun x => f (π x)) :=
  hf.comp (h.uniform.mono' hw) (h.maps_disc hw)

variable [AddCommGroup X] [Module K X] [Prices X] [Cart X]

theorem rateAt {f : B → X} (h : Mild π) (x : A) (hf : HolAt f (π x))
    (hdf : ∀ {v}, Price 0 v → Price p (difZ f (π x) v)) {v} (hv : Price 0 v) :
    Price p (difZ (fun x => f (π x)) x v) := by
  rw [hf.difZ_comp (h.uniform.holAt x)]
  exact hdf (h.dif x hv)

end

theorem rate {f : B → C} (h : Mild π) (hf : UniformZ w f) (x : A)
    (hdf : ∀ {v}, Price 0 v → Price p (difZ f (π x) v)) {v} (hv : Price 0 v) :
    Price p (difZ (fun x => f (π x)) x v) :=
  h.rateAt x (hf.holAt _) hdf hv

theorem comp {f : B → C} (hf : Mild f) (h : Mild π) : Mild (fun x => f (π x)) :=
  ⟨h.pre le_rfl hf.uniform, fun _ => h.rate hf.uniform _ (hf.dif _)⟩

theorem pair {σ : A → C} (h : Mild π) (g : Mild σ) :
    Mild (fun x => (π x, σ x)) := by
  refine ⟨h.uniform.pair g.uniform, fun x _ hv => ?_⟩
  rw [(h.uniform.holAt x).difZ_pair (g.uniform.holAt x)]
  exact (h.dif x hv).pair (g.dif x hv)

theorem fst {f : A → B × C} (h : Mild f) : Mild (fun x => (f x).1) := by
  refine ⟨h.uniform.fst, fun x _ hv => ?_⟩
  rw [(h.uniform.holAt x).difZ_fst]
  exact (h.dif x hv).fst

theorem snd {f : A → B × C} (h : Mild f) : Mild (fun x => (f x).2) := by
  refine ⟨h.uniform.snd, fun x _ hv => ?_⟩
  rw [(h.uniform.holAt x).difZ_snd]
  exact (h.dif x hv).snd

theorem prodLeft (h : Mild π) : Mild (fun x : A × C => (π x.1, x.2)) :=
  (h.comp id.fst).pair id.snd

theorem prodRight (h : Mild π) : Mild (fun x : C × A => (x.1, π x.2)) :=
  id.fst.pair (h.comp id.snd)

theorem pre_strip {r : Gear} {X Y : Type} [Arcs X] [Reps X Y] {f : K × B → X}
    (h : Mild π) (hb : 0 ≤ r.b) (hf : Strip r f) :
    Strip r (fun x : K × A => f (x.1, π x.2)) where
  lifts := h.prodRight.uniform.lifts.post hf.lifts
  hol z a := by
    refine (hf.hol z (π a)).comp ?_ (fun y hy => ⟨hy.1, h.maps_disc hb a hy.2⟩)
    exact Hol.id.fst.pair (((h.uniform.mono' hb).hol a).comp Hol.id.snd (fun _ hy => hy.2))

theorem of_price (h : UniformZ 0 π) (hp : Price 0 π) : Mild π :=
  ⟨h, fun x _ hv => by
    simpa only [add_zero, sub_zero] using (h.price_difZ hp hv).apply x⟩

section
variable {ι : Type} [Finite ι] {f : A → ι → B}

theorem apply (h : Mild f) (i : ι) : Mild (fun x => f x i) := by
  refine ⟨h.uniform.apply i, fun x _ hv => ?_⟩
  rw [(h.uniform.holAt x).difZ_apply]
  exact (h.dif x hv).apply i

theorem pi (h : ∀ i, Mild (fun x => f x i)) : Mild f := by
  have hf : UniformZ 0 f := .pi (fun i => (h i).uniform)
  refine ⟨hf, fun x _ hv => price_pi_iff.mpr (fun i => ?_)⟩
  rw [← (hf.holAt x).difZ_apply]
  exact (h i).dif x hv

end

variable [AddCommGroup S] [Module ℝ S] [RepsCart B S] {σ : A → B}

theorem add (h : Mild π) (g : Mild σ) : Mild (fun x => π x + σ x) := by
  refine ⟨h.uniform.add' g.uniform, fun x _ hv => ?_⟩
  rw [(h.uniform.holAt x).difZ_add (g.uniform.holAt x)]
  exact (h.dif x hv).add (g.dif x hv)

theorem sub (h : Mild π) (g : Mild σ) : Mild (fun x => π x - σ x) := by
  refine ⟨h.uniform.sub' g.uniform, fun x _ hv => ?_⟩
  rw [(h.uniform.holAt x).difZ_sub (g.uniform.holAt x)]
  exact (h.dif x hv).sub (g.dif x hv)

theorem linear [AddCommGroup T] [Module ℝ T] [RepsCart C T] (h : Mild π)
    (L : B →ₗ[K] C) (hp : ∀ v, Price 0 v → Price 0 (L v)) :
    Mild (fun x => L (π x)) := by
  refine ⟨h.uniform.linear' L, fun x _ hv => ?_⟩
  rw [(h.uniform.holAt x).difZ_linear]
  exact hp _ (h.dif x hv)

end Mild

end Stave

theorem Wing.Strip.holAt {A B X Y : Type} [AddCommGroup A] [Prices A] [PriceGroup A] [Arcs A]
    [Reps A X] [Arcs B] [Reps B Y] {r : Gear} {f : K × A → B} (h : Strip r f) (x) :
    HolAt f x :=
  (h.hol x.1 x.2).atZ (((WideZ.disc _ _).prod (.disc _ _)).near ⟨mem_disc_self, mem_disc_self⟩)

variable [ArcTheory] {ρ ρ' : Type} [Finite ρ] [Finite ρ'] {π : (ρ' → K) → (ρ → K)}
  {w η cost : ℝ} {c : (ρ → K) → Chart K} {p : (ρ → K) → Warp K} {r : Gear}

theorem DSL.Chart.Quality.comp (h : Chart.Quality w η c) (hp : Mild π) (hw : 0 ≤ w) :
    Chart.Quality w η (c ∘ π) where
  legal _ := h.legal _
  pos := hp.prodLeft.pre hw h.pos
  back j := hp.prodLeft.pre hw (h.back j)
  share j := hp.prodLeft.pre hw (h.share j)
  light := hp.prodLeft.pre hw h.light
  pad := hp.prodLeft.pre hw h.pad
  dif_pos {v a} hl := hp.prodLeft.rate h.pos (v, a) (h.dif_pos hl)
  dif_back {v j x} hpad hs := hp.prodLeft.rate (h.back j) (v, x) (h.dif_back hpad hs)

theorem DSL.Warp.Quality.comp (h : Warp.Quality w cost c p) (hp : Mild π) (hw : 0 ≤ w) :
    Warp.Quality w cost (c ∘ π) (p ∘ π) where
  legal _ := h.legal _
  slope := hp.prodLeft.pre hw h.slope
  aff := hp.prodLeft.pre hw h.aff
  g := hp.prodLeft.pre hw h.g
  plus := hp.prodLeft.pre hw h.plus
  minus := hp.prodLeft.pre hw h.minus
  dif_slope a := hp.prodLeft.rate h.slope a (h.dif_slope _)
  dif_aff a := hp.prodLeft.rate h.aff a (h.dif_aff _)
  sec_g _ := h.sec_g _
  sec_g_inv _ := h.sec_g_inv _

theorem Wing.Quality.comp {f : (ρ → K) → Wing K} (h : Wing.Quality r f) (hp : Mild π)
    (hb : 0 ≤ r.b) :
    Wing.Quality r (f ∘ π) where
  chart := h.chart.comp hp hb
  warp := h.warp.comp hp hb
  rates {v a} hl := {
    theta := hp.prodLeft.rate h.theta (v, a.1) (h.rates hl).theta
    knit := hp.prodLeft.rate h.knit (v, a.1) (h.rates hl).knit
    fine := hp.prodLeft.rate h.fine (v, a.1) (h.rates hl).fine
    u z := hp.prodLeft.prodRight.rateAt (z, v, a.1) (h.u.holAt _) ((h.rates hl).u z)
  }
  leg := hp.prodLeft.pre hb h.leg
  theta := hp.prodLeft.pre hb h.theta
  shine := hp.prodLeft.pre hb h.shine
  canvas := hp.prodLeft.pre hb h.canvas
  hinge := hp.prodLeft.pre hb h.hinge
  knit := hp.prodLeft.pre hb h.knit
  fine := hp.prodLeft.pre hb h.fine
  q := hp.prodLeft.pre hb h.q
  p := hp.prodLeft.pre hb h.p
  skew := hp.prodLeft.pre_strip hb h.skew
  unskew := hp.prodLeft.pre_strip hb h.unskew
  drift := hp.prodLeft.pre_strip hb h.drift
  undrift := hp.prodLeft.pre_strip hb h.undrift
  u := hp.prodLeft.pre_strip hb h.u
  w := hp.prodLeft.pre_strip hb h.w
  pol := hp.prodLeft.pre_strip hb h.pol

variable {g : (ρ → K) → K4 → M4} {s : (ρ → K) → Stave K} {m : (ρ → K) → Mast}

theorem Stave.Quality.comp (h : Stave.Quality r g s) (hp : Mild π) :
    Stave.Quality r (g ∘ π) (s ∘ π) := by
  have hr := (h.legal 0).valid
  have hb := hr.η_nonneg.trans hr.η_le
  exact {
    legal _ := h.legal _
    nominal := hp.prodLeft.pre hb h.nominal
    nominal_inv := hp.prodLeft.pre hb h.nominal_inv
    wing e := (h.wing e).comp hp hb
    flag := hp.prodLeft.pre hb h.flag
    freq := hp.prodLeft.pre hb h.freq
  }

theorem Mast.Quality.comp (h : Mast.Quality r s m) (hp : Mild π) (hr : r.Valid) :
    Mast.Quality r (s ∘ π) (m ∘ π) := by
  have hb := hr.η_nonneg.trans hr.η_le
  have hw := le_trans (mul_nonneg (by norm_num) hb) hr.lt_pitch.le
  exact {
    legal _ := h.legal _
    mark := hp.prodLeft.pre hb h.mark
    tile hk := hp.prodLeft.pre
      (add_nonneg (add_nonneg hw (mul_nonneg (by norm_num) hb)) hr.cap_nonneg) (h.tile hk)
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
