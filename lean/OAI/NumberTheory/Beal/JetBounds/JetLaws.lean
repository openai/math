module

public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.Frobenius
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Beal.SectorTap.Definitions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Filter Profile
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

/-! ### Marker propagation -/

/-- Syntactic supply of two jet layers on the slot's band, through
height `t` from floor zero, across sector `cut.J`. Slot action:
reads `s.σ⁻¹ • x`. -/
inductive ScaledModel.Feeds (L : ScaledModel v κ) (W : World L.series)
    : Cut → Slot K → ℝ → W.Val (fun _ => 𝓞 K) → Prop where
  | exact {c s t x} : W.HasTapMod c t 0 x → L.Feeds W c s t x
  | add {c s t x y} : L.Feeds W c s t x → L.Feeds W c s t y → L.Feeds W c s t (x + y)
  | smul {c s t x} : L.Feeds W c s t x → ∀ a : 𝓞 K, L.Feeds W c s t (a • x)
  | mul {a : Angle} {s : Slot K} {t h} {x y : W.Val (fun _ => 𝓞 K)}
      (le : 4*t ≤ h)
      (hx : L.RealizesProfile W (.full a.left) ((a.leaf s.band).up 0 h) (s.σ⁻¹ • x))
      (hy : L.RealizesProfile W (.full a.right) ((a.leaf s.band).up 0 h) (s.σ⁻¹ • y)) :
      L.Feeds W a.cut s t (x * y)

/-! ### Unramified taper -/

namespace ScaledModel

/-- One low-energy band, a one-layer and two-layer jet at given
heights jointly. On bringing the floor up to d, we can still count
all the capacities above d in every slot simultaneously. -/
structure TaperPack (L : ScaledModel v κ) (a : Angle) (D : Band)
    (H : ℝ) (N : ℕ) [NeZero N] where
  /-- First height: one layer. Second height: both layers. -/
  jet : Gal(K/ℚ) → ℝ → ℝ → Probe L.series a.mid (fun _ => ModO K N)
  floor τ {t u} : 0 ≤ u → u ≤ t → t ≤ H → Probe.tap 0 ≤ jet τ t u
  ceil τ {t u} : 0 ≤ u → u ≤ t → t ≤ H → jet τ t u ≤ Probe.tap (up t)
  stable τ {t u} (c : ModO K N) : 0 ≤ u → u ≤ t → t ≤ H →
    (jet τ t u).pull 0 (fun _ => .mulLeft c) ≤ jet τ t u
  unit τ {t u} (c : 𝓞 K) : v.abv (τ⁻¹ (c:K)) = 1 → 0 ≤ u → u ≤ t → t ≤ H →
    (jet τ t u).pull 0 (fun _ => .mulLeft (modO N c)) = jet τ t u
  supply {W : World L.series} τ {t u l r} (c : 𝓞 K)
      {x y : W.Val (fun _ => 𝓞 K)} :
    L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x) →
    L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 r) (τ⁻¹ • y) →
    0 ≤ u → u ≤ t → t ≤ H →
    0 ≤ l → 0 ≤ r →
    ((t ≤ (1-a.η)/2 * (l+r) ∧ u ≤ (1-a.η)/2 * min l r) ∨
      ((v.resPrime.val : 𝓞 K) ∣ c ∧ u ≤ (1-a.η)/2 * (l+r))) →
    W.Has ((jet τ t u).focus a.all 0) (fun i w => modO N (c * (x i w * y i w)))
  joint {s : Finset Gal(K/ℚ)} (hne : s.Nonempty)
      (t u : Gal(K/ℚ) → ℝ) {d : ℝ} :
    (∀ τ ∈ s, 0 ≤ u τ ∧ u τ ≤ t τ ∧ t τ ≤ H) →
    0 ≤ d →
    (s.sup' hne (fun τ => jet τ (t τ) (u τ))).defect (Probe.tap (up d)) =
      Asymptotic.const L.U (a.ω * D.len *
        ∑ τ ∈ s, (max (t τ - d) 0 + max (u τ - d) 0))

/-! ### Unramified dither during sweeps -/

abbrev sweepTile (v : FinPlace K) := ModO K (v.resPrime.val ^ 2)

/-- Several possibly high-energy slots. The precision is no longer
fixed in advance; we get saturation on *any* lift of a fresh tile. -/
structure SweepPack (L : ScaledModel v κ) (c : Cut) (P : Band) (H : ℝ) where
  N : ℕ
  [ne : NeZero N]
  jet : Slot K → ℝ → Probe L.series c.J (fun _ => ModO K N)
  floor s {t} : s.band ≤ P → 0 ≤ t → t ≤ H → Probe.tap 0 ≤ jet s t
  ceil s {t} : s.band ≤ P → 0 ≤ t → t ≤ H → jet s t ≤ Probe.tap (up t)
  stable s {t} (a : ModO K N) : s.band ≤ P → 0 ≤ t → t ≤ H →
    (jet s t).pull 0 (fun _ => .mulLeft a) ≤ jet s t
  supply {W : World L.series} s {t} {x : W.Val (fun _ => 𝓞 K)} :
    L.Feeds W c s t x →
    s.band ≤ P → 0 ≤ t → t ≤ H →
    W.Has ((jet s t).focus c.I 0) (fun i w => modO N (x i w))
  defect s {t u} : s.band ≤ P → 0 ≤ u → u ≤ t → t ≤ H →
    (jet s t).defect (jet s u) = Asymptotic.const L.U (c.J.mass * 2 * s.band.len * (t-u))
  joint {s : Finset (Slot K)} {h} (y : sweepTile v → 𝓞 K)
      (lift : ∀ x, modO _ (y x) = x) :
    (∀ i ∈ s, i.band ≤ P) →
    (s : Set (Slot K)).Pairwise (fun i j => i.σ = j.σ →
      Disjoint (i.band : Set ℝ) (j.band : Set ℝ)) →
    0 ≤ h → h ≤ H →
    let tap : Read L.series (fun _ => Env.atom c.J (sweepTile v)) := Read.tap (up h) (fun _ => id)
    (tap ⊔ s.sup (fun i => (jet i H).read (fun _ x => modO N (y x)))).cost =
      tap.cost + Asymptotic.const L.U (c.J.mass * 2 * (∑ i ∈ s, i.band.len) * (H-h))

attribute [instance] SweepPack.ne

/-! ### Portal -/

abbrev overlapCoords (s : Spectral.Input K) := s.Rows ⊕ Fin 2

/-- Ordinary markers (one leaf family) and capacity accounting
for self-overlap among all slots simultaneously. -/
structure LeafPack (L : ScaledModel v κ) (hk : 0 < κ) (s : Spectral.Input K)
    (I : Sector) (t loss : ℝ) where
  N : ℕ
  [ne : NeZero N]
  probe : Probe L.series I (fun _ => s.Rows → ModO K N)
  floor : Probe.tap 0 ≤ probe
  cap : probe.cap 0 = Asymptotic.const L.U (I.mass *
    (Module.finrank ℚ K * s.band.len * t - 2 * loss))
  supply {W : World L.series} (x : s.Rows → W.Val (fun _ => 𝓞 K))
      (htyped : ∀ i, W.Typed I (x i)) (hfloor : ∀ i, W.At 0 (x i))
      (hp : W.Has probe (fun i w j => modO N (x j i w))) (τ : Gal(K/ℚ)) :
    L.RealizesProfile W (.full I) ((s.band.scale (κ/2) (by positivity)).up 0 t) (τ⁻¹ • x (s.slot τ))

attribute [instance] LeafPack.ne

/-- Overlap between the jet supplied by leaf markers, and flag basis taps. -/
structure FlagOverlap (L : ScaledModel v κ) (hk : 0 < κ) (s : Spectral.Input K)
    (c : Cut) (d U₀ U loss : ℝ) (N : ℕ) [NeZero N] where
  probe : Probe L.series c.J (fun _ => overlapCoords s → ModO K N)
  floor : Probe.tap (up d) ≤ probe
  ceil : probe ≤ Probe.tap (up (d + U))
  le_cap : Asymptotic.const L.U (c.J.mass *
    (Module.finrank ℚ K * (2 * s.band.len * U₀ + (s.flag v).psi s.band +
        2 * s.band.width * s.δ v) -
      2 * s.band.width * Real.log (v.abv (discr K)) -
      4 * loss)) ≤ probe.cap (up d)
  by_marker {W : World L.series} (x : overlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (feed : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (d+U) (x (.inl (s.slot τ)))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))
  by_taps {W : World L.series} (x : overlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (cipher : ∀ i, W.HasTapMod c (d+U) 0 (x (.inl i) - ∑ j, s.L i j • x (.inr j)))
      (alpha : W.HasTapMod c (d+(U₀ + (s.flag v).w/2)) 0
        (∑ j, (s.flag v).α j • x (.inr j)))
      (beta : W.HasTapMod c (d+(U₀ - (s.flag v).w/2)) 0
        (∑ j, (s.flag v).β j • x (.inr j))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))

end ScaledModel

variable [IsGalois ℚ K]

/-! ### Interface -/

class JetAPI (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Prop where
  taper {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      (a : Angle) (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
      (H : ℝ) (pos : 0 < H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
      (N : ℕ) [NeZero N] (dvd : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack a D H N)
  sweep {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      (c : Cut) (P : Band) (simple : P.hi ≤ v.resPrime.val * P.lo)
      (H : ℝ) (pos : 0 < H) :
    Nonempty (L.SweepPack c P H)
  flagOverlap (s : Spectral.Input K) (v : FinPlace K)
      (U₀ : ℝ) (h : (s.flag v).w/2 ≤ U₀) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (L.FlagOverlap hk s c d U₀ U loss N))
  /-- Frobenius shift of ordinary windows at low energy. -/
  realizesProfile_frob {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      {g : ℝ → ℝ} (hg : Window 0 g)
      (low : ∀ r, 0 < r → r * g r ≤ κ * Real.log v.resPrime.val)
      {W : World L.series} {c : Cut} {x : W.Val (fun _ => 𝓞 K)} :
    L.RealizesProfile W c (fun r => g (v.resPrime.val * r)) x →
    L.RealizesProfile W c g (frob v • x)
  /-- Frobenius shift of marker supplies: twice the energy budget. -/
  feeds_frob {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      {g : ℝ → ℝ} (hg : Window 0 g)
      {s : Slot K} {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
      (low : ∀ r, 0 < r → r * (g r - a) ≤ κ * (2 * Real.log v.resPrime.val))
      (le : ∀ r, 0 < r → g (v.resPrime.val * r) ≤ s.band.up a t r)
      {W : World L.series} {c : Cut} {x : W.Val (fun _ => 𝓞 K)} :
    L.Feeds W c s t x → W.HasTapMod c a 0 x →
    L.RealizesProfile W c g (frob v • s.σ⁻¹ • x)
  /-- Saturation of ordinary windows on conjugates. -/
  covers {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      {ι : Type} [Finite ι] {D : ι → Band} {t : ℝ} (ht : 0 ≤ t)
      (cover : ∀ r : ℝ, 0 < r → ∃ (i : ι) (n : ℤ), (v.resPrime.val : ℝ)^n * r ∈ D i)
      (low : ∀ i, t * (D i).hi ≤ κ * Real.log v.resPrime.val)
      {W : World L.series} {I : Sector} {x : W.Val (fun _ => 𝓞 K)} :
    (∀ (σ : Gal(K/ℚ)) i, L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • x)) →
    W.At (up t) (fun i w => modO v.resPrime.val (x i w))

end OAI.NumberTheory.Beal
