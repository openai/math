module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Cast

/-!
# At the exit of the axialization

At fixed clock pulse and depth in the exit band, a charge (angular frequency)
determines the occupied array label, if any. Thus **after** axialization each
actual color of a field at that pulse can be read off from a single array
entry without any estimates. We use this for passing from demodulation
tests on the arrays to the Fan's palette condition (`Cast.Coat`). This
is formulated as a structural criterion (`Palette` + `cast_coat`);
the argument includes identifying the Fourier colors **after** evaluating
all the other clocks, via Fubini and uniqueness (`Painted`).

We then provide the projection (`Prism` + `Ready`) used to enforce
the prescribed axial charges exactly on the array entries of the exit
metric, with preservation of all the canvas tests. It is essentially
a circle average (tapered to the exit band), and costs only the failure
of equivariance that is already present in the array.

Compare ADS `dann` and F D. Here we work structurally; later we
discharge the criteria on the underlying dictionary and geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Engine F.Fan
open scoped Engine.ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]

theorem liftsOn_shift {I R : Type} [Reps I R] {U : Set I} {d : I → PixelSite} {c : I → K}
    (hd : LiftsOn d U) (hc : LiftsOn c U) :
    LiftsOn (fun i => (d i).shift (c i)) U := by
  refine (hd.fst.add ?_).pair hd.snd
  refine .pi fun j => ?_
  by_cases h : j = 1
  · simpa only [h, Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne h]
    exact .const _

variable [Request] [Design] [Forecast] [Size] [Place.Socket]

section
variable {m : Menu}

/-- Scalar field for the Fan: keep the final Angle clock θ and
evaluate all other clocks at zero. -/
def coat (f : Film m) : CoatField :=
  fun θ a x => slice f (a, θ, x) 0

/-- Take the color keeping the clocks. -/
def painted (f : Film m) (d : PixelSite) (ℓ : K) (z : Label m) : KC :=
  fourierCoeffZ (fun u => slice f (d.shift (2*K.pi*u)) z) ℓ

variable {f : Film m} {d : PixelSite} {ℓ : K} {l : Label m} {w : ℝ}

theorem lifts_pot (hf : Lifts f) (d : PixelSite) :
    Lifts (fun z : Label m × K => slice f (d.shift (2*K.pi*z.2)) z.1) :=
  hf.comp (liftsOn_atSlot (liftsOn_shift (.const _) (LiftsOn.mul (.const _) (.snd .id)))
    (.fst .id)) (fun _ _ => Set.mem_univ _)

theorem loop_painted (hf : Film.Regular w f) (d ℓ) :
    PeriodicZ (painted f d ℓ) := by
  intro z v hv
  simp only [painted, hf.slice_loop _ z v hv]

variable [FourierTheory]

theorem lifts_painted (hf : Lifts f) (d ℓ) :
    Lifts (painted f d ℓ) :=
  liftsOn_fourierCoeffZ ((lifts_pot hf d).mono (Set.subset_univ _)) (.const _)

theorem coeff_painted (hf : Lifts f) (d ℓ l) :
    fourierCoeffZ (painted f d ℓ) l =
      fourierCoeffZ (fun u => seat f (d.shift (2*K.pi*u)) l) ℓ :=
  let h := (lifts_pot hf d).mono (Set.subset_univ unitZ.set)
  (fourierCoeffZ_prod h (l, ℓ)).symm.trans (fourierCoeffZ_prod' h _)

/-- Allowed labels at a point have unique integral charges. -/
structure Spectrum (ok : Label m → Prop) (coin : Label m → K) : Prop where
  zero : ok 0
  ax_zero : coin 0 = 0
  int {l : _} : CartInt l → ok l → IntK (coin l)
  inj {l l' : _} : CartInt l → CartInt l' → ok l → ok l' → coin l = coin l' → l = l'

/-- One prescribed axial charge per allowed label, and actual
equivariance of the array entries under shifts of the axial sky. -/
structure Painted (w : ℝ) (ok : Label m → Prop) (coin : Label m → K)
    (f : Film m) (d : PixelSite) : Prop extends Spectrum ok coin where
  regular : Film.Regular w f
  carries {l : _} : CartInt l → seat f d l ≠ 0 → ok l
  charge {l : _} : CartInt l → ∀ u,
    seat f (d.shift (2*K.pi*u)) l = waveZ (coin l) u * seat f d l

namespace Painted

open Classical
variable {ok : Label m → Prop} {coin : Label m → K}
variable (h : Painted w ok coin f d)
include h

theorem coeff (hi : IntK ℓ) (hl : CartInt l) :
    fourierCoeffZ (painted f d ℓ) l = if ℓ = coin l then seat f d l else 0 := by
  rw [coeff_painted h.regular.width.lifts]
  simp only [h.charge hl]
  by_cases hn : seat f d l = 0
  · simp only [hn, mul_zero, fourierCoeffZ_zero, ite_self]
  · have ht := fourierCoeffZ_waveZ_smul (seat f d l)
      (cartInt_k.mpr (h.int hl (h.carries hl hn))) (cartInt_k.mpr hi)
    split <;> rename_i he
    · rw [ite_eq_left he] at ht
      exact ht
    · rw [ite_eq_right he] at ht
      exact ht

/-- Hence the color at zero clocks is just that array entry. -/
theorem found (hl : CartInt l) (hok : ok l) :
    painted f d (coin l) 0 = seat f d l := by
  suffices he : painted f d (coin l) = fun z => waveZ l z • seat f d l by
    simp only [he, waveZ_zero_right, one_smul]
  refine fourierCoeffZ_inj
    (lifts_painted h.regular.width.lifts _ _) (loop_painted h.regular _ _)
    (LiftsOn.mul (LiftsOn.pairZ (.const _) .id).wave (.const _)) ?_ ?_
  · intro x y hy
    simp only [periodicZ_waveZ hl x y hy]
  · intro k hk
    rw [h.coeff (h.int hl hok) hk, fourierCoeffZ_waveZ_smul _ hl hk]
    by_cases he : k = l
    · simp only [he, ↓reduceIte]
    rw [ite_eq_right he]
    split
    · next h' =>
      by_contra hn
      exact he (h.inj hk hl (h.carries hk hn) hok h'.symm)
    · rfl

theorem empty :
    painted f d 0 0 = seat f d 0 := by
  rw [← h.ax_zero]
  exact h.found .zero h.zero

theorem occupied (hi : IntK ℓ) (hn : painted f d ℓ 0 ≠ 0) :
    ∃ l, CartInt l ∧ ok l ∧ coin l = ℓ := by
  by_contra! hno
  suffices he : painted f d ℓ = fun _ => 0 from hn (congrFun he 0)
  refine fourierCoeffZ_inj
    (lifts_painted h.regular.width.lifts _ _) (loop_painted h.regular _ _)
    (.const _) (fun _ _ _ => rfl) ?_
  intro k hk
  rw [h.coeff hi hk, fourierCoeffZ_zero]
  split
  · next he =>
    by_contra hse
    exact hno _ hk (h.carries hk hse) he.symm
  · rfl

theorem turn {ζ} (ht : Turn ζ) (z) :
    slice f (d.shift ζ) z = slice f d z := by
  rw [← h.regular.synth_seat, ← h.regular.synth_seat]
  refine congrFun (synthZ_congr ?_) z
  intro l hl
  have hax := h.charge hl (ζ / (2*K.pi))
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)] at hax
  rw [hax]
  by_cases hz : seat f d l = 0
  · rw [hz, mul_zero]
  rw [(cartInt_k.mpr (h.int hl (h.carries hl hz))).waveZ_eq_one (cartInt_k.mpr ht), one_mul]

end Painted

variable {c : Canvas m}

theorem coat_eq (hf : c.Holds f) {x} (a θ θ')
    (h : x ∈ c.dry ∨ IntK (θ - θ')) :
    coat f θ a x = coat f θ' a x := by
  rw [coat, coat, ← hf.regular.synth_seat, ← hf.regular.synth_seat]
  refine congrFun (synthZ_congr ?_) 0
  intro l hl
  rcases h with hd | hi
  · exact hf.dry hd _ _ _ _ hl
  · have := periodic_seat hf.regular.loop a x l θ' _ (cartInt_k.mpr hi)
    simpa only [add_sub_cancel] using this

end

/-! ## Coating criterion -/

open Engine.Aurora
variable {b : Place.Book} {j : Jar b} (s : Show j)

/-- Fan node as a pulse pose. We always adjust by the jar yaw,
which only has to agree mod one with the Fan convention through
the light zone. Elsewhere this doesn't matter: Angle is dry. -/
def site (j : Jar b) (n : Node) : PixelSite :=
  j.field (n.sky 0) n.1 n.pocket

omit [Size] [Place.Socket] in
theorem node_center (y : Slip) (n : Node) : n ∈ n.ball y :=
  ⟨mem_disc_self, mem_disc_self, mem_box_self⟩

/-- Strip phase multiplier. -/
def shell (C : Cast) (b : Ann K) (a : C.Label) (n : Node) : KC :=
  KC.wave (- (C.phase a).value C.lamp (C.pane (C.ray a)) n.1 (n.starPoint b))

/-- Compatibility slot charges versus outgoing ray labels.
For nontrivial charges, `witness` says that a permitted array label
corresponds to (at least) one outgoing ray label, on a suitable deck.
`peel` says that if a specific live ray label bears that charge, the
demodulation needed for this ray agrees with the array demodulation
up to a factor smooth through the outgoing window. Through these
windows the permitted labeling is constant. -/
structure Palette
    (coin : PixelSite → Label b.page → K) (g : Gate b.page)
    (C : Cast) (band : Set (KV 4)) : Prop where
  outside {q} : q ∈ band → ¬ b.dial.Ap b.ann 540 (q 3) → ¬ b.Lit (b.ann.pocketChart q)
  axis {n n' : Node} : n.pocket ∈ band → n' ∈ n.ball b.yr →
    ∀ a θ, g.axis (a, θ, b.ann.pocketChart n'.pocket)
  yaw {n n' : Node} : n.pocket ∈ band → n' ∈ n.ball b.yr →
    b.Lit (b.ann.pocketChart n'.pocket) → IntK (n'.pass C.lamp b.ann - (site j n').2.1)
  spectrum {d} : g.axis d → Spectrum (s.Admits d) (coin d)
  weight {d l} : g.axis d → CartInt l → s.Admits d l →
    ∀ u, g.weight (2*K.pi*u) d l = waveZ (coin d l) u
  move {n n' : Node} {l} : n.pocket ∈ band → n' ∈ n.ball b.yr → CartInt l →
    (s.Admits (site j n') l ↔ s.Admits (site j n) l) ∧
      (s.Admits (site j n) l → coin (site j n') l = coin (site j n) l)
  pose {n : Node} {h} : n.pocket ∈ band → Arc h → Set.MapsTo h delta (n.ball b.yr) →
    s.ZoomPose s.day (fun t => site j (h t))
  valid : s.canvas.Valid
  lattice (a) : IntK (C.ax a)
  witness {n : Node} {l} : n.pocket ∈ band → CartInt l → s.Admits (site j n) l →
    coin (site j n) l ≠ 0 →
    ∃ a, C.ax a = coin (site j n) l ∧ C.len a ≤ 1 ∧
      ∃ u v, IntK u ∧ Turn v ∧
        C.Lives b.yr (C.ray a) (n.deck b.ann u v).1 (n.deck b.ann u v).pocket
  peel {n : Node} {a l} : n.pocket ∈ band →
    C.ax a ≠ 0 → C.len a ≤ 1 → C.Lives b.yr (C.ray a) n.1 n.pocket →
    CartInt l → s.Admits (site j n) l → coin (site j n) l = C.ax a →
    ∃ R, Hol R (n.ball b.yr) ∧ ∀ n' ∈ n.ball b.yr,
      shell C b.ann a n' = R n' * s.dye (site j n') l

namespace Palette

variable {s} {coin : PixelSite → Label b.page → K} {g : Gate b.page}
  {C : Cast} {band : Set (KV 4)} {n n' : Node} {f : Film b.page}

variable (hp : Palette s coin g C band) (hf : s.canvas.Holds f) (hg : g.Holds f)
include hp hf

include hg in
theorem pigment {d} (hd : g.axis d) :
    Painted s.canvas.w (s.Admits d) (coin d) f d where
  toSpectrum := hp.spectrum hd
  regular := hf.regular
  carries := hf.carries
  charge {l} hl u := by
    rw [hg.axis hl hd]
    by_cases hz : seat f d l = 0
    · rw [hz, mul_zero, mul_zero]
    rw [hp.weight hd hl (hf.carries hl hz)]

theorem demodulated (hn : n.pocket ∈ band) {l} (hl : CartInt l) :
    Hol (fun n' => s.dye (site j n') l * seat f (site j n') l) (n.ball b.yr) := by
  intro h hh hm
  let r := s.motion (fun t => site j (h t))
  have hr : r ∈ s.canvas.scans :=
    Or.inl ⟨_, ⟨_, rfl, hp.pose hn hh hm⟩, rfl⟩
  exact hf.tunes hr l hl

variable [FourierTheory]

theorem color_eq (hn : n.pocket ∈ band) (hn' : n' ∈ n.ball b.yr) (ℓ) :
    color C.lamp b.ann (coat f) ℓ n' = painted f (site j n') ℓ 0 := by
  refine congrArg (fun F => fourierCoeffZ F ℓ) (funext fun u => ?_)
  have es : n'.sky (2*K.pi*u) = n'.sky 0 + Pi.single 1 (2*K.pi*u) := by
    funext i
    fin_cases i <;> simp [Node.sky]
  rw [es]
  refine coat_eq hf _ _ (site j n').2.1 ?_
  by_cases ht : b.Lit (b.ann.pocketChart n'.pocket)
  · exact Or.inr (hp.yaw hn hn' ht)
  · exact Or.inl ht

include hg

omit [FourierTheory] in
theorem pigment_at (hn : n.pocket ∈ band) (hn' : n' ∈ n.ball b.yr) :
    Painted s.canvas.w (s.Admits (site j n')) (coin (site j n')) f (site j n') :=
  hp.pigment hf hg (hp.axis hn hn' _ _)

theorem empty (hn : n.pocket ∈ band) :
    Hol (color C.lamp b.ann (coat f) 0) (n.ball b.yr) := by
  intro h hh hm
  let r := s.motion (fun t => site j (h t))
  have hr : r ∈ s.canvas.scans :=
    Or.inl ⟨_, ⟨_, rfl, hp.pose hn hh hm⟩, rfl⟩
  refine (hp.demodulated hf hn .zero hh hm).congr ?_
  intro t ht
  have hd : s.dye (site j (h t)) 0 = 1 := hp.valid.dye_zero hr t ht
  dsimp only
  rw [hd, one_mul, hp.color_eq hf hn (hm ht), (hp.pigment_at hf hg hn (hm ht)).empty]

theorem occupied (hn : n.pocket ∈ band) (hn' : n' ∈ n.ball b.yr) {ℓ}
    (hi : IntK ℓ) (hnz : color C.lamp b.ann (coat f) ℓ n' ≠ 0) :
    ∃ l, CartInt l ∧ s.Admits (site j n) l ∧ coin (site j n) l = ℓ := by
  rw [hp.color_eq hf hn hn'] at hnz
  obtain ⟨l, hl, hok, he⟩ := (hp.pigment_at hf hg hn hn').occupied hi hnz
  have h := hp.move hn hn' hl
  have ho := h.1.mp hok
  exact ⟨l, hl, ho, (h.2 ho).symm.trans he⟩

theorem enveloped (hn : n.pocket ∈ band) {a} (ha : C.ax a ≠ 0) (hlen : C.len a ≤ 1)
    (hlive : C.Lives b.yr (C.ray a) n.1 n.pocket) :
    Hol (C.strip b.ann (coat f) a) (n.ball b.yr) := by
  by_cases hnz : ∃ n' ∈ n.ball b.yr, color C.lamp b.ann (coat f) (C.ax a) n' ≠ 0
  · obtain ⟨n', hn', hnz⟩ := hnz
    obtain ⟨l, hl, hok, he⟩ := hp.occupied hf hg hn hn' (hp.lattice a) hnz
    obtain ⟨R, hr, hc⟩ := hp.peel hn ha hlen hlive hl hok he
    refine (hr.mul (hp.demodulated hf hn hl)).congr ?_
    intro x hx
    have m := hp.move hn hx hl
    change _ = shell C b.ann a x * color C.lamp b.ann (coat f) (C.ax a) x
    dsimp only
    rw [hc _ hx, mul_assoc, hp.color_eq hf hn hx, ← he, ← m.2 hok,
      (hp.pigment_at hf hg hn hx).found hl (m.1.mpr hok)]
  · push Not at hnz
    refine (Hol.const 0).congr ?_
    intro x hx
    rw [Cast.strip, hnz x hx, mul_zero]

/-- Suffices for the outgoing packet condition. -/
theorem cast_coat : C.Coat b.yr b.ann band (coat f) where
  period _ _ _ _ hu := coat_eq hf _ _ _ (Or.inr (by rwa [add_sub_cancel_left]))
  turn {q} hq _ _ _ ht :=
    (hp.pigment hf hg
      (hp.axis (n := (0, 0, q)) hq (node_center _ _) _ _)).turn ht _
  outer hq he _ _ _ := coat_eq hf _ _ _ (Or.inl (hp.outside hq he))
  hol_empty := hp.empty hf hg
  incident hn hi hne hnz := by
    obtain ⟨l, hl, hok, rfl⟩ := hp.occupied hf hg hn (node_center _ _) hi hnz
    exact hp.witness hn hl hok hne
  hol_strip hn ha hlen hlive := hp.enveloped hf hg hn ha hlen hlive

end Palette

/-! ## Exact axial projection -/

section
omit [Request] [Design] [Forecast] [Size] [Place.Socket]

/-- The phase angle need only lift through the support. -/
theorem masked_phase {I R : Type} [Reps I R] {U : Set I} {q : I → KC} {φ : I → K}
    (hq : LiftsOn q U) (hφ : LiftsOn φ {i ∈ U | q i ≠ 0}) :
    LiftsOn (fun i => KC.phase (φ i) * q i) U := by
  refine ⟨fun x => Complex.exp (hφ.model x * Complex.I) * hq.model x, ?_⟩
  intro i hi x hx
  by_cases hz : q i = 0
  · obtain ⟨z, hz'⟩ : ∃ z : KC, Reads z (Complex.exp (hφ.model x * Complex.I)) := by
      have mc : Moderate (Real.cos (hφ.model x)) :=
        moderate_iff.mpr ⟨0, .of_forall ((Real.abs_cos_le_one _).trans_eq stepR_zero.symm)⟩
      have ms : Moderate (Real.sin (hφ.model x)) :=
        moderate_iff.mpr ⟨0, .of_forall ((Real.abs_sin_le_one _).trans_eq stepR_zero.symm)⟩
      obtain ⟨a, ha⟩ := mc.exists_value
      obtain ⟨b, hb⟩ := ms.exists_value
      use KC.mk a b
      rw [reads_kc_iff, KC.mk_re, KC.mk_im]
      simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      exact ⟨ha, hb⟩
    have := hz'.mul (hq.models hi hx)
    simpa only [hz, mul_zero] using this
  · exact (hφ.models ⟨hi, hz⟩ hx).phase.mul (hq.models hi hx)

theorem turn_shift_add (d : PixelSite) (c c' : K) :
    (d.shift c).shift c' = d.shift (c+c') := by
  simp only [PixelSite.shift, Pi.single_add, add_assoc]

theorem arc_shift {d : K → PixelSite} (hd : Arc d) (c : K) :
    Arc (fun t => (d t).shift c) :=
  (hd.fst.add (.const _)).pair hd.snd

theorem disc_shift {d d' : PixelSite} (c : K) {w : ℝ} (h : d ∈ disc w d') :
    d.shift c ∈ disc w (d'.shift c) := by
  change High w (d.shift c - d'.shift c)
  simpa [PixelSite.shift, Prod.mk_sub_mk]

end

/-- Partial projection, with scalar taper. Axis charges are in radians per rotation parameter,
which runs from zero to `2π`. -/
structure Prism (m : Menu) where
  tint : KV 4 → K
  coin : KV 4 → Label m → K

namespace Prism

section
variable {m : Menu} (p : Prism m)

variable {B C : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]

abbrev Panel (m : Menu) (B : Type) := Site (Fin (G.dim m)) → B

def span (f : Panel m B) (d : PixelSite) (l : Label m) (u : K) :=
  seat f (d.shift (2*K.pi*u)) l

/-- Axial Fourier coefficient at this seat's charge. -/
def ink (f : Panel m B) (d : PixelSite) (l : Label m) :=
  fourierCoeffZ (span f d l) (p.coin d.2.2 l)

def mix (f : Panel m B) : PixelSite → Label m → B :=
  fun d l => seat f d l + (p.tint d.2.2 : KC) • (p.ink f d l - seat f d l)

/-- Sky periodicity, imposed on input seat functions. -/
def Turned (f : Panel m B) :=
  ∀ d l, CartInt l → PeriodicZ (span f d l)

/-- Tapered projection. -/
def split (f : Panel m B) := printFilm (p.mix f)

variable [IsScalarTower K KC B] [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Module KC C] [IsScalarTower K KC C]

theorem map_split (L : B →ₗ[KC] C) (f : Panel m B) (x) :
    L (p.split f x) = p.split (fun z => L (f z)) x := by
  rw [split, map_printFilm, split]
  refine congrArg (fun g => printFilm g x) (funext fun d => funext fun l => ?_)
  simp only [mix, ink, span, map_add, map_smul, map_sub, map_fourierCoeffZ, map_seat]
  rfl

theorem smear (f : Film m) (d : PixelSite) (l : Label m) :
    p.mix f d l = seat f d l + (p.tint d.2.2 : KC) * (p.ink f d l - seat f d l) := rfl

end

variable {s}
/-- Taper on; the label is eligible. -/
def Hit (p : Prism b.page) (s : Show j) (d : PixelSite) (l : Label b.page) : Prop :=
  CartInt l ∧ p.tint d.2.2 ≠ 0 ∧ s.Admits d l

/-- Need liftability and local constancy of charges just through the
eligible active part. In particular we don't need any liftable indicator
of that part. Sky-shifting an eligible day scan should still give a day
scan (up to smooth factor). And the taper is off wherever we still have
probe scans, i.e., before E-only control has been established. -/
structure Ready (p : Prism b.page) (s : Show j) : Prop where
  valid : s.canvas.Valid
  wide : UniformZ s.canvas.w p.tint
  pose {d} : s.ZoomPose s.day d → Arc (fun t => p.tint (d t).2.2)
  open_ {X} : s.Open X → p.tint X = 0
  shift {d : PixelSite} {u l} : p.Hit s (d.shift u) l → s.Admits d l
  lifts : LiftsOn (fun z : PixelSite × Label b.page => p.coin z.1.2.2 z.2) {z | p.Hit s z.1 z.2}
  whole {d l} : p.Hit s d l → IntK (p.coin d.2.2 l)
  tiny {d l} : p.Hit s d l →
    ∀ d' ∈ disc s.canvas.w d, p.coin d'.2.2 l = p.coin d.2.2 l
  stable {d t₀ l} : s.ZoomPose s.day d → t₀ ∈ delta → p.Hit s (d t₀) l →
    ∀ t ∈ delta, p.coin (d t).2.2 l = p.coin (d t₀).2.2 l
  shifted {d : K → PixelSite} {t₀ l} : s.ZoomPose s.day d → t₀ ∈ delta → p.Hit s (d t₀) l → ∀ u,
    s.ZoomPose s.day (fun t => (d t).shift u) ∧ ∃ R : K → KC, Arc R ∧
      ∀ t ∈ delta, s.dye (d t) l = R t * s.dye ((d t).shift u) l
  price : Price 0 p.tint

namespace Ready

variable {p : Prism b.page} {f : Film b.page} {l : Label b.page}

theorem mix_eq {d : PixelSite} (ht : p.tint d.2.2 = 0) :
    p.mix f d l = seat f d l := by
  rw [smear, ht, KC.ofK_zero, zero_mul, add_zero]

theorem mix_of_span {d d' : PixelSite} (he : d.2.2 = d'.2.2)
    (h : span f d l = span f d' l) (hf : seat f d l = seat f d' l) :
    p.mix f d l = p.mix f d' l := by
  simp only [smear, ink, he, h, hf]

variable (hp : p.Ready s) (hf : s.canvas.Holds f)
include hp hf

theorem mix_off {d : PixelSite} (hl : CartInt l) (hh : ¬p.Hit s d l) :
    p.mix f d l = seat f d l := by
  by_cases ht : p.tint d.2.2 = 0
  · exact mix_eq ht
  have ho : ¬s.Admits d l := fun h => hh ⟨hl, ht, h⟩
  have hz : seat f d l = 0 := by
    by_contra hn; exact ho (hf.carries hl hn)
  have hspan : span f d l = fun _ => 0 := by
    funext u
    by_contra hn
    exact ho (hp.shift (u := 2*K.pi*u) ⟨hl, ht, hf.carries hl hn⟩)
  simp only [smear, ink, hz, hspan, fourierCoeffZ_zero, sub_zero, mul_zero, add_zero]

variable [FourierTheory]

omit hp in
theorem lifts_span (d l) : Lifts (span f d l) :=
  (lifts_seat hf.regular.width.lifts).comp
    ((liftsOn_shift (.const _) (.mul (.const _) .id)).pair (.const _))
    fun _ _ => Set.mem_univ _

theorem lifts_mix :
    LiftsOn (Function.uncurry (p.mix f)) {z | CartInt z.2} := by
  let U := {z : PixelSite × Label b.page | CartInt z.2}
  let c (z : PixelSite × Label b.page) := p.coin z.1.2.2 z.2
  let t (z : PixelSite × Label b.page) := KC.ofK (p.tint z.1.2.2)
  have lt : Lifts t :=
    (hp.wide.lifts.comp LiftsOn.id.fst.snd.snd (fun _ _ => Set.mem_univ _)).ofK
  have ls := lifts_seat hf.regular.width.lifts
  suffices h : LiftsOn (fun z => t z * p.ink f z.1 z.2) U by
    have l := ls.restrict U
    refine (l.add (h.sub ((lt.restrict U).mul l))).congr ?_
    intro z _
    simp only [Function.uncurry, smear, mul_sub, t]
  let w z u := t z * span f z.1 z.2 u
  let g z u := waveZ (-c z) u * w z u
  have lw : Lifts (Function.uncurry w) :=
    (lt.comp (.fst .id) (fun _ _ => Set.mem_univ _)).mul
      (ls.comp ((liftsOn_shift LiftsOn.id.fst.fst (.mul (.const _) (.snd .id))).pair
        LiftsOn.id.fst.snd) (fun _ _ => Set.mem_univ _))
  have lg : LiftsOn (Function.uncurry g) (U ×ˢ unitZ.set) := by
    refine masked_phase (lw.restrict _) (.mul (.const _) (.pairZ (.neg ?_) (.snd .id)))

    refine hp.lifts.comp (.fst .id) ?_
    rintro ⟨⟨d, l⟩, u⟩ ⟨⟨hl, _⟩, hn⟩
    change KC.ofK (p.tint d.2.2) * seat f (d.shift (2*K.pi*u)) l ≠ 0 at hn
    obtain ⟨ht, hne⟩ := mul_ne_zero_iff.mp hn
    have ht' := mt (fun h => (congrArg KC.ofK h).trans KC.ofK_zero) ht
    exact ⟨hl, ht', hp.shift ⟨hl, ht', hf.carries hl hne⟩⟩
  refine (liftsOn_fourierCoeffZ lg (.const 0)).congr ?_
  intro z _
  dsimp only
  calc
    fourierCoeffZ (g z) 0 = fourierCoeffZ (w z) (0 - -c z) :=
      fourierCoeffZ_modulate _ _ _
    _ = _ := by
      rw [zero_sub, neg_neg]
      exact fourierCoeffZ_smul (t z) _ _

variable (ht : Turned f)
include ht

/-- The same rule treats both uniform and demodulated widths. -/
theorem arc_mix
    (d : K → PixelSite) (hl : CartInt l) (D : K → KC)
    (hs : Arc (fun t => D t * seat f (d t) l))
    (hc : Arc (fun t => p.tint (d t).2.2))
    (ha : ∀ t₀ ∈ delta, p.Hit s (d t₀) l →
      (∀ t ∈ delta, p.coin (d t).2.2 l = p.coin (d t₀).2.2 l) ∧
      ∀ u, Arc (fun t => D t * span f (d t) l u)) :
    Arc (fun t => D t * p.mix f (d t) l) := by
  by_cases he : ∃ t ∈ delta, p.Hit s (d t) l
  · obtain ⟨t₀, ht₀, hh⟩ := he
    obtain ⟨hfix, ha⟩ := ha t₀ ht₀ hh
    have he : Arc (fun t => D t * p.ink f (d t) l) := by
      let g t u := D t * span f (d t) l u
      have hg : ∀ t ∈ delta, Lifts (g t) := fun _ _ =>
        LiftsOn.mul (.const _) (lifts_span hf _ _)
      have hp' : ∀ t ∈ delta, PeriodicZ (g t) := fun _ _ x y h =>
        congrArg (_ * ·) (ht _ _ hl x y h)
      refine ((arc_iff_fourierCoeffZ hg hp').mp ha _
        (cartInt_k.mpr (hp.whole hh))).congr ?_
      intro t ht
      dsimp only
      rw [ink, hfix t ht]
      exact fourierCoeffZ_smul (D t) _ _

    refine (hs.add (hc.ofK.mul (he.sub hs))).congr ?_
    intro t _
    dsimp only [smear]
    rw [mul_add, ← mul_sub, mul_left_comm _ (D t)]
  · refine hs.congr ?_
    intro t ht
    simp only [hp.mix_off hf hl (fun h => he ⟨t, ht, h⟩)]

theorem tray : Tray.Regular s.canvas.w (p.mix f) := by
  have hs := hf.regular.seats
  constructor
  · exact hp.lifts_mix hf
  · intro l hl
    constructor
    · exact (hp.lifts_mix hf).comp (.pair .id (.const _)) fun _ _ => hl
    · intro d₀ d hd hm
      have := hp.arc_mix hf ht d hl (fun _ => 1)
      simp only [one_mul] at this
      apply this ((hs.wide hl).hol _ hd hm)
      · refine hp.wide.hol d₀.2.2 hd.snd.snd ?_
        intro t ht
        have h := hm ht
        rw [disc_prod, disc_prod] at h
        exact h.2.2
      · intro t₀ ht₀ hh
        constructor
        · intro t ht
          exact hp.tiny hh _ (by rw [disc_eq (hm ht₀)]; exact hm ht)
        · intro u
          exact (hs.wide hl).hol _ (arc_shift hd _) fun _ ht => disc_shift _ (hm ht)
  · intro l hl a x θ θ' h
    exact mix_of_span rfl (funext fun _ => hs.loop hl _ _ θ θ' h)
      (hs.loop hl _ _ θ θ' h)
  · intro d l hl hn
    by_contra hh
    have hz (d) : seat f d l = 0 := by
      by_contra h; exact hh (hs.price hl h)
    apply hn
    have he : span f d l = fun _ => 0 := funext fun _ => hz _
    rw [smear, hz, ink, he, fourierCoeffZ_zero, sub_zero, mul_zero, add_zero]

theorem audit (d : K → PixelSite) (hd : s.ZoomPose s.day d) (hl : CartInt l) :
    Arc (fun t => s.dye (d t) l * p.mix f (d t) l) := by
  have h {d : K → PixelSite} (hd : s.ZoomPose s.day d) :
      Arc (fun t => s.dye (d t) l * seat f (d t) l) := by
    have hr : s.motion d ∈ s.canvas.scans := Or.inl ⟨_, ⟨_, rfl, hd⟩, rfl⟩
    exact hf.tunes hr _ hl
  refine hp.arc_mix hf ht d hl _ (h hd) (hp.pose hd) ?_
  intro t₀ ht₀ hh
  refine ⟨hp.stable hd ht₀ hh, ?_⟩
  intro u
  obtain ⟨hd', R, hr, he⟩ := hp.shifted hd ht₀ hh (2*K.pi*u)
  refine (hr.mul (h hd')).congr ?_
  intro t ht
  simp only [he _ ht, span, mul_assoc]

theorem holds [ArcTheory] : s.canvas.Holds (p.split f) := by
  refine Canvas.Holds.prints (fun _ hr => hp.valid.scans hr) (hp.tray hf ht) ?_ ?_ ?_

  · intro d l hl hn
    by_contra hh
    rw [hp.mix_off hf hl (fun e => hh e.2.2)] at hn
    exact hh (hf.carries hl hn)
  · intro r hr
    rcases hr with h|h
    · obtain ⟨d, ⟨sc, hsc, hd⟩, rfl⟩ := h
      have : sc = s.day := hsc
      subst sc
      intro l hl
      exact hp.audit hf ht d hd hl
    · have hr : r ∈ s.canvas.scans := Or.inr h
      refine (hf.tunes hr).congr (hp.valid.scans hr) ?_
      obtain ⟨_, _, d, ho, rfl⟩ := h
      exact fun _ _ _ _ => (mix_eq (d := d) (hp.open_ ho)).symm
  · intro x hx a t t' l hl
    exact mix_of_span rfl (funext fun _ => hf.dry hx _ _ _ _ hl)
      (hf.dry hx _ _ _ _ hl)

theorem seat_split (d) (hl : CartInt l) :
    seat (p.split f) d l = p.mix f d l :=
  (hp.tray hf ht).seat_print _ hl

theorem axial {d : PixelSite} (hd : p.tint d.2.2 = 1) (hl : CartInt l)
    (hi : IntK (p.coin d.2.2 l)) (u : K) :
    seat (p.split f) (d.shift (2*K.pi*u)) l = waveZ (p.coin d.2.2 l) u * seat (p.split f) d l := by
  have eq {d : PixelSite} (h : p.tint d.2.2 = 1) : p.mix f d l = p.ink f d l := by
    rw [smear, h, KC.ofK_one, one_mul, add_sub_cancel]

  have h : span f (d.shift (2*K.pi*u)) l = fun v => span f d l (v+u) := by
    funext v; rw [span, turn_shift_add, span, mul_add, add_comm]
  rw [hp.seat_split hf ht _ hl, hp.seat_split hf ht _ hl, eq hd,
    eq (d := d.shift _) hd, ink, h, ink]
  exact fourierCoeffZ_translate (lifts_span hf _ _) (ht _ _ hl) u (cartInt_k.mpr hi)

/-- Cost on seats at a single pixel; any target price. -/
theorem billed {q : ℝ} (d : PixelSite) (hl : CartInt l)
    (h : p.Hit s d l → ∀ u,
      Price q (seat f (d.shift (2*K.pi*u)) l - waveZ (p.coin d.2.2 l) u * seat f d l)) :
    Price q (seat (p.split f) d l - seat f d l) := by
  rw [hp.seat_split hf ht _ hl]
  by_cases hh : p.Hit s d l
  · have hi := cartInt_k.mpr (hp.whole hh)
    have lw : Lifts (fun u => waveZ (p.coin d.2.2 l) u • seat f d l) :=
      LiftsOn.mul (LiftsOn.pairZ (.const _) .id).wave (.const _)
    have hi' : Price q (p.ink f d l - seat f d l) := by
      have hq := price_fourierCoeffZ (((lifts_span hf d l).sub lw).restrict unitZ.set)
        (fun u _ => h hh u) (p.coin d.2.2 l)
      rwa [fourierCoeffZ_sub, fourierCoeffZ_waveZ_smul _ hi hi, ite_eq_left rfl] at hq
    rw [smear, add_sub_cancel_left]
    simpa only [zero_add] using (hp.price d.2.2).ofK.mul hi'
  · rw [hp.mix_off hf hl hh, sub_self]
    exact .zero

variable [ArcTheory]

theorem gated {d : PixelSite} (hd : p.tint d.2.2 = 1) (hl : CartInt l)
    (u : K) (w : KC) (hw : s.Admits d l → w = waveZ (p.coin d.2.2 l) u) :
    seat (p.split f) (d.shift (2*K.pi*u)) l = w * seat (p.split f) d l := by
  have hne : p.tint d.2.2 ≠ 0 := by rw [hd]; exact one_ne_zero
  by_cases hh : s.Admits d l
  · rw [hw hh]
    exact hp.axial hf ht hd hl (hp.whole ⟨hl, hne, hh⟩) _
  have hc := hp.holds hf ht
  have hz : seat (p.split f) d l = 0 := by
    by_contra hn; exact hh (hc.carries hl hn)
  rw [hz, mul_zero]
  by_contra hn
  exact hh (hp.shift ⟨hl, hne, hc.carries hl hn⟩)

end Ready

/-! ## Compatibility with symmetries -/

namespace Ready

variable {p : Prism b.page} {f : Film b.page}
variable (hp : p.Ready s) (hf : s.canvas.Holds f)
include hp hf

/-- Can use any frequency off the active part. -/
theorem smear_as {d l} (hl : CartInt l) (n : K) (hn : p.Hit s d l → p.coin d.2.2 l = n) :
    p.mix f d l = seat f d l +
      (p.tint d.2.2 : KC) * (fourierCoeffZ (span f d l) n - seat f d l) := by
  rw [smear, ink]
  by_cases ht : p.tint d.2.2 = 0
  · simp only [ht, KC.ofK_zero, zero_mul]
  by_cases hh : p.Hit s d l
  · rw [hn hh]
  have hz : span f d l = fun _ => 0 := by
    funext u
    by_contra h
    exact hh ⟨hl, ht, hp.shift ⟨hl, ht, hf.carries hl h⟩⟩
  simp only [hz, fourierCoeffZ_zero]

theorem smeared {g : Film b.page} {d d' : PixelSite}
    (h : ∀ u z, slice f (d.shift u) z = slice g (d'.shift u) z)
    (ht : p.tint d.2.2 = p.tint d'.2.2)
    (hc : ∀ l, p.Hit s d l → p.coin d.2.2 l = p.coin d'.2.2 l) (z) :
    slice (p.split f) d z = slice (p.split g) d' z := by
  rw [split, split, slice_printFilm, slice_printFilm]
  have he (u) : seat f (d.shift u) = seat g (d'.shift u) := by
    rw [seat_slice, seat_slice, funext (h u)]
  have he0 : seat f d = seat g d' := by
    simpa [PixelSite.shift] using he 0
  refine congrFun (synthZ_congr ?_) z
  intro l hl
  have hs : span f d l = span g d' l := by funext u; simp only [span, he]
  rw [hp.smear_as hf hl _ (hc l), he0, hs, ht, smear, ink]

theorem smeared_at {g : Film b.page} {a a' : Air} {x x'}
    (h : ∀ u k, f (a + Pi.single 1 u, k, x) = g (a' + Pi.single 1 u, k, x'))
    (ht : p.tint x = p.tint x')
    (hc : ∀ θ l, p.Hit s (a, θ, x) l → p.coin x l = p.coin x' l) (k) :
    p.split f (a,k,x) = p.split g (a',k,x') := by
  have hr := hp.smeared hf (d := (a, chi k, x)) (d' := (a', chi k, x')) (g := g)
    (fun _ _ => h _ _) ht (hc _) (eh k, gh k)
  simpa only [slice, atSlot, enc_decode] using hr

open scoped ComplexConjugate

theorem reality [FourierTheory] (h : Turned f) (hr : ∀ z, conj (f z) = f z)
    (hc : ∀ d l, p.Hit s d l → p.coin d.2.2 (-l) = -p.coin d.2.2 l) (x) :
    conj (p.split f x) = p.split f x := by
  have hs (d l) : conj (seat f d l) = seat f d (-l) := by
    simp only [seat, conj_fourierCoeffZ, hr]
  rw [split, printFilm_slots, conj_synthZ]
  let d := (slots x).1
  have he : synthZ (fun l => conj (p.mix f d l)) = synthZ (fun l => p.mix f d (-l)) := by
    refine synthZ_congr ?_
    intro l hl
    rw [hp.smear_as hf hl (-p.coin d.2.2 (-l))
      (fun hh => by rw [hc _ _ hh, neg_neg]), smear, ink]
    have hv : (fun u => conj (span f d l u)) = span f d (-l) := funext fun _ => hs _ _
    rw [map_add, map_mul, map_sub, KC.conj_ofK, conj_fourierCoeffZ, hv, hs, neg_neg]
  have ht := hp.tray hf h
  rw [he, synthZ_reflect (ht.lifts_grid _) (ht.support _), neg_neg]

end Ready

/-! ## Projection on matrix fields -/

open Ext.Raw Engine.Aurora.Raw

theorem split_entry {m : Menu} (p : Prism m) (f : Panel m KM) (x i j) :
    p.split f x i j = p.split (fun z => f z i j) x :=
  p.map_split (Matrix.entryLinearMap KC KC i j) f x

namespace Ready

variable {p : Prism b.page} {f : Panel b.page KM}
variable (hp : p.Ready s) (hf : s.canvas.HasMatrix f)
include hp hf

/-- Transport at a pair of sites. Need charge compatibility on the active
part at the second site. -/
theorem commute {a a' : Air} {x x'} (L : KM →ₗ[KC] KM)
    (h : ∀ u k, f (a' + Pi.single 1 u, k, x') = L (f (a + Pi.single 1 u, k, x)))
    (ht : p.tint x' = p.tint x)
    (hc : ∀ θ l, p.Hit s (a', θ, x') l → p.coin x' l = p.coin x l) (k) :
    p.split f (a',k,x') = L (p.split f (a,k,x)) := by
  rw [map_split]
  refine Matrix.ext fun i j => ?_
  rw [split_entry, split_entry]
  exact hp.smeared_at (hf i j) (fun u k => congrFun (congrFun (h u k) i) j) ht hc _

omit hp hf in
theorem symm_matrix (h : ∀ z, (f z).IsSymm) (x) : (p.split f x).IsSymm := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.transpose_apply, split_entry, split_entry, funext (fun z => (h z).apply i j)]

variable (ht : Turned f)
include ht

omit hp hf in
theorem turned_entry (i j : Fin 4) : Turned (fun z => f z i j) := by
  intro d l hl u v hv
  simp only [span, ← seat_entry]
  exact congrFun (congrFun (ht d l hl u v hv) i) j

variable [FourierTheory]

open scoped ComplexConjugate in
theorem real_matrix (hr : ∀ z i j, conj (f z i j) = f z i j)
    (hc : ∀ d l, p.Hit s d l → p.coin d.2.2 (-l) = -p.coin d.2.2 l) (x i j) :
    conj (p.split f x i j) = p.split f x i j := by
  rw [split_entry]
  exact hp.reality (hf i j) (turned_entry ht i j) (fun z => hr z i j) hc x

theorem billed_matrix {q : ℝ} (d : PixelSite) {l} (hl : CartInt l)
    (h : p.Hit s d l → ∀ u,
      Price q (seat f (d.shift (2*K.pi*u)) l - waveZ (p.coin d.2.2 l) u • seat f d l)) :
    Price q (seat (p.split f - f) d l) := by
  rw [seat_sub, Pi.sub_apply, Pi.sub_apply, price_matrix_iff]
  intro i j
  rw [Matrix.sub_apply, seat_entry, seat_entry, funext (fun z => split_entry p f z i j)]
  refine hp.billed (hf i j) (turned_entry ht i j) _ hl (fun hh u => ?_)
  rw [← seat_entry, ← seat_entry]
  exact h hh u i j

variable [ArcTheory]

theorem holds_matrix : s.canvas.HasMatrix (p.split f) := by
  intro i j
  simp only [split_entry]
  exact hp.holds (hf i j) (turned_entry ht i j)

theorem gated_matrix {d : PixelSite} (hd : p.tint d.2.2 = 1) {l} (hl : CartInt l)
    (u : K) (w : KC) (hw : s.Admits d l → w = waveZ (p.coin d.2.2 l) u) :
    seat (p.split f) (d.shift (2*K.pi*u)) l = w • seat (p.split f) d l := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, seat_entry, split_entry]
  exact hp.gated (hf i j) (turned_entry ht i j) hd hl u w hw

/-- Where the input already turns as prescribed (this is automatic where
the taper is off), projection is exact identity. -/
theorem fixed_matrix (a x)
    (h : ∀ θ l, p.Hit s (a, θ, x) l → ∀ u,
      seat f ((show PixelSite from (a, θ, x)).shift (2*K.pi*u)) l =
        waveZ (p.coin x l) u • seat f (a, θ, x) l)
    (k) : p.split f (a,k,x) = f (a,k,x) := by
  have he (θ l) (hl : CartInt l) : seat (p.split f) (a, θ, x) l = seat f (a, θ, x) l := by
    apply sub_eq_zero.mp
    change ((seat (p.split f) - seat f) (a, θ, x) l) = 0
    rw [← seat_sub]
    refine zero_of_price fun q => hp.billed_matrix hf ht _ hl (fun hh u => ?_)
    rw [h θ l hh u, sub_self]
    exact .zero

  have hs := (hp.holds_matrix hf ht).regular.print_seat
  exact (congrFun hs (a,k,x)).symm.trans
    ((congrFun (synthZ_congr (he (chi k))) (eh k, gh k)).trans
      (congrFun hf.regular.print_seat (a,k,x)))

end Ready

theorem turned_matrix {m : Menu} {f : Panel m KM}
    (h : ∀ a ζ k x, Turn ζ → f (a + Pi.single 1 ζ, k, x) = f (a,k,x)) :
    Turned f := by
  intro d l _ u v hv
  simp only [span, mul_add, ← turn_shift_add]
  have ht : Turn (2*K.pi*v) := by
    unfold Turn
    rwa [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero), ← cartInt_k]
  simp only [seat, PixelSite.shift, h _ _ _ _ ht]

end Prism

/-! ## From final node windows to day poses -/

omit [Size] [Place.Socket]

open F

def nodeWidths (y : Slip) : Fin 4 → ℝ :=
  ![Fan.time y, Fan.time y, 2*Fan.d y + width y, Fan.d y + width y]

theorem node_ball (y : Slip) {n z : Node} (h : z ∈ n.ball y) :
    z.1 ∈ disc (width y) n.1 ∧
    z.2.1 ∈ disc (Fan.time y) n.2.1 ∧
    z.pocket ∈ box (nodeWidths y) n.pocket := h

theorem node_ball_eq (y : Slip) {n n' : Node} (h : n' ∈ n.ball y) :
    n'.ball y = n.ball y := by
  rw [Node.ball, Node.ball, disc_eq h.1, disc_eq h.2.1, Node.pocket, box_eq h.2.2]

/-- Comparing to the center by a pose only requires one arc. -/
theorem node_join (y : Slip) {n n' : Node} (h : n' ∈ n.ball y) :
    ∃ f, Arc f ∧ Set.MapsTo f delta (n.ball y) ∧ f 0 = n ∧ ∃ t ∈ delta, f t = n' := by
  let v := n' - n
  obtain ⟨⟨q₁, q₁p, h₁⟩, ⟨q₂, q₂p, h₂⟩, h₃⟩ := node_ball y h
  have hsc : High 0 (boxScale (nodeWidths y) v.2.2) := by
    rw [high_boxScale]
    exact fun i => by rw [add_zero]; exact h₃ i
  obtain ⟨q₃, q₃p, h₃⟩ := hsc
  let q := min (q₁ - width y) (min (q₂ - Fan.time y) q₃)

  have qp : 0 < q := lt_min (sub_pos.mpr q₁p) (lt_min (sub_pos.mpr q₂p) q₃p)
  have q₁v : Price (q + width y) v.1 :=
    h₁.mono (le_sub_iff_add_le.mp (min_le_left ..))
  have q₂v : Price (q + Fan.time y) v.2.1 :=
    h₂.mono (le_sub_iff_add_le.mp ((min_le_right ..).trans (min_le_left ..)))
  have q₃v : Price q (boxScale (nodeWidths y) v.2.2) :=
    h₃.mono ((min_le_right ..).trans (min_le_right ..))
  let w := (mon q)⁻¹ • v
  have m := (ExactPrice.mon q).low.inv
  have p₁ : Price (width y) w.1 := by
    simpa only [neg_add_cancel_left] using! m.smul q₁v
  have p₂ : Price (Fan.time y) w.2.1 := by
    simpa only [neg_add_cancel_left] using! m.smul q₂v
  have p₃ (i) : Price (nodeWidths y i) (w.2.2 i) := by
    have r := price_boxScale.mp q₃v i
    rw [add_comm] at r
    simpa only [neg_add_cancel_left] using! m.smul r
  refine ⟨_, Arc.line n w, ?_, by simp, mon q, (Price.mon q).high qp, ?_⟩
  · exact fun _ ht => ⟨mapsTo_line_disc _ p₁ ht,
      mapsTo_line_disc _ p₂ ht, mapsTo_line_box n.2.2 p₃ ht⟩
  · simp [w, smul_inv_smul₀ (mon_pos _).ne', v]

/-- Every path through this box is a day pose (with the pocket in
the weather field at its base point). -/
theorem field_pose {n : Node} {h}
    (hh : Arc h) (hm : Set.MapsTo h delta (n.ball b.yr))
    (hw : s.x ≤ width b.yr) (ht : s.time ≤ Fan.time b.yr)
    (hr : Low (Fan.time b.yr - s.time) (b.ann.red * b.ann.pocketUnit))
    (hz : (h 0).pocket 2 ∈ G.Wx.field b.yr) :
    s.Pose (fun t => (h t).sky 0) (fun t => (h t).1) (fun t => (h t).pocket) := by
  rw [← node_ball_eq _ (hm zero_mem_delta)] at hm
  have hs : Arc (fun t => (h t).sky 0) := by
    apply arc_pi_iff.mpr
    intro i
    fin_cases i
    · exact hh.snd.fst.fst
    · exact Arc.const 0
    · exact hh.snd.fst.snd
  have hs₀ {t} (ht' : t ∈ delta) := mem_disc.mp (hm ht').2.1
  refine ⟨⟨⟨hs, ?_, ?_, fun ht' => (hs₀ ht').snd.mono ht⟩, hh.snd.snd, hz, ?_⟩, hh.fst,
    fun ht' => High.mono (hm ht').1 hw⟩
  · intro t ht'
    rw [div_div]
    have := (hs₀ ht').fst.div hr
    rw [sub_sub_cancel] at this
    exact this
  · intro t _ _
    simp only [Node.sky]
    change High _ ((0-0)*3/_)

    rw [sub_self, zero_mul, zero_div]
    exact .zero
  · intro t ht' i
    refine High.mono ((hm ht').2.2 i) ?_
    fin_cases i
    · exact ht
    · exact ht
    · change (b.d + s.x) + G.Wx.kappa b.yr ((h 0).pocket 2) / 2 ≤ 2 * b.d + width b.yr
      have vk : G.Wx.kappa b.yr ((h 0).pocket 2) / 2 ≤ b.d :=
        (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr (G.Wx.kappa_le ..)
      rw [add_right_comm, two_mul]
      exact add_le_add (add_le_add le_rfl vk) hw
    · exact add_le_add le_rfl hw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
