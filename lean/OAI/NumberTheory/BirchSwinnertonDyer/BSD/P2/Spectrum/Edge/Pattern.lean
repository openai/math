module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Focus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

variable {d : Type} [Fintype d]
variable {P : Shifts d} {p : Test P} {w : Window d}

/-!
# Radial slicing and two-coordinate packing

After fixing a small η, slice raw input tiles by relative
radial width θ. Assign distinct grid points to be targeted
later for transfer terms (one per slice). Grid step 100θ,
two dimensions: radial and transverse. The number of slices is
order θ⁻¹ whereas grid capacity is order θ⁻² (fixed tolerance).
-/

namespace Tile

variable (b : Tile d) {l h : ℝ}

def slice (l h : ℝ) : Tile d where
  pts := b.pts ∩ Prod.fst ⁻¹' Set.Icc l h
  pos x hx := b.pos x hx.1
  compact := b.compact.inter_right (isClosed_Icc.preimage continuous_fst)
  convex := b.convex.inter ((convex_Icc _ _).linear_preimage (LinearMap.fst ℝ _ _))
  cell e := insert ⟨Dir.r,h⟩ (insert ⟨-Dir.r,-l⟩ (b.cell e))
  tent_cell e x := by
    rw [Set.mem_inter_iff,← b.tent_cell]
    simp [tent]
    tauto

lemma slice_join {k} (hk : l ≤ k) (hh : k ≤ h) :
    (b.slice l h).mass = (b.slice l k).mass + (b.slice k h).mass := by
  have e : (b.slice l h).pts = (b.slice l k).pts ∪ (b.slice k h).pts := by
    simp only [slice, ← Set.inter_union_distrib_left, ← Set.preimage_union,
      Set.Icc_union_Icc_eq_Icc hk hh]
  rw [← Band.mass_union e, Band.mass_zero (Band.null_inf Axis.radial.ne
    (a := (b.slice l k).toBand) (b := (b.slice k h).toBand)
    (r := k) (fun _ hx => hx.2.2) (fun _ hx => hx.2.1)), zero_add]

lemma slice_mass {g : ℕ → ℝ} (hg : Monotone g) {n} (hn : 0 < n)
    (hl : g 0 ≤ botRad b.toBand) (hh : topRad b.toBand ≤ g n) :
    (∑ i : Fin n, (b.slice (g i) (g (i+1))).mass) = b.mass := by
  have e : (b.slice (g 0) (g n)).pts = b.pts :=
    Set.inter_eq_left.mpr fun _ hx =>
      ⟨hl.trans (band_rad hx).1, (band_rad hx).2.trans hh⟩
  unfold Band.mass
  rw [← e]
  change ∑ i : Fin n, (b.slice (g i) (g (i+1))).mass = (b.slice _ _).mass
  clear hh e
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Fin.sum_univ_castSucc, b.slice_join (hg n.zero_le) (hg (Nat.le_succ n)), ← ih]
    rfl

end Tile

/-- Tile and tag schedule. Distinct tags have radial tag different
or, when radial tag agrees, transverse tag different. -/
structure Tiles (p : Test P) (w : Window d) (η : ℝ) where
  I : Type
  [finite : Fintype I]
  src : I → Fin p.n
  tile : I → Tile d
  sub (i) : (tile i).pts ⊆ (rawZone w (p.src (src i))).pts
  mass : ∑ i, (p.src i).mass ≤ ∑ i, (tile i).mass
  lo : I → ℝ
  hi : I → ℝ
  lo_pos (i) : 0 < lo i
  ord (i) : lo i ≤ hi i
  radial (i) : ∀ x ∈ (tile i).pts, x.1 ∈ Set.Icc (lo i) (hi i)
  pair (i j) : i ≠ j → src i = src j → hi i ≤ lo j ∨ hi j ≤ lo i
  θ : ℝ
  pos : 0 < θ
  tiny : 100 * θ ≤ η/2
  thin (i) : hi i ≤ lo i + θ * lo i
  s : I → ℝ
  t : I → ℝ
  sb (i) : s i ∈ Set.Icc 2 3
  tb (i) : t i ∈ Set.Ioc 0 (η/2)
  sgap (i j) : s i < s j → s i + 100 * θ ≤ s j
  tgap (i j) : t i < t j → t i + 100 * θ ≤ t j
  inj (i j) : s i = s j → t i = t j → i = j

attribute [instance] Tiles.finite

variable {η : ℝ}

theorem tiles (p : Test P) (w : Window d) (he : 0 < η) (hs : η ≤ 1) :
    Nonempty (Tiles p w η) := by
  let b i := rawZone w (p.src i)
  let r i := botRad (b i).toBand
  have rp (i) : 0 < r i := botRad_pos _
  have : ∀ᶠ k : ℕ in atTop, ∀ i, topRad (b i).toBand ≤ r i + k * ((η/200)*r i) :=
    eventually_all.mpr fun i => by
      have rp := rp i
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
        (topRad (b i).toBand / ((η/200)*r i)))] with k hk
      exact le_add_of_nonneg_of_le rp.le ((div_le_iff₀ (by positivity)).mp hk)
  obtain ⟨k,hk,kp⟩ := (this.and (eventually_gt_atTop 0)).exists
  obtain ⟨m,hm⟩ := exists_gt (p.n * k)
  have mp : 0 < m := by omega
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast mp
  let I := Fin p.n × Fin (k*m)
  obtain ⟨e⟩ : Nonempty (I ↪ Fin m × Fin m) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa [I,← mul_assoc] using Nat.mul_le_mul_right m hm.le)
  let θ := η/200/m
  have tp : 0 < θ := by unfold θ; positivity
  have tm : θ*m = η/200 := div_mul_cancel₀ _ (by positivity)
  let f (i : Fin m) := (i.val + 1 : ℝ)*(100*θ)
  have fm : StrictMono f := by intro i j hij; unfold f; gcongr; exact hij
  have fg (i j) (h : f i < f j) : f i + 100*θ ≤ f j := by
    have : (i.val+1 : ℝ) ≤ j.val := by exact_mod_cast show i.val+1 ≤ j.val from fm.lt_iff_lt.mp h
    unfold f
    rw [add_mul (j.val : ℝ), one_mul]; gcongr
  have fb (i) : 0 < f i ∧ f i ≤ η/2 := by
    unfold f
    have : (i.val+1 : ℝ) ≤ m := by exact_mod_cast i.isLt
    exact ⟨by positivity, (mul_le_mul_of_nonneg_right this (by positivity)).trans (by linarith)⟩
  let g i (j : ℕ) := r i + j * (θ*r i)
  have gm (i) : Monotone (g i) := by
    intro j j' h
    have := rp i
    unfold g; gcongr
  have ge (i j) : r i ≤ g i j := by simpa [g] using gm i (Nat.zero_le j)
  have gh (i) : topRad (b i).toBand ≤ g i (k*m) := by
    unfold g
    rw [Nat.cast_mul, mul_assoc, ← mul_assoc (m : ℝ), mul_comm (m : ℝ),tm]
    exact hk i
  refine ⟨{
    I := I
    src := Prod.fst
    tile i := (b i.1).slice (g i.1 i.2) (g i.1 (i.2+1))
    sub _ _ hx := hx.1
    mass := ?_
    lo i := g i.1 i.2
    hi i := g i.1 (i.2+1)
    lo_pos i := (rp _).trans_le (ge ..)
    ord i := gm _ (Nat.le_succ _)
    radial _ _ hx := hx.2
    pair := ?_
    θ := θ
    pos := tp
    tiny := by linarith [mul_le_mul_of_nonneg_left mr tp.le]
    thin := ?_
    s i := 2 + f (e i).1
    t i := f (e i).2
    sb i := ⟨by linarith [(fb (e i).1).1], by linarith [(fb (e i).1).2]⟩
    tb i := fb _
    sgap i j h := by rw [add_assoc]; gcongr; exact fg _ _ (by linarith)
    tgap i j := fg _ _
    inj i j h h' := e.injective (Prod.ext (fm.injective (add_left_cancel h)) (fm.injective h')) }⟩
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp
    rw [(b i).slice_mass (gm i) (Nat.mul_pos kp mp) (by simp [g,r]) (gh i)]
    exact mass_mono (swell_ge le_rfl)
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h h'
    dsimp at h' ⊢
    subst i'
    rcases lt_trichotomy j j' with h|rfl|h
    · exact Or.inl (gm _ h)
    · contradiction
    · exact Or.inr (gm _ h)
  · rintro ⟨i,j⟩
    suffices g i (j+1) = g i j + θ*r i by
      dsimp; rw [this]; gcongr; exact ge ..
    unfold g
    push_cast; ring

variable {T : Tiles p w η} {ε : ℝ} {n : ℕ}

def zoom (n : ℕ) := N n ^ 2

def step (ε : ℝ) (n : ℕ) := ε / N n

/-- Data for miniatures, after choice of ε and n. -/
structure Pattern (T : Tiles p w η) (ε : ℝ) (n : ℕ) : Prop where
  ep : 0 < ε
  es : 10*ε ≤ η
  hs : η ≤ 1
  np : 0 < n
  mesh (i) : T.lo i / zoom n ≤ T.θ * step ε n
  slim (i) : ∀ x ∈ (T.tile i).pts, ε * ‖x‖ ≤ T.θ * x.1

theorem pattern (T : Tiles p w η) (hp : 0 < η) (hs : η ≤ 1) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ n in atTop, Pattern T ε n := by
  have tp := T.pos
  have h : ∀ᶠ ε in 𝓝[>] 0, ∀ i, ∀ x ∈ (T.tile i).pts, ε*‖x‖ ≤ T.θ*x.1 :=
    eventually_all.mpr fun i => by
      obtain ⟨C,hC⟩ := (T.tile i).compact.isBounded.exists_norm_le
      have hn : Tendsto (fun ε : ℝ => ε*C) (𝓝[>] 0) (𝓝 0) := by
        simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
          nhdsWithin_le_nhds).mul_const C
      filter_upwards [hn.eventually (gt_mem_nhds (mul_pos tp (T.lo_pos i))),
        self_mem_nhdsWithin] with ε he hep
      intro x hx
      exact le_trans (mul_le_mul_of_nonneg_left (hC _ hx) (le_of_lt hep))
        (le_trans (le_of_lt he) (mul_le_mul_of_nonneg_left (T.radial i x hx).1 tp.le))
  filter_upwards [h,Ioo_mem_nhdsGT (show 0 < η/10 by positivity)] with ε slim he
  obtain ⟨ep,es⟩ := he
  have mesh : ∀ᶠ n in atTop, ∀ i, T.lo i / zoom n ≤ T.θ * step ε n :=
    eventually_all.mpr fun i => by
      have := T.lo_pos i
      unfold zoom step
      scale_rate
  filter_upwards [mesh,eventually_gt_atTop 0] with n mesh np
  exact ⟨ep, by linarith, hs, np, mesh, slim⟩

namespace Pattern

variable (g : Pattern T ε n)
include g

lemma zp : (0 : ℝ) < zoom n := by unfold zoom; exact_mod_cast pow_pos (N_pos g.np) 2
lemma sp : 0 < step ε n := div_pos g.ep (N_rpos g.np)
lemma ts : T.θ ≤ 1/100 := by linarith [T.tiny,g.hs]

end Pattern

/-! ## Algebra of the packing -/

def ray (j : d) (b : ℝ) : Dir d :=
  ⟨(Dir.coord j).w - b • Dir.r.w, by
    intro e; simpa [Dir.coord,Dir.r] using congrFun (congrArg Prod.snd e) j⟩

def cross (j : d) := -ray j 1

@[simp] lemma ray_val (j : d) (b : ℝ) (z : Plane d) :
    ray j b z = z.2 j - b*z.1 := by
  rw [Dir.val,ray]; simp

@[simp] lemma cross_val (j : d) (z : Plane d) :
    cross j z = z.1 - z.2 j := by simp [cross]

open Space
universe v
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
  {M : Arena Op} {D : Market Op d} {X : Space M D}
  {x y : X.A} {u : Dir d}

section
variable {Q : Page d} {a b a' b' : ℝ}

/-- Confined between two levels. -/
structure Span (Q : Page d) (u : Dir d) (x : X.A) (a b : ℝ) : Prop where
  below : X.Conf Q x ⟨u,b⟩
  above : X.Conf Q x ⟨-u,-a⟩

theorem Span.mono (h : Span Q u x a b) (ha : a' ≤ a) (hb : b ≤ b') :
    Span Q u x a' b' :=
  ⟨h.below.mono hb,h.above.mono (neg_le_neg ha)⟩

theorem Span.mul (h : Span Q u x a b) (h' : Span Q u y a' b') :
    Span Q u (x*y) (a+a') (b+b') :=
  ⟨h.below.mul h'.below, by rw [neg_add]; exact h.above.mul h'.above⟩

theorem Span.pow (h : Span Q u x a b) (k : ℕ) :
    Span Q u (x^k) (k*a) (k*b) :=
  ⟨h.below.pow k, by rw [← mul_neg]; exact h.above.pow k⟩

end

/-- Slope j within θ of c. -/
structure Slope (Q : Page d) (j : d) (θ c : ℝ) (x : X.A) : Prop where
  hi : X.Conf Q x ⟨ray j (c+θ),0⟩
  lo : X.Conf Q x ⟨-ray j (c-θ),0⟩

def center (o : Option d) (k : d) : ℝ := if o = some k then -1 else 1

/-- Size and slope of a miniature, or one of its reflections. -/
structure Patch (r θ : ℝ) (o : Option d) (x : X.A) : Prop where
  radial : Span mainPage Dir.r x r (r+θ*r)
  slope (k) : Slope mainPage k θ (center o k) x

lemma Patch.crossSpan {r θ} {o : Option d}
    (h : Patch r θ o x) (hs : θ ≤ 1) (k : d) :
    Span mainPage (cross k) x ((1-center o k)*r - 4*θ*r) ((1-center o k)*r + 4*θ*r) := by
  have hcell := in_insert.mpr ⟨h.radial.below,in_insert.mpr ⟨h.radial.above,
    in_insert.mpr ⟨(h.slope k).hi, in_singleton.mpr (h.slope k).lo⟩⟩⟩
  constructor <;> apply hcell.of_tent <;>
    intro z hz <;> simp [tent] at hz ⊢ <;>
    unfold center at * <;> split_ifs at hz ⊢ <;> nlinarith

namespace Pattern

variable (g : Pattern T ε n)

def cell (_ : Pattern T ε n) (i : T.I) : Cell d :=
  mini (lens ε) (T.tile i) (zoom n)

structure Bud (i : T.I) (x : X.A) : Prop where
  aug : X.aug x = 0
  loc : X.In mainPage x (g.cell i)

namespace Bud

variable {g : Pattern T ε n} {i : T.I}

lemma bound (h : g.Bud i x) {a}
    (ha : ∀ z, (lens ε).coord z ∈ (T.tile i).pts → u z ≤ a) :
    X.Conf mainPage x ⟨u,a/zoom n⟩ :=
  h.loc.bound (fun z hz => (le_div_iff₀' g.zp).mpr (by
    rw [← Dir.apply_smul]; exact ha _ (Tile.mem ((mem_mini g.zp).mp hz)))) (by simp [h.aug])

lemma radial (h : g.Bud i x) :
    Span mainPage Dir.r x (T.lo i / zoom n) (T.hi i / zoom n) := by
  constructor
  · exact h.bound fun z hz => by simpa using (T.radial i _ hz).2
  · rw [← neg_div]
    exact h.bound fun z hz => by simpa using (T.radial i _ hz).1

lemma patch (h : g.Bud i x) :
    Patch (T.lo i / zoom n) T.θ none x := by
  refine ⟨h.radial.mono le_rfl ?_,fun k => ?_⟩
  · rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (T.thin i) g.zp.le
  have b z (hz : (lens ε).coord z ∈ (T.tile i).pts) :
      |z.1 - z.2 k| ≤ T.θ * z.1 := by
    have hk := (Axis.lateral k).abs ((lens ε).coord z)
    rw [Axis.lateral_f, lens_val g.ep, abs_div, abs_of_pos g.ep, div_le_iff₀' g.ep] at hk
    simpa using hk.trans (g.slim i _ hz)
  constructor <;>
    rw [← zero_div (zoom n : ℝ)] <;> apply h.bound <;>
    intro z hz <;> simp [center] <;>
    obtain ⟨_,_⟩ := abs_le.mp (b z hz) <;> linarith

lemma power_rad (h : g.Bud i x) :
    Span mainPage Dir.r (x ^ zoom n) (T.lo i) (T.hi i) := by
  have := h.radial.pow (zoom n)
  rwa [mul_div_cancel₀ _ g.zp.ne', mul_div_cancel₀ _ g.zp.ne'] at this

lemma power_conf (h : g.Bud i x) (k : w.Face) :
    X.Conf mainPage (x ^ zoom n)
      ⟨(lens ε).dir k, edge (p.src (T.src i)).toFoot k.val⟩ := by
  rw [← mul_div_cancel₀ (edge _ _) g.zp.ne']
  apply Conf.pow
  refine h.bound fun z hz => ?_
  have h' := T.sub i hz
  change _ ∈ (swell _ _ _).pts at h'
  rw [pts_swell (botRad_pos _)] at h'
  simpa using h' k

end Bud

end Pattern

/-- A tag hit by radial and transverse frequencies. Here we quantize
r and r−uⱼ at the *same* scale. -/
structure Spot (δ σ s : ℝ) (h : d → ℝ) (x : X.A) : Prop where
  rad : Span mainPage Dir.r x ((s-δ)*σ) ((s+δ)*σ)
  cross (k) : Span mainPage (cross k) x ((h k-δ)*σ) ((h k+δ)*σ)

def hit (j : d) (t : ℝ) (k : d) := if j = k then t else 0

def nearest (r a : ℝ) : ℕ := ⌈a/r⌉₊

lemma nearest_pos {r a : ℝ} (hp : 0 < r) (ha : 0 < a) : 0 < nearest r a :=
  Nat.ceil_pos.mpr (by positivity)

lemma nearest_round {r a : ℝ} (hp : 0 < r) (ha : 0 < a) :
    a ≤ nearest r a * r ∧ nearest r a * r ≤ a+r := by
  refine ⟨(div_le_iff₀ hp).mp (Nat.le_ceil _),?_⟩
  rw [← le_div_iff₀ hp,add_div,div_self hp.ne']
  exact (Nat.ceil_lt_add_one (by positivity)).le

def weights (r σ s h : ℝ) : ℕ × ℕ :=
  (nearest r ((s-h/2)*σ), nearest r ((h/2)*σ))

lemma weights_pos {r σ s h : ℝ} (hp : 0 < r) (hσ : 0 < σ)
    (hs : s ∈ Set.Icc 2 3) (hh : h ∈ Set.Ioc 0 2) :
    0 < (weights r σ s h).1 ∧ 0 < (weights r σ s h).2 :=
  ⟨nearest_pos hp (mul_pos (by linarith [hs.1,hh.2]) hσ),
   nearest_pos hp (mul_pos (half_pos hh.1) hσ)⟩

/-- Rounding to arbitrary targets in the rectangle. -/
lemma target_spot {r θ σ s h} {j : d}
    (hx : Patch r θ none x) (hy : Patch r θ (some j) y)
    (hs : s ∈ Set.Icc 2 3) (hh : h ∈ Set.Ioc 0 2)
    (hp : 0 < r) (tp : 0 < θ) (ts : θ ≤ 1/100) (hσ : 0 < σ) (hr : r ≤ θ*σ) :
    Spot (20*θ) σ s (hit j h) (x^(weights r σ s h).1 * y^(weights r σ s h).2) := by
  unfold weights
  obtain ⟨ha,ha'⟩ := nearest_round hp (mul_pos (show 0 < s-h/2 by linarith [hs.1,hh.2]) hσ)
  obtain ⟨hb,hb'⟩ := nearest_round hp (mul_pos (half_pos hh.1) hσ)
  dsimp only
  generalize nearest r ((s-h/2)*σ) = a at ha ha' ⊢
  generalize nearest r ((h/2)*σ) = b at hb hb' ⊢
  have ab : (a+b : ℝ) * r ≤ 4*σ := by
    linarith [mul_le_mul_of_nonneg_right hs.2 hσ.le, mul_le_mul_of_nonneg_right ts hσ.le]
  have err := mul_le_mul_of_nonneg_left ab tp.le
  constructor
  · exact ((hx.radial.pow a).mul (hy.radial.pow b)).mono (by linarith) (by linarith)
  · intro k
    have ts' : θ ≤ 1 := by linarith
    refine (((hx.crossSpan ts' k).pow a).mul ((hy.crossSpan ts' k).pow b)).mono ?_ ?_ <;>
      simp [center,hit] <;> split <;> linarith

lemma Spot.bound {δ σ s h} (hx : Spot δ σ s h x) {C : Cut d}
    (hp : ∀ z : Plane d, z.1 ∈ Set.Icc ((s-δ)*σ) ((s+δ)*σ) →
      (∀ k, z.1 - z.2 k ∈ Set.Icc ((h k-δ)*σ) ((h k+δ)*σ)) →
      C.u z ≤ C.b) :
    X.Conf mainPage x C := by
  let c : d × Bool → Cut d
    | (k,true) => ⟨Edge.cross k,(h k+δ)*σ⟩
    | (k,false) => ⟨-Edge.cross k,-((h k-δ)*σ)⟩
  have hi : X.In mainPage x (Finset.univ.image c) := by
    intro _ hu
    obtain ⟨⟨k,_|_⟩,_,rfl⟩ := Finset.mem_image.mp hu
    · exact (hx.cross k).above
    · exact (hx.cross k).below
  refine (in_insert.mpr ⟨hx.rad.below,in_insert.mpr ⟨hx.rad.above,hi⟩⟩).of_tent ?_
  intro z hz
  simp [tent] at hz
  refine hp z ⟨hz.2.1,hz.1⟩ fun k =>
    ⟨by simpa [c,le_sub_iff_add_le] using hz.2.2 _ k (.inl rfl),
     by simpa [c] using hz.2.2 _ k (.inr rfl)⟩

variable [Nonempty d]

def lane (o : Option d) := o.getD (Classical.arbitrary d)
def offset : Option d → ℝ
  | none => 0
  | some _ => 1

namespace Pattern

variable (g : Pattern T ε n)

def height (_ : Pattern T ε n) (o : Option d) (i) := offset o + T.t i

def Tag (o : Option d) (i) (x : X.A) :=
  Spot (20*T.θ) (step ε n) (T.s i) (hit (lane o) (g.height o i)) x

def exps (o : Option d) (i) :=
  weights (T.lo i / zoom n) (step ε n) (T.s i) (g.height o i)

omit [Nonempty d] in
lemma hb (o i) : g.height o i ∈ Set.Ioc 0 2 := by
  cases o <;> simp [height,offset] <;>
    constructor <;> linarith [(T.tb i).1,(T.tb i).2,g.hs]

omit [Nonempty d] in
lemma exps_pos (o i) : 0 < (g.exps o i).1 ∧ 0 < (g.exps o i).2 :=
  weights_pos (div_pos (T.lo_pos _) g.zp) g.sp (T.sb i) (g.hb o i)

lemma tagged {o i} (hx : g.Bud i x)
    (hy : Patch (T.lo i / zoom n) T.θ (some (lane o)) y) :
    g.Tag o i (x^(g.exps o i).1 * y^(g.exps o i).2) :=
  target_spot hx.patch hy (T.sb _) (g.hb ..) (div_pos (T.lo_pos _) g.zp)
    T.pos g.ts g.sp (g.mesh i)

lemma hit_close (o i k) :
    |hit (lane o) (g.height o i) k - (tick o).2 k| ≤ η/2 := by
  obtain ⟨tp,ts⟩ := T.tb i
  cases o <;> simp [height,offset,lane,hit] <;>
    split <;> rw [abs_le] <;> constructor <;> linarith

lemma tag_bound {o i} (hx : g.Tag o i x) (f : w.Face) :
    X.Conf mainPage x
      ⟨(lens ε).dir f, f.val.f (tick o)/N n + η/N n⟩ := by
  refine Spot.bound hx (fun z hr hk => ?_)
  have ep := g.ep
  have he : 0 ≤ η := by linarith [g.es]
  have np := N_rpos g.np
  have interval {z s : ℝ}
      (hz : z ∈ Set.Icc ((s-20*T.θ)*step ε n) ((s+20*T.θ)*step ε n)) :
      (s-20*T.θ)*ε ≤ (N n)*z ∧ (N n)*z ≤ (s+20*T.θ)*ε := by
    simpa only [step, ← mul_div_assoc, Set.mem_Icc, div_le_iff₀' np, le_div_iff₀' np] using hz
  suffices ‖(N n : ℝ) • (lens ε).coord z - tick o‖ ≤ η by
    have b := (f.val.bound _).trans this
    rw [map_sub,map_smul,smul_eq_mul] at b
    dsimp
    rw [Frame.dir_apply, ← add_div, le_div_iff₀' np]
    linarith
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg he]
  constructor
  · obtain ⟨l,r⟩ := interval hr
    simp only [Prod.fst_sub,Prod.smul_fst,Frame.fst,tick_fst,smul_eq_mul,sub_zero,
      Real.norm_eq_abs,abs_le]
    have hn : 0 ≤ T.s i - 20*T.θ := by linarith [(T.sb i).1,g.ts]
    have hu : T.s i + 20*T.θ ≤ 10 := by linarith [(T.sb i).2,g.ts]
    exact ⟨(neg_nonpos.mpr he).trans ((mul_nonneg hn ep.le).trans l),
      r.trans ((mul_le_mul_of_nonneg_right hu ep.le).trans g.es)⟩
  intro k
  obtain ⟨l,r⟩ := interval (hk k)
  obtain ⟨lo,hi⟩ := abs_le.mp (g.hit_close o i k)
  simp only [Prod.snd_sub,Prod.smul_snd,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    lens_val g.ep, ← mul_div_assoc, Real.norm_eq_abs, abs_le]
  rw [le_sub_iff_add_le, le_div_iff₀ ep, sub_le_iff_le_add, div_le_iff₀ ep]
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith [T.tiny]) ep.le) l,
    r.trans (mul_le_mul_of_nonneg_right (by linarith [T.tiny]) ep.le)⟩

end Pattern

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
