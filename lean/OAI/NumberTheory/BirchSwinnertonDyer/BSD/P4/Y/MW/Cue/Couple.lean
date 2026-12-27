module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Frame.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Cue.Trim

/-!
# Rectangle coupling

Match masks across grids, using both spectral subspaces
from the tight packet construction.
With the other parameters fixed, the bound in `rectangles` is inversely
proportional to the block radius.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Cue

open Common Module Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Frame Masks

/-- Quadratic Gaussian exponent after trimming by
`H * sqrt (1 + w/u)` pixels, and worst-case rate `L`
for the echo. Choose H so the resulting correction
has suppression `4 * (u+w)`. -/
private theorem choose_margin (a b L : ℝ)
    (ha : 0 < a) (hb : 4 ≤ b) (hL : 0 < L) :
    ∃ H : ℝ, 2*b ≤ H ∧ 1 + 2*Real.log b + L + 4 ≤ a * (H/2)^2 := by
  let y := 1 + 2*Real.log b + L + 4
  have hy : 0 ≤ y := by
    have := Real.log_nonneg (by linarith : 1 ≤ b)
    dsimp [y]
    positivity
  let r := Real.sqrt (y/a)
  refine ⟨2 * max b r, by gcongr; exact le_max_left .., ?_⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_comm a, ← div_le_iff₀ ha]
  calc
    _ = r^2 := (Real.sq_sqrt (div_nonneg hy ha.le)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right ..) _

private theorem rate {a b L k m u w D H W ε : ℝ} (S : ℕ)
    (hb : 4 ≤ b) (hL : 0 < L) (hk : 0 ≤ k) (hm : 0 < m)
    (hu : 0 < u) (hw : 0 ≤ w) (he : 0 < ε)
    (margin : 1 + 2*Real.log b + L + 4 ≤ a * (H/2)^2)
    (hW : W = H * Real.sqrt (1+w/u))
    (hs : 2*(S : ℝ) = k*u) (hD : D = m^2 * (k*u))
    (poly : D^4 ≤ Real.exp (k*u)) :
    Real.exp (k*u*L) * (D^4 * Real.exp (-a * D * (W/m/2)^2) * (b^4)^S)
      ≤ Real.exp (k * (-(4*(u+w)) + ε)) := by
  have footprint : -a * D * (W/m/2)^2 = -(a * (H/2)^2) * (k*(u+w)) := by
    rw [hD, hW, div_pow, div_pow, mul_pow H, Real.sq_sqrt (by positivity)]
    field_simp
  have cost : (b^4)^S = Real.exp (2*Real.log b * (k*u)) := by
    rw [← hs, show 2*Real.log b * (2*S) = S * (4 * Real.log b) by ring, Real.exp_nat_mul]
    rw [show (4:ℝ) = (↑(4:ℕ)) by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [footprint, cost]
  have log := Real.log_nonneg (by linarith : 1 ≤ b)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right poly (Real.exp_pos _).le) (Real.exp_pos _).le)
      (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_right margin (by positivity : 0 ≤ k*(u+w))
  have h₂ : 0 ≤ (1 + 2*Real.log b + L)*(k*w) := by positivity
  linarith only [h₁,h₂,mul_nonneg hk he.le]

variable {M : Dyad}

private abbrev N (g : Pipe M) (u : ℚ) (k : ℕ) :=
  M.m^2 * g.S u k

/-- Harmless scale constraints enough for the geometry and rate estimates. -/
private structure Large (g : Pipe M) (u : ℚ) (ε : ℝ) (k : ℕ) : Prop where
  scale : 2*(g.S u k : ℝ) = k*(u : ℝ)
  degree : 2*(N g u k : ℝ) = (M.m : ℝ)^2 * (k * (u : ℝ))
  pos : 0 < N g u k
  error : 1 ≤ ε * (2 * (N g u k : ℝ))
  poly : (2 * (N g u k : ℝ))^4 ≤ Real.exp (k*(u : ℝ))

private theorem large (g : Pipe M) {u : ℚ} (hu : 0 < u) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Large g u ε (Nat.factorial n) := by
  let f (n : ℕ) := 2 * (g.S u n.factorial : ℝ)
  let m := (M.m : ℝ)^2
  have := M.m_pos
  have mf : 0 < m := by unfold m; positivity
  have tend : Tendsto f atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (g.tendsto_S hu)).const_mul_atTop (by norm_num)
  have pol := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp tend).const_mul (m^4)
  have err := ((tend.const_mul_atTop mf).const_mul_atTop he).eventually (eventually_ge_atTop 1)
  filter_upwards [g.eventual_S hu, err, pol.eventually (ge_mem_nhds (by simp : m^4*0 < 1)),
    (g.tendsto_S hu).eventually (eventually_gt_atTop 0)] with n hn he hp hpos
  change f n = _ at hn
  have deg : 2 * (N g u n.factorial : ℝ) = m * f n := by
    dsimp [N, m, f]; push_cast; ring
  refine ⟨hn, hn ▸ deg, mul_pos (by positivity) hpos, deg.symm ▸ he, ?_⟩
  rw [deg, ← hn, mul_pow, ← div_le_one (Real.exp_pos _), div_eq_mul_inv,
    ← Real.exp_neg, mul_assoc]
  exact hp

/-- Points whose label yields the chosen bit. -/
private def Pixel (M : Dyad) (R : ℕ) (q : (κ → ℕ) → Bool) (η : Bool) (x : T ℂ) : Prop :=
  ∃ v : Box, ‖v‖ ≤ 4 ∧ ∃ l : Cell M.m, x = center v l ∧ q (block R l) = η

/-- `f` is an available fraction of centers staying far from all points `P`. -/
private def Area (M : Dyad) (z : T ℂ) (W f : ℝ) (P : T ℂ → Prop) : Prop :=
  ∀ d : ℕ, 0 < d → M.m ∣ d →
    ∃ s : Finset (ntors (T ℂ) d), (s.card : ℝ) = f * (d : ℝ)^2 ∧
      ∀ t ∈ s, ∀ x, P x → W ≤ M.m * rad (x-(z+t))

private theorem area (M : Dyad) (z : T ℂ) {W : ℝ} (hW : 1 ≤ W)
    (R : ℕ) (hR : 0 < R) (q : (κ → ℕ) → Bool) :
    ∃ f : Bool → ℝ, 1 - 56*W/R ≤ f false + f true ∧
      ∀ η, Area M z W (f η) (Pixel M R q η) := by
  obtain ⟨f,low,find⟩ := trim roll
    (fun v => by
      rw [roll_eq_zero]
      constructor
      · rintro ⟨b,rfl⟩ i; exact ⟨_,rfl⟩
      · intro h; choose b hb using h; exact ⟨b,funext hb⟩)
    card_κ rad
    (fun x => by obtain ⟨v,h,h'⟩ := exists_min x; exact ⟨_,h,h'.le⟩)
    M.m_pos hR q W hW
  refine ⟨f,low,fun η d hd dvd => ?_⟩
  have size := torsion_size d hd
  have : Finite (ntors (T ℂ) d) := Nat.finite_of_card_ne_zero (by rw [size]; positivity)
  let := Fintype.ofFinite (ntors (T ℂ) d)
  obtain ⟨s,card,far⟩ := find η z (ntors (T ℂ) d) (by
    intro x hx
    obtain ⟨k,hk⟩ := dvd
    rw [ntors.mem_iff, hk, mul_comm, mul_smul, hx, smul_zero])
  refine ⟨s,by rwa [← Nat.card_eq_fintype_card, size, Nat.cast_pow] at card, ?_⟩
  rintro t ht x ⟨v,hv,l,rfl,bit⟩
  apply far t ht _ l bit
  exact ⟨_,rfl,fun i => by
    rw [mul_div_cancel₀ _ (by exact_mod_cast M.m_pos.ne'), add_sub_cancel_left]
    exact (norm_le_pi_norm v i).trans hv⟩

/-- Perturb from the grid point to any point of its disc. -/
private theorem clearance {x y : T ℂ} {D : Bud ℂ} {W b : ℝ}
    (hb : 0 ≤ b) (hW : 2*b ≤ W)
    (disc : D.Draft M b) (far : W ≤ M.m * rad (x-y)) (t : ℂ) (ht : ‖t‖ ≤ 1) :
    W / M.m / 2 ≤ rad (D.put t + x - y) := by
  have hm : 0 < (M.m : ℝ) := by exact_mod_cast M.m_pos
  have h : W ≤ b + M.m * rad (D.put t + x - y) := by
    apply (far.trans (mul_le_mul_of_nonneg_left (rad_triangle x (D.put t + x) y) hm.le)).trans
    rw [mul_add, rad_sub_comm x, add_sub_cancel_right]
    exact add_le_add ((disc.rad_hi _ ht).trans (mul_le_of_le_one_right hb ht)) le_rfl
  rw [div_right_comm, div_le_iff₀ hm]
  linarith only [h,hW]

private theorem space
    {z : T ℂ} {P : T ℂ → Prop} {f b a W ε : ℝ} (frame : Packet z a)
    (area : Area M z W f P) (hb : 4 ≤ b) (hW : 2*b ≤ W)
    {D : Bud ℂ} (disc : D.Draft M b) {u : ℚ} {k : ℕ} {g : Pipe M} {e : Ω →+* ℂ}
    (large : Large g u ε k) (l : g.Lens e b (g.S u k)) :
    ∃ U : Submodule ℂ (Col g.P (M.width u) k → ℂ),
      DimGE U (f-ε) ∧
      ∀ h ∈ U, ‖h‖ ≤ 1 →
        ∀ x, P x → ∀ t, ‖t‖ ≤ 1 →
          sz (l.view h) (D.put t + x) ≤
            let d := 2 * (N g u k : ℝ)
            d^4 * Real.exp (-a * d * (W/M.m/2)^2) * (b^4)^(g.S u k) := by
  let n := N g u k
  have n0 : 0 < n := large.pos
  have div : M.m ∣ n := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  obtain ⟨s,size,far⟩ := area (2*n) (by positivity) (dvd_mul_of_dvd_right div _)
  have dvd : 4 ∣ n := dvd_trans (by decide : 4 ∣ 16) (M.sixteen_dvd.trans div)
  obtain ⟨V,dim,bound⟩ := frame _ n0 dvd s
  refine ⟨V.map l.view.symm.toLinearMap, ?_, ?_⟩
  · have card : Fintype.card (Col g.P (M.width u) k) = 2*n :=
      (finrank_pi ℂ).symm.trans (l.view.finrank_eq.trans (finrank_V ℂ n0))
    rw [DimGE, card, l.view.symm.finrank_map_eq, Nat.cast_mul, Nat.cast_ofNat]
    have low : f * (2*(n:ℝ)) ≤ finrank ℂ V + 1 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (n : ℝ))
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, mul_left_comm, ← sq, ← size]
      exact_mod_cast dim
    rw [sub_mul]
    exact sub_le_iff_le_add.mpr (low.trans (add_le_add le_rfl large.error))
  · intro h hh hu x hx t ht
    have mem : l.view h ∈ V := by
      obtain ⟨v,hv,rfl⟩ := hh
      rwa [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    have b0 : 0 ≤ b := by linarith
    have w0 : 0 ≤ W := by linarith
    exact bound _ mem _
      (fun y => (l.forward h y).trans (mul_le_of_le_one_right (by positivity) hu))
      _ _ (by positivity)
      (fun i hi => clearance b0 hW disc (far _ hi _ hx) t ht)

private theorem suppress
    {z : T ℂ} {P : T ℂ → Prop} {f b a W H L w : ℝ}
    {D : Bud ℂ} {u : ℚ} {g : Pipe M} {e : Ω →+* ℂ}
    (frame : Packet z a) (hb : 4 ≤ b) (hL : 0 < L)
    (margin : 1 + 2*Real.log b + L + 4 ≤ a * (H/2)^2)
    (hu : 0 < u) (hw : 0 ≤ w)
    (hW : 2*b ≤ W) (width : W = H * Real.sqrt (1+w/u))
    (key : g.Keyed) (disc : D.Draft M b)
    {I I' : Type} {G : Grid M Ω I} {G' : Grid M Ω I'}
    (echo : ∀ᶠ n in atTop, g.Echo D b L e G u (Nat.factorial n))
    (echo' : ∀ᶠ n in atTop, g.Echo D b L e G' u (Nat.factorial n))
    (area : Area M z W f P)
    {A : Set I} {A' : Set I'}
    (hp : ∀ i ∈ A, P ((G.map e).p i))
    (hp' : ∀ i ∈ A', P ((G'.map e).p i)) :
    (g.table u G).Suppressed (g.table u G') e (4*(u+w)) 2 A A' (1-f) := by
  intro ε he
  filter_upwards [large g hu he,
    (g.tendsto_S hu).eventually (key.lens e disc.one_lt disc.cap),
    echo, echo'] with n large hl echo echo'
  obtain ⟨l⟩ := hl
  obtain ⟨U,dim,bound⟩ := space frame area hb hW disc large l
  refine ⟨U, by rwa [sub_sub_cancel], fun h hh h1 => ?_⟩
  have pos : 0 < (u : ℝ) := by exact_mod_cast hu
  have b0 : 0 ≤ b := by linarith
  let k := n.factorial
  have small {J : Type} {F : Grid M Ω J} (echo : g.Echo D b L e F u k)
      (i : J) (p : P ((F.map e).p i)) :
      (g.table u F).SmallJet e k (4*(u+w)) ε i (u*2) h := by
    obtain ⟨v,norm,jet⟩ := echo l i h (u*2) (by linarith) 1 zero_lt_one le_rfl _
      (by positivity) (bound h hh h1 _ p)
    rw [one_pow, div_one] at norm
    exact ⟨v, norm.trans (rate _ hb hL (by positivity) (by exact_mod_cast M.m_pos)
      pos hw he margin width large.scale large.degree large.poly), jet⟩
  exact ⟨fun i hi => small echo i (hp i hi), fun i hi => small echo' i (hp' i hi)⟩

/-- Read the mask in period coordinates `(l + v)/m` with
shift bounded by four. The bit is any function `q` of the pair of
block labels. -/
@[expose] def Blocks {I : Type} (G : Grid M ℂ I) (R : ℕ)
    (q : (κ → ℕ) → Bool) (A : Set I) : Prop :=
  ∃ v : Box, ‖v‖ ≤ 4 ∧ G.Shade {l | q (fun j => (l j).val / R)} v A

private theorem split {I : Type} {G : Grid M ℂ I} {R : ℕ} {q} {A}
    (h : Blocks G R q A) :
    (∀ i ∈ A, Pixel M R q true (G.p i)) ∧ (∀ i ∈ Aᶜ, Pixel M R q false (G.p i)) := by
  obtain ⟨v,hv,shade⟩ := h
  constructor
  · intro i hi
    obtain ⟨l,e,s⟩ := shade i
    exact ⟨v,hv,l,e,s.mp hi⟩
  · intro i hi
    obtain ⟨l,e,s⟩ := shade i
    exact ⟨v,hv,l,e,Bool.eq_false_iff.mpr (fun h => hi (s.mpr h))⟩

theorem rectangles (air : Airborne) (echoes : Echoes) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M} (g : Pipe M), g.Keyed →
      ∀ (e : Ω →+* ℂ) {I I' : Type} (G : Grid M Ω I) (G' : Grid M Ω I')
      {u : ℚ}, 0 < u →
      ∀ {R}, 0 < R → ∀ {q A A'},
        Blocks (G.map e) R q A → Blocks (G'.map e) R q A' →
        ∀ {d c}, 0 ≤ d → 0 ≤ c →
          (g.table u G).CoupledOver (g.table u G') e A A' d c
            (C * Real.sqrt (1 + (d+2*c)/u) / R) := by
  obtain ⟨polar,b,hb,discs⟩ := air
  obtain ⟨z,a,ha,frame⟩ := packets polar
  obtain ⟨L,hL,echo⟩ := echoes b hb
  obtain ⟨H,hH,margin⟩ := choose_margin a b L ha hb hL
  refine ⟨56*H, by linarith, ?_⟩
  intro M g key e I I' G G' u hu R hR q A A' bG bG' d c hd hc
  let w := d+2*c
  have hw : 0 ≤ w := by unfold w; positivity
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  let W := H * Real.sqrt (1+w/u)
  have hW : 2*b ≤ W :=
    hH.trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))))
  obtain ⟨f,low,areas⟩ := area M z (by linarith : 1 ≤ W) R hR q
  obtain ⟨D,disc⟩ := discs M
  have := G.finite
  have := G'.finite
  let := Fintype.ofFinite I
  let := Fintype.ofFinite I'
  have echo₁ := echo D disc g e G hu
  have echo₂ := echo D disc g e G' hu
  obtain ⟨p₁,p₂⟩ := split bG
  obtain ⟨p₁',p₂'⟩ := split bG'
  refine ⟨4*(u+w), by positivity, 2, by norm_num, ?_, 1-f true, 1-f false, ?_,
    suppress frame hb hL margin hu hw hW rfl key disc echo₁ echo₂ (areas true) p₁ p₁',
    suppress frame hb hL margin hu hw hW rfl key disc echo₁ echo₂ (areas false) p₂ p₂'⟩
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    change w < _
    linarith only [hw,hu']
  · rw [mul_assoc (56 : ℝ)]
    change _ ≤ 1 + 56*W/R
    linarith only [low]

private theorem digit {I : Type} {G : Grid M ℂ I} {j : κ} {h : ℕ} {A : Set I}
    (d : G.Digit j h A) : Blocks G (2^h) (fun l => (l j).testBit 0) A := by
  simpa only [Blocks, Grid.Digit, Nat.testBit_div_two_pow, zero_add] using d

/-- Digit masks are rectangle masks: use blocks of length `2^h`. -/
theorem cue : Airborne → Echoes → Cued := by
  intro air echoes
  obtain ⟨C,hC,couple⟩ := rectangles air echoes
  refine ⟨C,hC,?_⟩
  intro M g key e I _ G G' u hu j h A A' b b' d c hd hc
  simpa only [loss, Nat.cast_pow, Nat.cast_ofNat] using
    couple g key e G G' hu (by positivity) (digit b) (digit b') hd hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Cue
