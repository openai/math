module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Pocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ToneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDetuneSlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneLinearAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Singular correction solver from local estimates

We connect the pocket construction to actual Jacobi solving on the
punctured outer face.

* How to wash out the singularity: any sufficiently good local solution
  near zero can be extended to a global one with the same corner up to
  a constant. Uses the regular solver (Echo).
* Local calculus of the Jacobi operator on pocket fields, by splicing.
* The pocket fixed point argument and error propagation. Except for
  the local EE estimates (`Tests`), this finishes the solver.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

open Wave Wave.Lab Echo Hear Tip Kin Matrix

section

variable [Request] [Design] [Block] [Loom]

variable {X R : Type} [Reps X R] {S : Scope X} {a : X} {j i v w : ℝ}
  {g f h : X → LabTen}

lemma k_big (s : S.Valid j) : 100 ≤ S.F.k := by
  price [s.family.lower]

lemma ample (s : S.Valid j) : 10 ^ 71 * S.F.k ≤ high S.F.k := by
  price [s.ceiling, s.family.lower]

lemma reserve_high (s : S.Valid j) : reserve S.F.k ≤ high S.F.k := by
  unfold reserve toll
  linarith only [k_big s, ample s]

lemma high_big (s : S.Valid j) : 100 < high S.F.k := by
  linarith only [k_big s, ample s]

lemma two_toll (s : S.Valid j) : 2 * toll S.F.k ≤ high S.F.k := by
  unfold toll
  linarith only [k_big s, ample s]

lemma toll_high (s : S.Valid j) : toll S.F.k ≤ high S.F.k := by
  linarith only [two_toll s, high_big s]

namespace Base

variable (G : Base S j g)
include G

lemma strike : S.Strike j :=
  ⟨G.toValid, fun a ha => (G.fast a ha).mono (reserve_high G.toValid)⟩

lemma positive : 0 < high S.F.k := lt_trans (by norm_num) (high_big G.toValid)

variable [ToneTheory]

lemma T : S.Tones 0 j := G.strike.tones (.inr rfl)

lemma song : S.Song 0 j (high S.F.k) g :=
  G.T.master_song G.toMaster G.positive

lemma song' : S.Song 0 j (toll S.F.k) g := G.song.mono (toll_high G.toValid)

lemma key : S.OnKey 0 g := G.T.master_key G.toMaster G.positive

variable {r : K} {n m : ℕ} {x : KV 4}

lemma fit (s : ToneSpan 0 r) (ha : a ∈ S.F.dom) : FitG (S.σ a) r (g a) :=
  G.T.fit_song G.song G.key s a ha

lemma smooth (h : S.Lyric 0 j n v f) (s : ToneSpan 0 r) (ha : a ∈ S.F.dom) :
    SmoothT (f a) (shell r 1) :=
  (G.T.output h s a ha).toSmoothT

lemma wall (h : S.Lyric 0 j n v f) (ha : a ∈ S.F.dom) : SmoothT (f a) (shell 1 1) :=
  (G.smooth h (r := 1/2) (.inr ⟨rfl, by norm_num⟩) ha).mono
    fun _ hx => ⟨le_trans (by norm_num) hx.1, hx.2⟩

lemma A (k : S.Hold 0 j n v g h) (hn : n ≤ 4) :
    S.Lyric 0 j (n+2) (v-S.bend) (S.linRes g h) := by
  simpa only [mul_zero, sub_zero] using
    G.T.linRes k hn G.song' G.key G.toMaster.onTune (le_refl 0) (by simp)

lemma B_A [DetuneTheory] (k : S.Hold 0 j n v g h) (ha : a ∈ S.F.dom) (θ)
    (hx : x ∈ fieldSet 0) : S.divB g (S.linRes g h) a θ x = 0 := by
  obtain ⟨r,s,u⟩ := G.T.span hx
  exact DetuneTheory.div_linRes (G.fit s ha) (G.T.fit_line k.toLine s a ha)
    (G.vac a ha).clean (k.clean a ha) θ x u ((G.vac a ha).res θ x hx.2.2)

variable [LinearTheory]

lemma mom_add (hf : S.Lyric 0 j n v f) (hh : S.Lyric 0 j m w h) (ha : a ∈ S.F.dom) :
    S.dmom g (f+h) a = S.dmom g f a + S.dmom g h a :=
  (dmom_linear _ _).add (G.wall hf ha) (G.wall hh ha)

lemma A_add (hf : S.Lyric 0 j n v f) (hh : S.Lyric 0 j m w h) (ha : a ∈ S.F.dom)
    (θ) (hx : x ∈ fieldSet 0) :
    S.linRes g (f+h) a θ x = S.linRes g f a θ x + S.linRes g h a θ x := by
  obtain ⟨_,s,u⟩ := G.T.span hx
  exact (linRes_linear (G.fit s ha) θ u).add (G.smooth hf s ha) (G.smooth hh s ha)

lemma A_sub (hf : S.Lyric 0 j n v f) (hh : S.Lyric 0 j m w h) (ha : a ∈ S.F.dom)
    (θ) (hx : x ∈ fieldSet 0) :
    S.linRes g (f-h) a θ x = S.linRes g f a θ x - S.linRes g h a θ x := by
  obtain ⟨_,s,u⟩ := G.T.span hx
  exact (linRes_linear (G.fit s ha) θ u).sub (G.smooth hf s ha) (G.smooth hh s ha)

lemma B_sub (hf : S.Lyric 0 j n v f) (hh : S.Lyric 0 j m w h) (ha : a ∈ S.F.dom)
    (θ) (hx : x ∈ fieldSet 0) :
    S.divB g (f-h) a θ x = S.divB g f a θ x - S.divB g h a θ x := by
  obtain ⟨_,s,u⟩ := G.T.span hx
  exact (divB_linear _ _ θ u).sub (G.smooth hf s ha) (G.smooth hh s ha)

lemma B_rest [DetuneTheory] (hf : S.Lyric 0 j n v f) (k : S.Hold 0 j 0 w g h)
    (ha : a ∈ S.F.dom) (θ) (hx : x ∈ fieldSet 0) :
    S.divB g (f-S.linRes g h) a θ x = S.divB g f a θ x := by
  rw [G.B_sub hf (G.A k (by decide)) ha θ hx, G.B_A k ha θ hx, sub_zero]

end Base

/-! ### The regular return -/

variable {p : X → WallTen} {c : X → Ch}

/-- Interface for a first approximation: localized away from wall,
with exact corner. Small source error on a spot, not globally. -/
structure Pass (S : Scope X) (j v : ℝ) (g f : X → LabTen) (c : X → Ch)
    (h : X → LabTen) : Prop where
  hold : S.Hold 0 j 0 (v-10) g h
  mom (a : X) : a ∈ S.F.dom → S.dmom g h a = 0
  corner (a : X) : a ∈ S.F.dom → ∀ t y, y ∈ punctured →
    Truck.up (S.Q a) (Hear.corner (S.Q a) (h a) t y) = c a t y
  err (a : X) : a ∈ S.F.dom → ∀ {e : ℝ}, Keys S e g f c a →
    ∀ θ x, x ∈ (S.range a).spot 0 j →
      Price (e-10) (pitch 2 (f - S.linRes g h) a θ x)

section

variable [SolverOps]

/-- Feed back the new residual (cut out and extended to a regular
field through zero). -/
def rinse (j : ℝ) (s : Strip) (σ : Speed) (g f : LabTen) (p : WallTen) (h : LabTen) :
    LabTen :=
  let r := f - Lab.linRes σ.ν g h
  h + Echo.jac s σ g (fun θ x => mask s j x ^ 8 • r θ x) p

variable [SecNorm] [SolverTheory] [ToneTheory] [HearTheory] [HearMatchTheory]
  [DetuneTheory] [LinearTheory]

lemma Pass.fed (u : Pass S j v g f c h) (G : Base S j g) (src : S.Lyric 0 j 2 v f)
    (sig : S.Hymn v p) :
    Fed S j v g f p c (fun a => rinse j (S.F.strip a) (S.σ a) (g a) (f a) (p a) (h a)) := by
  let r := f - S.linRes g h
  let q := S.paint j r
  let k := (S.hot j).jac S.σ g q p
  change Fed S j v g f p c (h+k)
  have nb := k_big G.toValid
  have ar : S.Lyric 0 j 2 (v-10-S.bend) r :=
    G.T.sub_lyric (src.mono (by unfold Scope.bend; linarith only [nb]))
      (G.A u.hold (by decide))
  obtain ⟨sq,aq⟩ := G.T.paint_lyric ar (by decide)
  have ap : (S.hot j).Signal (v-10-S.bend-S.bend) p :=
    (sig.mono (by unfold Scope.bend; linarith only [nb])).signal_hot j
  have run := G.strike.run_hot
  have ag := G.T.master_hot (G.toMaster.mono (two_toll G.toValid))
  have pair (a) (ha : a ∈ S.F.dom) := (run.eval a ha).solver.jac_eqs
    (ag.eval a ha) (G.vac a ha) (aq.eval a ha) (ap.eval a ha)
  have vk := run.solver.jac ag G.vac aq ap
  have ok : S.Hold 0 j 0 (v-loss S.F.k) g k := by
    refine ⟨G.T.line_of_variation (vk.mono ?_) ?_, fun a ha => (pair a ha).1⟩
    · dsimp only [loss, toll, Scope.bend, Scope.hot]; linarith only [nb]
    intro a b r e
    have m := G.sync e
    exact (SolverTheory.sync (run.eval a m.left) (run.eval b m.right) m.strip m.rel).jac
      (ag.eval a m.left) (G.vac a m.left) (aq.eval a m.left) (ap.eval a m.left)
      (ag.eval b m.right) (G.vac b m.right) (aq.eval b m.right) (ap.eval b m.right)
      (G.agree e) (sq.agree e) (sig.agree e)
  refine ⟨G.T.add_hold (u.hold.mono (by unfold loss; linarith only [nb])) ok, ?_, ?_, ?_⟩
  · intro a ha
    rw [G.mom_add u.hold.toLyric ok.toLyric ha, u.mom a ha, zero_add]
    exact (pair a ha).2
  · intro a ha t
    use Truck.up (S.Q a) (k a 0 (ktx t 0))
    intro y hy
    have gr := G.range a ha
    have mh := u.hold.toLyric.field_zero.mantle.mantle a ha
    have mk := ok.toLyric.field_zero.mantle.mantle a ha
    have ak : Hear.corner (S.Q a) (k a) t y = _ :=
      mk.bulk_corner gr (vk.eval a ha).bulk t y hy
    have e : Hear.corner (S.Q a) ((h+k) a) t y =
        Hear.corner (S.Q a) (h a) t y + Hear.corner (S.Q a) (k a) t y :=
      mh.add_corner mk gr t y hy
    rw [e, ak, map_add, u.corner a ha t y hy]
  intro a ha e key θ x hx
  have small (θ y) (hy : y ∈ fieldSet 0) (l : xRat (S.F.strip a) j y ≤ 2) :
      Price (e-10) (pitch 2 r a θ y) := by
    apply u.err a ha key
    exact ⟨⟨hy.1,.inl hy.2.1⟩, (Price.ofNat 2).of_le (div_nonneg hy.1.le ((G.range a ha).b_pos _).le) l⟩
  have db : PriceT (e-10-S.bend) (S.divB g q a) := by
    refine G.T.divB_paint g ar (by decide) ha small ?_
    intro θ y hy
    dsimp only [pitch, r]
    rw [G.B_rest src u.hold ha θ hy]
    exact (key.div θ y hy).mono (by linarith only)
  have c1 : Price (e - loss S.F.k) (rhoDisk x ^ 2 • (S.linRes g k a θ x - q a θ x)) := by
    have p := (run.eval a ha).solver.jac_price
      (ag.eval a ha) (G.vac a ha) (aq.eval a ha) (ap.eval a ha) db θ x hx.2.2
    have rad : Price 0 (rhoDisk x) :=
      (Price.ofNat 2).of_le hx.1.le (HearWork.tube_radius.mp hx.2.2)
    exact ((rad.pow 2).smul p).mono (by
      dsimp only [loss, toll, Scope.bend, Scope.hot]; linarith only [nb])
  have c2 : Price (e - loss S.F.k) (rhoDisk x ^ 2 • (q a θ x - r a θ x)) := by
    dsimp only [q]
    rcases le_total 1 (xRat (S.F.strip a) j x) with l|l
    · rw [Scope.paint_eq _ _ l, sub_self, smul_zero]
      exact Price.zero
    rw [Scope.paint, smul_sub, smul_comm]
    have v := small θ x hx (l.trans (by norm_num))
    refine Price.sub (((HearWork.mask_price ..).pow 8 |>.smul v).mono ?_) (v.mono ?_) <;>
      unfold loss <;> linarith only [nb]
  have cf := c1.add c2
  rw [← smul_add, sub_add_sub_cancel] at cf
  dsimp only [pitch, Pi.sub_apply]
  rw [G.A_add u.hold.toLyric ok.toLyric ha θ hx,
    show S.linRes g h a θ x + S.linRes g k a θ x - f a θ x = S.linRes g k a θ x - r a θ x by dsimp [r]; abel]
  exact cf

end

/-! ### On the spot -/

def Agree {A : Type} (S : Scope X) (j : ℝ) (f h : X → TField A) : Prop :=
  ∀ ⦃a⦄, a ∈ S.F.dom → ∀ θ, Set.EqOn (f a θ) (h a θ) ((S.range a).spot 0 j)

open Filter

variable {x : KV 4}

lemma venue {r : Range} (v : r.Valid j) (hx : x ∈ r.spot 0 j) :
    r.spot 0 j ∈ nhdsZ x := by
  obtain ⟨d,h,i⟩ := HearWork.exists_size r x
  filter_upwards [disc_mem_nhdsZ (x := x) d] with _ hy
  exact (HearWork.patch_spot v hx (.inl rfl) (HearWork.via_thick v hx.1 h i hy).2).1

lemma congrMatch {ν} (θ) {f g : LabTen} (e : ∀ᶠ y in nhdsZ x, ∀ θ, f θ y = g θ y) :
    MatchAt ν θ x ν θ x f g :=
  ⟨rfl, Slide.same.mpr (e.mono fun _ hy => hy _)⟩

lemma trivialMatch {ν} (θ) (f : LabTen) : MatchAt ν θ x ν θ x f f :=
  ⟨rfl, Slide.same.mpr (EventuallyEq.refl ..)⟩

lemma Agree.matchesAt (e : Agree S j f h) (s : S.Valid j) (ha : a ∈ S.F.dom)
    (hx : x ∈ (S.range a).spot 0 j) (ν θ) :
    MatchAt ν θ x ν θ x (f a) (h a) :=
  congrMatch _ (mem_of_superset (venue (s.range a ha) hx) fun _ hy θ => e ha θ hy)

lemma Agree.A (e : Agree S j f h) (s : S.Valid j) (g) :
    Agree S j (S.linRes g f) (S.linRes g h) :=
  fun _ ha θ _ hx => ((trivialMatch ..).linRes (e.matchesAt s ha hx _ θ)).eq

lemma Agree.B (e : Agree S j f h) (s : S.Valid j) (g) :
    Agree S j (S.divB g f) (S.divB g h) :=
  fun _ ha θ _ hx => ((trivialMatch ..).divB (e.matchesAt s ha hx _ θ)).eq

/-! ### Localizing a patch -/

def clip (s : Strip) (j : ℝ) (f : LabTen) : LabTen :=
  fun θ x => (1 - mask s j x) • f θ x

def taper (S : Scope X) (j : ℝ) (f : X → LabTen) : X → LabTen :=
  fun a => clip (S.F.strip a) j (f a)

-- Common prerequisites for pocket geometry.

set_option linter.unusedSectionVars false
variable [ArcTheory] [AxK.Theory] [BridgeTheory] [HearTheory]

lemma Base.reheat (G : Base S j g) (l : j ≤ i) (u : i ≤ 15) : Base S i g :=
  { G with toValid := strong G.toValid l u }

lemma taper_agree (S : Scope X) (l : j < i) (f) : Agree S i (taper S j f) f := by
  intro a ha θ x hx
  have z : mask (S.F.strip a) j x = 0 := HearWork.mask_zero (spot_inside l hx).2
  rw [taper, clip, z, sub_zero, one_smul]

lemma parity_front (hx : x ∈ fieldSet 0) : parity x ∈ fieldSet 0 := by
  rw [fieldSet, Set.mem_ofPred_eq, HearWork.tube_radius, rinv]
  exact ⟨hx.1,hx.2.1,HearWork.tube_radius.mp hx.2.2⟩

lemma taper_zero (s : S.Valid j) (ha : a ∈ S.F.dom) (hx : x ∈ fieldSet 0)
    (n : x ∉ (S.range a).spot 0 j) (f θ) : taper S j f a θ x = 0 := by
  have m : mask (S.F.strip a) j x = 1 :=
    HearWork.outer_mask (s.range a ha) (fun p => n (spot_iff.mpr ⟨hx.1,p⟩))
      (show High _ (x-x) from sub_self x ▸ High.zero)
  rw [taper, clip, m, sub_self, zero_smul]

variable [GermTheory] [EarTheory] [ElemTheory] [Neck.NeckTheory]

lemma taper_field [ToneTheory] (G : Base S j g) (p : S.Mantle 0 j v f)
    (h : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ (S.range a).spot 0 j →
      (f a θ x).IsSymm ∧ EvenAt (f a θ) x) :
    S.Hold 0 j 0 v g (taper S j f) ∧ ∀ a ∈ S.F.dom,
      S.dmom g (taper S j f) a = 0 ∧ S.dDrive (taper S j f) a = 0 := by
  apply G.T.child
  · refine ⟨?_, fun a ha θ x hx => ?_, fun a ha => Truck.invtT_iff.mpr (fun θ x hx => ?_)⟩
    · rw [pitch_zero]
      exact Scope.FieldOK.cut G.toValid front p
    · by_cases l : x ∈ (S.range a).spot 0 j
      · exact (h a ha θ x l).1.smul _
      rw [taper_zero G.toValid ha hx l]; simp
    · unfold EvenAt
      by_cases l : x ∈ (S.range a).spot 0 j
      · have m : mask (S.F.strip a) j (parity x) = mask (S.F.strip a) j x := by
          unfold mask xRat; rw [rinv]; rfl
        dsimp only [taper, clip]
        rw [m, (h a ha θ x l).2, Matrix.mul_smul, Matrix.smul_mul]
      · have n : parity x ∉ (S.range a).spot 0 j := by
          intro hx
          exact l (by simpa only [parity_parity] using parity_spot hx)
        rw [taper_zero G.toValid ha hx l, taper_zero G.toValid ha (parity_front hx) n, mul_zero, zero_mul]
  · intro a ha θ x hx e
    refine taper_zero G.toValid ha hx (fun l => ?_) f θ
    have z := (HearWork.spot_high (G.range a ha) l.2).abs_lt_mon
    rw [mon_zero] at z
    exact z.not_ge (e.trans (le_abs_self _))

/-! ### Working from the pocket -/

abbrev beach (S : Scope X) (j : ℝ) (z : X → Ch) : X → LabTen :=
  fun a => (row S j a).land (z a)

abbrev board (S : Scope X) (j : ℝ) (f : X → LabTen) : X → Ch :=
  fun a => (row S j a).fuel (f a)

abbrev dock (S : Scope X) (j i : ℝ) (z : X → Ch) : X → LabTen :=
  taper S ((j+i)/2) (beach S j z)

/-- Pocket Jacobi operator. -/
def Desk.carve (d : Desk) (σ : Speed) (g : LabTen) (z : Ch) : Ch :=
  d.fuel (Lab.linRes σ.ν g (d.land z))

abbrev A (S : Scope X) (j : ℝ) (g : X → LabTen) (z : X → Ch) : X → Ch :=
  board S j (S.linRes g (beach S j z))

lemma dock_agree (S : Scope X) (l : j < i) (z) : Agree S i (dock S j i z) (beach S j z) :=
  taper_agree S (by linarith only [l]) _

variable [ToneTheory] {z d : X → Ch}

namespace Pocket

lemma docked (p : Pocket S 0 v z) (G : Base S j g) (l : j < i) (u : i ≤ 15) :
    S.Hold 0 i 0 v g (dock S j i z) ∧
    ∀ a ∈ S.F.dom, S.dmom g (dock S j i z) a = 0 := by
  have lo : j < (j+i)/2 := by linarith only [l]
  have hi : (j+i)/2 ≤ i := by linarith only [l]
  have ok := G.reheat lo.le (hi.trans u)
  obtain ⟨k,r⟩ := taper_field ok (p.land G.toValid lo (hi.trans u))
    (fun _ ha θ _ hx => p.land_symmetries G.toValid ha θ (spot_inside lo hx))
  exact ⟨k.reheat ok.toValid front (G.reheat l.le u).heat hi, fun a ha => (r a ha).1⟩

lemma beached (p : Pocket S 0 v z) (G : Base S j g) :
    Reaches S j 0 v (beach S j z) :=
  fun _ l u => ⟨_, (p.docked G l u).1.toLyric, fun _ ha => dock_agree S l z ha⟩

lemma linRes (p : Pocket S 0 v z) (G : Base S j g) :
    Reaches S j 2 (v - S.bend) (S.linRes g (beach S j z)) := by
  intro i l u
  have k := G.reheat l.le u
  exact ⟨_, k.A (p.docked G l u).1 (by decide),
    fun _ ha => (dock_agree S l z).A k.toValid g ha⟩

lemma carved (p : Pocket S 0 v z) (G : Base S j g) (l : j < 15) :
    Pocket S (-2) (v - S.bend) (A S j g z) :=
  (p.linRes G).fuel G.toValid l

lemma rest (p : Pocket S 0 v z) (G : Base S j g) (hf : S.Lyric 0 j 2 (v-S.bend) f) :
    Reaches S j 2 (v-S.bend) (f - S.linRes g (beach S j z)) := by
  intro i l u
  have k := G.reheat l.le u
  obtain ⟨_,g,e⟩ := p.linRes G l u
  exact ⟨_, k.T.sub_lyric (reheat G.toValid l.le u hf) g,
    fun a ha θ _ hx => congrArg (_ - ·) (e a ha θ hx)⟩

variable [LinearTheory]

lemma B_rest [DetuneTheory] (p : Pocket S 0 v z) (G : Base S j g) (l : j < 15)
    (hf : S.Lyric 0 j 2 w f) (ha : a ∈ S.F.dom) (θ) (hx : x ∈ (row S j a).inside) :
    S.divB g (f-S.linRes g (beach S j z)) a θ x = S.divB g f a θ x := by
  obtain ⟨i,l,u,hx⟩ := spot_witness l hx
  have k := G.reheat l.le u.le
  have e : Agree S i (f-S.linRes g (dock S j i z)) (f-S.linRes g (beach S j z)) :=
    fun _ h θ _ hy => congrArg (_ - ·) ((dock_agree S l z).A k.toValid g h θ hy)
  rw [← e.B k.toValid g ha θ hx]
  exact k.B_rest (reheat G.toValid l.le u.le hf) (p.docked G l u.le).1 ha θ
    (spot_field (k.range a ha) hx)

/-- Linear on the pocket fiber. Allow agreement just on the bud. -/
lemma A_sub (p : Pocket S 0 v z) (q : Pocket S 0 w d) (G : Base S j g) (l : j < 15)
    {c} (e : Coincide S c (z-d)) :
    Coincide S (A S j g c) (A S j g z - A S j g d) := by
  intro a ha t y hy
  let x := (row S j a).event t y
  obtain ⟨i,l,u,hx⟩ := spot_witness l ((opened (G.range a ha)).inside t hy)
  have k := G.reheat l.le u.le
  have b := dock_agree S l z
  have r := dock_agree S l d
  have m : Agree S i (beach S j c) (dock S j i z - dock S j i d) := by
    intro a ha θ x hx
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, b ha θ hx, r ha θ hx]
    have E : c a (x 0) ((row S j a).localPt x) = _ :=
      e ha (x 0) (window (G.range a ha) l hx)
    simp only [beach, Desk.land, Desk.down, E, Pi.sub_apply, map_sub, smul_sub]
  have m₁ : S.linRes g (beach S j c) a 0 x =
      S.linRes g (beach S j z) a 0 x - S.linRes g (beach S j d) a 0 x := by
    rw [m.A k.toValid g ha 0 hx, k.A_sub (p.docked G l u.le).1.toLyric
      (q.docked G l u.le).1.toLyric ha 0 (spot_field (k.range a ha) hx),
      b.A k.toValid g ha 0 hx, r.A k.toValid g ha 0 hx]
  dsimp only [A, board, Pi.sub_apply, Desk.fuel]
  rw [m₁, map_sub, smul_sub]

end Pocket

end

section

-- Corner calculus on spots.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Block] [Loom]

variable {X R : Type} [Reps X R] {S : Scope X} {r : Range} {j i d v w : ℝ}
  {a : X} {x y : KV 4} {g f : X → LabTen} {z c : X → Ch} {p : X → WallTen}

variable [ArcTheory] [AxK.Theory] [BridgeTheory] [HearTheory]

variable [GermTheory] [EarTheory] [ElemTheory] [Neck.NeckTheory]

lemma z_price (x) : Price 0 (kZ x) := by
  rw [kZ_equation]
  refine Price.sub ((Price.ofNat 2).of_le (by positivity) ?_) Price.one
  rw [div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (rhoDisk x / 2)]

lemma z_close (hx : Price d (rhoDisk x)) : Price (d+d) (kZ x - 1) := by
  have e : kZ x - 1 = -(kZ x + 1) * ((rhoDisk x * 2⁻¹) * (rhoDisk x * 2⁻¹)) := by
    rw [kZ_equation, ← div_eq_mul_inv]
    generalize rhoDisk x / 2 = u
    field_simp
    ring
  have b := hx.mul half_price
  rw [add_zero] at b
  rw [e]
  simpa only [zero_add] using ((z_price x).add Price.one).neg.mul (b.mul b)

lemma zsq_close (hx : Price d (rhoDisk x)) : Price (d+d) (kZ x ^ 2 - 1) := by
  rw [show kZ x^2 - 1 = (kZ x + 1) * (kZ x - 1) by ring]
  simpa only [zero_add] using ((z_price x).add Price.one).mul (z_close hx)

lemma b_bill (h : r.Valid j) (t) : Price j ((table r j).scale t) := by
  have b := (ExactPrice.mon j).price.mul (HearWork.high_L h t).price
  rw [add_zero] at b
  exact b

lemma rho_bill (h : r.Valid j) (p : Price d ((table r j).ratio x)) :
    Price (d+j) (rhoDisk x) := by
  rw [← div_mul_cancel₀ (rhoDisk x) (h.b_pos (x 0)).ne']
  exact p.mul (b_bill h (x 0))

lemma z_unit (h : r.Valid j) (hx : x ∈ r.spot 0 j) : ExactPrice 0 (kZ x) :=
  ExactPrice.one.also ((z_close (rho_bill h hx.2)).high (by linarith only [h.heat.1]))

lemma zsq_close_rat (h : r.Valid j) (hx : Price d ((table r j).ratio x)) (d0 : 0 ≤ d) :
    Price d (kZ x ^ 2 - 1) :=
  (zsq_close (rho_bill h hx)).mono (by linarith only [d0,h.heat.1])

lemma inside_spot (hx : x ∈ (table r j).inside) : x ∈ r.spot 0 j :=
  spot_iff.mpr ⟨hx.1,hx.2.price⟩

lemma Reaches.neutral {n} (p : Reaches S j n v f) (s : S.Valid j) (l : j < 15)
    (ha : a ∈ S.F.dom) (θ) (hx : x ∈ (row S j a).inside) :
    f a θ x = f a 0 x := by
  obtain ⟨_,r,u,h⟩ := spot_witness l hx
  exact smul_right_injective _ (pow_ne_zero n hx.1.ne') ((p.halo s r u.le).mantle _ ha |>.neutral x h θ)

/-- Residual size transfers down. -/
lemma Reaches.unload (p : Reaches S j 2 v f) (s : S.Valid j) (l : j < 15)
    (ha : a ∈ S.F.dom)
    (u : ∀ t, BudPrice (-2) w (board S j f a t))
    (θ) (hx : x ∈ (row S j a).inside) : Price w (pitch 2 f a θ x) := by
  have v := s.range a ha
  have o := opened v
  let y := (row S j a).localPt x
  have h : Price w (srad y ^ 2 • (row S j a).fuel (f a) (x 0) y) := by
    have h := u (x 0) y (o.local_mem hx)
    rw [neg_neg, zpow_ofNat] at h
    exact h
  rw [GetFuel _ o, show (row S j a).event (x 0) y = x from o.out_in x] at h
  have b := (z_unit v (inside_spot hx)).pow 2
  have k := b.inv.price.smul h
  rw [inv_smul_smul₀ b.ne_zero] at k
  have c := (Truck.uncarry_good o.axes).price k
  rw [Truck.uncarry_carry o.axes] at c
  rw [pitch, p.neutral s l ha θ hx]
  simpa using c

lemma board_sub (S : Scope X) (j : ℝ) (f g : X → LabTen) :
    board S j (f-g) = board S j f - board S j g := by
  funext a t y
  simp only [board, Desk.fuel, Pi.sub_apply, map_sub, smul_sub]

lemma Pocket.bill (p : Pocket S 0 v z) (ha : a ∈ S.F.dom) (t) (hy : y ∈ budSet) :
    Price v (z a t y) := by
  simpa using p.pay ha t y hy

abbrev load (S : Scope X) (j : ℝ) (c : X → Ch) : X → Ch :=
  fun a => (row S j a).fit (c a)

/-- Height: agreement with the specified corner to positive order. -/
def Height (S : Scope X) (j w : ℝ) (c z : X → Ch) : Prop :=
  ∀ ⦃a⦄, a ∈ S.F.dom → ∀ t, ∀ y ∈ budSet, ∀ ⦃d⦄, Price d (srad y) →
    Price (w+d) (z a t y - load S j c a t y)

structure Ready (S : Scope X) (j v : ℝ) (g f : X → LabTen) (c z : X → Ch) : Prop where
  pocket : Pocket S 0 (v-3) z
  height : Height S j (v-3) c z
  err ⦃a : X⦄ : a ∈ S.F.dom → ∀ {e}, Keys S e g f c a →
    ∀ t, BudPrice (-2) (e-3) ((board S j f - A S j g z) a t)

lemma Height.localize (h : Height S j w c z) (s : S.Valid j)
    (cp : S.Notch v c) (ha : a ∈ S.F.dom) (hx : x ∈ (row S j a).inside)
    (p : Price d ((row S j a).ratio x)) :
    Price (w+d) ((row S j a).down (z a) 0 x - c a (x 0) (toCabin ftn (S.Q a) x)) := by
  let d := row S j a
  have o : d.Open := opened (s.range a ha)
  have m := o.local_mem hx
  have e : c a (x 0) (toCabin ftn d.Q x) = load S j c a (x 0) (d.localPt x) := by
    have b := o.cabin (x 0) (d.localPt x)
    rw [o.out_in] at b
    rw [b]
    exact reset_time ((cp.note a ha _).sta _ (scale_mem (o.pos _) m.1)) _
  change Price _ (_ - c a (x 0) (toCabin ftn d.Q x))
  rw [e]
  exact h ha _ _ m (by rwa [o.srad_in])

lemma Height.beach (h : Height S j w c z) (s : S.Valid j) (cp : S.Notch v c)
    (pz : Pocket S 0 w z) (ha : a ∈ S.F.dom) (hx : x ∈ (row S j a).inside)
    (p : Price d ((row S j a).ratio x)) (d0 : 0 ≤ d) :
    Price (w+d) (Outer.beach S j z a 0 x -
      Truck.down (S.Q a) (c a (x 0) (toCabin ftn (S.Q a) x))) := by
  have r := s.range a ha
  have t := Truck.down_good r.axes
  have bill : Price w ((row S j a).down (z a) 0 x) :=
    pz.bill ha _ ((opened r).local_mem hx)
  have b := (zsq_close_rat r p d0).smul (t.price bill)
  rw [sub_smul, one_smul, add_comm d] at b
  have e := t.price (h.localize s cp ha hx p)
  rw [map_sub] at e
  have k := b.add e
  rw [sub_add_sub_cancel] at k
  exact k

lemma ratio_mono (l : j ≤ i) (p : Price d ((table r i).ratio x)) :
    Price d ((table r j).ratio x) := by
  rw [next_ratio r i]
  rw [div_eq_mul_inv]
  exact (p.mul (ExactPrice.mon _).inv.price).mono (by linarith only [l])

variable [ToneTheory] [HearMatchTheory]

lemma Pocket.reaches (p : Pocket S 0 (v-3) z) (G : Base S j g)
    (hf : S.Lyric 0 j 2 v f) :
    Reaches S j 2 (v-3-S.bend) (f-S.linRes g (beach S j z)) :=
  p.rest G (hf.mono (by unfold Scope.bend; linarith only [k_big G.toValid]))

lemma Ready.pass (pz : Ready S j v g f c z) (G : Base S j g) (inp : Input S j v f p c)
    (l : j < i) (u : i ≤ 15) : Pass S i v g f c (dock S j i z) := by
  obtain ⟨k,m⟩ := pz.pocket.docked G l u
  have e := dock_agree S l z
  have s := (G.reheat l.le u).toValid
  refine ⟨k.mono (by linarith only), m, ?_, ?_⟩
  · intro a ha t y hy
    have r := s.range a ha
    have w : corner (S.Q a) (dock S j i z a) t y = Truck.down (S.Q a) (c a t y) := by
      apply eq_of_price
      intro q
      obtain ⟨d,d0,qd⟩ : ∃ d, 0 < d ∧ q ≤ v - 3 + d :=
        ⟨max 1 (q-(v-3)), lt_of_lt_of_le one_pos (le_max_left _ _),
          by linarith only [le_max_right (1:ℝ) (q-(v-3))]⟩
      refine (k.toLyric.field_zero.mantle.mantle a ha).test_corner r
        ((inp.notch.note a ha t).linear (Truck.down (S.Q a))) d0 t ?_ y hy
      rintro x hx rfl hp
      rw [e ha _ hx]
      exact (pz.height.beach G.toValid inp.notch pz.pocket ha (spot_inside l hx)
        (ratio_mono l.le hp.price) d0.le).mono qd
    rw [w]
    exact Truck.up_down r.axes _
  · intro a ha b key θ x hx
    have v := (pz.pocket.reaches G inp.lyric).unload G.toValid (lt_of_lt_of_le l u) ha
      (w := b-3) (by rw [board_sub]; exact pz.err ha key) θ (spot_inside l hx)
    dsimp only [pitch, Pi.sub_apply]
    rw [e.A s g ha θ hx]
    exact v.mono (by linarith only)

end

open Ext

variable [Request] [Design] [Block] [Loom]

variable {X R : Type} [Reps X R]

abbrev chopped (h : X → Ch) : X → Ch := fun a t => chop level (h a t)

/-- Difference between the frozen and actual Jacobi operators. -/
abbrev deltaA (S : Scope X) (j : ℝ) (g : X → LabTen) (h : X → Ch) : X → Ch :=
  chopped h - A S j g h

/-- The two key EE estimates.

* Difference of Jacobi operators gains. The greater the depth the
  greater the gain; except we are limited by the lapse mismatch.
* Transferring compatibility between the lab and pocket.
-/
structure Tests (S : Scope X) (j : ℝ) (g : X → LabTen) : Prop where
  diff {v h} : Pocket S 0 v h → ∀ {a}, a ∈ S.F.dom →
    ∀ {d e}, e ≤ v+d+5 → ∀ t,
    (∀ y ∈ budSet, ExactPrice d (srad y) →
      Price e ((lapse (g a)-1) • h a t y)) →
    ∀ y ∈ budSet, ExactPrice d (srad y) →
      Price (e-3) (srad y ^ 2 • deltaA S j g h a t y)
  div {v f} : Reaches S j 2 v f → ∀ {a}, a ∈ S.F.dom → ∀ {e w},
    (∀ t, BudPrice (-2) w (board S j f a t)) →
    (∀ x, x ∈ (row S j a).inside → Price e (pitch 3 (S.divB g f) a 0 x)) →
    ∀ t, BudPrice (-3) (min e (w+1)) (EE.Spot.divDen level (board S j f a t))

/-! ### Positive-degree iteration -/

namespace Desk

/-- On a metric candidate h working to leading order, solve
`chop(h₊) = f - chop(c) + (chop - A)h` for a new positive-degree
piece (subject to constraints). Here f and c are expressed in
pocket coordinates. -/
def step (d : Desk) (σ : Speed) (g f : LabTen) (c h : Ch) : Ch :=
  let z := d.fit c
  fun t => z t + remedy (d.fuel f t - chop level (z t) + (chop level (h t) - d.carve σ g h t))

def spin (d : Desk) (σ : Speed) (g f : LabTen) (c : Ch) : Ch :=
  close (fun n => (d.step σ g f c)^[n] 0)

end Desk

/-- Parameters for the iteration. -/
structure Run (S : Scope X) (j v : ℝ) (g f : X → LabTen)
    (p : X → WallTen) (c : X → Ch) : Prop where
  G : Base S j g
  src : Input S j v f p c
  room : j < 15
  tests : Tests S j g

variable {S : Scope X} {j v w : ℝ} {g f : X → LabTen} {p : X → WallTen} {c : X → Ch}

namespace Run

variable (r : Run S j v g f p c)

abbrev seat (_ : Run S j v g f p c) := load S j c

abbrev fare (_ : Run S j v g f p c) := board S j f

def parcel (h : X → Ch) :=
  r.fare - chopped r.seat + deltaA S j g h

abbrev next (h : X → Ch) :=
  r.seat + fun a t => remedy (r.parcel h a t)

abbrev goal (_ : Run S j v g f p c) : X → Ch :=
  fun a => (row S j a).spin (S.σ a) (g a) (f a) (c a)

/-- Fixed point in the class. -/
structure Fixed (h : X → Ch) : Prop where
  pocket : Pocket S 0 (v-3) h
  equation : Coincide S h (r.next h)

end Run

-- Common pocket hypotheses for iteration.

set_option linter.unusedSectionVars false

variable [ArcTheory] [AxK.Theory] [BridgeTheory] [HearTheory]
  [GermTheory] [EarTheory] [ElemTheory] [Neck.NeckTheory] [Neck.TateTheory]
  [ToneTheory] [HearMatchTheory] [LinearTheory]
  [Cal.ZoomTheory] [Neck.FamilyTheory] [AFTheory]

open Ext.EE.Spot Filter

variable {a : X} {y : KV 4} {h k : X → Ch}

lemma bud_hood (hy : y ∈ budSet) : budSet ∈ Cal.hood y := by
  rw [Cal.hood_zoom]
  exact mem_of_superset (discAF_mem _ 0) (budSet.disc_subset le_rfl y hy)

lemma Pocket.nice {d} (ph : Pocket S d v h) (ha : a ∈ S.F.dom)
    (t) (hy : y ∈ budSet) : Cal.niceM (h a t) y :=
  Cal.niceM_zoom.mpr ((ph.bud ha t).holAt y hy)

lemma depth (hy : y ∈ budSet) : ∃ d, 0 < d ∧ ExactPrice d (srad y) := by
  obtain ⟨d,p⟩ := exists_exact hy.1.ne'
  exact ⟨_,p.high_iff.mp hy.2,p⟩

lemma tier_nonneg (s : S.Valid j) (ha : a ∈ S.F.dom) :
    0 ≤ (S.F.plan a).p := HearWork.p_nonneg (s.range a ha)

lemma cutter : LocalLinear (chop level) := linDensity_linear ..

namespace Run

variable (r : Run S j v g f p c)
include r

lemma seated : Pocket S 0 v r.seat := r.src.fit r.G.toValid

lemma loaded : Pocket S (-2) v r.fare :=
  (reachable r.G.toValid r.src.lyric).fuel r.G.toValid r.room

lemma lap (ha : a ∈ S.F.dom) : Price 100 (lapse (g a)-1) :=
  (r.G.lapse.item.price _ ha).mono (high_big r.G.toValid).le

lemma gain (ph : Pocket S 0 w h) : Pocket S (-2) (w+1) (deltaA S j g h) := by
  have a := ph.chopped r.G.toValid
  have b := ph.carved r.G r.room
  refine ((a.mono (min_le_left ..)).sub (b.mono (min_le_right ..))).reprice ?_
  intro a ha t y hy
  obtain ⟨d,d0,dy⟩ := depth hy
  rw [neg_neg, zpow_ofNat]
  have b := r.tests.diff ph ha (show w+4 ≤ w+d+5 by linarith only [d0]) t
    (fun _ hy _ => ((r.lap ha).smul (ph.bill ha t hy)).mono (by linarith only)) y hy dy
  exact b.mono (by linarith only)

lemma wrapped (ph : Pocket S 0 (v-3) h) : Pocket S (-2) (v-3) (r.parcel h) :=
  ((r.loaded.mono (by linarith only)).sub ((r.seated.chopped r.G.toValid).mono
    (by linarith only))).add ((r.gain ph).mono (by linarith only))

lemma advance (ph : Pocket S 0 (v-3) h) : Pocket S 0 (v-3) (r.next h) :=
  (r.seated.mono (by linarith only)).add ((r.wrapped ph).cured r.G.toValid)

lemma lip (ph : Pocket S 0 (v-3) h) (pk : Pocket S 0 (v-3) k)
    (d : Budget S 0 w (h-k)) : Budget S 0 (w+1) (r.next h - r.next k) := by
  have p := r.gain ((ph.sub pk).reprice d)
  intro a ha t
  have e : Set.EqOn (deltaA S j g (h-k) a t) (r.parcel h a t - r.parcel k a t) budSet := by
    intro y hy
    have eA : A S j g (h-k) a t y = A S j g h a t y - A S j g k a t y :=
      ph.A_sub pk r.G r.room (fun _ _ _ => fun _ _ => rfl) ha t hy
    have eC : chopped (h-k) a t y = chopped h a t y - chopped k a t y :=
      cutter.sub (ph.nice ha t hy) (pk.nice ha t hy)
    dsimp only [parcel, deltaA, Pi.sub_apply, Pi.add_apply]
    rw [eA, eC]
    abel
  have rem := remedies (tier_nonneg r.G.toValid ha)
  dsimp only [next, Pi.sub_apply, Pi.add_apply]
  rw [add_sub_add_left_eq_sub, ← rem.sub ((r.wrapped ph).ten ha t) ((r.wrapped pk).ten ha t),
    ← rem.congr (p.ten ha t) e]
  exact rem.price (p.ten ha t) (p.pay ha t)

lemma fixed : r.Fixed r.goal := by
  let u (n : ℕ) (a : X) := ((row S j a).step (S.σ a) (g a) (f a) (c a))^[n] 0
  have nxt (n) : u (n+1) = r.next (u n) := by
    funext a
    exact Function.iterate_succ_apply' _ _ _
  have P (n) : Pocket S 0 (v-3) (u n) := by
    induction n with
    | zero => exact .zero
    | succ n ih => rw [nxt]; exact r.advance ih
  have D (n : ℕ) : Budget S 0 (v-3+n) (u (n+1) - u n) := by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]; exact ((P _).sub (P _)).pay
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, nxt (n+1)]
      simpa only [← nxt] using r.lip (P _) (P _) ih
  obtain ⟨P',d⟩ := Pocket.complete r.G.toValid P (v-3) D
  refine ⟨P', ?_⟩
  intro a ha t y hy
  apply eq_of_price
  intro q
  obtain ⟨n,hn⟩ := exists_nat_gt (q-(v-3))
  have b := d (n+1) ha t y hy
  have m := (r.lip P' (P n) (d n)) ha t y hy
  simp only [neg_zero, zpow_zero, one_smul, Pi.sub_apply, ← nxt] at b m
  exact Price.sub_trans (b.mono (by push_cast; linarith only [hn])) (m.sub_symm.mono (by linarith only [hn]))

end Run

/-! ### The corner test -/

variable {d e : ℝ}

lemma bud_depth {p : ℝ} (hp : 0 ≤ p) {k : ℤ} {z : Inn} (u : Bud p k z)
    (b : BudPrice k v z) (hy : y ∈ budSet) (dy : Price d (srad y)) :
    Price (v+d) (srad y ^ (-k) • (z y - Bud.root k z y)) := by
  have t := dy.smul (u.price_remainder hp b y hy)
  rw [smul_smul, ← zpow_one_add₀ hy.1.ne', show 1 + -(k+1) = -k by omega] at t
  rw [add_comm]; exact t

lemma Run.deep (r : Run S j v g f p c) (ha : a ∈ S.F.dom)
    (key : Keys S e g f c a) (d0 : 0 ≤ d) (l : e ≤ v + d)
    (t) (hy : y ∈ budSet) (dy : Price d (srad y)) :
    Price e (srad y ^ 2 • (r.fare a t y - chopped r.seat a t y)) := by
  have h := r.G.range a ha
  let D := row S j a
  have o : D.Open := opened h
  let x := D.event t y
  let b := D.scale t / ftn
  let z := b • y
  let L := Truck.carry (S.Q a)
  let u := pitch 2 f a
  let k := corner (S.Q a) u t
  have hz : z ∈ punctured := scale_mem (o.pos t) hy.1
  have hx := event_spot h t hy
  have dx : Price d (D.ratio x) := (o.ratio t y).symm ▸ dy
  have m := r.src.lyric.field.mantle
  have ca : Price e (u 0 x - k z) := by
    have ck : Note (S.F.plan a).p 0 k := (m.notch r.G.toValid).note a ha t
    have t' : Price e (u 0 x - k (toCabin ftn D.Q x)) :=
      ((m.mantle a ha).gain h 0 x hx dx).mono l
    have eq : toCabin ftn D.Q x = ktx (t/ftn) (ksp z) := o.cabin t y
    rwa [eq, reset_time (ck.sta z hz)] at t'
  have bill : Price v (L (u 0 x)) :=
    (Truck.carry_good h.axes).price (HearWork.mantle_price (m.mantle a ha) 0 hx)
  rw [smul_sub]
  refine Price.sub_trans (b := L (k z)) ?_ ?_
  · rw [show _ • _ = kZ x ^ 2 • L (u 0 x) from GetFuel _ o (f a) t y]
    have t' := (zsq_close_rat h dx d0).smul bill
    rw [sub_smul, one_smul, add_comm] at t'
    apply Price.sub_trans (t'.mono l)
    rw [← map_sub]
    exact (Truck.carry_good h.axes).price ca
  · have m : chopped r.seat a t y = b ^ 2 • chop level (c a t) z :=
      chop_scale ((r.src.chord ha t).toNote.holAt z hz)
    have rz : srad z = srad y * b := (srad_scale (o.pos t).le y).trans (mul_comm ..)
    rw [m, smul_smul, ← mul_pow, ← rz]
    exact (key.corner t z hz).sub_symm

namespace Run.Fixed

variable {r : Run S j v g f p c} (u : r.Fixed h)
include u

lemma height : Height S j (v-3) c h := by
  intro a ha t y hy d dy
  have p := r.wrapped u.pocket
  have w := p.cured r.G.toValid
  have hp := tier_nonneg r.G.toValid ha
  let add := remedy (r.parcel h a t)
  have eq : h a t y = load S j c a t y + add y := u.equation ha t hy
  rw [eq, add_sub_cancel_left]
  have z : Bud.root 0 add y = 0 := (remedies hp).corner (p.ten ha t) hy.1
  have q := bud_depth (z := add) hp (w.bud ha t) (w.pay ha t) hy dy
  simpa only [z, sub_zero, neg_zero, zpow_zero, one_smul] using q

lemma lapse_test (ha : a ∈ S.F.dom) (key : Keys S e g f c a) (l : e ≤ v-3+d)
    (t) (hy : y ∈ budSet) (dy : Price d (srad y)) :
    Price e ((lapse (g a)-1) • h a t y) := by
  have m := ((r.lap ha).smul (u.height ha t y hy dy)).mono
    (show e ≤ _ by linarith only [l])
  rw [smul_sub] at m
  have k : Price e ((lapse (g a)-1) • load S j c a t y) :=
    key.lapse t _ (scale_mem ((opened (r.G.range a ha)).pos t) hy.1)
  simpa only [sub_add_cancel] using m.add k

lemma tuned (ha : a ∈ S.F.dom) (key : Keys S e g f c a) (t) :
    InTune (-2) (e-3) (Bud.root (-2) (r.parcel h a t)) := by
  have p := r.wrapped u.pocket
  have hp := tier_nonneg r.G.toValid ha
  let d := |e-v| + 10
  have d0 : 0 < d := by unfold d; positivity
  have l : e ≤ v - 3 + d := by unfold d; linarith only [le_abs_self (e-v)]
  apply ((p.bud ha t).note_root hp).sentinel d
  intro y hy dy
  have by' : y ∈ budSet := ⟨hy, dy.high_iff.mpr d0⟩
  have w := bud_depth hp (p.bud ha t) (p.pay ha t) by' dy.price
  have b : Price (e-3) (srad y ^ 2 • r.parcel h a t y) := by
    change Price _ (srad y ^ 2 • ((r.fare a t y - chopped r.seat a t y) + deltaA S j g h a t y))
    rw [smul_add]
    apply Price.add
    · exact (r.deep ha key d0.le (by linarith only [l]) t by' dy.price).mono (by linarith only)
    · exact r.tests.diff u.pocket ha (by linarith only [l]) t
        (fun _ hy dy => u.lapse_test ha key l t hy dy.price) y by' dy
  rw [smul_sub, neg_neg, zpow_ofNat] at w
  rw [neg_neg, zpow_ofNat]
  simpa only [sub_sub_cancel] using b.sub (w.mono (by linarith only [l]))

/-! ### Error propagation -/

lemma defect (ha : a ∈ S.F.dom) (t) :
    Set.EqOn ((r.fare - A S j g h) a t)
      (r.parcel h a t - chop level (remedy (r.parcel h a t))) budSet := by
  intro y hy
  have m := (r.wrapped u.pocket).cured r.G.toValid
  have add := cutter.add (r.seated.nice ha t hy) (m.nice ha t hy)
  have e : chopped h a t y =
      chopped r.seat a t y + chop level (remedy (r.parcel h a t)) y :=
    Eq.trans (cutter.congr (u.pocket.nice ha t hy)
      (mem_of_superset (bud_hood hy) (fun _ hx => u.equation ha t hx))) add
  change r.fare a t y - A S j g h a t y =
    (r.fare a t y - chopped r.seat a t y + (chopped h a t y - A S j g h a t y)) -
      chop level (remedy (r.parcel h a t)) y
  rw [e]; abel

lemma reaches :
    Reaches S j 2 (v-3-S.bend) (f-S.linRes g (beach S j h)) :=
  u.pocket.reaches r.G r.src.lyric

lemma queue : Pocket S (-2) (v-3-S.bend) (r.fare - A S j g h) := by
  unfold fare A
  rw [← board_sub]
  exact u.reaches.fuel r.G.toValid r.room

variable [EE.Theory]

lemma compat (ha : a ∈ S.F.dom) (t) (hy : y ∈ budSet) :
    divDen level ((r.fare - A S j g h) a t) y = divDen level (r.parcel h a t) y := by
  let z := r.parcel h a t
  have p := r.wrapped u.pocket
  have q := p.cured r.G.toValid
  have e : divDen level (chop level (remedy z)) y = 0 :=
    Indicial.div_chop ⟨q.nice ha t hy,
      mem_of_superset (bud_hood hy) fun _ hx => q.symm ha t hx⟩
  calc
    _ = divDen level (z - chop level (remedy z)) y :=
      (divDen_linear _).congr (u.queue.nice ha t hy)
        (mem_of_superset (bud_hood hy) fun _ hx => u.defect ha t hx)
    _ = divDen level z y - divDen level (chop level (remedy z)) y :=
      (divDen_linear _).sub (p.nice ha t hy) ((q.chopped r.G.toValid).nice ha t hy)
    _ = _ := by rw [e, sub_zero]

variable [DetuneTheory]

lemma ready : Ready S j v g f c h := by
  refine ⟨u.pocket, u.height, ?_⟩
  intro a ha e key
  let P w := ∀ t, BudPrice (-2) w ((r.fare - A S j g h) a t)
  have step (w : ℝ) (hw : P w) : P (min (e-3) (w+1)) := by
    intro t
    have d : BudPrice (-3) (min e (w+1))
        (divDen level (board S j (f-S.linRes g (beach S j h)) a t)) := by
      refine r.tests.div u.reaches ha (by rw [board_sub]; exact hw) ?_ t
      intro x hx
      dsimp only [pitch]
      rw [u.pocket.B_rest r.G r.room r.src.lyric ha 0 hx]
      exact key.div 0 x (spot_field (r.G.range a ha) (inside_spot hx))
    rw [board_sub] at d
    have p : BudPrice (-3) (min (e-3) (w+1)) (divDen level (r.parcel h a t)) :=
      (d.congr (fun _ hy => u.compat ha t hy)).mono
        (min_le_min_right _ (by linarith only))
    have q := (remedies (tier_nonneg r.G.toValid ha)).error
      ((r.wrapped u.pocket).ten ha t) p ((u.tuned ha key t).mono (min_le_left ..))
    refine q.neg.congr ?_
    intro y hy
    rw [u.defect ha t hy]
    exact neg_sub ..
  let w := v-3-S.bend
  have yo (n : ℕ) : P (min (e-3) (w+n)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact fun t => (u.queue.pay ha t).mono (min_le_right ..)
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      refine fun t => (step _ ih t).mono (le_min (min_le_left ..) ?_)
      rw [← min_add_add_right]
      exact min_le_min_right _ (by linarith only)
  obtain ⟨n,hn⟩ := exists_nat_gt (e-3-w)
  have d := yo n
  rw [min_eq_left (by linarith only [hn])] at d
  exact d

end Run.Fixed

/-! ### Conclusion -/

set_option linter.unusedSectionVars true

variable [EE.Theory] [DetuneTheory] [SecNorm] [SolverOps] [SolverTheory]

theorem solver
    (h : ∀ {X R : Type} [Reps X R] {S : Scope X} {j g}, Base S j g → j < 15 → Tests S j g) :
    Feeds feed := by
  refine Classical.epsilon_spec (p := Feeds) ⟨fun j i s σ Q g f p c =>
    let d : Desk := ⟨s,Q,j⟩
    rinse i s σ g f p (clip s ((j+i)/2) (d.land (d.spin σ g f c))), ?_⟩
  intro X R _ S j i g v f p c G l u src
  have room := lt_of_lt_of_le l u
  let r : Run S j v g f p c := ⟨G,src,room,h G room⟩
  exact (r.fixed.ready.pass G src l u).fed (G.reheat l.le u)
    (reheat G.toValid l.le u src.lyric) src.hymn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer
