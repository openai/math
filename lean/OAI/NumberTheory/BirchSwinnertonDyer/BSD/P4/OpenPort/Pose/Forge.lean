module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortWave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gust
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed.Whistle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Estimate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Compass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Breeze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShutterEnds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Rank

/-!
# Spinning a spoke
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Slice P3.Vol P3.Stars

variable {P : Probe} [P.Saturated]

variable {B : Basin}

inductive Mode | L | Y

def Ticket (c : Cove B) (Y : Primary) : Mode → Type
  | .L => Place ℚ
  | .Y => PLift (Entry c.S Y)

variable {c : Cove B} {Y : Primary} {M : Mode}

namespace Ticket

def num : {M : Mode} → Ticket c Y M → ℝ
  | .L, p => Place.size p
  | .Y, _ => 0

def pond : {M : Mode} → Ticket c Y M → c.Systems (StaticCat B.R)
  | .L, p => c.pondL Y p
  | .Y, y => c.pondY ⟨Y,PLift.down y⟩

lemma keep (p : Ticket c Y M) : p.pond.KeepsTime := by
  cases M
  · exact c.keepL Y p
  · exact c.keepY ⟨Y,PLift.down p⟩

variable {I : Type} {c : I → Cove B} {u v : I → ℝ}
  {p : ∀ i, Ticket (c i) Y M}

lemma sails (hc : Cove.Control v c) (s : Sounder u v) (h : ExpLin v fun i => (p i).num) :
    Pond.Sails (weightSys _) u v (fun i => (p i).pond) := by
  cases M
  · exact hc.staticSailsL s Y (p := p) h
  · exact hc.staticSailsY s (fun i => PLift.down (p i))

lemma blows (hc : Cove.Control v c) (s : Sounder u v) (h : ExpLin v fun i => (p i).num) :
    Pond.Blows u v (fun i => (p i).pond) := by
  cases M
  · exact hc.blowsL s Y (p := p) h
  · exact hc.blowsY s (fun i => PLift.down (p i))

end Ticket

/-- A spoke for the clock dial. -/
structure Pilot (B : Basin) (Y : Primary) (M : Mode) where
  c : Cove B
  p : Ticket c Y M
  a : c.Test
  s : a.Socket
  leaf : a.Leaf s.j
  q : Aim
  timing : ∀ t ∈ a.times, t s.j - t a.center ∈ q.domain

abbrev Pilot.slot (k : Pilot B Y M) : Slot B.R.P.up :=
  ⟨k.c.domain, k.c.M, k.c.W, k.p.pond, k.p.keep, k.a, k.s, k.q, k.timing⟩

variable {I : Type} {u v : I → ℝ} {k : I → Pilot B Y M}

structure Fit (u v : I → ℝ) (k : I → Pilot B Y M) : Prop where
  sound : Sounder u v
  control : Cove.Control v (fun i => (k i).c)
  place : ExpLin v (fun i => (k i).p.num)
  test : Test.Control u v (fun i => (k i).a)
  len : Moderate u (fun i => (k i).q.r - (k i).q.l)

private lemma Fit.comp (h : Fit u v k) {J : Type} (r : J → I) : Fit (u ∘ r) (v ∘ r) (k ∘ r) :=
  ⟨h.sound.comp r, h.control.comp r, h.place.comp r, h.test.comp r, h.len.comp r⟩

private abbrev Pilot.rig (k : Pilot B Y M) : Ribbon := (B.rock (k.c.bay k.a)).prim Y 0

private abbrev Pilot.pool (k : Pilot B Y M) := ((k.c.bare Y).obj k.a).sea 0

private def Pilot.showcase : {M : Mode} → (k : Pilot B Y M) →
    (k.pool ⟶ k.pool) → (k.slot.X ⟶ k.slot.X)
  | .L, k => litLMap k.p
  | .Y, k => litYMap _ 0 0 (arch_mem_opens k.c.S)

private lemma Pilot.cut (k : Pilot B Y M) (h : k.rig.Valid B.toContext) (U : Set ℝ) :
    k.slot.cut U =
      k.showcase (h.prism.cut (k.slot.lag ⁻¹' U)) := by
  have rep := (B.rock_valid (k.c.bay k.a)).rep_prism Y (k.slot.lag ⁻¹' U) 0
  let f := (k.c.bare Y).cut k.a (k.slot.lag ⁻¹' U)
  have good := k.c.good Y k.a
  cases M
  · exact archL_eq (f := f) k.p good rep
  · exact archY_eq (f := f) _ 0 0 (arch_mem_opens k.c.S) good rep

private lemma Fit.speed (h : Fit u v k) :
    Ribbon.Speed B.toContext u v (fun i => (k i).rig) :=
  (h.test.bay.rock_speed h.sound).forPrim Y (.const _ 0)

private lemma Fit.cap (h : Fit u v k) {U : I → Set ℝ} (hu : ∀ i, (U i).OrdConnected) :
    Runs u v 0 0 (fun i => ((k i).slot.cap (U i)).mat) := by
  let S i := (k i).slot
  let e (i) : (k i).c.Step (k i).a (k i).a :=
    .cut _ ((S i).rect (hu i)).isSector
  have z := (Ticket.sails h.control h.sound h.place).edge id e h.test h.test
    (fun i => (S i).rect (hu i))
  have y := z.congr_delay (fun i => (e i).lo_same rfl) (fun i => (e i).upper_same rfl)
  exact y.map (PropCat.complexify_preserves _)

private lemma Pilot.point (k : Pilot B Y M) (h : k.rig.Valid B.toContext) (x : ℝ) :
    k.slot.cut {x} = 0 := by
  let s : Set (ℝ → ℝ) := {t | t k.s.j - t k.a.center = x}
  have hs : IsSector k.rig.star.face s :=
    (k.slot.rect (Set.ordConnected_singleton (a := x))).isSector
  have z : h.prism.cut s = 0 := by
    apply h.prism_free k.leaf.1 k.a.mem k.leaf.2 x
    intro ε hε
    have sub : s ⊆ Time.slab k.s.j k.a.center x ε := fun t (e : t _ - t _ = _) =>
      ⟨by rw [e]; linarith, by rw [e]; linarith⟩
    rw [← h.prism.inter hs (IsSector.slab k.leaf.1 k.a.mem ..), Set.inter_eq_left.mpr sub]
  rw [Pilot.cut k h]
  change k.showcase (h.prism.cut s) = _
  rw [z]
  cases M
  · exact litLMap_zero ..
  · exact litYMap_zero ..

private lemma Pilot.off (k : Pilot B Y M) (h : k.rig.Valid B.toContext)
    {u v : Set ℝ} (hu : k.slot.Reads u) (hv : k.slot.Reads v)
    (L : Finset ℝ) (eqv : ∀ s ∈ k.q.domain, s ∉ L → (s ∈ u ↔ s ∈ v)) :
    k.slot.cut u = k.slot.cut v := by
  let w := ⋃ x ∈ L, ({x} : Set ℝ)
  have hx (x : ℝ) (_ : x ∈ L) : k.slot.Reads {x} := .interval Set.ordConnected_singleton
  have hw : k.slot.Reads w := .biUnion hx
  have z : k.slot.cut wᶜ = 𝟙 _ := by
    rw [Slot.cut_compl hw, Slot.cut_biUnion hx (fun _ _ h => by simpa using h)]
    simp [Pilot.point k h]
  rw [← Category.comp_id (k.slot.cut u), ← Category.comp_id (k.slot.cut v), ← z,
    ← Slot.cut_inter hu hw.compl, ← Slot.cut_inter hv hw.compl]
  refine Slot.cut_congr (hu.inter hw.compl) (hv.inter hw.compl) (fun s hs => ?_)
  simp only [Set.mem_inter_iff]
  exact and_congr_left fun h => eqv s hs (by simpa [w] using h)

/-- Flip negative-slope digit stripes to the positive convention.
There are finitely many walls to disregard (for this one digit).
-/
private lemma Pilot.faceRight (k : Pilot B Y M) (h : k.rig.Valid B.toContext) (f : Aff) :
    let S := k.slot
    ∃ f' : Aff, f'.slope = |f.slope| ∧
      S.cut (S.strobe f) = S.cut (S.strobe f') := by
  intro S
  rcases le_or_gt 0 f.slope with hf|hf
  · exact ⟨f, (abs_of_nonneg hf).symm, rfl⟩
  let f' : Aff := ⟨-f.slope, 1-f.base⟩
  let wall (x : ℤ) := (x - f.base) / f.slope
  classical
  refine ⟨f', (abs_of_neg hf).symm, k.off h (S.read_strobe _) (S.read_strobe _)
    ((S.bins f).image wall) ?_⟩
  intro s hs hne
  have lt : (⌊f s⌋ : ℝ) < f s := by
    apply (Int.floor_le _).lt_of_ne
    intro e
    refine hne (Finset.mem_image.mpr ⟨_, S.mem_bins f hs, ?_⟩)
    apply (div_eq_iff hf.ne).mpr
    rw [e, f.apply]; ring
  have a : f' s = 1 - f s := by simp [f',Aff.apply]; ring
  have b : ⌊f' s⌋ = -⌊f s⌋ := by
    rw [a, Int.floor_eq_iff, Int.cast_neg]
    constructor <;> linarith [Int.lt_floor_add_one (f s)]
  exact and_congr_right fun _ => by rw [b, odd_neg]

private lemma rightTick (q : Aim) (f : Aff) (hf : 0 ≤ f.slope) :
    ∃ g : Time.Ticks, -Real.log g.h ≤ ell f.slope ∧ ∀ s ∈ q.domain, g.bin s = ⌊f s⌋ := by
  rcases hf.eq_or_lt with hf|hf
  · let L := q.r - q.l + 1
    have hL : 1 ≤ L := le_add_of_nonneg_left (sub_nonneg.mpr q.le)
    refine ⟨⟨q.l - ⌊f.base⌋*L, L, zero_lt_one.trans_le hL⟩,
      (neg_nonpos.mpr (Real.log_nonneg hL)).trans (ell_nonneg _), fun s hs => ?_⟩
    rw [Time.Ticks.bin_eq, Time.Ticks.atBin, f.apply, ← hf, zero_mul, zero_add]
    simp only [sub_add_cancel]
    exact ⟨hs.1, hs.2.trans_lt (by unfold L; linarith)⟩
  · refine ⟨⟨-f.base/f.slope, f.slope⁻¹, inv_pos.mpr hf⟩, ?_, fun s _ => ?_⟩
    · dsimp only
      rw [Real.log_inv, neg_neg, ell, abs_of_pos hf]
      exact Real.log_le_log hf (by linarith)
    · simp only [Time.Ticks.bin, f.apply, div_inv_eq_mul]
      congr 1
      field_simp
      ring

private lemma Pilot.encode (k : Pilot B Y M) (h : k.rig.Valid B.toContext) (f : Aff) :
    let S := k.slot
    ∃ (s : Set (ℝ → ℝ)) (g : Time.Ticks),
      IsSector k.rig.star.face s ∧
      -Real.log g.h ≤ ell f.slope ∧
      (∀ t ∈ k.rig.times, t ∈ s ↔ S.lag t ∈ g.stripe) ∧
      S.cut (S.strobe f) = k.showcase (h.prism.cut s) := by
  intro S
  obtain ⟨f',e,z⟩ := k.faceRight h f
  obtain ⟨g,w,p⟩ := rightTick S.q f' (by rw [e]; exact abs_nonneg _)
  rw [e,ell,abs_abs] at w
  refine ⟨_,_, S.read_strobe f', w, fun t ht => ?_, z.trans (k.cut h _)⟩
  have ht' : t ∈ S.test.times := (B.rock_times (k.c.bay k.a)).subset ht
  rw [Time.Ticks.mem_stripe, p (S.lag t) (S.timing t ht')]
  exact and_iff_right (S.timing t ht')

variable {w : I → ℝ}

private lemma Fit.scaled (h : Fit u v k)
    (hu : Poly w u) (hv : Lin w v) {b : I → ℝ} (hb : Poly b w)
    {n : I → ℕ} (hn : Moderate b (fun i => n i))
    {A : I → ℝ} (ha : ExpLin w A) (f : I → Aff)
    (pay : ∀ i, ell (f i).slope ≤ A i * (1 + n i)) :
    Runs b w 0 0 (fun i =>
      let S := (k i).slot
      Real.exp (-(Clock.ε*n i)) • (S.cut (S.strobe (f i))).mat) := by
  have r := ((h.speed).mono (hb.trans hu)).mono_v hb hv
  choose s g hs hw hg he using (fun i => (k i).encode (r.valid i) (f i))
  have cost i := (hw i).trans (pay i)
  have hp : Moderate b (fun i => (k i).p.num) :=
    h.place.moderate.mono (hb.trans hv.poly)
  -- As for native-clock digits (Gust).
  obtain ⟨_,_,hh,x,y,t⟩ := r.stripe_urge hs
    (fun i => (Ribbon.mem_leaves _).mpr (k i).leaf) hn ha cost hg
  dsimp only
  simp only [he]
  cases M
  · exact (t.kbitL (p := fun i => (k i).p) hh hp).windDigit Clock.ε_pos r.poly (.refl _) x y
  · have ms := (h.control.places.small h.sound.slow).mono (hb.trans hu)
    have g := h.test.glow h.sound Y
    have glow : Glow b w (fun i => (k i).pool) :=
      ⟨hb,g.frame.mono (hb.trans hu),g.ceil.mono hv,g.floor.mono hv⟩
    exact (t.kbitEnds hh ms (.zero _) (.zero _) (fun _ => arch_mem_opens _) glow glow).2.windDigit
      Clock.ε_pos r.poly (.refl _) x y

private lemma tint (n : ℕ) : ell (2^(n+1)) ≤ 2*(1+n) := by
  induction n with
  | zero => exact (ell_le _).trans (by norm_num)
  | succ n ih =>
    rw [pow_succ]
    refine (ell_mul ..).trans ?_
    push_cast
    linarith [show ell 2 ≤ 2 from (ell_le _).trans (by norm_num)]

private lemma Fit.digit (h : Fit u v k)
    (hu : Poly w u) (hv : Lin w v) (f : I → Aff)
    (hf : ExpLin w (fun i => ell (f i).slope)) :
    let S i := (k i).slot
    Clock.Wind w w (fun i => ((S i).whole (f i)).bits) ∧
    Clock.Wind w w (fun i => ((S i).frac (f i)).bits) := by
  let b (p : I × ℕ) := |w p.1| + ell p.2
  let r := @Prod.fst I ℕ

  have hb : Poly b (w ∘ r) :=
    (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  have hn : Moderate b (fun p => p.2) :=
    (Poly.refl _).of_le' fun _ => (abs_of_nonneg (ell_nonneg _)).le.trans
      (le_add_of_nonneg_left (abs_nonneg _))
  have aux := (h.comp r).scaled (hu.comp _) (hv.comp _) hb hn
    ((hf.comp r).add (.const _ 2))
  intro S
  have charge (i : I) (n : ℕ) :
      ell (2^(n+1)*(f i).slope) ≤ (ell (f i).slope + 2)*(1+n) := by
    refine (ell_mul ..).trans ?_
    linarith [tint n, mul_nonneg (ell_nonneg (f i).slope)
      (Nat.cast_nonneg (α := ℝ) n)]
  constructor
  · refine Clock.Wind.of_scaled (.refl _) (aux (fun ⟨i,n⟩ => (S i).zoom (f i) n) ?_)
    rintro ⟨i,n⟩
    refine le_trans ?_ (charge i n)
    dsimp only [Slot.zoom, ClockFace.step]
    rw [div_div_eq_mul_div, mul_comm ((f i).slope), ell_le_iff, abs_div]
    exact div_le_self (abs_nonneg _) ((ClockFace.one_le_width _).trans (le_abs_self _))
  · refine Clock.Wind.of_scaled (.refl _)
      (aux (fun ⟨i,n⟩ => (f i).scale (2^(n+1))) (fun _ => charge ..))

private lemma Fit.vent (h : Fit u v k) (hu : Poly w u) (hv : Lin w v) :
    Vent (fun i => (k i).slot) w where
  cap r _ e := ((h.comp r).cap e).mono (hu.comp r) (hv.comp r)
  digit r := (h.comp r).digit (hu.comp r) (hv.comp r)

private lemma Aim.narrow (q : Aim) (d : ℕ) (k : ℤ × ℤ) {s} (hs : s ∈ q.cell d k) :
    |s - q.sample d k| ≤ (q.r-q.l + (d+1))*Real.exp (-ell q.z.re) := by
  have h := q.diameter hs.1 (q.sample_mem ⟨_, hs⟩).1
  rw [Real.exp_neg, ell, Real.exp_log (by positivity), ← div_eq_mul_inv,
    le_div_iff₀' (by positivity)]
  exact h

private lemma interval {I : Finset ℝ} {a b} (ha : a ∈ I) (hb : b ∈ I)
    {s : Set ℝ} (h : s.OrdConnected) :
    IntervalSector I {t | t a - t b ∈ s} := by
  obtain ⟨_,_,u,v,p⟩ := exists_walls h
  simp_rw [p,neg_sub]
  exact ⟨_,ha,_,hb,_,_,u,v,rfl⟩

private lemma double_rank {W : Lat P} {A B : RCat W.tameA .L}
    {f : A ⟶ B} {y : B.ι} {x : A.ι} {p : Growth} {z s r : ℝ}
    (h : RankCat.rk (f.mat y x) ≤ Real.exp (p z - 1/2*s - r)) :
    Ban.rk (((PropCat.complexify P).map ((lit W).map f)).mat y x) ≤
      ENNReal.ofReal (Real.exp ((p+1) z - s/2 - r)) := by
  rw [rk_complexLit, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₂ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2)).trans ?_
  rw [show (p+1) z - s/2 - r = 1 + (p z - 1/2*s - r) by simp; ring, Real.exp_add]
  gcongr

private lemma Fit.thin (h : Fit u v k) (hu : Poly w u)
    (d : I → ℕ) (hd : Moderate w (fun i => d i))
    (j : I → ℤ × ℤ) (x y : ∀ i, (k i).slot.shape.ι)
    (hx : Moderate w (fun i => (k i).slot.depth (x i))) (hy : Moderate w (fun i => (k i).slot.depth (y i))) :
    ∃ c : ℝ, ∃ p : Growth, ∀ i,
      let S := (k i).slot
      Ban.rk ((S.cap (S.q.cell (d i) (j i))).mat (y i) (x i)) ≤
        ENNReal.ofReal (Real.exp (p |w i| - S.stress/2 - reach (S.depth (x i)) (S.depth (y i)) (v i) c)) := by
  have r := h.speed.mono hu
  have a i := (k i).leaf.1
  have b i := (k i).a.mem
  have n i := (k i).leaf.2
  have z i := interval (a i) (b i) ((k i).q.interval (d i) (j i))
  have e i (t) (_ : t ∈ (k i).rig.times) h := (k i).q.narrow (d i) (j i)
    (s := t (k i).s.j - t (k i).a.center) h
  have m := (h.len.mono hu).add (hd.add (.const _ 1))
  have θ : (1:ℝ)/2 < 1 := by norm_num
  dsimp only
  simp only [Slot.cap, fun i => (k i).cut (r.valid i)]
  cases M
  · have hp : Moderate w (fun i => (k i).p.num) := h.place.moderate.mono r.poly
    obtain ⟨c,p,g⟩ := r.shutter z a b n (fun _ => ell_nonneg _) m e
      (p := fun i => (k i).p) hp hx hy θ
    exact ⟨c,p+1,fun i => double_rank (g i)⟩
  · obtain ⟨c,p,g⟩ := r.shutterY z a b n (fun _ => ell_nonneg _) m e
      ((h.control.places.small h.sound.slow).mono hu)
      (fun _ => arch_mem_opens _) hx hy θ
    exact ⟨c,p+1,fun i => double_rank (g i)⟩

lemma Fit.plan (h : Fit u v k) :
    Plan (fun i => (k i).slot) u v where
  poly := h.sound.slow
  len := h.len
  breeze r _ hu hv := (h.comp r).vent hu hv
  slab r _ hu _ hd j _ _ hx hy := (h.comp r).thin hu _ hd j _ _ hx hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose
