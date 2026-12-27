module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Pier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Returns.Close

/-!
# Returns to the pier
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}
open Category Preadditive Limits Shore Rec P3.Paired P3.Vol

open Returns

abbrev currentP (X : Shore R) (q : ℝ) (p : Caps) : ArchSea R :=
  unmixObj (X.skyY q p)

/-- Betti comparison on the compact port, on nonnegative streams. -/
abbrev spectrumP (X : Shore R) (q : ℝ) (p : Caps) :
    currentP X q p ⟶ currentP X q p :=
  unmix (X.skyY_nonneg q p) (X.spectrum q p)

abbrev spectrumPipes (X : ℤ → Shore R) (q : ℝ) (p : Profile) (n : ℤ) :=
  spectrumP (X n) q (p n)

variable {X : ℤ → Shore R} {q : ℝ} {p : Profile}

lemma spectrum_clear (g : Fleet intParam X) (hp : TightPole intParam p) :
    ClearSlotsMap _ _ (spectrumPipes X q p) :=
  ⟨fun _ => Label.rate 1,fun _ => le_rfl,.const ..,
    (g.spectrum q hp).weight.toPWt (fun n => (X n).skyY_nonneg q (p n))⟩

private lemma slot_lane : Poly cost fun i => intParam i.1 :=
  (Poly.refl _).of_le' fun i => le_add_of_nonneg_right (by positivity)

private lemma slot_pow : Poly cost fun i => i.2 :=
  (Poly.refl _).of_le' fun i => by
    rw [abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (by positivity)

private lemma short (q : ℝ) {b : ℝ} (hb : 0 < b) :
    Short cost (fun i => q + b*i.2) (fun i => ⌈Real.exp (b*i.2)⌉) := by
  refine ⟨fun _ => Int.ceil_nonneg (by positivity),?_⟩
  refine (Poly.const _ (2 / Real.exp q)).of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity),Real.exp_add,mul_comm (Real.exp q),← div_div]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  linarith [Int.ceil_lt_add_one (Real.exp (b*i.2)),
    Real.one_le_exp (show 0 ≤ b*i.2 by positivity)]

private lemma paid (q : ℝ) {a b c : ℝ} (ha : 0 < a) (hb : b ≤ a) (hc : 1 ≤ c) :
    Poly cost fun i => Real.exp (- gain a i) * max 1 (Shore.fee c (q + b*i.2)) := by
  have cp : 0 ≤ c := zero_le_one.trans hc
  refine (Poly.const _ (max 1 (c*Real.exp q))).of_le' fun i => ?_
  rw [abs_of_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (le_max_left ..))),
      mul_max_of_nonneg _ _ (by positivity),mul_one]
  refine max_le_max (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold gain; positivity))) ?_
  rw [Shore.fee,mul_left_comm,← Real.exp_add]
  gcongr
  unfold gain
  push_cast
  nlinarith [show 0 ≤ (i.2:ℝ) by positivity]

private lemma send {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] {A : MixedCat C} (ha : Shallow A)
    {f g t : A ⟶ A} {m : ℤ} (h : MixedCat.Through m (f ≫ g) (𝟙 _))
    (k : MixedCat.Through m (t ≫ g ≫ f) t) :
    (𝟙 _ - unmix ha f ≫ unmix ha g).mat.Allows 0 m ∧
    (unmix ha t - unmix ha t ≫ unmix ha g ≫ unmix ha f).mat.Allows 0 m :=
  ⟨.of_zero fun _ _ _ => h.symm.above _, .of_zero fun _ _ _ => k.symm.above _⟩

lemma spectrum_recover {P : ∀ n, (X n).QPilot}
    (hp : p.Tidy) (d : Shore.Clear intParam P)
    (T : ∀ n, End (currentP (X n) q (p n)))
    (S : ∀ n, End ((X n).skyY q (p n)))
    (st : ∀ n k, unmix ((X n).skyY_nonneg q (p n)) (S n ^ k) = T n ^ k)
    (gap : ∀ {t} (h : q ≤ t) n (k : ℕ), t ≤ q + k →
      (S n ^ k) ≫ ((X n).rays q (p n)).inr ≫ (P n).chart.row h = 0)
    (a : ℝ) (ha : 0 < a) :
    Recover T (spectrumPipes X q p) a := by
  let b := min a 1
  have hb : 0 < b := lt_min ha zero_lt_one
  let s (i : Slot) := q + b*i.2
  have h (i : Slot) : q ≤ s i := le_add_of_nonneg_right (by positivity)
  have ms : Poly cost s := (Poly.const ..).add ((Poly.const ..).mul slot_pow)
  obtain ⟨c,rtn,hc,price,see⟩ := ((d.reindex Prod.fst).mono slot_lane).see
    ms h (short _ hb) ((hp.comp Prod.fst).mono slot_lane)
  refine ⟨fun i => unmix ((X i.1).skyY_nonneg q (p i.1)) (rtn i), b, fun _ => 0, hb, .const ..,
    ⟨fun i => Label.rate (Shore.fee c (s i)), fun _ => le_rfl,
     paid _ ha (min_le_left ..) hc, price.weight.toPWt fun i => (X i.1).skyY_nonneg q (p i.1)⟩,
    fun i _ => ?_⟩
  have e : steps _ T i = unmix ((X i.1).skyY_nonneg q (p i.1)) (S i.1 ^ (i.2+1)) := (st ..).symm
  rw [e]
  have large : s i ≤ q + (i.2+1 : ℕ) := by
    dsimp only [s]
    gcongr
    exact (mul_le_of_le_one_left (by positivity) (min_le_right ..)).trans (by norm_cast; omega)
  exact send _ (see i).left ((see i).right _ (gap (h i) i.1 _ large))

namespace Lantern

variable {r : Radii} {L : Loom r X} {x : Blocks X} {M : Motif L x}
variable (A : Lantern M) (hp : Stable x p)

abbrev wind : Pair (ArchSea R) ℤ := (A.window hp).kernel

lemma recover (a : ℝ) (ha : 0 < a) :
    Recover (turn (A.wind hp)) (spectrumPipes X r.ell p) a :=
  spectrum_recover hp.tidy A.clear _ (turn (A.breeze hp)) (A.window hp).turn_pow_eq
    (fun h => A.gap hp h) a ha

end Lantern

/-! ## Light blocks -/

namespace ClearSlots

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] {P : Slots (MixedCat C)} (p : ClearSlots P)

lemma get_eq (d : ∀ i, P.term i ⟶ P.term (i+1)) (sq sq') (t n) :
    unmix (p.lane n) ((P.pair d sq).blocks.get t n) =
      (p.light.pair (fun i => unmix (p.term i) (d i)) sq').blocks.get t n := by
  cases t <;> dsimp only [Slots.pair,Blocks.get,Blocks.ofD,Tag.dst] <;>
    rw [unmix_comp _ (p.term _),unmix_comp _ (p.term _)]
  · rw [echo_eq,πecho_eq]
  · rw [echo_eq]
    rfl
  · rfl
  · rw [πecho_eq]
    rfl

end ClearSlots

lemma Bridge.Window.get_eq
    {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] {S : Stack (MixedCat C)}
    {r : Reactor S} {V : Vertical r} {B : Bridge V} {D : Seats V.P}
    (w : B.Window D) (t n) :
    unmix (w.port.lane n) ((B.kernel D).blocks.get t n) =
      w.kernel.blocks.get t n :=
  w.port.get_eq ..

/-! ## A block criterion for β to be a chain map -/

section

variable {C D : Shore R} {a b : Caps} {I J : Cloud R}

/-- Lift an analytic column to Betti via the prism section. -/
def signal (f : I ⟶ C.skyY q a) : I ⟶ C.skyB :=
  f ≫ (C.prism q a).inr ≫ C.skyBeta q

lemma signal_snd (f : I ⟶ C.skyY q a) :
    signal f ≫ (C.rays q a).snd = f ≫ C.spectrum q a := by
  simp [signal,Shore.spectrum]

abbrev shine (u : C ⟶ D) : C.skyB ⟶ D.skyB :=
  (cirrus R).map u.betti

/-- Equivariance up to compact expansions at a large stage. -/
def SignalStep (s : ℝ) (u : C ⟶ D) (h : I ⟶ J) (f : I ⟶ C.skyY q a) (g : J ⟶ D.skyY q b) : Prop :=
  ∃ k : I ⟶ D.skyΓ s b,
    k ≫ (D.rays s b).inl = signal f ≫ shine u - h ≫ signal g

end

variable {Y : Slots (Cloud R)}

abbrev Flute (Y : Slots (Cloud R)) (X : ℤ → Shore R) (q : ℝ) (p : Profile) :=
  ∀ n, Y.lane n ⟶ (X n).skyY q (p n)

def Plays (s : ℝ) (x : Blocks X) (y : StepBlocks Y.lane Y.lane) (f : Flute Y X q p) : Prop :=
  ∀ t n, SignalStep s (x.get t n) (y t n) (f n) (f (t.dst n))

def tone (f : Flute Y X q p) (i : ℤ) :
    Y.term i ⟶ (mist (banks X)).term i :=
  Y.dia _ (fun n => signal (f n)) i

variable {x : Blocks X} {y : StepBlocks Y.lane Y.lane} {s : ℝ}

lemma Plays.tones {f : Flute Y X q p} (e : Plays s x y f) (i : ℤ) :
    ∃ k : Y.term i ⟶ (mist (waves X s p)).term (i+1),
      k ≫ (veil R).map (inc X s p (i+1)) =
        tone f i ≫ (veil R).map (dB x i) - Y.beat Y y i ≫ tone f (i+1) := by
  unfold Plays SignalStep at e
  choose k hk using e
  refine ⟨Y.beat (mist (waves X s p)) k i,?_⟩
  rw [dB_beat,Slots.map_beat,inc,Slots.map_dia,tone,tone,Slots.beat_dia,Slots.dia_beat,
    Slots.beat_dia,← Slots.beat_sub]
  apply Slots.beat_congr
  exact hk

namespace Lantern
variable {r : Radii} {L : Loom r X} {M : Motif L x}
    (A : Lantern M) (hp : Stable x p) {f : Flute Y X r.ell p}

lemma tone_high (h : r.ell ≤ s) (i : ℤ) :
    tone f i ≫ (A.bridge hp).high s i = 0 := by
  rw [tone,A.high_eq hp h,Slots.dia_dia,← Slots.dia_zero]
  apply Slots.dia_congr
  intro n
  rw [signal,assoc,assoc, (A.clear.point n).azure.beta_row_of_le_assoc h le_rfl]
  simp

include M hp in
lemma tone_snd (i : ℤ) :
    tone f i ≫ ((cloudy (M.loft hp)).seg i).snd =
      Y.dia (Lantern.stage hp (M := M)).slots (fun n => f n ≫ (X n).spectrum r.ell (p n)) i := by
  change tone f i ≫ (veil R).map ((bord X r.ell p).seat i).snd =
      Y.dia (mist (flats X r.ell p)) _ i
  rw [tone,Layers.seat_snd,Slots.map_dia,Slots.dia_dia]
  exact Slots.dia_congr (fun n => signal_snd (f n))

lemma inter (e : Plays s x y f) (hs : r.ell + 7 * r.T ≤ s) (t n) :
    (f n ≫ (X n).spectrum r.ell (p n)) ≫ (A.breeze hp).blocks.get t n =
      y t n ≫ (f (t.dst n) ≫ (X _).spectrum r.ell (p _)) := by
  let W := (stage hp (M := M)).slots
  let g (m) : Y.lane m ⟶ W.lane m := f m ≫ (X m).spectrum r.ell (p m)
  refine (Slots.of_beat_square (X := Y) (Y := Y) (Z := W) (W := W) (d := y)
    (e := (A.breeze hp).blocks.get) (f := g) (g := g) (fun i => ?_) t n).symm
  have h : r.ell ≤ s := (le_add_of_nonneg_right L.stack.gain_nonneg).trans hs
  have d : W.beat W (A.breeze hp).blocks.get i = (A.bridge hp).d i :=
    (A.bridge hp).kernel_d ..
  rw [d]
  unfold W g
  rw [← tone_snd,← tone_snd,assoc,← assoc]
  obtain ⟨k,hk⟩ := e.tones i
  exact ((A.bridge hp).chain_of_high _ _ hs k hk
    (A.tone_high hp h _) (by rw [assoc,A.tone_high hp h,comp_zero])).symm

lemma wind_get (t n) :
    unmix ((A.window hp).port.lane n) ((A.breeze hp).blocks.get t n) =
      (A.wind hp).blocks.get t n :=
  (A.window hp).get_eq t n

end Lantern

/-! ## Combining the two tests -/

abbrev lightLanes (Y : Slots (Cloud R)) (n : ℤ) := unmixObj (Y.lane n)

abbrev remix {I J : Cloud R} (hj : Shallow J)
    (f : unmixObj I ⟶ unmixObj J) : I ⟶ J :=
  propMixed f hj

abbrev remixY {I : Cloud R} {D : Shore R} {a : Caps}
    (f : unmixObj I ⟶ currentP D q a) : I ⟶ D.skyY q a :=
  remix (D.skyY_nonneg q a) f

variable {U V : ℤ → ArchSea R}

def Closes (S : ∀ n, End (U n)) (f : ∀ n, U n ⟶ V n) : Prop :=
  ∃ g, Ticket _ _ S (closed S f g) f ∧ ∀ n, g n ≫ f n = 𝟙 _

abbrev currents (X : ℤ → Shore R) (q : ℝ) (p : Profile) (n : ℤ) :=
  currentP (X n) q (p n)

abbrev pass (z : Blocks U) (hz : IsDiff z) : Pair (ArchSea R) ℤ := ⟨U,z,hz⟩

namespace Lantern
variable {r : Radii} {L : Loom r X} {M : Motif L x}
    (A : Lantern M) (hp : Stable x p)

/-- Last step after closing. -/
lemma finish (Z : Pair (ArchSea R) ℤ) (f : ∀ n, Z.R n ⟶ currents X r.ell p n)
    (c : Closes (turn Z) f)
    (e : P3.Paired.Inter Z.blocks (A.wind hp).blocks
      (fun n => f n ≫ spectrumPipes X r.ell p n)) :
    ∃ j : Z ⟶ A.wind hp, Ticket _ _ (turn Z) (turn _) j.f := by
  let j : Z ⟶ A.wind hp := ⟨_,e⟩
  obtain ⟨g,t,rfl'⟩ := c
  refine ⟨j,t.closed_comp rfl' (A.window hp).fast
    (spectrum_clear A.clear.fair.fleet hp.tidy) (fun n => ?_) (A.recover hp)⟩
  rw [← assoc (f n)]
  exact turn_comm j n

lemma ticket
    (Y : Slots (Cloud R)) (h : ∀ n, Shallow (Y.lane n))
    (z : Blocks (lightLanes Y)) (hz : IsDiff z)
    (f : ∀ n, lightLanes Y n ⟶ currents X r.ell p n)
    (c : Closes (turn (pass z hz)) f)
    (step : ∀ t n, SignalStep (r.ell + 7 * r.T) (x.get t n)
      (remix (h _) (z.get t n)) (remixY (f n)) (remixY (f (t.dst n)))) :
    ∃ j : pass z hz ⟶ A.wind hp, Ticket _ _ (turn (pass z hz)) (turn _) j.f := by
  have e : Plays (r.ell + 7 * r.T) x (Y := Y) (fun t n => remix (h _) (z.get t n))
      (fun n => remixY (f n)) := step
  refine A.finish hp (pass z hz) f c (.of_get fun t n => ?_)
  rw [← A.wind_get]
  exact congrArg (unmix (h n)) (A.inter hp e le_rfl t n)

end Lantern

/-! ## Computing a signal step at high stage -/

variable {C D : Shore R} {a b : Caps} {I J : Cloud R}
    {u : C ⟶ D} {m : C.sea q ⟶ D.sea s}

/-- Laurent-projection expression for the archimedean operator. -/
abbrev bring (a b : Caps) (m : C.sea q ⟶ D.sea s) :
    C.skyY q a ⟶ D.skyY s b :=
  (cirrus R).map (m.actY sky a b arch_mem)

lemma compact_bring (a b : Caps) (m : C.sea q ⟶ D.sea s) :
    (C.compactRays q a).inr ≫ m.localMap arch ≫ (D.compactRays s b).snd =
    m.actY sky a b arch_mem := by
  dsimp only [compactRays,Atlantic.Hom.actY]
  rw [assoc]

  have e : (C.skyIso q).hom ≫ m.localMap arch =
      m.locals sky ≫ (D.skyIso s).hom :=
    (m.locals_σπ archUp).symm
  rw [reassoc_of% e,Iso.hom_inv_id_assoc]

@[reassoc] lemma bring_eq (a b : Caps) (m : C.sea q ⟶ D.sea s) :
    (C.prism q a).inr ≫ (cirrus R).map (m.localMap arch) ≫ (D.prism s b).snd =
    bring a b m := by
  change (cirrus R).map _ ≫ (cirrus R).map _ ≫ (cirrus R).map _ = _
  rw [← Functor.map_comp,← Functor.map_comp,compact_bring]

lemma signal_shine (e : u.Rep m) (b : Caps) (f : I ⟶ C.skyY q a) :
    signal f ≫ shine u ≫ (D.rays s b).snd =
    f ≫ bring a b m ≫ D.spectrum s b := by
  have h : C.skyBeta q ≫ shine u =
      (cirrus R).map (m.localMap arch) ≫ D.skyBeta s := by
    rw [skyBeta,shine,← Functor.map_comp,e.beta,Functor.map_comp]
    rfl
  rw [signal,assoc,assoc,reassoc_of% h,← proj_spectrum,bring_eq_assoc]

lemma signal_step (h : I ⟶ J) (f : I ⟶ C.skyY q a) (g : J ⟶ D.skyY q b)
    (e : u.Rep m) (l : q ≤ s)
    (square : f ≫ bring a b m = h ≫ g ≫ bring b b (D.rise l)) :
    SignalStep s u h f g := by
  have high : signal g ≫ (D.rays s b).snd = g ≫ bring b b (D.rise l) ≫ D.spectrum s b := by
    have t := signal_shine (Hom.Rep.rise D l) b g
    rwa [shine, id_betti, CategoryTheory.Functor.map_id,id_comp] at t
  have zero : (signal f ≫ shine u - h ≫ signal g) ≫ (D.rays s b).snd = 0 := by
    rw [sub_comp,assoc,assoc,signal_shine e,high,reassoc_of% square,sub_self]
  refine ⟨(signal f ≫ shine u - h ≫ signal g) ≫ (D.rays s b).fst, (D.rays s b).hom_ext ?_ ?_⟩
  · simp
  · rw [zero,assoc,SumFrame.inl_snd,comp_zero]


abbrev bringP (a b : Caps) (m : C.sea q ⟶ D.sea s) :
    currentP C q a ⟶ currentP D s b :=
  unmix (C.skyY_nonneg q a) (bring a b m)

lemma signal_step_p (hi : Shallow I) (hj : Shallow J)
    {h : unmixObj I ⟶ unmixObj J}
    {f : unmixObj I ⟶ currentP C q a}
    {g : unmixObj J ⟶ currentP D q b}
    (e : u.Rep m) (l : q ≤ s)
    (square : f ≫ bringP a b m = h ≫ g ≫ bringP b b (D.rise l)) :
    SignalStep s u (remix hj h) (remixY f) (remixY g) :=
  signal_step _ _ _ e l (unmix_inj hi square)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare
