module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Arrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# From sky-equivariant jets to axial fees

ADS dann (F D7). In the axial correction one works modulo means. This file
provides the basic algebra and two ways to price such a correction: from a
bound on the jet, or just from bounds on its first **differences** along the
axis (the latter criterion is also necessary).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Place Microwave T.Glide
open Aurora (Widths)
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

abbrev AirJet (m : Menu) := Air → KV 4 → Slot m → KC

def restJet {m : Menu} (F : AirJet m) : AXJet m :=
  fun v => F (Sky.rest v)

def sight (b : Book) (J : Air → OH) : AirJet b.page :=
  fun a p => Ark.note b.yr b.ann p fun q => J a (b.ann.pocketChart p, q)

/-- Regularity of a sky-indexed jet. The large widths need hold only through
the shutter and on the single passive-angle slice. -/
structure Fletch (b : Book) (w : Widths) (F : AirJet b.page) : Prop where
  lift : LiftsOn (Function.uncurry F) {z | Walk b z.2}
  period {y p} : Turn y → Walk b p → ∀ a, F a (p + Pi.single 3 (b.ann.a * y)) = F a p
  hol {p} : b.Shutter p → ∀ v,
    Hol (Function.uncurry (restJet F)) (disc w.pass v ×ˢ box (w.pocket b) p)

/-- Sky equivariance of such a jet. -/
structure Pan (b : Book) (F : AirJet b.page) : Prop where
  slide {p} : Walk b p → ∀ a t z,
    F (a + ![t*b.ann.pocketUnit*b.ann.red,z*b.ann.pocketUnit/3,0]) p =
      F a (T.Glide.slide t z p)
  beat {p d} : Walk b p → Beat .entered b.yr.time b.mz d → ∀ a, F (a+d) p = F a p

variable {b : Book} {p : KV 4} {w w' : Widths}

/-! ## Walks -/

theorem walk_of_shutter (hp : b.Shutter p) : Walk b p :=
  ⟨hp.ap.mono (mon_pos _).le (by norm_num), hp.depth⟩

theorem Walk.slide (hp : Walk b p) (t z) : Walk b (T.Glide.slide t z p) :=
  ⟨by simpa [T.Glide.slide] using hp.1, by simpa [T.Glide.slide] using hp.2⟩

theorem Walk.period (hp : Walk b p) {y} (hy : Turn y) :
    Walk b (p + Pi.single 3 (b.ann.a * y)) :=
  ⟨by simpa using hp.1.turn hy, by simpa using hp.2⟩

theorem shutter_slide (hp : b.Shutter p) (t z) : b.Shutter (slide t z p) :=
  ⟨by simpa [slide] using hp.ap, by simpa [slide] using hp.depth,
    by simpa [slide] using hp.floor⟩

theorem walk_box (hf : 0 < b.f) (hw : 0 ≤ w.x) (hp : Walk b p)
    {q} (hq : q ∈ box (w.pocket b) p) : Walk b q := by
  have hy : High (b.d + w.x) (q 3 - p 3) := hq 3
  have hy' : High (b.f * Dial.room b.page) (q 3 - p 3) :=
    hy.mono (le_trans (by eprice [hf]) (le_add_of_nonneg_right hw))
  have hx : High (2*b.d + w.x) (q 2 - p 2) := hq 2
  refine ⟨hp.1.perturb (mon_pos _).le (ExactPrice.mon _).low hy', ?_⟩
  rw [← sub_add_cancel (q 2) (p 2)]
  exact (hx.price.mono (le_add_of_nonneg_right hw)).add hp.2

private theorem domain_mono (hw : w.Widens w') (v : K) (b : Book) (p : KV 4) :
    disc w'.pass v ×ˢ box (w'.pocket b) p ⊆ disc w.pass v ×ˢ box (w.pocket b) p := by
  apply Set.prod_mono (disc_anti hw.pass)
  apply box_anti
  intro i
  fin_cases i
  · exact hw.time
  · exact hw.time
  · exact add_le_add (le_refl _) hw.x
  · exact add_le_add (le_refl _) hw.x

/-! ## Fletch -/

omit [Request] [Design] [Forecast] in
theorem lift_rest : Lifts Sky.rest := by
  apply LiftsOn.pi
  intro i
  unfold Sky.rest
  split
  · exact .id
  · exact .const _

theorem Fletch.flight {F : AirJet b.page} (h : Fletch b w F) (hp : Pan b F) :
    Flight b w (restJet F) where
  hol := h.hol
  lift := h.lift.comp ((LiftsOn.id.fst.post lift_rest).pair LiftsOn.id.snd) (fun _ => id)
  period hy hx v := h.period hy hx _
  deck {v t z p} ht hz hx v' := by
    let d : Air := ![t*b.ann.pocketUnit*b.ann.red,z*b.ann.pocketUnit/3,v]
    have hd : Beat .entered b.yr.time b.mz d := by
      refine ⟨?_,ht⟩
      have e : b.mz * d 1 = b.cashUnit * z := by
        change _ * (z * _ / 3) = _
        unfold Book.cashUnit
        ring
      rw [e]
      exact hz
    have e : Sky.rest (v' + v) + ![t*b.ann.pocketUnit*b.ann.red,z*b.ann.pocketUnit/3,0] =
        Sky.rest v' + d := by
      funext i
      fin_cases i <;> simp [Sky.rest, d]
    dsimp only [restJet]
    rw [← hp.slide hx, e, hp.beat hx hd]

private def starLinear {ι : Type} : (ι → KC) →ₗ[K] (ι → KC) where
  toFun := star
  map_add' := star_add
  map_smul' c x := by
    funext i
    change conj (c • x i) = c • conj (x i)
    rw [KC.smul_def, KC.smul_def, map_mul, KC.conj_ofK]

namespace Pan

variable {F G : AirJet b.page} (h : Pan b F)
include h

omit h in
theorem zero : Pan b 0 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem add (g : Pan b G) : Pan b (F+G) where
  slide hp a t z := congrArg₂ (·+·) (h.slide hp a t z) (g.slide hp a t z)
  beat hp hd a := congrArg₂ (·+·) (h.beat hp hd a) (g.beat hp hd a)

theorem linear (L : Module.End K (Slot b.page → KC)) :
    Pan b (fun a p => L (F a p)) where
  slide hp a t z := congrArg L (h.slide hp a t z)
  beat hp hd a := congrArg L (h.beat hp hd a)

theorem neg : Pan b (-F) := h.linear (-LinearMap.id)

theorem sub (g : Pan b G) : Pan b (F-G) :=
  sub_eq_add_neg F G ▸ h.add g.neg

theorem smul (c : KC) : Pan b (c • F) :=
  h.linear (c • LinearMap.id)

theorem smul_k (c : K) : Pan b (c • F) :=
  h.linear (c • LinearMap.id)

theorem star : Pan b (star F) :=
  h.linear starLinear

theorem congr (e : ∀ a p, Walk b p → F a p = G a p) : Pan b G where
  slide hp a t z := by rw [← e _ _ hp, h.slide hp, e _ _ (hp.slide t z)]
  beat hp hd a := by rw [← e _ _ hp, h.beat hp hd, e _ _ hp]

end Pan

namespace Fletch

variable {F G : AirJet b.page} (h : Fletch b w F)
include h

omit h in
theorem zero : Fletch b w 0 :=
  ⟨.const _, fun _ _ _ => rfl, fun _ _ => .const _⟩

theorem add (g : Fletch b w G) : Fletch b w (F+G) where
  lift := h.lift.add g.lift
  hol hp v := (h.hol hp v).add (g.hol hp v)
  period hy hp a := congrArg₂ (·+·) (h.period hy hp a) (g.period hy hp a)

theorem linear (L : Module.End K (Slot b.page → KC)) :
    Fletch b w (fun a p => L (F a p)) where
  lift := h.lift.linear L
  hol hp v := (h.hol hp v).linear L
  period hy hp a := congrArg L (h.period hy hp a)

theorem neg : Fletch b w (-F) := h.linear (-LinearMap.id)

theorem sub (g : Fletch b w G) : Fletch b w (F-G) :=
  sub_eq_add_neg F G ▸ h.add g.neg

theorem smul (c : KC) : Fletch b w (c • F) :=
  h.linear (c • LinearMap.id)

theorem smul_k (c : K) : Fletch b w (c • F) :=
  h.linear (c • LinearMap.id)

theorem star : Fletch b w (star F) :=
  h.linear starLinear

theorem mono (hw : w.Widens w') : Fletch b w' F :=
  { h with hol := fun hp v => (h.hol hp v).mono (domain_mono hw v b _) }

theorem congr (hf : 0 < b.f) (hw : 0 ≤ w.x)
    (e : ∀ a p, Walk b p → F a p = G a p) : Fletch b w G where
  lift := h.lift.congr (fun _ => e _ _)
  hol hp v := (h.hol hp v).congr (fun _ hz => e _ _ (walk_box hf hw (walk_of_shutter hp) hz.2))
  period hy hp a := by rw [← e _ _ (hp.period hy), h.period hy hp, e _ _ hp]

end Fletch

namespace Flight

variable {F G : AXJet b.page} (h : Flight b w F)
include h

omit h in
theorem zero : Flight b w 0 :=
  ⟨.const _, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => .const _⟩

theorem add (g : Flight b w G) : Flight b w (F+G) where
  lift := h.lift.add g.lift
  hol hp v := (h.hol hp v).add (g.hol hp v)
  period hy hp a := congrArg₂ (·+·) (h.period hy hp a) (g.period hy hp a)
  deck ht hz hp v := congrArg₂ (·+·) (h.deck ht hz hp v) (g.deck ht hz hp v)

theorem linear (L : Module.End K (Slot b.page → KC)) :
    Flight b w (fun a p => L (F a p)) where
  lift := h.lift.linear L
  hol hp v := (h.hol hp v).linear L
  period hy hp a := congrArg L (h.period hy hp a)
  deck ht hz hp v := congrArg L (h.deck ht hz hp v)

theorem neg : Flight b w (-F) := h.linear (-LinearMap.id)

theorem sub (g : Flight b w G) : Flight b w (F-G) :=
  sub_eq_add_neg F G ▸ h.add g.neg

theorem smul (c : KC) : Flight b w (c • F) :=
  h.linear (c • LinearMap.id)

theorem smul_k (c : K) : Flight b w (c • F) :=
  h.linear (c • LinearMap.id)

theorem star : Flight b w (star F) :=
  h.linear starLinear

theorem mono (hw : w.Widens w') : Flight b w' F :=
  { h with hol := fun hp v => (h.hol hp v).mono (domain_mono hw v b _) }

theorem congr (hf : 0 < b.f) (hw : 0 ≤ w.x)
    (e : ∀ a p, Walk b p → F a p = G a p) : Flight b w G where
  lift := h.lift.congr (fun _ => e _ _)
  hol hp v := (h.hol hp v).congr (fun _ hz => e _ _ (walk_box hf hw (walk_of_shutter hp) hz.2))
  period hy hp a := by rw [← e _ _ (hp.period hy), h.period hy hp, e _ _ hp]
  deck ht hz hp v := by rw [← e _ _ (hp.slide _ _), h.deck ht hz hp, e _ _ hp]

end Flight

/-! ## The linear map -/

variable {F G : AXJet b.page}

theorem feeZ_eq (b : Book) (F : AXJet b.page) (v p) :
    feeZ b F v p = F v p - ∫ᶻ z, F v (slide 0 (zstep b * z) p) ∂unitZ := by
  funext i
  rw [Pi.sub_apply, integralZ_apply]
  rfl

theorem feeZ_congr (hp : Walk b p) {v}
    (e : ∀ q, Walk b q → F v q = G v q) :
    feeZ b F v p = feeZ b G v p := by
  rw [feeZ_eq, feeZ_eq, e p hp]
  congr 1
  exact integralZ_congr fun _ _ => e _ (hp.slide _ _)

theorem feeZ_linear (L : Module.End K (Slot b.page → KC)) (F : AXJet b.page) :
    feeZ b (fun v p => L (F v p)) = (fun v p => L (feeZ b F v p)) := by
  funext v p
  rw [feeZ_eq, feeZ_eq, map_sub, map_integralZ]

theorem feeZ_star (b : Book) (F : AXJet b.page) :
    feeZ b (star F) = star (feeZ b F) :=
  feeZ_linear starLinear F

theorem feeZ_smul (b : Book) (c : KC) (F : AXJet b.page) :
    feeZ b (c • F) = c • feeZ b F :=
  feeZ_linear (c • LinearMap.id) F

theorem feeZ_smul_k (b : Book) (c : K) (F : AXJet b.page) :
    feeZ b (c • F) = c • feeZ b F :=
  feeZ_linear (c • LinearMap.id) F

theorem feeZ_add (b : Book) (F G : AXJet b.page) :
    feeZ b (F+G) = feeZ b F + feeZ b G := by
  funext v p
  simp only [feeZ_eq, Pi.add_apply, integralZ_add]
  abel

def feeZLinear (b : Book) : Module.End KC (AXJet b.page) where
  toFun := feeZ b
  map_add' := feeZ_add b
  map_smul' := feeZ_smul b

theorem feeZ_neg (b : Book) (F : AXJet b.page) :
    feeZ b (-F) = -feeZ b F :=
  map_neg (feeZLinear b) F

theorem feeZ_sub (b : Book) (F G : AXJet b.page) :
    feeZ b (F-G) = feeZ b F - feeZ b G :=
  map_sub (feeZLinear b) F G

@[simp] theorem feeZ_zero (b : Book) : feeZ b 0 = 0 :=
  map_zero (feeZLinear b)

theorem feeZ_sum (b : Book) {ι : Type*} (s : Finset ι) (F : ι → AXJet b.page) :
    feeZ b (∑ i ∈ s, F i) = ∑ i ∈ s, feeZ b (F i) :=
  map_sum (feeZLinear b) F s

namespace PaidZ

theorem zero : PaidZ b 0 := by intro _ _ _; rw [feeZ_zero]

theorem add (h : PaidZ b F) (g : PaidZ b G) : PaidZ b (F+G) := by
  intro p hp v; rw [feeZ_add]; exact congrArg₂ (·+·) (h hp v) (g hp v)

theorem linear (h : PaidZ b F) (L : Module.End K (Slot b.page → KC)) :
    PaidZ b (fun v p => L (F v p)) := by
  intro p hp v; rw [feeZ_linear]; exact congrArg L (h hp v)

variable (h : PaidZ b F)
include h

theorem neg : PaidZ b (-F) := h.linear (-LinearMap.id)

theorem sub (g : PaidZ b G) : PaidZ b (F-G) := sub_eq_add_neg F G ▸ h.add g.neg

theorem smul (c : KC) : PaidZ b (c • F) := h.linear (c • LinearMap.id)

theorem smul_k (c : K) : PaidZ b (c • F) := h.linear (c • LinearMap.id)

theorem star : PaidZ b (star F) := h.linear starLinear

theorem congr (e : ∀ v p, Walk b p → F v p = G v p) : PaidZ b G := by
  intro p hp v
  rw [← feeZ_congr hp (e v), h hp, e _ _ hp]

end PaidZ

namespace RealWalk

theorem zero : RealWalk b 0 := fun _ _ _ _ => by simp

variable (h : RealWalk b F)
include h

theorem add (g : RealWalk b G) : RealWalk b (F+G) :=
  fun _ hp v i => by simp [h hp, g hp]

theorem neg : RealWalk b (-F) :=
  fun _ hp v i => by simp [h hp]

theorem sub (g : RealWalk b G) : RealWalk b (F-G) := sub_eq_add_neg F G ▸ h.add g.neg

theorem smul (c : K) : RealWalk b (c • F) :=
  fun _ hp v i => by simp [h hp]

theorem congr (e : ∀ v p, Walk b p → F v p = G v p) : RealWalk b G :=
  fun _ hp _ _ => by rw [← e _ _ hp, h hp]

theorem star_eq (hp : Walk b p) (v) : star F v p = F v p := by
  funext i
  change conj (F v p i) = _
  ext <;> simp [h hp]

theorem star : RealWalk b (star F) :=
  h.congr fun v _ hp => (h.star_eq hp v).symm

theorem feeZ : RealWalk b (feeZ b F) := by
  intro p hp v i
  have e : conj (Kiln.feeZ b F v p i) = Kiln.feeZ b F v p i := by
    change Star.star (Kiln.feeZ b F) v p i = _
    rw [← feeZ_star,
      feeZ_congr hp (fun _ hq => h.star_eq hq v)]
  have := congrArg KC.im e
  rw [KC.conj_im] at this
  exact neg_eq_self.mp this

end RealWalk

/-! ## Projection on flights -/

variable {X R : Type} [Reps X R] {U : Set X}

theorem lift_slideZ {p : X → KV 4} {z : X → K}
    (hp : LiftsOn p U) (hz : LiftsOn z U) :
    LiftsOn (fun x => slide 0 (zstep b * z x) (p x)) U := by
  refine hp.add (LiftsOn.pi ?_)
  intro j
  fin_cases j
  · exact .const _
  · exact (LiftsOn.const _).mul hz
  · exact .const _
  · exact .const _

theorem lifts_spoke (h : LiftsOn (Function.uncurry F) {z | Walk b z.2})
    (hp : Walk b p) (v) :
    Lifts (fun z => F v (slide 0 (zstep b * z) p)) :=
  h.comp ((LiftsOn.const v).pair (lift_slideZ (.const _) .id)) (fun _ _ => hp.slide _ _)

/-- Take axial fee at a moving observation point. -/
theorem lift_feeZ [IntegrationTheory] [GenericTheory]
    {f : X → AXJet b.page} {v : X → K} {p : X → KV 4}
    (hv : LiftsOn v U) (hp : LiftsOn p U) (hw : ∀ x ∈ U, Walk b (p x))
    (hf : LiftsOn (fun y : X × K × KV 4 => f y.1 y.2.1 y.2.2)
      (U ×ˢ {z | Walk b z.2})) :
    LiftsOn (fun x => feeZ b (f x) (v x) (p x)) U := by
  simp_rw [feeZ_eq]
  refine (hf.comp (LiftsOn.id.pair (hv.pair hp)) (fun x hx => ⟨hx, hw x hx⟩)).sub ?_
  refine LiftsOn.integralZ_finite ?_
  let S := U ×ˢ (unitZ : MeasureZ K).set
  have i : LiftsOn id S := .id
  have m := hv.comp i.fst fun _ h => h.1
  have s : LiftsOn (fun y : X × K => slide 0 (zstep b * y.2) (p y.1)) S :=
    lift_slideZ (hp.comp i.fst (fun _ h => h.1)) i.snd
  exact hf.comp (i.fst.pair (m.pair s)) fun _ h => ⟨h.1,(hw _ h.1).slide _ _⟩

variable [IntegrationTheory]

theorem arc_feeZ {f : K → AXJet b.page}
    (hl : ∀ t ∈ delta, LiftsOn (Function.uncurry (f t)) {z | Walk b z.2})
    (ha : ∀ v p, Walk b p → Arc (fun t => f t v p))
    (hp : Walk b p) (v) :
    Arc (fun t => feeZ b (f t) v p) := by
  simp_rw [feeZ_eq]
  exact (ha _ _ hp).sub (arc_integralZ_finite (fun _ _ => ha _ _ (hp.slide _ _))
    (fun _ ht => (lifts_spoke (hl _ ht) hp _).mono (Set.subset_univ _)))

namespace Flight

variable (h : Flight b w F)
include h

/-- The width condition ensures every point in a box is itself in the
liftable domain, as needed to form means. -/
theorem feeZ [GenericTheory] (hf : 0 < b.f) (hw : 0 ≤ w.x) : Flight b w (feeZ b F) where
  lift := lift_feeZ LiftsOn.id.fst LiftsOn.id.snd (fun _ => id)
    (h.lift.comp LiftsOn.id.snd (fun _ h => h.2))
  period {y p} hy hp v := by
    rw [feeZ_eq, feeZ_eq, h.period hy hp]
    congr 1
    apply integralZ_congr
    intro z _
    dsimp only [slide]
    rw [add_right_comm]
    exact h.period hy (hp.slide _ _) _
  deck ht hz hp v := by
    rw [feeZ_eq, feeZ_eq, h.deck ht hz hp]
    congr 1
    apply integralZ_congr
    intro z _
    dsimp only [slide]
    rw [add_right_comm]
    exact h.deck ht hz (hp.slide _ _) _
  hol {p} hp v := by
    change Hol (fun a : K × KV 4 => Kiln.feeZ b F a.1 a.2) _
    simp_rw [feeZ_eq]
    refine (h.hol hp v).sub ?_
    intro u hu hm
    apply arc_integralZ_finite
    · intro z _
      let k := zstep b * z
      apply h.hol (shutter_slide hp 0 k) v
        (hu.fst.pair (hu.snd.add (Arc.const _)))
      intro t ht
      refine ⟨(hm ht).1, fun i => ?_⟩
      simp only [k, slide, Pi.add_apply, add_sub_add_right_eq_sub]
      exact (hm ht).2 i
    · intro t ht
      have hp' := walk_box hf hw (walk_of_shutter hp) (hm ht).2
      exact (lifts_spoke h.lift hp' _).mono (Set.subset_univ _)

omit [IntegrationTheory] in
theorem periodZ {z} (hz : b.DeckZ z) (hp : Walk b p) (v) :
    F v (slide 0 z p) = F v p := by
  have ht : b.DeckT 0 0 := by
    rw [Book.DeckT, zero_mul, zero_mul]
    exact Round.zero
  simpa only [add_zero] using h.deck ht hz hp v

theorem shear (hp : Walk b p) (v z) :
    Kiln.feeZ b F v (slide 0 z p) - Kiln.feeZ b F v p =
      F v (slide 0 z p) - F v p := by
  rw [feeZ_eq, feeZ_eq]
  suffices (∫ᶻ x, F v (slide 0 (zstep b * x) (slide 0 z p)) ∂unitZ) =
      ∫ᶻ x, F v (slide 0 (zstep b * x) p) ∂unitZ by rw [this]; abel
  by_cases hu : b.cashUnit = 0
  · apply integralZ_congr
    intro x _
    dsimp only [slide]
    rw [add_right_comm]
    exact h.periodZ (by simp [Book.DeckZ, Turn, hu]) (hp.slide _ _) _
  have h2 := mul_ne_zero (by norm_num : (2 : K) ≠ 0) K.pi_pos.ne'
  have hs : zstep b ≠ 0 := div_ne_zero h2 hu
  have e (x y) :
      slide 0 (zstep b * (x + y)) p = slide 0 (zstep b * y) (slide 0 (zstep b * x) p) := by
    funext i
    dsimp only [slide, Pi.add_apply]
    fin_cases i <;> simp [mul_add, add_assoc]
  have hd : PeriodicZ (fun x => F v (slide 0 (zstep b * x) p)) := by
    intro x y hy
    dsimp only
    rw [e]
    refine h.periodZ ?_ (hp.slide _ _) v
    unfold Book.DeckZ Turn zstep
    have : b.cashUnit * (2 * K.pi / b.cashUnit * y) / (2 * K.pi) = y := by
      rw [← mul_assoc, mul_div_cancel₀ _ hu, mul_div_cancel_left₀ _ h2]
    rw [this]
    exact cartInt_k.mp hy
  rw [← unitZ_translate (z / zstep b) hd (lifts_spoke h.lift hp v)]
  exact integralZ_congr fun x _ => by rw [add_comm x, e, mul_div_cancel₀ _ hs]

theorem paidZ : PaidZ b (Kiln.feeZ b F) := by
  intro p hp v
  rw [feeZ_eq, sub_eq_self]
  apply (integralZ_congr (g := fun x => F v (slide 0 (zstep b*x) p) - F v p +
    Kiln.feeZ b F v p) (fun x _ => sub_eq_iff_eq_add.mp (h.shear hp v _))).trans
  rw [integralZ_add, integralZ_sub, unitZ_const, unitZ_const, feeZ_eq]
  abel

end Flight

/-! ## Pricing the fee -/

variable {q : ℝ} {v : K}

theorem price_feeZ_of_sub [GenericTheory] (hp : Walk b p)
    (hl : LiftsOn (Function.uncurry F) {z | Walk b z.2})
    (hq : ∀ z, Price q (F v (slide 0 z p) - F v p)) :
    Price q (feeZ b F v p) := by
  rw [feeZ_eq, ← unitZ_const (A := K) (F v p), ← integralZ_sub]
  rw [← zero_add q]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
    ((LiftsOn.const _).sub ((lifts_spoke hl hp v).mono (Set.subset_univ _)))
    (fun _ _ => (hq _).sub_symm)

theorem price_feeZ [GenericTheory] (hp : Walk b p)
    (hl : LiftsOn (Function.uncurry F) {z | Walk b z.2})
    (hq : ∀ z, Price q (F v (slide 0 z p))) :
    Price q (feeZ b F v p) := by
  have e : slide 0 0 p = p := by
    funext i; dsimp only [slide, Pi.add_apply]; fin_cases i <;> simp
  exact price_feeZ_of_sub hp hl fun z => (hq z).sub (e ▸ hq 0)

variable {A A' : AirJet b.page}

private theorem fee_air [GenericTheory] (hp : Walk b p) (h : Pan b A)
    (hl : LiftsOn (Function.uncurry (restJet A)) {z | Walk b z.2})
    (hs : ∀ c, Price q (A (Sky.rest v + Pi.single 1 c) p - A (Sky.rest v) p)) :
    Price q (feeZ b (restJet A) v p) := by
  apply price_feeZ_of_sub hp hl
  intro z
  dsimp only [restJet]
  rw [← h.slide hp, zero_mul, zero_mul]
  have e (u : K) : (![0,u,0] : Air) = Pi.single 1 u := by
    funext i; fin_cases i <;> simp
  rw [e]
  apply hs

theorem price_feeZ_restJet [GenericTheory] (h : Fletch b w A) (g : Pan b A)
    (hp : Walk b p) (hs : ∀ c, Price q (A (Sky.rest v + Pi.single 1 c) p - A (Sky.rest v) p)) :
    Price q (feeZ b (restJet A) v p) :=
  fee_air hp g (h.flight g).lift hs

theorem price_feeZ_restJet_sub [GenericTheory] (h : Fletch b w A) (h' : Fletch b w' A')
    (g : Pan b A) (g' : Pan b A') (hp : Walk b p)
    (hs : ∀ a c, Price q ((A-A') (a+Pi.single 1 c) p - (A-A') a p)) (v) :
    Price q (feeZ b (restJet A) v p - feeZ b (restJet A') v p) := by
  change Price q ((feeZ b (restJet A) - _) v p)
  rw [← feeZ_sub]
  exact fee_air hp (g.sub g') ((h.flight g).lift.sub (h'.flight g').lift) (hs _)

/-- Conversely a fee estimate over both slide parameters controls first
differences over the axial direction in any given sky. -/
theorem Fletch.price_shear (h : Fletch b w A) (g : Pan b A) (hp : Walk b p)
    (hu : b.ann.pocketUnit ≠ 0) (hr : b.ann.red ≠ 0)
    (hs : ∀ t z, Price q (feeZ b (restJet A) v (slide t z p)))
    {a : Air} (ha : a 2 = v) (c : K) :
    Price q (A (a+Pi.single 1 c) p - A a p) := by
  let t := (a 0 / b.ann.red) / b.ann.pocketUnit
  let z := a 1 * 3 / b.ann.pocketUnit
  let k := c * 3 / b.ann.pocketUnit
  have et : t * b.ann.pocketUnit * b.ann.red = a 0 := by
    rw [div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hr]
  have ez : z * b.ann.pocketUnit / 3 = a 1 := by
    rw [div_mul_cancel₀ _ hu, mul_div_cancel_right₀ _ (by norm_num)]
  have ek : (z+k) * b.ann.pocketUnit / 3 = a 1 + c := by
    rw [add_mul, add_div, ez, div_mul_cancel₀ _ hu, mul_div_cancel_right₀ _ (by norm_num)]
  have ac : A a p = restJet A v (slide t z p) := by
    rw [restJet, ← g.slide hp, et, ez]
    apply congrArg (fun d => A d p)
    funext i
    dsimp only [Pi.add_apply]
    fin_cases i <;> simp [Sky.rest, ha]
  have ac' : A (a+Pi.single 1 c) p = restJet A v (slide t (z+k) p) := by
    rw [restJet, ← g.slide hp, et, ek]
    apply congrArg (fun d => A d p)
    funext i
    dsimp only [Pi.add_apply]
    fin_cases i <;> simp [Sky.rest, ha]
  have e : slide t (z+k) p = slide 0 k (slide t z p) := by
    funext i
    dsimp only [slide, Pi.add_apply]
    fin_cases i <;> simp [add_assoc]
  rw [ac, ac', e, ← (h.flight g).shear (hp.slide _ _), ← e]
  exact (hs t (z+k)).sub (hs t z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
