module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PacketListen

@[expose] public section
noncomputable section

/-!
One concrete spectral cut on a stock by side copies.
A split of an integer signal into two has a spectral gap at the requested
slope; it may also enlarge the alphabet. The cut property holds persistently.
Also if (in any ready continuation) the old symbol is constant on quiet pairs
there, so is the new one.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Stock

open NumberField Gates

variable {F K A B C : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {X : Stock F A} {Y : Stock F B} {Z : Stock F C} {e : Axis}
/-- A descendant inheriting a symbol. -/
structure Yields (X : Stock F A) (e : Axis) (Y : Stock F B) (pull : B → A) : Prop where
  cont : X.Continues e (Y.map pull)
  ready : Y.Ready e

variable {p : B → A} {q : C → B} {v : FPlace F}

lemma Ready.self (h : X.Ready e) : X.Yields e X id :=
  ⟨Continues.refl ..,h⟩

lemma Continues.yields {Y : Stock F A} (h : X.Continues e Y) (r : Y.Ready e) :
    X.Yields e Y id := ⟨h,r⟩

lemma Yields.trans (h : X.Yields e Y p) (k : Y.Yields e Z q) :
    X.Yields e Z (p ∘ q) := ⟨h.cont.trans (k.cont.map p),k.ready⟩

lemma Yields.mem (h : X.Yields e Y p) {b} (hb : b ∈ Y.values) : p b ∈ X.values := by
  rw [← h.cont.values,values_map]
  exact Set.mem_image_of_mem _ hb

lemma Tagged.yields {g : K →ₐ[ℚ] F} {I : Band} {m} {x : A → 𝓞 K}
    (hx : X.Tagged e g I m x) (h : X.Yields e Y p) :
    Y.Tagged e g I m (x ∘ p) := hx.of_signal (h.cont.map x)

lemma Also.yields_agree {x : A → C} (hx : (X.map x).Also e.val)
    (h : X.Yields e Y p) (v : FPlace F) :
    Y.Agree e v (x ∘ p) := hx.desc_agree (Y := Y) (y := x ∘ p) (h.cont.map x) v

/-- An economic step also guaranteeing persistent recovery via agreement. -/
structure Upgrade (X : Stock F A) (e : Axis) (Y : Stock F B) (prev : B → A) (β : ℝ) : Prop
    extends X.Yields e Y prev where
  height : Y.height ≤ X.height
  entropy : X.entropy e.val ≤ Y.entropy e.val + β
  recover : ∀ {C : Type} {Z : Stock F C} {pull : C → B} {v : FPlace F},
    Y.Yields e Z pull → Z.Agree e v (prev ∘ pull) → Z.Agree e v pull

variable {β γ : ℝ}

lemma Ready.upgrade (h : X.Ready e) : X.Upgrade e X id 0 :=
  ⟨h.self,le_rfl,(add_zero _).ge,fun _ g => g⟩

lemma Upgrade.mono (h : X.Upgrade e Y p β) (le : β ≤ γ) :
    X.Upgrade e Y p γ :=
  { h with entropy := h.entropy.trans (by gcongr) }

lemma Upgrade.trans (h : X.Upgrade e Y p β) (k : Y.Upgrade e Z q γ) :
    X.Upgrade e Z (p ∘ q) (β + γ) where
  toYields := h.toYields.trans k.toYields
  height := k.height.trans h.height
  entropy := by linarith only [h.entropy,k.entropy]
  recover via g := k.recover via (h.recover (k.toYields.trans via) g)

open Realize
open scoped RealInnerProductSpace
variable {x : A → 𝓞 K} {P : Page} {d : Plane} {l : Line} {a t T : ℝ}
lemma Shade.cone (h : (X.map x).Shade e P d) (r : X.Ready e) :
    Cone P (-d) (r.read v x) := by
  rw [cone_window]
  intro t ht b hb
  rw [BandAlg.twistPrism_proj,r.read_val]
  refine h.readK ((Cell.axBound_band (neg_ne_zero.mpr ht.ne') ht.ne').mono inf_le_right)
    (neg_pos.mpr hb) (fun q hq => ?_)
  have w := (Cell.mem_cut hb.ne).mp (Cell.mem_inf.mp hq).1
  rw [inner_neg_left] at w
  exact (neg_lt.mp w).le

lemma LegShade.above (h : (X.map x).LegShade e l.axis l.line.pos a) (r : X.Ready e) :
    Above l (r.read v x) a := by
  rw [above_iff (fits_sheet l),
    show slope e l.axis a = legDir e l.axis a 1 from by ext <;> simp [Realize.slope,axis,legDir]]
  exact (h.pos _ (congrArg TLine.pos (fits_sheet l l rfl))).cone r

lemma LegShade.below (h : (X.map x).LegShade e l.axis l.line.neg a) (r : X.Ready e) :
    Below l (r.read v x) (-a) :=
  (LegShade.above (l := l.rev) h r).rev

lemma CompactShade.short (h : (X.map x).CompactShade e T) (r : X.Ready e) :
    Short (r.read v x) T :=
  fun _ => ⟨(h _ _).below r,(h _ _).above r⟩

/-- Exhaustion on a cut. -/
lemma Agree.cut {y z : A → 𝓞 K} (hx : X.Agree e v x) {r : X.Ready e}
    (c : CutPair l a T (r.read v x) (r.read v y) (r.read v z)) :
    X.Agree e v z := by
  rw [r.read_quiet] at hx ⊢
  intro I
  obtain ⟨δ,-,hz⟩ := (c.eventually_listen I).exists
  rw [← hz,down_apply]
  exact Gates.Ink.sub _ (hx I) (Gates.Ink.up _ (hx I) _ _ _)

def Split (Y : Stock F (A × ℤ)) (e : Axis) (f : A → ℤ) (l : Line) (a T : ℝ)
    (K : Type) [Field K] [NumberField K] :=
  ∀ {C : Type} {Z : Stock F C} {q : C → A × ℤ} (k : Y.Yields e Z q)
    (v : FPlace F) (s : ℤ →+ 𝓞 K),
    CutPair l a T
      (k.ready.read v (fun c => s (f (q c).1)))
      (k.ready.read v (fun c => s (f (q c).1 - (q c).2)))
      (k.ready.read v (fun c => s (q c).2))

lemma Split.recover {Y : Stock F (A × ℤ)} {f : A → ℤ} {q : C → A × ℤ}
    (h : Y.Split e f l a T K) (k : Y.Yields e Z q)
    (hq : Z.Agree e v (Prod.fst ∘ q)) : Z.Agree e v q := by
  have hg := hq.map (fun a => (f a : 𝓞 K))
  have hz := hg.cut (h k v (Int.castAddHom _))
  intro u
  exact Prod.ext (hq u) (Int.cast_injective (hz u))

variable (K X e) in
theorem split_step (f : A → ℤ) {b : ℝ}
    (hb : 1 ≤ b) (hf : ∀ x ∈ X.values, |(f x : ℝ)| ≤ b)
    (hβ : 0 < β) (hu : β ≤ 1) (l : Line) (a : ℝ) :
    ∃ Y : Stock F (A × ℤ), X.Upgrade e Y Prod.fst β ∧
      Y.Split e f l a (Side.window b β) K ∧
      ∀ y ∈ Y.values, |(y.2 : ℝ)| ≤ 20*b/β ∧ |(↑(f y.1 - y.2 : ℤ) : ℝ)| ≤ 20*b/β := by
  obtain ⟨Y,r,c,h,e',w,cz,cy,lz,ly⟩ := X.slope_split e f hb hf hβ hu l.axis l.line a
  let T := Side.window b β
  suffices cut : Y.Split e f l a T K from
    ⟨Y,⟨⟨c,r⟩,h,e',fun k => cut.recover k⟩,cut,w⟩
  intro C Z q k v s
  refine ⟨?_, Side.window_pos hb hβ, ?_, ?_, ?_, ?_⟩
  · rw [← map_add]
    apply congrArg
    ext1
    simp
  · rw [show a + 1/T = -(-a - T⁻¹) from by ring]
    apply LegShade.below
    exact (ly.cont (k.cont.map _)).map s
  · rw [one_div]
    apply LegShade.above
    exact (lz.cont (k.cont.map _)).map s
  · apply CompactShade.short
    exact (cy.cont (k.cont.map _)).map s
  · apply CompactShade.short
    exact (cz.cont (k.cont.map _)).map s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock
