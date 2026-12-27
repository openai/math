module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Carrier.Writer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Snowglobe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Screen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sky.SkySync

/-!
# Comparing seams

Change of origin and deck lifts. Pass concentrated ideals through the
ultraproduct. Use the convergence estimate with bound independent of mode.

- `Sky.push_ice`: carry concentrated cuts through comparisons.
- `Sky.write`: carry individual rewrite entries. Use the finite-window recipe
  to compute on both sides (windows sufficiently large uniformly in mode).
  All ingredients intertwine or push forward. Solution and uniqueness-of-output
  are subobject relations preserved in the ultraproduct.
- `Drama.ready`: specialize this argument even for the plain support check.
- `Drama.slot`: slot associated to any tightening seam.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Timepiece.Escapement

open _root_.CategoryTheory CategoryTheory Filter P2 Ramp SharedCat

variable {p : Nat.Primes}

/-- Ratio of new over old exponents. The sign convention here is that
origins move **back** by α before applying the deck shifts. Degrees of the
two deck shifts must agree. -/
def stride (α : ℝ) (g : Bool → WeilGroup p) : ℝ :=
  (p : ℝ) ^ (g false).deg * Real.exp (-α)

lemma stride_pos (α : ℝ) (g : Bool → WeilGroup p) : 0 < stride α g :=
  mul_pos (zpow_pos (by exact_mod_cast p.2.pos) _) (Real.exp_pos _)

@[simp] lemma stride_unit (α : ℝ) :
    stride (p := p) α (fun _ => 1) = Real.exp (-α) := by
  simp [stride]

/-- Coverage profiles correspond under change of chart. -/
structure Switch (α : ℝ) (g : Bool → WeilGroup p) (m m' : ℕ → Prof p) : Prop where
  deg : (g true).deg = (g false).deg
  prof : ∀ᶠ l in atTop, ∀ σ σ' : inert p,
    σ'.val = (g false)⁻¹ * σ.val * g true → m' l σ' = stride α g * m l σ

variable {α : ℝ} {g : Bool → WeilGroup p} {m m' : ℕ → Prof p} {w w' : ℝ}

lemma Switch.refl (m : ℕ → Prof p) : Switch 0 (fun _ => 1) m m where
  deg := rfl
  prof := .of_forall fun _ σ σ' h => by
    obtain rfl : σ' = σ := Subtype.ext (by simpa using h)
    simp

open MeasureTheory in
private lemma wd_eq (f : Prof p) : wd f = ∫ σ, outProf f σ := by
  have h : (inert p : Set (WeilGroup p)).indicator (outProf f) = outProf f := by
    funext σ
    by_cases e : σ ∈ inert p
    · exact Set.indicator_of_mem e _
    · exact (Set.indicator_of_notMem e _).trans (outProf_of_notMem f e).symm
  rw [← h, integral_indicator inert.isOpen.measurableSet,
    ← integral_subtype_comap inert.isOpen.measurableSet, wd_apply, ← inert.comap_volume]
  exact integral_congr_ae (ae_of_all _ fun σ => (outProf_val _ σ).symm)

open MeasureTheory in
lemma Switch.width (h : Switch α g m m') (hm : Tight m w) (hm' : Tight m' w') :
    w' = stride α g * w := by
  obtain ⟨l, e, h₁, h₂⟩ := (h.prof.and (hm.tail.and hm'.tail)).exists
  rw [← h₂.2.1, ← h₁.2.1, wd_eq, wd_eq, ← integral_mul_right_eq_self _ (g true),
    ← integral_mul_left_eq_self _ (g false)⁻¹, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  beta_reduce
  have mem : (g false)⁻¹ * σ * g true ∈ inert p ↔ σ ∈ inert p := by
    simp only [inert.mem, WeilGroup.deg_mul, h.deg]
    rw [WeilGroup.deg_inv]; omega
  by_cases hs : σ ∈ inert p
  · rw [outProf_of_mem _ (mem.mpr hs), outProf_of_mem _ hs]
    exact e _ _ rfl
  · rw [outProf_of_notMem _ (mt mem.mp hs), outProf_of_notMem _ hs, mul_zero]

variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n n' : ℕ}
variable {I : Type} [Fintype I] [LinearOrder I]
variable {i j : I} {s s' : State p I} {a b : ℝ}

variable {u : Ultrafilter ℕ}
variable {A : ℕ → Drama R z c p n} {A' : ℕ → Drama R z c p n'} {B : Block z I}
variable {θ : uW u R c n ⟶ uW u R c n'}

open scoped Topology ERankMetric

lemma tendsto_rawIce (u : Ultrafilter ℕ) (A : ℕ → Drama R z c p n) (B : Block z I)
    (X Y : Fob p) (hij : i ≠ j) (hl : s.AllLive)
    (dx : (s.rim i).depth = a • X.rate) (dy : (s.rim j).depth = b • Y.rate)
    (hm : Tight m w) :
    Tendsto (fun k => (reel R u).rawCut (uObj u A B s)
        (fun l => (A l).sync B i j X Y (m k) s))
      atTop (𝓝 ((reel R u).rawCut (uObj u A B s)
        (fun l => (A l).ice B i j X Y m s))) := by
  obtain ⟨t, Q, h, rfl⟩ := Board.through hij X.rate_nonneg Y.rate_nonneg (hl i) (hl j) dx dy
  refine Ultra.std_rawCut_tendsto _ _
    (WSys.License.error_tends (h.factor R c n) Q.x.w) ?_
  filter_upwards [hm.tail] with k hk l
  exact (A l).dist_ice B X Y h (fun _ => h.allLive _ _ hl) hm hk.2.2 Q

lemma Sky.push_ice (η : Sky u A A' B α θ) (hs : s.rot α = s')
    (X Y X' Y' : Fob p) (hij : i ≠ j) (hl : s.AllLive)
    (dx : (s.rim i).depth = a • X.rate) (dy : (s.rim j).depth = b • Y.rate)
    {a' b' : ℝ} (dx' : (s'.rim i).depth = a' • X'.rate) (dy' : (s'.rim j).depth = b' • Y'.rate)
    (ex : X' = (X.rot α).shift (g false)) (ey : Y' = (Y.rot α).shift (g true))
    (hm : Tight m w) (hm' : Tight m' w') (h : Switch α g m m') :
    ((reel R u).rawCut (uObj u A B s)
        (fun l => (A l).ice B i j X Y m s)).push (η.app hs) ≤
      (reel R u).rawCut (uObj u A' B s') (fun l => (A' l).ice B i j X' Y' m' s') := by
  have hl' : s'.AllLive := by rw [← hs, State.allLive_rot]; exact hl
  refine le_of_tendsto_of_tendsto
    ((ERankMetric.continuous_push (η.app hs)).continuousAt.tendsto.comp
      (tendsto_rawIce u A B X Y hij hl dx dy hm))
    (tendsto_rawIce u A' B X' Y' hij hl' dx' dy' hm') ?_
  subst X' Y'
  filter_upwards [hm.eventually_nonneg, h.prof] with _ hn e
  exact η.push_sync hs X Y hij hl hn _ _ _ rfl h.deg e

end BSD.P3.Timepiece.Escapement

/-! ## Application: the pair window board -/

namespace BSD.P3.Timepiece.Escapement.Drama

open _root_.CategoryTheory CategoryTheory Filter SharedCat Ramp P2 Refinement

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
variable (A : Drama R z c p n) (e : Bool ↪ Axis z) (F : Bool → Fob p)

/-- Window ink at a pair of axes. -/
def ink (m : ℕ → Prof p) : (A.stage e F).Ink :=
  fun Q => A.ice (AxBlock.of e) false true (F false) (F true) m (pairState R F Q)

variable {m m' : ℕ → Prof p} {w w' : ℝ}

theorem ink_congr (h : m =ᶠ[atTop] m') :
    A.ink e F m = A.ink e F m' :=
  funext fun _ => A.ice_congr _ _ _ _ _ h _

theorem ink_antitone (hm : Tight m w) (hm' : Tight m' w') (h : ∀ᶠ l in atTop, m l ≤ m' l) :
    A.ink e F m' ≤ A.ink e F m :=
  fun Q => A.ice_antitone _ _ _ (by decide) (pairState_live R F Q)
    (pairState_depth R F Q false) (pairState_depth R F Q true) hm hm' h

theorem ink_strong (hm : Tight m w) :
    (A.stage e F).Strong (pairDensity R c n F) (A.ink e F m) w := by
  rw [← pairBoard_factor]
  exact A.ice_strong _ _ _ (pairBoard R F) (pairState_live R F) hm

end BSD.P3.Timepiece.Escapement.Drama

namespace BSD.P3.Timepiece.Escapement.Switch

open P2 Ramp

variable {p : Nat.Primes} {m m' : ℕ → Prof p} {α : ℝ} {g : Bool → WeilGroup p}
variable (R : Realization)
variable {F F' : Bool → Fob p}
variable (eq : ∀ b, F' b = ((F b).rot α).shift (g b))
include eq

lemma paints_eq : ∀ b, (paints R F b).rot α = paints R F' b := by
  intro b
  simp [paints, eq, Fob.wet_rot]

lemma kappa_eq (h : Switch α g m m') (b : Bool) :
    (F' b).kappa R = stride α g * (F b).kappa R := by
  have d : (g b).deg = (g false).deg := by cases b; rfl; exact h.deg
  rw [eq, Fob.kappa_shift, Fob.kappa_rot, d, ← mul_assoc, stride]

lemma panel_eq (h : Switch α g m m') (Q : Quad) :
    panel R F' (Q.scale _ (stride_pos α g)) = panel R F Q := by
  ext b
  all_goals
    simp only [panel, Quad.scale_ax, Seg.div_lo, Seg.div_hi, Seg.scale_lo, Seg.scale_hi,
      h.kappa_eq R eq, mul_div_mul_left _ _ (stride_pos α g).ne']

end BSD.P3.Timepiece.Escapement.Switch

namespace BSD.P3.Timepiece.Escapement

open _root_.CategoryTheory CategoryTheory Limits SharedCat Ramp P2 Refinement

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n n' : ℕ}

/-! ## From cuts to slots -/

/-- Entry certificate at one box. Here a and b in normalized cell units. -/
private def Scene (A : Drama R z c p n) (e : Bool ↪ Axis z) (F : Bool → Fob p)
    (s : Bool → Seg) (m : ℕ → Prof p) (j k : Bool → ℤ) (i : Bool) (a b : ℝ)
    (x : End (W R c n)) : Prop :=
  let B := AxBlock.of e
  let w := paints R F
  Sparkle (A.send B w s j) (A.read B w s k)
    (A.ice B false true (F false) (F true) m (State.canvas w s))
    (imageSubobject (A.pane B w s i a b)) x.coeHom

variable {α : ℝ} {g : Bool → WeilGroup p} {m m' : ℕ → Prof p} {w w' : ℝ}
variable {u : Ultrafilter ℕ}
variable {A : ℕ → Drama R z c p n} {A' : ℕ → Drama R z c p n'}
variable {θ : uW u R c n ⟶ uW u R c n'}
variable {e : Bool ↪ Axis z} {F F' : Bool → Fob p}

omit [R.World] in
private lemma raw_push {X Y : (reel R u).Raw}
    {f : ∀ l, X.rep l ⟶ X.rep l} {g : ∀ l, Y.rep l ⟶ Y.rep l} {θ : X ⟶ Y}
    (h : (reel R u).rawArrow X X f ≫ θ = θ ≫ (reel R u).rawArrow Y Y g) :
    ((reel R u).rawCut X (fun l => imageSubobject (f l))).push θ ≤
      (reel R u).rawCut Y (fun l => imageSubobject (g l)) := by
  rw [Ultra.rawCut_image, Ultra.rawCut_image, ← Subobject.image_comp, h]
  exact imageSubobject_comp_le ..

private lemma Sky.on_scene
    (η : Sky u A A' (AxBlock.of e) α θ)
    (eq : ∀ b, F' b = ((F b).rot α).shift (g b))
    (hm : Tight m w) (hm' : Tight m' w') (h : Switch α g m m')
    {s : Bool → Seg} {j k : Bool → ℤ} {i : Bool} {a b : ℝ}
    {x : ℕ → End (W R c n)} {x' : ℕ → End (W R c n')}
    (hx : ∀ l, Scene (A l) e F s m j k i a b (x l))
    (hx' : ∀ l, Scene (A' l) e F' s m' j k i a b (x' l)) :
    (reel R u).rawArrow (uW u R c n) _ (fun l => (x l).coeHom) ≫ θ =
      θ ≫ (reel R u).rawArrow _ (uW u R c n') (fun l => (x' l).coeHom) := by
  unfold Scene at hx hx'
  have ep := Switch.paints_eq R eq
  have hs := State.canvas_rot _ s ep
  refine (Sparkle.raw (reel R u) (uW u R c n)
    (uObj u A (AxBlock.of e) (State.canvas (paints R F) s)) hx).natural
    (Sparkle.raw (reel R u) (uW u R c n')
      (uObj u A' (AxBlock.of e) (State.canvas (paints R F') s)) hx')
    θ (η.app hs) ?_ ?_ ?_ ?_
  · exact η.send _ s ep j
  · exact η.read _ s ep k
  · exact η.push_ice hs _ _ _ _ (by decide) (State.canvas_live _ _)
      (Rim.depth_roll_wet ..) (Rim.depth_roll_wet ..)
      (Rim.depth_roll_wet ..) (Rim.depth_roll_wet ..) (eq false) (eq true) hm hm' h
  · apply raw_push
    exact η.pane _ s ep i a b

open Filter

private lemma Sky.on_entry
    (η : Sky u A A' (AxBlock.of e) α θ)
    (eq : ∀ b, F' b = ((F b).rot α).shift (g b))
    (hm : Tight m w) (hm' : Tight m' w') (h : Switch α g m m')
    {j k : Bool → ℤ} {i : Bool} {a a' : ℝ} (ha : a' = stride α g * a)
    {x : ℕ → End (W R c n)} {x' : ℕ → End (W R c n')}
    (hx : ∀ᶠ Q in Quad.huge, ∀ l, Scene (A l) e F (panel R F Q) m j k i
      (a / (F i).kappa R) ((a + w) / (F i).kappa R) (x l))
    (hx' : ∀ᶠ Q in Quad.huge, ∀ l, Scene (A' l) e F' (panel R F' Q) m' j k i
      (a' / (F' i).kappa R) ((a' + w') / (F' i).kappa R) (x' l)) :
    (reel R u).rawArrow (uW u R c n) _ (fun l => (x l).coeHom) ≫ θ =
      θ ≫ (reel R u).rawArrow _ (uW u R c n') (fun l => (x' l).coeHom) := by
  have hs := stride_pos α g
  rw [ha, h.width hm hm', ← mul_add, h.kappa_eq R eq i,
    mul_div_mul_left _ _ hs.ne', mul_div_mul_left _ _ hs.ne'] at hx'
  obtain ⟨Q, hc, hc'⟩ := (hx.and ((Quad.tendsto_scale _ hs).eventually hx')).exists
  rw [h.panel_eq R eq Q] at hc'
  exact η.on_scene eq hm hm' h hc hc'

open BSDSpec.Timepiece.Comb

section
variable {K : Type} (L : Drama R z c p n) (charts : K → Fob p)
variable (e : Bool ↪ Axis z) (k : Bool → K)

theorem Drama.ink_regular (hm : Tight m w) :
    (L.carrier charts e k).Regular (L.ink e (charts ∘ k) m) w := by
  unfold Carrier.Regular
  rw [L.frame_density]
  exact L.ink_strong _ _ hm

abbrev Drama.inkWrite (m : ℕ → Prof p) (w : ℝ) (i : Bool) (a : ℝ) :
    LM Bool (End (W R c n)) :=
  (L.carrier charts e k).write (L.ink e (charts ∘ k) m) w i a

private lemma Drama.illuminates (hm : Tight m w) (j k' : Bool → ℤ) (i : Bool) (a : ℝ)
    {Q : Quad} (l : Q.Lens (fun b => (charts (k b)).kappa R) j k' i a w 0) :
    Scene L e (charts ∘ k) (panel R (charts ∘ k) Q) m j k' i
      (a / (charts (k i)).kappa R) ((a + w) / (charts (k i)).kappa R)
      ((L.inkWrite charts e k m w i a).entry k' j) := by
  have h := (L.carrier charts e k).write_recipe (L.ink_regular charts e k hm) l
  rw [Carrier.band, congrArg (fun f => imageSubobject f)
    (L.carrier_mask charts e k Q i a (a + w))] at h
  exact ⟨h.1, (le_of_eq (inf_comm ..)).trans h.2⟩

end

variable {K K' : Type}

/-- Intertwining for entries of the rewrite projections. -/
theorem Sky.write (η : Sky u A A' (AxBlock.of e) α θ)
    (f : K → Fob p) (f' : K' → Fob p) (k : Bool → K) (k' : Bool → K')
    (eq : ∀ b, f' (k' b) = ((f (k b)).rot α).shift (g b))
    (hm : Tight m w) (hm' : Tight m' w') (h : Switch α g m m')
    {a a' : ℝ} (ha : a' = stride α g * a) (i : Bool) (j t : Bool → ℤ) :
    (reel R u).rawArrow (uW u R c n) _
        (fun l => (((A l).inkWrite f e k m w i a).entry t j).coeHom) ≫ θ =
      θ ≫ (reel R u).rawArrow _ (uW u R c n')
        (fun l => (((A' l).inkWrite f' e k' m' w' i a').entry t j).coeHom) :=
  η.on_entry (F := f ∘ k) (F' := f' ∘ k') eq hm hm' h ha
    ((Quad.eventually_lens ..).mono fun _ hl l => (A l).illuminates f e k hm j t i a hl)
    ((Quad.eventually_lens ..).mono fun _ hl l => (A' l).illuminates f' e k' hm' j t i a' hl)

section
variable (L : Drama R z c p n) (L' : Drama R z c p n')

/-- Special case of `Sky.write`: plain film map, no ultrafilter or rotation.
Deck relabeling allowed. -/
lemma Drama.write_rel
    (f : K → Fob p) (f' : K' → Fob p) (k : Bool → K) (k' : Bool → K')
    (eq : ∀ b, f' (k' b) = (f (k b)).shift (g b))
    (hm : Tight m w) (hm' : Tight m' w') (h : Switch 0 g m m')
    {a a' : ℝ} (ha : a' = stride 0 g * a)
    (θ : W R c n ⟶ W R c n')
    (η : L.film (AxBlock.of e) ⟶ L'.film (AxBlock.of e))
    (hη : θ ≫ (L'.pass _).hom = (L.pass _).hom ≫ η.app _)
    (i : Bool) (j t : Bool → ℤ) :
    ((L.inkWrite f e k m w i a).entry t j).coeHom ≫ θ =
      θ ≫ ((L'.inkWrite f' e k' m' w' i a').entry t j).coeHom := by
  have s := (Sky.still (pure 0) η hη).write f f' k k' (fun b => by rw [eq, Fob.rot_zero])
    hm hm' h ha i j t
  rw [Ultra.rawArrow_comp_rawArrow, Ultra.rawArrow_comp_rawArrow] at s
  exact reel_eq (pure 0) s
end

namespace Drama
variable (L : Drama R z c p n) (charts : K → Fob p) (e : Bool ↪ Axis z) (k : Bool → K)

/-- The slots will indeed be supported on their pair of axes: a rewrite entry
commutes with any θ extending to this pair block, by intertwining at identity switch. -/
theorem ready (hm : Tight m w) :
    (L.carrier charts e k).Ready (L.ink e (charts ∘ k) m) w where
  regular := L.ink_regular charts e k hm
  supported i a t j := by
    change _ ∈ L.support (Finset.univ.map e)
    rw [L.mem_support]
    intro θ hθ
    obtain ⟨_, eq⟩ := (hθ (AxBlock.of e) (by
      rw [AxBlock.of_s, Finset.coe_map, Finset.coe_univ, Set.image_univ])).exists
    exact L.write_rel L charts charts k k (by simp) hm hm (Switch.refl _) (show a = _ by simp)
      θ _ eq i j t

/-- The slot from a tightening seam. -/
def slot (m : ℕ → Prof p) (w : ℝ) (hm : Tight m w) : Slot (L.frame charts e k) w :=
  (L.carrier charts e k).slot _ _ (L.ready charts e k hm)

theorem slot_write (hm : Tight m w) :
    (L.slot charts e k m w hm).write =
      (L.carrier charts e k).write (L.ink e (charts ∘ k) m) w := rfl

theorem slot_match (hm : Tight m w) :
    (L.carrier charts e k).Match (L.ink e (charts ∘ k) m) (L.slot charts e k m w hm) :=
  Carrier.slot_match ..

theorem slot_shrink (hm : Tight m w) (hm' : Tight m' w')
    (h : ∀ᶠ l in atTop, m l ≤ m' l) :
    (L.slot charts e k m w hm).Restricts (L.slot charts e k m' w' hm') :=
  Carrier.slot_restrict _ _ _ (L.ink_antitone e _ hm hm' h)

/-- Deck relabeling. -/
theorem slot_switch (charts' : K' → Fob p) (k' : Bool → K')
    (eq : ∀ b, charts' (k' b) = (charts (k b)).shift (g b))
    (hm : Tight m w) (hm' : Tight m' w') (h : Switch 0 g m m')
    {a a' : ℝ} (ha : a' = stride 0 g * a) (i : Bool) :
    (L.slot charts e k m w hm).write i a =
      (L.slot charts' e k' m' w' hm').write i a' := by
  refine LM.ext fun t j => End.ext ?_
  have s := L.write_rel (e := e) L charts charts' k k' eq hm hm' h ha
    (𝟙 _) (𝟙 _) ((Category.id_comp _).trans (Category.comp_id _).symm) i j t
  rw [Category.comp_id, Category.id_comp] at s
  exact s

end Drama
end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
