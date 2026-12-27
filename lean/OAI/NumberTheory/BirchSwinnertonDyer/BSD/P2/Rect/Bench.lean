module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Resonance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Tour

/-!
Context for negative extension. The first construction produces
projectors for seam kernels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc SharedCat
attribute [local instance 2000] Preorder.smallCategory

open Stage _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d e : Stage}
variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]
variable {F : SensorSystem R C} {rk : Rank R}


/-- Projector realizing a given sensor subobject (pointwise). -/
def Models (F : SensorSystem R C) {S : ι → Subring R} {P : VP L b S}
    (U : ∀ j z, Subobject ((feel F j z).obj P)) (p : P ⟶ P) : Prop :=
  p ≫ p = p ∧ ∀ j z, imageSubobject ((feel F j z).map p) = U j z

/-- Context for negative extension. -/
structure Bench {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
    [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]
    (r : Pole) (L : Plot R) (M : Support A R) (F : SensorSystem R C)
    (d e : Stage) where
  g : d.Grow e
  X : Scalar (d.page A r) L M
  rank : Rank R
  sound : F.Sound L M rank
  lit : Lit d X.toScalarCore F
  hr : 0 < mass r

section
variable {S : ι → Subring R} {P : VP L b S}

theorem models_tight (Snd : F.Sound L M rk) (closed : ∀ j, rk.Closed (S j))
    (U : ∀ j z, Subobject ((feel F j z).obj P))
    {Q : VP L b.bump (fun j => S j.1)}
    (f : (VP.expand b).obj P ⟶ Q) (l : Q ⟶ (VP.expand b).obj P)
    (h : ∀ j : ι × ℕ, ∀ z,
      (U j.1 z).arrow ≫ (feel F j z).map f ≫ (feel F j z).map l = (U j.1 z).arrow)
    (c : ℝ) (c0 : 0 ≤ c)
    (w : ∀ j z, heft F Q j z ≤ size (U j.1 z) + c * Real.exp (- b.bump.u j)) :
    ∃ p, Models F U p := by
  let X : SensorPi C ι := fun t => U t.1 t.2
  let i : X ⟶ F.sense.obj P := fun t => (U t.1 t.2).arrow
  have : Mono i := ⟨fun g g' h => funext fun t =>
    (cancel_mono (U t.1 t.2).arrow).mp (congrArg (fun u => u t) h)⟩
  obtain ⟨Z,u,g,m,e⟩ := descend_tight Snd closed i f l
    (funext fun t => h t.1 t.2) ⟨c,c0,w⟩
  refine ⟨retraction g ≫ g,?_,fun j z => ?_⟩
  · rw [Category.assoc,IsSplitMono.id_assoc]
  let G := SensorPi.eval (C := C) j z
  have r : (feel F j z).map g = G.map u.hom ≫ (U j z).arrow :=
    congrArg (fun a => a (j,z)) e
  change imageSubobject ((feel F j z).map (retraction g ≫ g)) = U j z
  rw [Functor.map_comp,Subobject.image_comp_epi,r]
  refine (Subobject.image_comp_epi (G.map u.hom) _).trans ?_
  change imageSubobject (U j z).arrow = _
  rw [imageSubobject_mono]
  simp

end

theorem width_header {s t : Sv I b} {m} {B} (w : widths s B = m) :
    widths t B = m + rent (t - s) :=
  sub_eq_iff_eq_add.mp ((widths_sub t s B).trans w)

namespace Bench

variable (W : Bench r L M F d e)

abbrev old := W.X.toScalarCore
abbrev H : WindowLaw d W.old := W.lit.clear.toWindowLaw

include W in theorem rate (I : Type) [Finite I] : 0 ≤ factor I (mass r) :=
  (factor_pos I W.hr).le

theorem closed (k : ι → I ↪ A) (j) : W.rank.Closed (M (Set.range (k j))) :=
  W.sound.closed (Set.finite_range _)

variable (k : ι → I ↪ A)

theorem gauge (t : d.RowV I b) : Gauge F W.old k t :=
  fun j z => ((W.lit.bright z).superb (k j) (rowAt j t)).volume

/-- Length at an upper kernel for seam increase. -/
theorem kernel_size (k : I ↪ A) (s : e.Row I) (t : d.Row I)
    (h : s.val ≤ t.val) (z B) :
    size (seamKernel ((testWin d W.old (F.eval z) k).obj t) B (t.val - s.val)) =
      factor I (mass r) * vol s.val.offset B := by
  rw [((W.lit.bright z).superb k t).kernel B _ (sub_nonneg.mpr h)
    (t.property.null.sub s.property.null),SeamTuple.offset_sub,sub_sub_cancel]

variable (s : e.RowV I b) (t : d.RowV I b) (h : s.val ≤ t.val)
variable {m : I → Wv b}

abbrev kernel (B) := targetK F W.old k t B (t.val - s.val)

include h in theorem size_K (B) (j z) :
    size (W.kernel k s t B j z) =
      factor I (mass r) * target (widths s.val B) j :=
  W.kernel_size (k j) (rowAt j s) (rowAt j t) (fun i l => h i l j) z (atPole j B)

theorem cost {s} (B) (u : Tape m (t.val-s)) (j z) :
    heft F ((W.H.ink k t).obj (reading B u.nn_fat)) j z ≤
      factor I (mass r) * target m j +
        factor I (mass r) * Real.exp (- b.u j) := by
  rw [(W.gauge k t).heft_read,← mul_add]
  exact mul_le_mul_of_nonneg_left (u.cost j) (W.rate I)

include h

/-- Projector, in the original VP category. -/
theorem projector (B) :
    ∃ p, Models F (W.kernel k s t B) p := by
  let g := LensChange.bump b
  let m := widths (g.row s).val (g.box B)
  obtain ⟨u⟩ := tape_exists m
    (s := (g.row t).val - (g.row s).val) (sub_nonneg.mpr (g.seam.monotone h))
  obtain ⟨l,hl⟩ := W.H.recover F (g.key k) (g.row t)
    (B := g.box B) (width_header rfl) u
  apply models_tight W.sound (W.closed k) (W.kernel k s t B)
    (W.H.read (g.key k) (g.row t) (g.box B) u.nn_fat) l hl _ (W.rate I)
  intro j z
  rw [W.size_K k s t h]
  exact W.cost (g.key k) (g.row t) (g.box B) u j z

omit h in theorem fixing {T : Type*} [Category* T] [Abelian T]
    {X Y : T} {i : X ⟶ Y} {U : Subobject Y} (e : imageSubobject i = U)
    {l : Y ⟶ Y} (r : U.arrow ≫ l = U.arrow) : i ≫ l = i := by
  subst U
  simpa [← Category.assoc] using congrArg (fun u => factorThruImageSubobject i ≫ u) r

variable {B : I → Pv b}
variable {P : VP L b (fun j => M (Set.range (k j)))}
variable (i : P ⟶ (pane W.old k t).obj B)
  (split : IsSplitMono i)
  (im : ∀ j z, imageSubobject ((feel F j z).map i) = W.kernel k s t B j z)
variable (tape : Tape m (t.val - s.val)) (w : widths s.val B = m)

include split im

theorem heft_eq (j z) :
    heft F P j z = factor I (mass r) * target (widths s.val B) j := by
  rw [← W.size_K k s t h B j z,← im,size_imageSubobject,rk_of_mono]

include w

omit h in theorem read_split :
    IsSplitMono (i ≫ W.H.read k t B tape.nn_fat) := by
  obtain ⟨l,hl⟩ := W.H.recover F k t (width_header w) tape
  have e : (i ≫ W.H.read k t B tape.nn_fat) ≫ l = i := by
    rw [Category.assoc]
    refine felt_ext W.sound (fun j z => ?_)
    rw [Functor.map_comp,Functor.map_comp]
    exact fixing (im j z) (hl j z)
  exact splitMono_left _ l (by rwa [e])

/-- On the kernel, evaluation on the main readings becomes invertible
in the near quotient. -/
theorem read_near {ρ} (hρ : ErrorRate.near b.u ≤ ρ) :
    IsIso ((W.rank.Q ρ).map (i ≫ W.H.read k t B tape.nn)) := by
  rw [W.H.read_share k t B tape.nn tape.sub, ← Category.assoc,Functor.map_comp]
  apply iso_comp
  · have := W.read_split k s t i split im tape w
    refine full_near W.sound hρ inferInstance ⟨_, W.rate I,fun j z => ?_⟩
    change heft F ((W.H.ink k t).obj (reading B tape.nn_fat)) j z ≤ heft F P j z + _
    rw [W.heft_eq k s t h i split im,w]
    exact W.cost k t B tape j z
  · have := (W.H.ink_arc k t).share B tape.nn tape.sub
    refine full_near_epi W.sound hρ inferInstance ⟨_, W.rate I,fun j z => ?_⟩
    change heft F ((W.H.ink k t).obj (reading B tape.nn_fat)) j z ≤ heft F ((W.H.ink k t).obj (reading B tape.nn)) j z + _
    rw [(W.gauge k t).heft_read W.H _ tape.nn,bulk_target tape.size]
    exact W.cost k t B tape j z

end Bench
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
