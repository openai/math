import OAI.Geometry.Skein.CylinderMovie.MovieOperations

/-!
Restrictions near the ends determine the endpoints of a cylinder field. Constant time extension
realizes a spatial field at every slice.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

lemma startFilter_neBot : NeBot startFilter := by
  refine Filter.neBot_iff.mpr ?_
  intro he
  obtain ⟨a, ha⟩ := eventually_startFilter.mp (show ∀ᶠ _ in startFilter, False by rw [he]; simp)
  obtain ⟨t, h, k⟩ := exists_between a.property.1
  exact ha ⟨t, h, k.trans a.property.2⟩ k

lemma endFilter_neBot : NeBot endFilter := by
  refine Filter.neBot_iff.mpr ?_
  intro he
  obtain ⟨a, ha⟩ := eventually_endFilter.mp (show ∀ᶠ _ in endFilter, False by rw [he]; simp)
  obtain ⟨t, h, k⟩ := exists_between a.property.2
  exact ha ⟨t, a.property.1.trans h, k⟩ h

attribute [local instance] startFilter_neBot endFilter_neBot

variable {k m n : ℕ} {A : OpenManifold m} {B : OpenManifold n} {C : OpenManifold k}
variable {f : A.X → B.X}
variable {z : A.X} {t : OpenUnit}

/-- Constant in time. -/
abbrev pause (p : Field A) : Field (A.prod openUnitInterval) :=
  gaugePull (A.prod openUnitInterval) Prod.fst 1 p

abbrev sample (A : OpenManifold m) (f : A.X → B.X)
    (P : Field (B.prod openUnitInterval)) : Field (A.prod openUnitInterval) :=
  gaugePull (A.prod openUnitInterval) (B := B.prod openUnitInterval) (Prod.map f id) 1 P

lemma pause_cancel {p q : Field A} :
    pause p (z, t) = pause q (z, t) ↔ p z = q z := by
  refine gaugePull_cancel (A := A.prod openUnitInterval) (f := Prod.fst) ?_
  rw [d_fst]
  exact fun v => ⟨(v, 0), rfl⟩

lemma sample_mono {P Q : Field (B.prod openUnitInterval)} (h : P (f z, t) = Q (f z, t)) :
    sample A f P (z, t) = sample A f Q (z, t) := gaugePull_mono h

lemma sample_cancel (hf : LocalDiffeoAt A B f z) {P Q : Field (B.prod openUnitInterval)} :
    sample A f P (z, t) = sample A f Q (z, t) ↔ P (f z, t) = Q (f z, t) :=
  gaugePull_cancel (hf.prod localDiffeoAt_id).bij.2

lemma sample_id (P : Field (A.prod openUnitInterval)) : sample A id P = P := gaugePull_id _

lemma sample_smooth (hf : SmoothAt A B f z) :
    SmoothAt (A.prod openUnitInterval) (B.prod openUnitInterval) (Prod.map f id) (z, t) :=
  (hf.comp smoothAt_fst).pair smoothAt_snd

lemma sample_comp {g : B.X → C.X} (hf : SmoothAt A B f z) (hg : SmoothAt B C g (f z))
    (P : Field (C.prod openUnitInterval)) :
    sample A f (sample B g P) (z, t) = sample A (g ∘ f) P (z, t) := by
  unfold sample
  rw [gaugePull_comp (sample_smooth hf) (sample_smooth hg), mul_one]
  rfl

lemma sample_germ {f' : A.X → B.X} (he : f =ᶠ[𝓝 z] f')
    (P : Field (B.prod openUnitInterval)) :
    sample A f P (z, t) = sample A f' P (z, t) :=
  gaugePull_germ _ ((he.comp_tendsto (continuous_fst.continuousAt (x := (z, t)))).mono
    fun _ h => Prod.ext h rfl) rfl

lemma sample_pause (hf : SmoothAt A B f z) (p : Field B) :
    sample A f (pause p) (z, t) = pause (gaugePull A f 1 p) (z, t) := by
  unfold sample pause
  rw [gaugePull_comp (sample_smooth hf) smoothAt_fst,
    gaugePull_comp (A := A.prod openUnitInterval) (x := (z, t)) smoothAt_fst hf]
  rfl

variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {s : Background h M}
variable {x y : DecoratedTangle s} {P : Field (Ambient M)}

lemma EndCondition.start {u} {p : Field (Inner M)} (hP : EndCondition x y P)
    (h : ∀ᶠ t in startFilter, P (u, t) = pause p (u, t)) :
    x.field u = p u := by
  obtain ⟨t, h₁, h₂⟩ := (hP.initialSlice.and h).exists
  exact pause_cancel.mp ((h₁ u).symm.trans h₂)

lemma EndCondition.finish {u} {p : Field (Inner M)} (hP : EndCondition x y P)
    (h : ∀ᶠ t in endFilter, P (u, t) = pause p (u, t)) :
    y.field u = p u := by
  obtain ⟨t, h₁, h₂⟩ := (hP.finalSlice.and h).exists
  exact pause_cancel.mp ((h₁ u).symm.trans h₂)

lemma EndCondition.unique {x' y' : DecoratedTangle s} {P' : Field (Ambient M)}
    (hP : EndCondition x y P) (hP' : EndCondition x' y' P') (e : P = P') :
    x = x' ∧ y = y' := by
  subst P'
  exact ⟨DecoratedTangle.ext (funext fun u => hP.start (hP'.initialSlice.mono fun _ h => h u)),
    DecoratedTangle.ext (funext fun u => hP.finish (hP'.finalSlice.mono fun _ h => h u))⟩

lemma EndCondition.stationary {u} (hP : EndCondition x y P)
    (h : ∀ t, P (u, t) = still x (u, t)) :
    y.field u = x.field u :=
  hP.finish (.of_forall h)

variable {F : A.X → M.inside.X}

lemma EndCondition.before (hP : EndCondition x y P) :
    ∀ᶠ t in startFilter, ∀ z, SmoothAt A (Inner M) F z →
      sample A F P (z, t) = pause (gaugePull A F 1 x.field) (z, t) := by
  filter_upwards [hP.initialSlice] with t ht z hf
  exact (sample_mono (ht _)).trans (sample_pause hf _)

lemma EndCondition.after (hP : EndCondition x y P) :
    ∀ᶠ t in endFilter, ∀ z, SmoothAt A (Inner M) F z →
      sample A F P (z, t) = pause (gaugePull A F 1 y.field) (z, t) := by
  filter_upwards [hP.finalSlice] with t ht z hf
  exact (sample_mono (ht _)).trans (sample_pause hf _)

lemma EndCondition.sample_start (hP : EndCondition x y P) (hf : SmoothAt A (Inner M) F z)
    {p : Field A} (h : ∀ᶠ t in startFilter, sample A F P (z, t) = pause p (z, t)) :
    gaugePull A F 1 x.field z = p z := by
  obtain ⟨t, h₁, h₂⟩ := ((hP.before (A := A) (F := F)).and h).exists
  exact pause_cancel.mp ((h₁ _ hf).symm.trans h₂)

lemma EndCondition.sample_finish (hP : EndCondition x y P) (hf : SmoothAt A (Inner M) F z)
    {p : Field A} (h : ∀ᶠ t in endFilter, sample A F P (z, t) = pause p (z, t)) :
    gaugePull A F 1 y.field z = p z := by
  obtain ⟨t, h₁, h₂⟩ := ((hP.after (A := A) (F := F)).and h).exists
  exact pause_cancel.mp ((h₁ _ hf).symm.trans h₂)

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm
open scoped ContDiff

lemma lowerReg :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation lower :=
  Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_pos_val.comp
    (Manifold.Orientation.positive_real (f := fun t => t/2) (by fun_prop) fun _ => by norm_num))

lemma upperReg :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation upper :=
  Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_pos_val.comp
    (Manifold.Orientation.positive_real (f := fun t => (1+t)/2) (by fun_prop) fun _ => by norm_num))

lemma tri_mid (t : OpenUnit) : t ∈ range lower ∨ t = midTime ∨ t ∈ range upper := by
  obtain ⟨t, lo, hi⟩ := t
  rcases lt_trichotomy t (1/2) with h|rfl|h
  · exact .inl ⟨⟨2*t, by constructor <;> linarith⟩, Subtype.ext
      (show (2*t)/2 = t by ring)⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨⟨2*t-1, by constructor <;> linarith⟩, Subtype.ext
      (show (1+(2*t-1))/2 = t by ring)⟩)

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n} {x : A.X} {t : OpenUnit}

abbrev shiftTime (A : OpenManifold m) (l : OpenUnit → OpenUnit) :
    (A.prod openUnitInterval).X → (A.prod openUnitInterval).X :=
  Prod.map id l

abbrev skewTime (l : OpenUnit → OpenUnit) (a : Field (A.prod openUnitInterval)) :
    Field (A.prod openUnitInterval) :=
  gaugePull (A.prod openUnitInterval) (shiftTime A l) 1 a

lemma shiftTime_localDiffeo {l} (hl : LocalDiffeoAt openUnitInterval openUnitInterval l t) :
    LocalDiffeoAt (A.prod openUnitInterval) (A.prod openUnitInterval) (shiftTime A l) (x, t) :=
  localDiffeoAt_id.prod hl

lemma skew_cancel {l} (hl : LocalDiffeoAt openUnitInterval openUnitInterval l t)
    {a b : Field (A.prod openUnitInterval)} :
    skewTime l a (x, t) = skewTime l b (x, t) ↔ a (x, l t) = b (x, l t) :=
  gaugePull_cancel (shiftTime_localDiffeo hl).bij.2

lemma skew_sample {f} (hf : SmoothAt A B f x) {l}
    (hl : LocalDiffeoAt openUnitInterval openUnitInterval l t)
    (a : Field (B.prod openUnitInterval)) :
    skewTime l (sample A f a) (x, t) = sample A f (skewTime l a) (x, t) := by
  unfold skewTime sample
  rw [gaugePull_comp (shiftTime_localDiffeo hl).smoothAt (sample_smooth hf),
    gaugePull_comp (sample_smooth hf) (shiftTime_localDiffeo hl).smoothAt]
  rfl

structure ClosedAt (x : A.X) (top : Field (A.prod openUnitInterval)) (mid : Field A)
    (bot total : Field (A.prod openUnitInterval)) : Prop where
  low (t : OpenUnit) : skewTime lower total (x, t) = bot (x, t)
  high (t : OpenUnit) : skewTime upper total (x, t) = top (x, t)
  seam : total (x, midTime) = pause mid (x, midTime)

namespace ClosedAt
variable {top top' bot bot' total total' : Field (A.prod openUnitInterval)} {mid mid' : Field A}

lemma pull {y : B.X} {f : B.X → A.X}
    (h : ClosedAt (f y) top mid bot total) (hf : SmoothAt B A f y) :
    ClosedAt y (sample B f top) (gaugePull B f 1 mid) (sample B f bot) (sample B f total) where
  low t := (skew_sample hf (lowerReg.regular t) _).trans (sample_mono (h.low _))
  high t := (skew_sample hf (upperReg.regular t) _).trans (sample_mono (h.high _))
  seam := (sample_mono h.seam).trans (sample_pause hf mid)

lemma compare (h : ClosedAt x top mid bot total) (h' : ClosedAt x top' mid' bot' total')
    (ht : ∀ t, top (x, t) = top' (x, t)) (hm : mid x = mid' x)
    (hb : ∀ t, bot (x, t) = bot' (x, t)) (t) : total (x, t) = total' (x, t) := by
  rcases tri_mid t with ⟨t,rfl⟩|rfl|⟨t,rfl⟩
  · exact (skew_cancel (lowerReg.regular t)).mp (((h.low t).trans (hb t)).trans (h'.low t).symm)
  · rw [h.seam, h'.seam]
    exact pause_cancel.mpr hm
  · exact (skew_cancel (upperReg.regular t)).mp (((h.high t).trans (ht t)).trans (h'.high t).symm)

end ClosedAt

variable {K : BallOperations} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
  {b : Background h M}
variable {top bot total : Picture K M} {y : DecoratedTangle b}

lemma Spliced.closedAt (h : Spliced top y bot total) (x) :
    ClosedAt x top.field y.field bot.field total.field :=
  ⟨fun _ => congrFun h.lower _, fun _ => congrFun h.upper _, h.seam x⟩

lemma Spliced.raw_unique {total'} (h : Spliced top y bot total)
    (h' : Spliced top y bot total') : total = total' :=
  GermDiagram.ext (funext (fun ⟨x, t⟩ =>
    (h.closedAt x).compare (h'.closedAt x) (fun _ => rfl) rfl (fun _ => rfl) t))
    (h.pins.trans h'.pins.symm)

end

end OAI.Geometry.Skein.CylinderMovie
