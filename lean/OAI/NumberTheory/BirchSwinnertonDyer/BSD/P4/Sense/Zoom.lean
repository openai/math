module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Zoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SliceSat

/-!
# Zoom and leg assays

On completion, zoom to any fixed leg vector. To check vanishing at
a horizontal leg, it is enough and necessary to check ξ-divisibility
on each zoom.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
open CategoryTheory.Limits Patch.Space Function LegTwist

variable (x : Wrd I) (r : Obj S.P ⥤ AddCommGrpCat) (i : I)

abbrev focus (l) : test (S.X x) r →+ test (S.slice x l) r :=
  zoom _ _ (LegTwist.slice l)

abbrev zoom (l) :
    (test (S.X x) r).compAt (S.net.c i) →+
    (test (S.slice x l) r).compAt (S.unet.c i) :=
  zoomComp _ _ (LegTwist.slice l) (S.slice_unet_c l i)

theorem focus_bijective : Bijective (fun v l => S.focus x r l v) :=
  Patch.zoom_bijective _ _ LegTwist.slice
    ⟨fun _ _ h => Prod.ext (congrArg LegTwist.leg h) (congrArg LegTwist.twist h),
      fun t => ⟨(t.leg,t.twist),rfl⟩⟩

theorem zoom_bijective : Bijective (fun v l => S.zoom x r i l v) :=
  Patch.zoomComp_bijective _ _ LegTwist.slice (S.slice_unet_c · i)
    ⟨fun _ _ h => Prod.ext (congrArg LegTwist.leg h) (congrArg LegTwist.twist h),
      fun t => ⟨(t.leg,t.twist),rfl⟩⟩


theorem zoom_toComp (l v) :
    S.zoom x r i l ((test (S.X x) r).toComp _ v) =
      (test (S.slice x l) r).toComp _ (S.focus x r l v) :=
  zoomComp_toComp _ _ _ (S.slice_unet_c l i) v

theorem zoom_ext {u v}
    (h : ∀ l, S.zoom x r i l u = S.zoom x r i l v) : u = v :=
  (S.zoom_bijective x r i).1 (funext h)

section
variable {x} {y : Wrd I} {d : STw p I}
variable {l m : I → Leg}

theorem focus_sat (f : Sat (S.X x) (S.X y) d) (h : l + d.leg = m) (v) :
    S.focus y r m (testMap f r v) =
      testMap (f.slice h.le) r (S.focus x r l v) :=
  Patch.zoom_map r (LegTwist.slice l) (LegTwist.slice m) f _
    (fun _ => by subst m; rfl) (fun _ => rfl) v

theorem zoom_sat (f : Sat (S.X x) (S.X y) d) (h : l + d.leg = m) (v) :
    S.zoom y r i m ((testMap f r).compAt _ v) =
      (testMap (f.slice h.le) r).compAt _ (S.zoom x r i l v) :=
  zoomComp_natural r _ (S.slice_unet_c l i) _ (S.slice_unet_c m i)
    _ _ (S.focus_sat r f h) v

end

variable [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]

theorem zoom_act (l z v) :
    S.zoom x r i l ((((S.sky x).test r).w i).act z v) =
      (((S.sliceSky x l).test r).w i).act z (S.zoom x r i l v) :=
  zoomComp_act r (LegTwist.slice l) S.unet (S.sky x) i z v

theorem act_dvd_iff_zoom (z v) :
    (∃ u, (((S.sky x).test r).w i).act z u = v) ↔
      ∀ l, ∃ w, (((S.sliceSky x l).test r).w i).act z w = S.zoom x r i l v := by
  constructor
  · rintro ⟨u,rfl⟩ l
    exact ⟨_, (S.zoom_act x r i l z u).symm⟩
  · intro h
    choose w hw using h
    obtain ⟨u,rfl⟩ := (S.zoom_bijective x r i).2 w
    exact ⟨u, S.zoom_ext x r i fun l => (S.zoom_act x r i l z u).trans (hw l)⟩

variable (A : Cut Leg)

/-- Projection directly from completion to a leg slot. -/
abbrev legπ : Map ((test (S.X x) r).compAt (S.net.c i))
    (test (S.slot x [legCut i A]) r) :=
  winπ (S.X x) r ((S.moored_leg i A).live x)

theorem legπ_eq_zero_iff (v) :
    S.legπ x r i A v = 0 ↔ ∃ u, (((S.sky x).test r).w i).act (Leg.xiA p S.n A) u = v := by
  rw [(isSlot_winπ _ _ _).ker_singleton]
  exact Set.ext_iff.mp (Map.HasDuration.image (S.xi_duration x i A r)).symm v


theorem legπ_zoom (v) :
    S.legπ x r i A v = 0 ↔ ∀ l, ∃ w,
      (((S.sliceSky x l).test r).w i).act (Leg.xiA p S.n A) w = S.zoom x r i l v := by
  rw [S.legπ_eq_zero_iff, S.act_dvd_iff_zoom]

theorem π_zoom (v) :
    testNat (QSlot.π (S.X x) [legCut i A]) r v = 0 ↔ ∀ l, ∃ w,
      (((S.sliceSky x l).test r).w i).act (Leg.xiA p S.n A) w =
        (test (S.slice x l) r).toComp _ (S.focus x r l v) := by
  simpa only [S.zoom_toComp, legπ, winπ_toComp] using
    S.legπ_zoom x r i A ((test (S.X x) r).toComp _ v)

section
omit [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]

theorem focus_write (t : STw p I) (j v) :
    S.focus x r t.leg (testWrite (S.X x) r t j v) =
      testWrite (S.slice x t.leg) r t.twist j v := by
  apply test_ext
  intro d k
  change testRead (S.X x) r ⟨d,t.leg⟩ k (testWrite _ _ t j v) = _
  by_cases h : d = t.twist ∧ k = j
  · rcases h with ⟨rfl,rfl⟩
    rw [testRead_write, testRead_write]
  · rw [testRead_write_ne, testRead_write_ne _ _ _ h]
    exact fun hh => h ⟨congrArg LegTwist.twist hh.1, hh.2⟩


theorem focus_write_ne (t : STw p I) (j v) {l} (h : l ≠ t.leg) :
    S.focus x r l (testWrite (S.X x) r t j v) = 0 := by
  apply test_ext
  intro d k
  rw [map_zero]
  exact testRead_write_ne (S.X x) r v (t := t) (i := j) (j := k) (u := ⟨d,l⟩) fun hh => h (congrArg LegTwist.leg hh.1)

end

theorem π_app_zoom (t : STw p I) (j v) :
    r.map (((QSlot.π (S.X x) [legCut i A]).app t).app j) v = 0 ↔
      ∃ w, (((S.sliceSky x t.leg).test r).w i).act (Leg.xiA p S.n A) w =
        (test _ _).toComp _ (testWrite (S.slice x t.leg) r t.twist j v) := by
  rw [← (testWrite_injective (S.slot x [legCut i A]) r t j).eq_iff,
      map_zero, ← testNat_write, S.π_zoom, ← S.focus_write]
  refine ⟨fun h => h _, fun h l => ?_⟩
  by_cases e : l = t.leg
  · subst l; exact h
  · exact ⟨0, by rw [S.focus_write_ne _ _ _ _ _ e, map_zero, map_zero]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
