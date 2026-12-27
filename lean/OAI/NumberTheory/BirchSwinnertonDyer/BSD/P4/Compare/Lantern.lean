module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Motif
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RowsRow

/-!
# Lanterns: archimedean extension of residue readings
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}


open Category Preadditive Limits
open Shore Rec P3.Paired P3.Vol

variable {X : ℤ → Shore R} {r : Radii}
variable {L : Loom r X} {x : Blocks X}

abbrev mist (Y : Slots (Fog R)) : Slots (Cloud R) := Y.image (veil R)

lemma inc_ext {Z : Cloud R} {i : ℤ} {f g : (mist (banks X)).term i ⟶ Z}
    (h : ∀ t p, (veil R).map (inc X t p i) ≫ f = (veil R).map (inc X t p i) ≫ g) : f = g := by
  refine (mist (banks X)).feed_ext i fun b => ?_
  apply β_ext 0
  intro t a _
  let p : Profile := fun _ => a
  rw [← veil_fog, ← assoc,← Slots.map_feed,← Functor.map_comp,
    ← feed_inc X t p,Functor.map_comp,assoc,h, ← assoc,← Functor.map_comp,
    feed_inc,Functor.map_comp,assoc]

/-- Archimedean extension to Betti of the corrected residue readings. -/
structure Lantern (M : Motif L x) where
  clear : Shore.Clear intParam L.pilot
  beam (t : ℝ) (i : ℤ) :
    (mist (banks X)).term i ⟶ (mist (L.stack.slot t)).term i
  inc_beam (s p t i) :
    (veil R).map (inc X s p i) ≫ beam t i = (veil R).map (M.F s p t i)
  price : Flow _ _ intParam (beam r.ell)


namespace Lantern
attribute [reassoc] inc_beam

variable {M : Motif L x} (A : Lantern M)

lemma project {s t} (h : s ≤ t) (i) :
    A.beam t i ≫ (veil R).map (L.stack.slide t s i) = A.beam s i := by
  refine inc_ext (fun u p => ?_)
  rw [inc_beam_assoc,inc_beam,← Functor.map_comp,M.trunc u p h]

lemma chain (t i) :
    A.beam t i ≫ (veil R).map (M.reactor.d t i) =
      (veil R).map (dB x i) ≫ A.beam t (i+1) := by
  refine inc_ext (fun u p => ?_)
  obtain ⟨q,h⟩ := (M.along (t := u) le_rfl).admits p
  rw [inc_beam_assoc, ← Functor.map_comp,← M.chain h,Functor.map_comp,
    ← inc_beam,← assoc,← Functor.map_comp,h.dΓ_inc,Functor.map_comp, assoc]


variable {p : Profile} (hp : Stable x p)

/-- The vertical projection and kernel at infinity. -/
@[instance_reducible]
def bridge : Bridge (cloudy (M.loft hp)) where
  G := A.beam
  expand {s} hs t i := by
    rw [← Stack.map_slide]
    change (veil R).map (inc X s p i) ≫ _ =
         (veil R).map (M.F s p s i) ≫ _
    rw [inc_beam,← Functor.map_comp,M.slide_F le_rfl _ (r.a_ell.trans hs)]
  project h i := by rw [← Stack.map_slide]; exact A.project h i
  chain := A.chain

lemma window : (A.bridge hp).Window (sofas (M.loft hp)) :=
  (A.bridge hp).has_window (M.outlay hp) (fun _ _ => rfl) A.price

end Lantern

/-! ## Strip readings -/

variable {s t : ℝ} {p : Profile}

lemma β_row {Y : Shore R} {p : Y.QPilot} (d : p.chart.Azure) {J : Rect.Slab}
    (h : J.lo ≤ J.hi) (t a) :
    (veil R).map ((fog R).map (Y.β t a)) ≫ p.chart.row h =
      (veil R).map (glance p J t a) := by
  rw [glance_eq p h,veil_fog]
  exact d.board ..

/-- High-interval readings, lane by lane. -/
def fan (L : Loom r X) (h : s ≤ t) (i : ℤ) :
    (mist (banks X)).term i ⟶ (mist (strips X s t)).term i :=
  (mist (banks X)).dia _ (fun n => (L.pilot n).chart.row h) i

@[reassoc]
lemma inc_fan (d : Shore.Clear intParam L.pilot) (h : s ≤ t) (u p i) :
    (veil R).map (inc X u p i) ≫ fan L h i =
      (veil R).map (L.see s t u p i) := by
  rw [inc,fan,Loom.see,Slots.map_dia,Slots.map_dia,Slots.dia_dia]
  refine Slots.dia_congr (fun n => ?_)
  exact β_row (p := L.pilot n) (J := ⟨s,t⟩) ((d.point n).azure) h u (p n)


namespace Lantern
variable {M : Motif L x} (A : Lantern M) (hp : Stable x p)

lemma beam_expand (hs : r.a ≤ s) (h : s ≤ t) (i) :
    A.beam t i =
      A.beam s i ≫ (veil R).map (L.stack.slide s t i) +
      fan L h i ≫ (veil R).map (L.add s t i) := by
  refine inc_ext (fun u p => ?_)
  rw [comp_add,inc_beam_assoc,inc_beam,inc_fan_assoc A.clear,
    M.F_expand u p hs h,Functor.map_add,Functor.map_comp,Functor.map_comp]


/-- High readings of the bridge are lane-wise. -/
lemma high_eq (h : r.ell ≤ t) (i) :
    (A.bridge hp).high t i =
      (mist (banks X)).dia (mist (L.stack.slot t))
        (fun n => (L.pilot n).chart.row h ≫ (veil R).map (L.raise _ t n)) i := by
  rw [Bridge.high,← Stack.map_slide]
  change A.beam t i - (A.beam r.ell i ≫ (veil R).map (L.stack.slide r.ell t i)) = _
  rw [A.beam_expand r.a_ell h, add_sub_cancel_left,fan,Loom.add,Slots.map_dia,Slots.dia_dia]


abbrev stage := sofas (M.loft hp)
abbrev breeze : Pair (Cloud R) ℤ := (A.bridge hp).kernel (stage hp)

lemma gap (h : r.ell ≤ t) (n : ℤ) (k : ℕ) (large : t ≤ r.ell + k) :
    (turn (A.breeze hp) n ^ k) ≫
      (veil R).map ((bord X r.ell p).inr n) ≫ (L.pilot n).chart.row h = 0 := by
  let g (n : ℤ) :=
    (veil R).map ((bord X r.ell p).inr n) ≫ (L.pilot n).chart.row h ≫
    (veil R).map (L.raise _ t n)
  have e : (turn (A.breeze hp) n ^ k) ≫ g n = 0 := by
    refine (A.bridge hp).gap (stage hp) h g (fun i => ?_) n k large
    rw [Bridge.read,A.high_eq hp h]
    change _ = (veil R).map ((bord X r.ell p).seat i).inr ≫ _
    rw [Layers.seat_inr,Slots.map_dia,Slots.dia_dia]
    rfl
  have e' := congrArg (· ≫ (veil R).map (L.cut r.ell t n)) e
  dsimp only [g] at e'
  rw [assoc,assoc,assoc,← Functor.map_comp,L.raise_cut r.ν_ell h] at e'
  erw [CategoryTheory.Functor.map_id,comp_id,zero_comp] at e'
  exact e'

end Lantern


/-! ## Pricing -/

abbrev Flowing {U V : ℤ → Cloud R} (f : ∀ i, U i ⟶ V i) :=
  Flow U V intParam f

section
variable {U V : ℤ → Cloud R} {P Q : Slots (Fog R)}

lemma flowing_sum {J : Type} {f : J → ∀ i, U i ⟶ V i}
    (h : ∀ j, Flowing (f j)) (j : J) (s : Finset J) :
    Flowing (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Flow.zero (h j).source (h j).target
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma flowing_of_feed {f : ∀ i, (mist P).term i ⟶ V i}
    (hp : EasySlots P)
    (h : ∀ b, Flowing (fun i => (mist P).feed b i ≫ f i)) :
    Flowing f := by
  have k (b : Rest) : Flowing (fun i => (mist P).tap b i ≫ (mist P).feed b i ≫ f i) :=
    ((veil_flow (hp.tap b)).congr (fun i => Slots.map_tap ..)).comp (h b)
  refine ((k .echo).add (k .new)).congr (fun i => ?_)
  rw [← assoc,← assoc,← add_comp]
  simp [Slots.tap,Slots.feed,BinSum.total]

lemma flowing_dia {f : ∀ i, (mist P).lane i ⟶ (mist Q).lane i}
    (hp : EasySlots P) (hq : EasySlots Q) (h : Flowing f) :
    Flowing ((mist P).dia (mist Q) f) := by
  refine flowing_of_feed hp fun b => ?_
  simp_rw [Slots.feed_dia]
  exact ((h.reindex _).mono (poly_rest b)).comp
    ((veil_flow (hq.feed b)).congr (fun i => Slots.map_feed ..))

end

lemma flowing_fan (d : Shore.Clear intParam L.pilot) (h : s ≤ t) (hx : Weather X) :
    Flowing (fan L h) := by
  unfold fan
  refine flowing_dia hx.banks.easy (L.weft s t).easy ?_
  exact d.row h


/-- Suffices to extend one low output. -/
def Lantern.make {M : Motif L x}
    (d : Shore.Clear intParam L.pilot)
    (f : ∀ i, (mist (banks X)).term i ⟶ (mist (L.stack.slot r.a)).term i)
    (h : ∀ s p i, (veil R).map (inc X s p i) ≫ f i = (veil R).map (M.F s p r.a i))
    (g : Flowing f) : Lantern M where
  clear := d
  beam t i := f i ≫ (veil R).map (L.stack.slide r.a t i) +
    (if k : r.a ≤ t then fan L k i ≫ (veil R).map (L.add r.a t i) else 0)
  inc_beam s p t i := by
    rw [comp_add,reassoc_of% h]
    split
    · next k =>
      rw [inc_fan_assoc d,M.F_expand s p le_rfl k,
          Functor.map_add,Functor.map_comp,Functor.map_comp]
    · next k =>
      rw [comp_zero,add_zero,← Functor.map_comp,M.trunc s p (le_of_not_ge k)]
  price := by
    simp_rw [_root_.dite_eq_left r.a_ell]
    exact (g.comp (veil_flow (L.charge_slide _ _))).add
      ((flowing_fan d r.a_ell M.weather).comp (veil_flow (L.charge_add _ _)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare
