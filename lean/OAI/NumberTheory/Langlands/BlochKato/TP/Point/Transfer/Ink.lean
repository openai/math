module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Incidence
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Transfer of slot operators

`T.InksOp F G hc hr f g` asserts f agrees with the rows g on representatives.
This lets us thread the agreement through operations (composition etc.) and
test equations on rows.

First we show existence (direct transfer of row maps with their laws),
and uniqueness. Note g is a family of operators, so already has the required
naturality for ambiguous choices of twists, even in Lean: pay horizontal
incidence arrows along equality.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Scale Studio
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type}
variable {c l : Set (HD I K)} {c' l' : RowSeq I (Set (Paint K))}
variable {d e : HD I K} {d' e' : RowSeq I (Paint K)}

namespace Point.Transfer

open DC Function

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ)
  (F : ∀ n, I n → Fabric (E n).R (Paint K))
variable (G : ∀ n, I n → Fabric (E n).R (Paint K))
variable {r : HD I K} {r' : RowSeq I (Paint K)}

def InksOp (hc : Cart c c') (_hr : Draw r r')
    (f : (T.fleet F).Op (T.fleet G) c r)
    (g : ∀ n i, (F n i).Op (G n i) (c' n i) (r' n i)) : Prop :=
  ∀ ⦃d e : HD I K⦄ ⦃d' e' : RowSeq I (Paint K)⦄ (hd : Draw d d') (he : Draw e e')
    (h : d+r ≤ e) (x : (T.fleet F).slot c d),
    ∀ᶠ ω in T.env, ∀ i (a : d' (T.idx ω) i + r' (T.idx ω) i ≤ e' (T.idx ω) i),
      (T.slotChart G hc he).rep ((f.map h).f x) ω i =
        ((g _ i).map a).f ((T.slotChart F hc hd).rep x ω i)

section Lift

variable (hc : Cart c c') (hr : Draw r r')
  (g : ∀ n i, (F n i).Op (G n i) (c' n i) (r' n i))

open Classical in
private def enter (d e : HD I K) :
    (T.fleet F).slot c d ⟶d (T.fleet G).slot c e :=
  (T.slotChart F hc (draw d)).push (T.slotChart G hc (draw e))
    (fun n i => if h : reps d n i + r' n i ≤ reps e n i then (g n i).map h else 0)

private lemma rep_enter₀ (x : (T.fleet F).slot c d) (e) :
    ∀ᶠ ω in T.env, ∀ i (a : reps d (T.idx ω) i + r' (T.idx ω) i ≤ reps e (T.idx ω) i),
      (T.slotChart G hc (draw e)).rep ((T.enter F G hc g d e).f x) ω i =
        ((g _ i).map a).f ((T.slotChart F hc (draw d)).rep x ω i) := by
  classical
  unfold enter
  filter_upwards [(T.slotChart F hc (draw d)).push_zoom (T.slotChart G hc (draw e))
    (fun n i => if h : reps d n i + r' n i ≤ reps e n i then (g n i).map h else 0) x]
    with ω b i a
  rw [b, dite_eq_left a]

private lemma rep_enter (hd : Draw d d') (he : Draw e e') (x : (T.fleet F).slot c d) :
    ∀ᶠ ω in T.env, ∀ i (a : d' (T.idx ω) i + r' (T.idx ω) i ≤ e' (T.idx ω) i),
      (T.slotChart G hc he).rep ((T.enter F G hc g d e).f x) ω i =
        ((g _ i).map a).f ((T.slotChart F hc hd).rep x ω i) := by
  filter_upwards [T.rep_enter₀ F G hc g x e, T.rep_up F hc hd (draw d) le_rfl x,
    T.rep_up G hc (draw e) he le_rfl ((T.enter F G hc g d e).f x),
    T.eventually hd.eventually, T.eventually he.eventually]
    with ω h a b dd ee i k
  rw [Fabric.up_self] at a b
  have t : reps d (T.idx ω) i + r' (T.idx ω) i ≤ reps e (T.idx ω) i := by
    rwa [dd, ee]
  rw [b i (ee i).le, h i t, a i (dd i).ge, Fabric.Op.pre_apply, Fabric.Op.post_apply]

include hr in
@[no_expose]
def writeOp : (T.fleet F).Op (T.fleet G) c r where
  map {d e} _ := T.enter F G hc g d e
  pre {a d e} h k := by
    ext x
    rw [Hom.comp_f, LinearMap.comp_apply]
    refine ((T.slotChart G hc (draw e)).eq_iff _ _).mpr ?_
    filter_upwards [T.rep_enter₀ F G hc g x e,
      T.rep_enter₀ F G hc g (((T.fleet F).up c h).f x) e,
      T.rep_up F hc (draw a) (draw d) h x,
      T.eventually (((draw a).le (draw d)).mp h),
      T.eventually ((((draw d).add hr).le (draw e)).mp k)]
      with ω b c d s t i
    rw [c i (t i), d i (s i), Fabric.Op.pre_apply]
    exact (b i _).symm
  post {d e b} h k := by
    ext x
    rw [Hom.comp_f, LinearMap.comp_apply]
    refine ((T.slotChart G hc (draw b)).eq_iff _ _).mpr ?_
    filter_upwards [T.rep_enter₀ F G hc g x e, T.rep_enter₀ F G hc g x b,
      T.rep_up G hc (draw e) (draw b) k ((T.enter F G hc g d e).f x),
      T.eventually (((draw e).le (draw b)).mp k),
      T.eventually ((((draw d).add hr).le (draw e)).mp h)]
      with ω b c d s t i
    rw [d i (s i), b i (t i), Fabric.Op.post_apply]
    exact (c i _).symm

lemma inks_writeOp : T.InksOp F G hc hr (T.writeOp F G hc hr g) g :=
  fun _ _ _ _ hd he _ x => T.rep_enter F G hc g hd he x

end Lift

namespace InksOp

variable {T F G} {hc : Cart c c'} {hr : Draw r r'}
  {f : (T.fleet F).Op (T.fleet G) c r}
  {g : ∀ n i, (F n i).Op (G n i) (c' n i) (r' n i)}

lemma eq (a : T.InksOp F G hc hr f g) {f'}
    (b : T.InksOp F G hc hr f' g) : f = f' := by
  apply Fabric.Op.ext_min
  intro d
  ext x
  apply ((T.slotChart G hc ((draw d).add hr)).eq_iff _ _).mpr
  filter_upwards [a (draw d) ((draw d).add hr) le_rfl x,
    b (draw d) ((draw d).add hr) le_rfl x] with ω a b i
  rw [a i le_rfl, b i le_rfl]

lemma of_ae (a : T.InksOp F G hc hr f g) {g'}
    (h : ∀ᶠ n in uf.f, ∀ i, g n i = g' n i) : T.InksOp F G hc hr f g' := by
  intro d e d' e' hd he hle x
  filter_upwards [a hd he hle x, T.eventually h] with ω a h i k
  rw [a i k, h]

lemma repH (a : T.InksOp F G hc hr f g) (hd : Draw d d') (he : Draw e e')
    (h : d+r ≤ e) (j) (x : ((T.fleet F).slot c d).H j) :
    ∀ᶠ ω in T.env, ∀ i (k : d' (T.idx ω) i + r' (T.idx ω) i ≤ e' (T.idx ω) i),
      (T.slotChart G hc he).repH j ((f.map h).H j x) ω i =
        ((g _ i).map k).H j ((T.slotChart F hc hd).repH j x ω i) := by
  obtain ⟨x, _, dx, rfl⟩ := DC.exists_cls _ x
  rw [Hom.H_cls _ _ dx]
  filter_upwards [(T.slotChart F hc hd).repH_cls j dx,
    (T.slotChart G hc he).repH_cls j ((f.map h).cycle dx), a hd he h x,
    (T.dc_d_zero_iff _).mp ((T.slotChart F hc hd).cross.cycle dx)] with ω b c d e i k
  rw [b, c, d i k]
  exact (((g _ i).map k).H_cls _ (e i)).symm

lemma comp {H : ∀ n, I n → Fabric (E n).R (Paint K)}
    {v : HD I K} {v' : RowSeq I (Paint K)} {hv : Draw v v'} {f' g'}
    (b : T.InksOp G H hc hv f' g') (a : T.InksOp F G hc hr f g) :
    T.InksOp F H hc (hr.add hv) (f'.comp f) (fun n i => (g' n i).comp (g n i)) := by
  intro d e d' e' hd he h x
  filter_upwards [a hd (hd.add hr) le_rfl x, b (hd.add hr) he
    ((add_assoc ..).le.trans h) ((f.map le_rfl).f x)] with ω a b i k
  rw [Fabric.Op.comp_map', Fabric.Op.comp_map', Hom.comp_f, Hom.comp_f,
    LinearMap.comp_apply, LinearMap.comp_apply, b i ((add_assoc ..).le.trans k), a i le_rfl]

lemma restrict (a : T.InksOp F G hc hr f g)
    (hl : Cart l l') (h : (T.fleet G).Covers c l) {g'}
    (b : ∀ᶠ n in uf.f, ∀ i, ∃ hy : (G n i).Covers (c' n i) (l' n i),
      g' n i = (g n i).restrict hy) :
    T.InksOp F G hl hr (f.restrict h) g' := by
  intro d e d' e' hd he k x
  obtain ⟨x, rfl⟩ := (T.fleet F).rf_surj _ _ x
  rw [Fabric.Op.restrict_rf_apply]
  filter_upwards [T.zoom_rf F hl hd x, T.zoom_rf F hc hd x,
    a hd he k (((T.fleet F).rf c d).f x),
    rep_to hc hl he he (h.to e) ((f.map k).f (((T.fleet F).rf c d).f x)),
    T.eventually b] with ω p q a o b i t
  obtain ⟨hy, g⟩ := b i
  rw [p, g, Fabric.Op.restrict_rf_apply, Fabric.Covers.map,
    o i (hy.to _), a i t, q]
  rfl

lemma pay (a : T.InksOp F G hc hr f g)
    {v v'} (hv : Draw v v') (h : r ≤ v) {g'}
    (b : ∀ᶠ n in uf.f, ∀ i, ∃ hy : r' n i ≤ v' n i, g' n i = (g n i).pay hy) :
    T.InksOp F G hc hv (f.pay h) g' := by
  intro d e d' e' hd he k x
  filter_upwards [T.eventually b, a hd he ((add_le_add_right h _).trans k) x]
    with ω b a i t
  obtain ⟨hy, g⟩ := b i
  rw [g]
  exact a i ((add_le_add_right hy _).trans t)

lemma add (a : T.InksOp F G hc hr f g) {f' g'}
    (b : T.InksOp F G hc hr f' g') :
    T.InksOp F G hc hr (f+f') (g+g') := by
  intro d e d' e' hd he k x
  filter_upwards [a hd he k x, b hd he k x,
    T.rep_add ((T.slotChart G hc he).cross.f ((f.map k).f x))
      ((T.slotChart G hc he).cross.f ((f'.map k).f x))] with ω a b h i t
  simp only [Pi.add_apply, Fabric.Op.add_map]
  rw [DC.Hom.add_f, DC.Hom.add_f, LinearMap.add_apply,
    LinearMap.add_apply, ← a i t, ← b i t]
  unfold Bridge.rep
  rw [map_add, h, Pi.add_apply]

lemma zero : T.InksOp F G hc hr 0 0 := by
  intro d e d' e' hd he k x
  simp only [Pi.zero_apply, Fabric.Op.zero_map, Hom.zero_f, LinearMap.zero_apply,
    Bridge.rep, map_zero]
  filter_upwards [T.lanes_zero (fun n i => (G n i).slot (c' n i) (e' n i))]
    with ω h i _ using h i

lemma id : T.InksOp F F hc draw_zero (Fabric.Op.id _ _)
    (fun _ _ => Fabric.Op.id _ _) := by
  intro d e d' e' hd he k x
  filter_upwards [T.rep_up F hc hd he ((add_zero _).symm.le.trans k) x] with ω h i t
  exact h i ((add_zero _).symm.le.trans t)

lemma sum {α : Type*} (s : Finset α)
    {f : α → (T.fleet F).Op (T.fleet G) c r}
    {g : α → ∀ n i, (F n i).Op (G n i) (c' n i) (r' n i)}
    (h : ∀ i ∈ s, T.InksOp F G hc hr (f i) (g i)) :
    T.InksOp F G hc hr (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (T := T) (F := F) (G := G) (hc := hc) (hr := hr))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end InksOp
end Point.Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP
