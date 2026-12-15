module
public import OAI.NumberTheory.Beal.ProbeCalculus.Context

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

theorem tap_pi {κ : Type} [Fintype κ] (K : PriceModel)
    {X : Type} [Finite X] {Y : κ → Type} (a : Plane)
    (f : X → ∀ j, Y j) :
    Body.tap K a f = ∑ j, Body.tap K a (fun x => f x j) := by
  unfold Body.tap
  rw [← Body.view_join]
  refine congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext fun b x y => ?_)
  exact ⟨fun h j e => congrFun (h e) j, fun h e => funext fun j => h j e⟩

theorem env_i_exists (A : ∀ i, Env (X i)) :
    ∃ I : ι → Sector, ∀ i, (A i).Typed (I i) id :=
  Classical.axiomOfChoice fun i => (A i).typed_exists

namespace Ctx

variable {b c : ∀ i, Body (L.lab i) (C i)}

theorem price_congr {Δ : Ctx L C} (e : Γ.A = Δ.A) (h : ∀ᶠ i in u, Γ.b i = Δ.b i) :
    Γ.price = Δ.price :=
  Asymptotic.mk_congr <| h.mono fun _ hi => by simp only [e,hi]

theorem more_more (Γ : Ctx L C) (b c : ∀ i, Body (L.lab i) (C i)) :
    (Γ.more b).more c = Γ.more (fun i => b i + c i) :=
  Ctx.ext rfl (funext fun _ => add_assoc ..)

theorem shift_more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) (s : ι → Plane) :
    (Γ.more b).shift s = (Γ.shift s).more (fun i => (b i).shift (s i)) :=
  Ctx.ext rfl (funext fun _ => Body.add_shift ..)

theorem Free.ext (h : Γ.Free b) (k : Γ.Ext Δ f) :
    Δ.Free (fun i => (b i).comap (f i)) := by
  intro E _ _ Θ g k'
  simpa only [Body.comap_comap, Function.comp_def] using h (k.trans k')

theorem Free.price (h : Γ.Free b) :
    (Γ.more b).price = Γ.price := by
  simpa only [Body.comap_id] using h (ext_refl Γ)

theorem Free.congr (h : Γ.Free b) (k : ∀ᶠ i in u, b i = c i) : Γ.Free c := by
  intro D _ _ Δ f e
  refine Eq.trans ?_ (h e)
  exact price_congr rfl (k.mono fun _ hi => by simp only [more_b,hi])

theorem free_zero (Γ : Ctx L C) : Γ.Free (fun _ => 0) := by
  intro D _ _ Δ f e
  exact price_congr rfl (Eventually.of_forall fun _ => by simp)

theorem Free.add (h : Γ.Free b) (k : Γ.Free c) :
    Γ.Free (fun i => b i + c i) := by
  intro D _ _ Δ f e
  have eq := k (e.trans (Δ.more_ext (fun i => (b i).comap (f i))))
  simpa only [Body.comap_add, more_more,id_eq] using eq.trans (h e)

theorem At.ext (h : Γ.At s x) (k : Γ.Ext Δ f) :
    Δ.At s (fun i d => x i (f i d)) := by
  unfold At at *
  simpa only [Body.comap_tap, Function.comp_def] using h.ext k

theorem At.congr (h : Γ.At s x) (k : ∀ᶠ i in u, x i = x' i) : Γ.At s x' :=
  Free.congr h <| k.mono fun _ hi => by rw [hi]

theorem Assigns.ext (h : Γ.Assigns A x) (k : Γ.Ext Δ f) :
    Δ.Assigns A (fun i d => x i (f i d)) :=
  ⟨h.1.ext k, h.2.ext k⟩

theorem Assigns.congr (h : Γ.Assigns A x) (k : ∀ᶠ i in u, x i = x' i) :
    Γ.Assigns A x' :=
  ⟨h.1.congr k, h.2.congr k⟩

theorem at_const (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, X i) :
    Γ.At s (fun i _ => x i) := by
  simpa only [At,Body.tap_const] using free_zero Γ

variable [Costs]

theorem price_mono {Δ : Ctx L C} (e : Γ.A = Δ.A) (h : ∀ᶠ i in u, Γ.b i ≤ Δ.b i) :
    Γ.price ≤ Δ.price := by
  apply Asymptotic.mk_mono
  filter_upwards [h, Γ.sep, Δ.sep] with i hi hg hd
  rw [e]
  exact Costs.cost_mono _ hg hd hi

theorem price_le_more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) :
    Γ.price ≤ (Γ.more b).price :=
  price_mono rfl (Eventually.of_forall fun _ => Body.le_add ..)

theorem price_more_mono (Γ : Ctx L C) (h : ∀ᶠ i in u, b i ≤ c i) :
    (Γ.more b).price ≤ (Γ.more c).price :=
  price_mono rfl (h.mono fun _ hi => add_le_add le_rfl hi)

theorem Free.mono (h : Γ.Free b) (k : ∀ᶠ i in u, c i ≤ b i) : Γ.Free c := by
  intro D _ _ Δ f e
  refine le_antisymm (le_trans ?_ (h e).le) (price_le_more ..)
  exact price_more_mono _ (k.mono fun _ hi => Body.comap_mono hi _)

theorem free_add : Γ.Free (fun i => b i + c i) ↔ Γ.Free b ∧ Γ.Free c := by
  refine ⟨fun h => ⟨h.mono ?_, h.mono ?_⟩, fun h => h.1.add h.2⟩
  · exact Eventually.of_forall fun _ => Body.le_add ..
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_left (Body.nonneg _)

theorem free_sum {κ : Type*} {p : Finset κ} {b : κ → ∀ i, Body (L.lab i) (C i)} :
    Γ.Free (fun i => ∑ j ∈ p, b j i) ↔ ∀ j ∈ p, Γ.Free (b j) := by
  classical
  induction p using Finset.induction with
  | empty => simp [free_zero]
  | @insert j p hj ih => simp [hj, free_add, ih]

private theorem free_shift_imp (h : (Γ.shift s).Free (fun i => (b i).shift (s i))) :
    Γ.Free b := by
  intro D _ _ Δ f e
  have eq := h (e.shift s)
  simp only [Body.comap_shift, ← shift_more, price_shift, more_A] at eq
  exact add_right_cancel eq

theorem free_shift :
    (Γ.shift s).Free (fun i => (b i).shift (s i)) ↔ Γ.Free b := by
  refine ⟨free_shift_imp, fun h => free_shift_imp (s := -s) ?_⟩
  simpa [shift_shift]

theorem at_shift :
    (Γ.shift t).At s x ↔ Γ.At (s-t) x := by
  unfold At
  rw [← free_shift (Γ := Γ) (s := t)]
  simp

theorem At.of_factors (hx : Γ.At s x)
    (h : ∀ᶠ i in u, ∀ a b, x i a = x i b → y i a = y i b) :
    Γ.At s y :=
  Free.mono hx <| h.mono fun _ hi => Body.tap_mono _ _ hi

theorem At.map (hx : Γ.At s x) (f : ∀ i, X i → Y i) :
    Γ.At s (fun i c => f i (x i c)) :=
  hx.of_factors (Eventually.of_forall fun _ _ _ h => congrArg _ h)

theorem At.pair (hx : Γ.At s x) (hy : Γ.At s y) :
    Γ.At s (fun i c => (x i c, y i c)) := by
  simpa only [At, Body.tap_pair, free_add] using And.intro hx hy

theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : ∀ i, C i → ∀ j, X j i} :
    Γ.At s x ↔ ∀ j, Γ.At s (fun i c => x i c j) := by
  let := Fintype.ofFinite κ
  simp_rw [At, tap_pi _ _ (x _)]
  rw [free_sum]
  simp

theorem free_taps_of_at (hx : Γ.At s x) {I : ι → Sector}
    (hi : ∀ᶠ i in u, (Γ.A i).Typed (I i) (x i)) {T : ι → Finset Plane}
    (h : ∀ᶠ i in u, ∀ r ∈ I i, ∀ a ∈ T i, temp r a ≤ temp r (s i)) :
    Γ.Free (fun i => Body.taps (L.lab i) (T i) (x i)) := by
  intro D _ _ Δ f e
  let y i := x i ∘ f i
  let b i := Body.tap (L.lab i) (s i) (y i)
  let c i := Body.taps (L.lab i) (T i) (y i)
  simp only [Body.comap_taps]
  change (Δ.more c).price = Δ.price
  refine le_antisymm ?_ (price_le_more ..)
  calc
    (Δ.more c).price ≤ ((Δ.more b).more c).price :=
      price_mono rfl (Eventually.of_forall fun _ => add_le_add (Body.le_add ..) le_rfl)
    _ = (Δ.more b).price := by
      apply Asymptotic.mk_congr
      filter_upwards [(Δ.more b).sep, hi, h, e.local'] with i hd hi h he
      apply Costs.cost_taps_eq hd (hi.comp he) (Finset.singleton_nonempty (s i))
      · change Δ.b i + b i + Body.taps _ _ (y i) ≤ _
        simp [b, add_assoc]
      · simpa using h
    _ = Δ.price := Free.price (hx.ext e)

theorem At.cool_typed (hx : Γ.At s x) {I : ι → Sector}
    (hi : ∀ᶠ i in u, (Γ.A i).Typed (I i) (x i))
    (h : ∀ᶠ i in u, ∀ r ∈ I i, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x := by
  have k := free_taps_of_at hx hi (T := fun i => {t i}) <| h.mono fun i hi => by
    simpa using hi
  simpa only [At, Body.taps_singleton] using k

theorem At.cool_on (hx : Γ.At s x) (hi : Γ.Typed I x)
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x :=
  hx.cool_typed (I := fun _ => I) hi h

theorem At.cool (hx : Γ.At s x)
    (h : ∀ᶠ i in u, ∀ r, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x := by
  obtain ⟨I,hi⟩ := env_i_exists Γ.A
  exact hx.cool_typed (Eventually.of_forall fun i => (hi i).post (x i))
    (h.mono fun _ hi r _ => hi r)

theorem at_body (h : ∀ᶠ i in u, Γ.b i + Body.tap (L.lab i) (s i) (x i) ≤ Γ.b i) :
    Γ.At s x := by
  intro D _ _ Δ f e
  refine le_antisymm (price_mono rfl ?_) (price_le_more ..)
  filter_upwards [h, e.more] with i hi hm
  obtain ⟨b,hb⟩ := hm
  rw [more_b,hb,add_right_comm,← Body.comap_add]
  exact add_le_add (Body.comap_mono hi _) le_rfl

theorem exists_at (Γ : Ctx L C) :
    ∃ t : ι → ℝ, Γ.At (fun i => up (t i)) (fun _ => id) := by
  classical
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  let t i := if hs : (Γ.b i).Sep then (Costs.free_low hs (I i)).choose else 0
  refine ⟨t, ?_⟩
  intro D _ _ Δ f e
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep, e.more, e.local'] with i hg hd hm he
  obtain ⟨c,hc⟩ := hm
  rw [add_comm] at hc
  rw [hc] at hd
  rw [more_A,more_b,hc,Body.comap_tap,Function.id_comp,
      ← Body.taps_singleton]
  apply (Costs.free_low hg (I i)).choose_spec ((hI i).comp he) _ hd
  simp [t,hg]

end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
