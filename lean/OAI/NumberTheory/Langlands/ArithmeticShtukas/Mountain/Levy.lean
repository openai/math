module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Movement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CargoLot
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spire.SpireLimit

/-!
# Compatible lots

Levy: allowances for billing one side (all kits).
Merchant: paired levies with lot estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Cache Sweep Filter _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {m : S.Records} {n : T.Records} [Serre.Available.{0}]
    {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
    {π : (W.bind R).Reindex V}
    {F : Face} {t : Twin} {o : Thermo t} {b : Beam F}
    {Z E : Type}

abbrev Award (c : Crew K S) (U : UFrame I) (m : S.Records) (F : Face) (E : Type) :=
  ∀ k : Kit, E → (k.venue c U F m).C.Obj → ℂ

def Parity (A : Set E) (x y : Award c U m F E) : Prop :=
  ∀ k : Kit, k.Fits → A.EqOn (x k) (y k)

abbrev Award.via {B : Type} (x : Award c U m F E) (p : B → E) : Award c U m F B :=
  fun k => x k ∘ p

variable [SeminormedAddCommGroup E] [NormedSpace ℂ E]

structure Levy (b : Beam F) (A : Set E) (r : ℝ) (x : Award c U m F E) : Prop where
  allowance (k : Kit) : k.Fits → Allowance (k.dial c U b m) A r (x k)
  grow {i j : Kit} : i.Edge j → ∀ w ∈ A, ∀ v, x i w v = x j w ((i.grow j c U F m).obj v)

namespace Levy

variable {A : Set E} {r : ℝ} {x : Award c U m F E}

lemma cong (h : Levy b A r x) {y} (e : Parity A y x) : Levy b A r y where
  allowance k hk := (h.allowance k hk).cong (e k hk)
  grow s w hw v := by rw [e _ s.src hw, e _ s.tgt hw, h.grow s w hw v]

lemma mono (h : Levy b A r x) {u} (e : r ≤ u) : Levy b A u x where
  allowance k hk := (h.allowance k hk).mono e
  grow s := h.grow s

lemma via (h : Levy b A r x) {B : Type} [SeminormedAddCommGroup B] [NormedSpace ℂ B]
    {A' : Set B} (p : B →ₗ[ℂ] E) (norm : ∀ w ∈ A', ‖p w‖ = ‖w‖)
    (maps : Set.MapsTo p A' A) : Levy b A' r (x.via p) where
  allowance k hk := (h.allowance k hk).via p norm maps
  grow s _ hw := h.grow s _ (maps hw)

end Levy

variable [GeneralizedBooleanAlgebra Z] [MintLaw]
    {g : Bids Z c U m}

/-- Optional extra space on a sound packing, for lots only. -/
def Knapsack.Rich (k : Knapsack) : Prop :=
  let w := (k.X.rolesSeed ∪ k.Y.rolesSeed) ∪ (k.X.rolesTest ∪ k.Y.rolesTest)
  ∃ v, Galley.Layout.Frequent v ∧ Disjoint v w ∧ Galley.Layout.Frequent (w ∪ v)ᶜ

structure Merchant (o : Thermo t) (c : Crew K S) (U : UFrame I) (m : S.Records)
    (g : Bids Z c U m) (a : Terms Z E) (r : ℝ)
    (x : Award c U m t.fx E) (y : Award c U m t.fy E) : Prop where
  left : Levy o.X a.ok r x
  right : Levy o.Y a.ok r y
  lot (k : Knapsack) : k.Sound → k.Rich → CargoLot (o.pack k c U m g) a r (x k.X) (y k.Y)

/-- Powered, independently of salaries. -/
def Kiln (o : Thermo t) (c : Crew K S) (U : UFrame I) (m : S.Records)
    (g : Bids Z c U m) (G : Detect.Signal.Grid) (D : Set (Task Z)) (r : Meter) : Prop :=
  ∀ k : Knapsack, k.Sound → Solar (o.pack k c U m g) G D r

namespace Merchant

variable {x : Award c U m t.fx E} {y : Award c U m t.fy E} {a : Terms Z E} {r : ℝ}

lemma cong (h : Merchant o c U m g a r x y)
    {x' y'} (u : Parity a.ok x' x) (v : Parity a.ok y' y) :
    Merchant o c U m g a r x' y' where
  left := h.left.cong u
  right := h.right.cong v
  lot k hk rich := (h.lot k hk rich).cong (u k.X hk.x) (v k.Y hk.y)

lemma mono (h : Merchant o c U m g a r x y)
    {r'} (e : r ≤ r') : Merchant o c U m g a r' x y where
  left := h.left.mono e
  right := h.right.mono e
  lot k hk rich := (h.lot k hk rich).mono e

lemma restrict (h : Merchant o c U m g a r x y)
    {D} (sub : D ⊆ a.domain) : Merchant o c U m g {a with domain := D} r x y where
  left := h.left
  right := h.right
  lot k hk rich := (h.lot k hk rich).restrict sub

lemma via (h : Merchant o c U m g a r x y)
    {B : Type} [SeminormedAddCommGroup B] [NormedSpace ℂ B] {a' : Terms Z B}
    (p : B →ₗ[ℂ] E) (norm : ∀ w ∈ a'.ok, ‖p w‖ = ‖w‖)
    (g' : a'.grid = a.grid) (deg : a.deg ≤ a'.deg) (sub : a'.domain ⊆ a.domain)
    (ok : ∀ v ∈ a'.ok, p v ∈ a.ok)
    (avg : ∀ Ω, ∀ v ∈ a'.ok, ∀ w ∈ a'.ok, a'.avg Ω v w → a.avg Ω (p v) (p w))
    (light : ∀ v ∈ a'.ok, v ∈ a'.light → p v ∈ a.light) :
    Merchant o c U m g a' r (x.via p) (y.via p) where
  left := h.left.via p norm (fun _ => ok _)
  right := h.right.via p norm (fun _ => ok _)
  lot k hk rich := (h.lot k hk rich).via p norm g' deg sub ok avg light

lemma upgrade {raw : Set E} {B : Submodule ℂ E} {r' : Meter}
    (h : Merchant o c U m g {a with light := raw} r x y)
    (s : Kiln o c U m g a.grid a.domain r')
    (ok : (B : Set E) = a.ok)
    (dense : a.ok ∩ a.light ⊆ closure (a.ok ∩ (Submodule.span ℝ (a.ok ∩ raw) : Set E))) :
    Merchant o c U m g a r x y where
  left := h.left
  right := h.right
  lot k hk rich := (h.lot k hk rich).upgrade (s k hk) ok dense

end Merchant


section Patch
omit [Serre.Available] [MintLaw]

variable {M V : Type} {X Y : Dial} {u u' : Parcel M X Y} {p : Terms M V}
    {x : V → X.C.Obj → ℝ} {y : V → Y.C.Obj → ℝ}

lemma Cargo.regift (h : Cargo u p x y) (e : p.domain.EqOn u' u) :
    Cargo u' p x y where
  xSpire Ω l s _ hw v := by
    refine (h.xSpire Ω l s hw v).restrict ?_
    rintro _ _ ⟨τ,z,rfl,b,act,rfl⟩
    beta_reduce at act ⊢
    rw [e z.1] at act ⊢
    exact ⟨τ,z,rfl,b,act,rfl⟩
  ySpire Ω l s _ _ hv hw av v := by
    refine (h.ySpire Ω l s hv hw av v).restrict ?_
    rintro _ _ ⟨τ,z,rfl,b,act,rfl⟩
    beta_reduce at act ⊢
    rw [e z.1] at act ⊢
    exact ⟨τ,z,rfl,b,act,rfl⟩
  flare hτ _ hv hl := by
    unfold Parcel.Flare
    rw [e hτ]
    exact h.flare hτ hv hl

abbrev Terms.strip (p : Terms M V) (Ω : M) (l : ℚ) : Terms M V :=
  {p with domain := p.slice Ω l}

lemma Cargo.patch
    (h : ∀ Ω l, (p.slice Ω l).Nonempty → Cargo u (p.strip Ω l) x y) : Cargo u p x y where
  xSpire Ω l s _ hv := by
    by_cases n : (p.slice Ω l).Nonempty
    · exact ((h Ω l n).xSpire Ω l s hv).restrict (fun _ z => ⟨z,z.2⟩)
    · exact fun _ => ⟨Polynomial.C _, by simp, Polynomial.eval_C,
        fun _ _ z => (n ⟨z.choose, z.choose_spec.1⟩).elim⟩
  ySpire Ω l s _ _ hv hw av := by
    by_cases n : (p.slice Ω l).Nonempty
    · exact ((h Ω l n).ySpire Ω l s hv hw av).restrict (fun _ z => ⟨z,z.2⟩)
    · exact fun _ => ⟨Polynomial.C _, by simp, Polynomial.eval_C,
        fun _ _ z => (n ⟨z.choose, z.choose_spec.1⟩).elim⟩
  flare {τ} hτ := (h τ.mask τ.label ⟨τ,hτ,rfl,rfl⟩).flare ⟨hτ,rfl,rfl⟩

lemma Cargo.localize {I' : Type*} {F' : Filter I'} [F'.NeBot] {D : I' → Set (Task M)}
    (h : ∀ i, Cargo u {p with domain := D i} x y)
    (d : ∀ τ ∈ p.domain, ∀ᶠ i in F', τ ∈ D i) :
    Cargo u p x y where
  xSpire Ω l s _ hv v := by
    refine Spire.of_limit (.of_forall fun i => (h i).xSpire Ω l s hv v)
      (tendsto_const_nhds (f := F')) ?_
    rintro _ _ ⟨τ,z,rfl,r⟩
    exact ⟨_, tendsto_const_nhds, (d τ z.1).mono fun i e => ⟨τ, ⟨e,z.2⟩, rfl,r⟩⟩
  ySpire Ω l s _ _ hv hw av v := by
    refine Spire.of_limit (.of_forall fun i => (h i).ySpire Ω l s hv hw av v)
      (tendsto_const_nhds (f := F')) ?_
    rintro _ _ ⟨τ,z,rfl,r⟩
    exact ⟨_, tendsto_const_nhds, (d τ z.1).mono fun i e => ⟨τ, ⟨e,z.2⟩, rfl,r⟩⟩
  flare {τ} hτ := by
    obtain ⟨i,e⟩ := (d _ hτ).exists
    exact (h i).flare e

end Patch

variable {x : Award c U m t.fx E} {y : Award c U m t.fy E} {a : Terms Z E} {r : ℝ}

lemma Merchant.rebid (h : Merchant o c U m g a r x y)
    {g'} (e : a.domain.EqOn g' g) : Merchant o c U m g' a r x y :=
  ⟨h.left, h.right, fun k hk rich =>
    ⟨(h.lot k hk rich).left, (h.lot k hk rich).right,
     (h.lot k hk rich).cargo.regift (fun _ mem => by unfold Thermo.pack; rw [e mem])⟩⟩

lemma Merchant.patch
    (hx : Levy o.X a.ok r x) (hy : Levy o.Y a.ok r y)
    (h : ∀ Ω l, (a.slice Ω l).Nonempty → Merchant o c U m g (a.strip Ω l) r x y) :
    Merchant o c U m g a r x y :=
  ⟨hx, hy, fun k hk rich => ⟨hx.allowance _ hk.x, hy.allowance _ hk.y,
    .patch (fun Ω l n => ((h Ω l n).lot k hk rich).cargo)⟩⟩

lemma Merchant.of_finite
    (h : ∀ D : Set (Task Z), D.Finite → D ⊆ a.domain →
      Merchant o c U m g {a with domain := D} r x y) :
    Merchant o c U m g a r x y := by
  classical
  let h₀ := h ∅ Set.finite_empty (Set.empty_subset _)
  refine ⟨h₀.left, h₀.right, fun k hk rich =>
    ⟨h₀.left.allowance _ hk.x, h₀.right.allowance _ hk.y, ?_⟩⟩
  refine Cargo.localize (F' := atTop) (D := fun s : Finset (Task Z) => s ∩ a.domain)
    (fun s => ((h _ ((Finset.finite_toSet s).inter_of_left _) Set.inter_subset_right).lot
      k hk rich).cargo) ?_
  intro τ hτ
  exact (eventually_finset_mem_atTop τ).mono fun _ e => ⟨e,hτ⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
