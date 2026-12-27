module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Fog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.OnePlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Locality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Compass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.PrismPressure

/-!
# Single walls in arithmetic fog

Entrywise vanishing in rank, uniformly charged, for a sector
thinning to a wall. At fixed cutoff, on Γ. Used to deduce
freeness for sector action on cutoff quotients (steps).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Topology

open Depth Shore Time


lemma fog_fades {R : P2.Realization} {X Y : L R} {I : Type}
    {l : Filter I} {f : I → (X ⟶ Y)} (hf : RCat.Fades l f) :
    RCat.Fades l (fun i => (fog R).map (f i)) := by
  refine ⟨?_, fun y x => ?_⟩
  · obtain ⟨l, h⟩ := hf.uniform
    exact ⟨l, (R.W.extend_rembed.rwt (h.relax (Regime.L_le _))).of_integral⟩
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr (hf.rank y x)

namespace Ribbon.Valid

variable {C : Context} {X : Ribbon}
variable (hx : X.Valid C) (A : Primary)

lemma wall_fades (q : ℝ) (a : Caps)
    {i j} (hi : i ∈ X.star.face) (hj : j ∈ X.star.face) (h : i ≠ j) (z : ℝ) :
    ∃ (b : Caps) (p : ∀ ε, (hx.cut A (slab i j z ε)).Pays q a q b),
      RCat.Fades (𝓝[>] 0) (fun ε => (fog C.R).map (p ε).sectionMap) := by
  classical
  obtain ⟨K, -, k⟩ := (hx.asPrim A q).prism_fee
  let b := a + Finsupp.onFinset X.reef (fun v => if v ∈ X.reef then K else 0)
    (by intro v hv; by_contra h; exact hv (ite_eq_right h))
  have pay (ε) : (hx.cut A (slab i j z ε)).Pays q a q b := by
    refine ⟨hx.reaches_cut A _ q, fun p => ?_⟩
    by_cases hp : Place.finite p ∈ X.reef
    · rw [show -b _ = -a (.finite p) - K by simp [b, hp]; ring]
      exact (hx.rep_prism A _ q).allows.mpr (k _ (RectSector.Icc hi hj ..) p _)
    · rw [show b (.finite p) = a (.finite p) by simp [b, hp]]
      exact hx.allows_cut A (hx.off_reef.mp hp) _ _
  refine ⟨b, pay, fog_fades ?_⟩
  rw [funext (fun ε => (pay ε).sectionMap_eq (hx.rep_prism A _ q))]
  exact ((hx.asPrim A q).prism_fades hi hj h z).actΓ ..

end Ribbon.Valid

/-! ### Descent across a cutoff interval -/
namespace Rec

open Limits

variable {R : P2.Realization}

/-- Step quotient from lo to hi. -/
structure Wharf (X : Shore R) (K : Fog R) (lo hi : ℝ) where
  le : lo ≤ hi
  π (a : Caps) : (fog R).obj (X.Γ hi a) ⟶ K
  nat {a b} (ab : Below a b) :
    (fog R).map (X.raise le_rfl ab) ≫ π b = π a
  zero (a) : (fog R).map (X.raise le (.refl a)) ≫ π a = 0
  epi (a) : IsSplitEpi (π a)
  cok (a) {Z} (f : (fog R).obj (X.Γ hi a) ⟶ Z)
    (hf : (fog R).map (X.raise le (.refl a)) ≫ f = 0) :
    ∃ g, π a ≫ g = f

attribute [instance] Wharf.epi
attribute [reassoc] Wharf.nat

namespace Wharf
variable {X Y Z : Shore R} {K L M : Fog R} {lo hi : ℝ}
  (x : Wharf X K lo hi) (y : Wharf Y L lo hi) (z : Wharf Z M lo hi)
  {f f' : X ⟶ Y} {g : Y ⟶ Z} {a b c : Caps}

/-- A cutoff-preserving map. -/
@[expose] def Even (f : X ⟶ Y) : Prop := ∀ q, f.Reaches q q

lemma Even.hit (e : Even f) (q a) : ∃ b, f.Pays q a q b :=
  let ⟨_, b⟩ := f.spends a; ⟨_, e q, b⟩

lemma desc (e : Even f) :
    ∃ F : K ⟶ L, ∀ {a b} (h : f.Pays hi a hi b),
      x.π a ≫ F = (fog R).map h.sectionMap ≫ y.π b := by
  have solve {a b} (h : f.Pays hi a hi b) :
      ∃ F, x.π a ≫ F = (fog R).map h.sectionMap ≫ y.π b := by
    apply x.cok
    have low : f.Pays lo a lo b := ⟨e lo, h.spends⟩
    rw [← Functor.map_comp_assoc, ←low.compare h x.le _ x.le (.refl _),
      Functor.map_comp_assoc, y.zero, comp_zero]
  obtain ⟨b, h⟩ := e.hit hi 0
  obtain ⟨F, hF⟩ := solve h
  refine ⟨F, ?_⟩
  intro c d k
  obtain ⟨G, hG⟩ := solve k
  suffices F = G by rw [this]; exact hG
  let u := 0 ⊓ c
  let v := b ⊔ d
  have low (a b) (p : f.Pays hi a hi b) (s : u ≤ a) (t : b ≤ v)
      (F : K ⟶ L)
      (e : x.π a ≫ F = (fog R).map p.sectionMap ≫ y.π b) :
      x.π u ≫ F =
        (fog R).map (p.mono le_rfl (.of_le s) le_rfl (.of_le t)).sectionMap ≫ y.π v := by
    rw [← x.nat_assoc (.of_le s), e, ←y.nat (.of_le t),
      ← Functor.map_comp_assoc (f:=p.sectionMap), p.sectionMap_raise,
      ← Functor.map_comp_assoc, Hom.Pays.raise_sectionMap]
  exact (cancel_epi (x.π u)).mp
    ((low _ _ h inf_le_left le_sup_left F hF).trans
      (low _ _ k inf_le_right le_sup_right G hG).symm)

/-- Action on the quotient. -/
noncomputable def map (e : Even f) : K ⟶ L := (x.desc y e).choose

@[reassoc]
lemma map_π (e : Even f) (h : f.Pays hi a hi b) :
    x.π a ≫ x.map y e = (fog R).map h.sectionMap ≫ y.π b :=
  (x.desc y e).choose_spec h

lemma Even.comp (e : Even f) (d : Even g) : Even (f ≫ g) := fun q => (e q).comp (d q)
lemma Even.sub (e : Even f) (d : Even f') : Even (f - f') := fun q => (e q).sub (d q)

@[reassoc]
lemma map_comp (e : Even f) (d : Even g) :
    x.map y e ≫ y.map z d = x.map z (e.comp d) := by
  obtain ⟨b, h⟩ := e.hit hi 0
  obtain ⟨c, k⟩ := d.hit hi b
  rw [← cancel_epi (x.π 0), x.map_π_assoc _ e h, y.map_π _ d k,
    ←Functor.map_comp_assoc, h.sectionMap_comp, x.map_π _ _ (h.comp k)]

lemma map_congr (e : Even f) (d : Even f') (h : f = f') :
    x.map y e = x.map y d := by subst h; rfl

lemma map_zero (e : Even f) (h : f = 0) : x.map y e = 0 := by
  subst h
  rw [← cancel_epi (x.π 0), x.map_π _ e (b:=0) .zero,
    Hom.Pays.zero_sectionMap, Functor.map_zero, zero_comp, comp_zero]

lemma map_id {f : X ⟶ X} (e : Even f) (h : f = 𝟙 _) : x.map x e = 𝟙 K := by
  subst h
  rw [← cancel_epi (x.π 0), x.map_π _ e (.id _ le_rfl (.refl _))]
  change (fog R).map (X.raise le_rfl (.refl _)) ≫ _ = _
  rw [raise_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

lemma map_sub (e : Even f) (d : Even f') :
    x.map y e - x.map y d = x.map y (e.sub d) := by
  obtain ⟨b, h⟩ := e.hit hi 0
  obtain ⟨c, k⟩ := d.hit hi 0
  have h := h.post le_rfl (.of_le (show b ≤ b ⊔ c from le_sup_left))
  have k := k.post le_rfl (.of_le (show c ≤ b ⊔ c from le_sup_right))
  rw [← cancel_epi (x.π 0), Preadditive.comp_sub, x.map_π _ e h, x.map_π _ d k,
    x.map_π _ _ (h.sub k), h.sub_sectionMap, Functor.map_sub, Preadditive.sub_comp]

end Wharf
namespace Wharf

variable {C : Context} {X : Ribbon} {hx : X.Valid C} {A : Primary}
  {K : Fog C.R} {lo hi : ℝ} (x : Wharf (hx.shore A) K lo hi)

@[expose]
def projection : SectorProj X.star.face K where
  cut s := x.map x (hx.reaches_cut A s)
  empty := x.map_zero x _ (hx.rays A).empty
  univ := x.map_id _ (hx.rays A).univ
  inter h k := by rw [map_comp]; exact x.map_congr _ _ _ ((hx.rays A).inter h k)
  compl h := by rw [map_sub]; exact x.map_congr _ _ _ ((hx.rays A).compl h)

lemma supported : x.projection.SupportedOn X.times :=
  fun _ h d => x.map_zero x (hx.reaches_cut A _) (hx.rays_support A h d)

lemma fades {i j} (hi' : i ∈ X.star.face) (hj : j ∈ X.star.face) (h : i ≠ j) (z : ℝ) :
    RCat.Fades (𝓝[>] 0) (fun ε => x.projection.cut (slab i j z ε)) := by
  obtain ⟨b, p, h⟩ := hx.wall_fades A hi 0 hi' hj h z
  have e (ε) : x.π 0 ≫ x.projection.cut (slab i j z ε) =
      (fog C.R).map (p ε).sectionMap ≫ x.π b :=
    x.map_π _ (hx.reaches_cut A _) (p ε)
  obtain ⟨⟨r⟩⟩ := x.epi 0
  have f := (h.post (.const (x.π b))).pre (.const r.section_)
  simpa only [←e, r.id_assoc] using f

end Wharf

lemma fades_constant {X Y : Fog R} {f : ℝ → (X ⟶ Y)} {g : X ⟶ Y}
    (h : RCat.Fades (𝓝[>] 0) f) (e : ∀ ε > (0:ℝ), f ε = g) : g = 0 := by
  refine MatSystem.hom_ext (Mat.ext fun y x => ?_)
  have k := (h.entry y x).congr' (f₂ := fun _ => g y x) (by
    filter_upwards [self_mem_nhdsWithin] with ε h
    rw [e ε h])
  exact tendsto_nhds_unique tendsto_const_nhds k

lemma Wharf.free {C : Context} {X : Ribbon} {hx : X.Valid C} {A : Primary}
    {K : Fog C.R} {lo hi : ℝ} (x : Wharf (hx.shore A) K lo hi) :
    x.projection.Free :=
  fun {_ _} hi {_} hj h z f e =>
    fades_constant ((x.fades hi hj h z).pre (.const f)) e

end Rec
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
