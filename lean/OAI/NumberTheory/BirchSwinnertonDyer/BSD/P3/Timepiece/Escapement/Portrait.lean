module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock.Booth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Canopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete

/-! Portrait axioms and normalization recipe. -/

/-! Passing from convergence of positions to compatibility of diagrams
over a rank ultraproduct. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat

namespace View
open Track Filter
open scoped Topology ERankMetric

variable {p : Nat.Primes} {I : Type} {κ : Type*}
  {C : Type*} [Category* C] [Abelian C] [LengthInf C] (u : Ultrafilter κ)

local notation "U" => Ultra.stdInf (fun _ => C) u

def product {T : Type*} [Category* T] (Y : κ → T ⥤ C) : T ⥤ (U).Raw where
  obj D := ⟨fun i => (Y i).obj D⟩
  map f := (U).rawArrow _ _ (fun i => (Y i).map f)
  map_id _ := by
    rw [← (U).rawArrow_id]
    exact congrArg _ (funext fun i => (Y i).map_id ..)
  map_comp _ _ := by
    rw [Ultra.rawArrow_comp_rawArrow]
    exact congrArg _ (funext fun _ => Functor.map_comp ..)

variable {X : κ → Fine p I ⥤ C} {Y : Plain I ⥤ C}
variable (A : ∀ i, View (X i) Y)

def ultra : View (product u X) (product u (fun _ => Y)) where
  leg l := (U).rawArrow _ _ (fun i => (A i).leg l)
  pre h l := ((U).rawArrow_comp_rawArrow ..).trans
    (congrArg _ (funext fun i => (A i).pre h l))
  post l h := ((U).rawArrow_comp_rawArrow ..).trans
    (congrArg _ (funext fun i => (A i).post l h))
  monic l := (U).mono_rawArrow _ _ (Eventually.of_forall fun i => (A i).monic l)
  full d := (U).isIso_rawArrow _ _ (Eventually.of_forall fun i => (A i).full d)

lemma ultra_position {D V} (l : D ≤ zoom p V) :
    (ultra u A).position l = (U).rawCut _ (fun i => (A i).position l) := by
  simp only [position_image]
  exact ((U).rawCut_image ((product u X).obj D) _ _).symm

theorem ultra_iso {Z : Fine p I ⥤ C} (B : View Z Y)
    (h : ∀ {D V} (l : D ≤ zoom p V),
      Tendsto (fun i => (A i).position l) u (𝓝 (B.position l))) :
    ∃ f : product u X ≅ product u (fun _ => Z),
      Tracks (ultra u A) (ultra u (fun _ => B)) (𝟙 _) f.hom := by
  apply (iso_exists (Iso.refl _) _).exists
  intro D V l
  rw [Iso.refl_hom, NatTrans.id_app, Subobject.push_id, ultra_position, ultra_position]
  apply edist_eq_zero.mp
  apply tendsto_nhds_unique ((U).tendsto_raw_edist ..)
  have t := (h l).edist (tendsto_const_nhds (x := B.position l))
  rw [edist_self] at t
  exact t

section

variable {C : Type*} [Category* C] [Abelian C]
variable {X X' : Fine p I ⥤ C} {Y : Plain I ⥤ C}
variable {A : View X Y} {B : View X' Y} {η : Y ⟶ Y}

lemma Sends.zero (h : A.Sends B η) : A.Sends (B.wind 0) η :=
  fun _ _ l => (h l).trans_eq (B.position_congr (twistRot_zero _).symm)

lemma Sends.lift {α : ℝ} (h : A.Sends (B.wind α) η)
    {W : C} {d V} (l : d ≤ zoom p V)
    (a : W ⟶ X.obj d) (b : W ⟶ X'.obj d) (fixed : twistRot α d = d)
    (start : a ≫ A.leg l ≫ η.app V = b ≫ B.leg l) :
    ∃ f : ∀ {D D'}, twistRot α D = D' → (X.obj D ⟶ X'.obj D'),
      (∀ {D D' L L'} (e : twistRot α D = D') (g : twistRot α L = L')
        (u : D ⟶ L) (v : D' ⟶ L'), X.map u ≫ f g = f e ≫ X'.map v) ∧
      a ≫ f fixed = b := by
  obtain ⟨z, hz⟩ := h.exists_tracks
  refine ⟨fun {D D'} e => z.app D ≫ X'.map (homOfLE e.le), ?_, ?_⟩
  · rintro D _ L _ rfl rfl u v
    change _ ≫ _ ≫ X'.map (𝟙 (twistRot α L)) =
      (_ ≫ X'.map (𝟙 (twistRot α D))) ≫ _
    rw [X'.map_id, X'.map_id]
    erw [Category.comp_id, Category.comp_id]
    exact z.naturality u
  · rw [← cancel_mono (B.leg l), ← start, Category.assoc, Category.assoc]
    erw [B.pre fixed.le]
    exact a ≫= hz l

end

end View

end BSD.P3.Timepiece.Escapement

end

/-! The portrait axioms and the normalization recipe. -/

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

open Track Filter Refinement
open scoped RootOrder Topology ERankMetric

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes} (M : Refinement R z p p) (n : ℕ)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)

attribute [local irreducible] QSlot

local notation "H" => hall R p n B.ord
local notation "Y" => Γ (Pod.X H)

local notation "Z" => hall R p n B.booth
local notation "a!" => (fun s => Drama.pod (M.face n s) B)

structure Portrait where
  link (s : SeatMode p) : (H).Link (a! s) (zoom p)
  e : Events ℝ (End Y)
  meter (E) : (H).code (e E) = M.clock n E
  turn {s t : SeatMode p} {α β : ℝ} {E : Set ℝ}
      (hs : ∀ x ∈ E, x ∈ Set.Ico 0 (Phase.period p) → s.time x = α)
      (ht : ∀ x ∈ E, x ∈ Set.Ico 0 (Phase.period p) → t.time x = β) :
    (link s).view.Sends ((link t).view.wind (α - β)) (e E)
  lim {D U} (l : D ≤ zoom p U) :
    Tendsto (fun i => (link (sketch p i)).view.position l) atTop
      (𝓝 ((link .absolute).view.position l))
  fromBooth {θ : End (W R p n)} : (Z).Shows θ → (a! .relative).Shows θ

namespace Portrait

variable {M n B}
variable (K : Portrait M n B)

instance : Subsingleton (Portrait M n B) := by
  constructor
  rintro ⟨l₁, e₁, m₁, -⟩ ⟨l₂, e₂, m₂, -⟩
  have he : e₁ = e₂ := by ext E : 1; exact (H).injective (by rw [m₁, m₂])
  have hl : l₁ = l₂ := Subsingleton.elim _ _
  subst e₂; subst l₂
  rfl

abbrev view (s : SeatMode p) : View (Γ (a! s).X) (Γ (H).X) :=
  (K.link s).view

variable {D : Fine p I} {U : Plain I}

/-- Step version. -/
lemma rephase (k) (l : D ≤ zoom p U) :
    (K.view .relative).rephase K.e (scanTime p k) l =
      (K.view (sketch p k)).position l := by
  have r (E : Set ℝ) : ∀ x ∈ E, x ∈ Set.Ico 0 (Phase.period p) →
      (SeatMode.relative (p := p)).time x = 0 :=
    fun _ _ _ => rfl
  apply View.rephase_eq
  · intro α
    have z := (K.turn (s := sketch p k) (α := α) (fun _ h _ => h) (r ((scanTime p k) ⁻¹' {α})))
    rw [sub_zero] at z
    exact z
  · intro α
    have z := (K.turn (t := sketch p k) (β := α) (r ((scanTime p k) ⁻¹' {α})) (fun _ h _ => h))
    rw [zero_sub] at z
    exact z

/-- Recipe for absolute positions from relative ones and clock.
The portrait hypothesis guarantees existence.
Only the relative link and the clock lift (each unique) enter the RHS.
The latter is found by extension/search through the passive coordinate.
-/
theorem recipe (l : D ≤ zoom p U) :
    (K.view .absolute).position l =
      limUnder atTop (fun k => (K.view .relative).rephase K.e (scanTime p k) l) := by
  simp only [rephase]
  exact (K.lim l).limUnder_eq.symm

include K in
/-- Lifting through normalization. -/
theorem promote {θ : End (W R p n)}
    (hr : (a! .relative).Shows θ) (comm : (M.clock n).CommutesWith θ) :
    (a! .absolute).Shows θ := by
  obtain ⟨u, rfl⟩ := ((H).shows_iff θ).mp ((K.link .relative).shows hr)
  have h := ((K.link .relative).induce_iff u).mp hr
  have g : K.e.CommutesWith u := fun E => (H).injective (by
    rw [map_mul, map_mul, K.meter]
    exact comm _)
  refine (K.link .absolute).induce u (fun D U l => ?_)
  apply le_of_tendsto_of_tendsto'
    (((ERankMetric.continuous_push (u.app U)).tendsto _).comp (K.lim l)) (K.lim l)
  intro k
  have a := (K.view .relative).preserves_rephase K.e (scanTime p k) u h g l
  rw [K.rephase] at a
  exact a

/-! Sky comparisons from the portrait. -/
include K

/-- Covariance on a piece on which both displays are constant. -/
theorem sky_turn (u) {s t : SeatMode p} {α β : ℝ} {E : Set ℝ}
    (hs : ∀ x ∈ E, x ∈ Set.Ico 0 (Phase.period p) → s.time x = α)
    (ht : ∀ x ∈ E, x ∈ Set.Ico 0 (Phase.period p) → t.time x = β) :
    Nonempty (Sky u (fun _ => M.face n s) (fun _ => M.face n t) B (α - β)
      ((reel R u).rawArrow _ _ (fun _ => M.clock n E))) := by
  let l := (K.link s).base.ge
  obtain ⟨f, nat, tick⟩ := (K.turn hs ht).lift l
    (a! s).ticket.hom ((M.clock n E).hom ≫ (a! t).ticket.hom) (twistRot_base ..)
    (by
      rw [← Category.assoc, (K.link s).leg_base, Category.assoc, (K.link t).leg_base]
      exact ((H).decode.mpr (K.meter E)).symm)
  exact canopy_const _ _ _ _ _ _ f (fun e g _ _ => nat e g _ _) tick

/-- Continuity comparison from sketches. -/
theorem sky_lim (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Nonempty (Sky u (fun i => M.face n (sketch p i)) (fun _ => M.face n .absolute)
      B 0 (𝟙 _)) := by
  let s := sketch p
  let t := SeatMode.absolute (p := p)
  let l := (K.link t).base.ge

  let X (σ : ℕ → SeatMode p) := View.product u (fun i => Γ (a! (σ i)).X)
  let V (σ : ℕ → SeatMode p) := View.ultra u (fun i => K.view (σ i))
  let m (σ : ℕ → SeatMode p) :=
    (filmReel R u).rawArrow (uWire u R p n) ((X σ).obj (.base (ordinary _ R.ref)))
      (fun i => (a! (σ i)).ticket.hom)
  have g (σ : ℕ → SeatMode p) :
      m σ ≫ (V σ).leg l =
        (filmReel R u).rawArrow _ _ (fun _ => (H).ticket.hom) :=
    ((filmReel R u).rawArrow_comp_rawArrow ..).trans
      (congrArg _ (funext fun i => (K.link (σ i)).leg_base))

  have h : (V s).Sends (V fun _ => t) (𝟙 _) := by
    obtain ⟨_, hg⟩ := View.ultra_iso u (fun i => K.view (s i)) (K.view t)
      (fun l => (K.lim l).mono_left hu)
    exact hg.sends
  obtain ⟨f, nat, tick⟩ := h.zero.lift l (m s) (m fun _ => t) (twistRot_base ..)
    (by rw [NatTrans.id_app, Category.comp_id, g, g])

  rw [← (reel R u).rawArrow_id]
  exact canopy _ _ _ _ _ (𝟙 _) f (fun e z _ _ => nat e z _ _)
    (tick.trans (congrArg _ (funext fun _ => (Category.id_comp _).symm)))

/-- Agreement at chart level on ordinary twists.
Existence of a chart identification realizing the link, and matching
operators whenever their passive coordinates agree. -/
theorem charts (s : SeatMode p) :
    ∃ g : (H).X ≅ (K.link s).mono.functor ⋙ (a! s).X,
      Γmap g.hom = (K.link s).curve.hom ∧
      ∀ (η : End (H).X) (ξ : End (a! s).X),
        (H).code (Γmap η) = (a! s).code (Γmap ξ) →
        η ≫ g.hom = g.hom ≫ Functor.whiskerLeft _ ξ := by
  let r := (atlas Pole).rays I Seam
  have a : r.IsSheaf (H).X :=
    ((R.framem (p.val ^ n)).isSheaf B.ord).push _
  have along : r.Along ((atlas (RefinedPole p)).rays I Seam) (TMap.ofHom (zoom p)) :=
    fun i b w => ordTw_unary (RefinedPole p) i ((atlas Pole).ray b w)
  have b : r.IsSheaf ((K.link s).mono.functor ⋙ (a! s).X) :=
    ((M.face n s).eco B).sheaf.precomp along
  let g := a.liftIso b (K.link s).curve
  have hg : Γmap g.hom = (K.link s).curve.hom := a.Γmap_lift b _
  refine ⟨g, hg, fun η ξ h => a.ext b ?_⟩
  rw [Γmap_comp, Γmap_comp, hg]
  ext U : 2
  exact (K.link s).match_code h rfl

end BSD.P3.Timepiece.Escapement.Portrait
end
end OAI.NumberTheory.BirchSwinnertonDyer
