module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StationSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AbelianJoin

/-!
# Lifting the projector through a finite depth

* Identify roof cohomology with Z
* Intertwine cutoff transfers with the Y and Z transfers
* Pass to a limit as target cutoff deepens
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {C : Type*} [Category* C] [Abelian C]
variable {A B : Sample p}

attribute [local instance] Abelian.hasFiniteBiproducts

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
variable {V : Type}

variable [LinearOrder ι] [Finite V]
variable {ℓ : ℝ} {bw : ι → ℝ} {fee : V → ℝ → ℝ → ℝ} {U W Fin : C → Prop}

namespace Manifest

omit [Finite V]
open mappingFiber
variable {X X' : Manifest V (CochainComplex C ℤ)}
  {Z Z' : CochainComplex C ℤ} {g : X.Y ⟶ Z} {g' : X'.Y ⟶ Z'}
  (h : X.arrow ≫ g = 0) (h' : X'.arrow ≫ g' = 0)

/-- Map out of a manifest to a quotient. As in `principalArrow` in CompactPrincipal but
here we also need the map on joins, without assuming exactness on the strings. -/
def out (k : ℤ) : X.fiber.homology k ⟶ Z.homology (k-1) :=
  homologyMap (cokernelMap _ g h) k ≫ inv (loopH Z (k-1) k (by omega))

lemma iso_out (ses : IsSES X.arrow g) (k : ℤ) : IsIso (out h k) :=
  have := quasiIso_cokernelMap _ g ses
  inferInstanceAs (IsIso (homologyMap (cokernelMap _ g h) k ≫ inv (loopH Z (k-1) k (by omega))))

lemma out_loopH (k : ℤ) :
    out h k ≫ loopH Z (k-1) k (by omega) = homologyMap (cokernelMap _ g h) k := by
  simp [out]

lemma δ_out (k : ℤ) :
    δ' X.arrow (k-1) k (by omega) ≫ out h k = homologyMap g (k-1) := by
  have e : mappingFiber.ι X.arrow ≫ cokernelMap _ g h = loopMap g := by
    unfold mappingFiber.ι cokernelMap loopMap
    simp only [← map_comp, Category.id_comp]
    congr 1
    exact (isZero_zero _).eq_of_src _ _
  erw [← cancel_mono (loopH Z (k-1) k (by omega)), Category.assoc, out_loopH, δ',
    Category.assoc, ← homologyMap_comp, e, loopH_natural]

lemma out_natural (f : X.Hom X') (c : Z ⟶ Z') (hc : f.right ≫ g' = g ≫ c) (k : ℤ) :
    homologyMap f.fiber k ≫ out h' k = out h k ≫ homologyMap c (k-1) := by
  rw [← cancel_mono (loopH Z' (k-1) k (by omega)), Category.assoc, Category.assoc,
    loopH_natural, ← Category.assoc (out h k), out_loopH, out_loopH]
  exact homologyMap_square (cokernelMap_natural _ _ h _ _ h' _ _ _ f.square hc) k

end Manifest

namespace Coast
namespace Clear

variable {F : Coast p V C} (sky : F.Clear)
include sky

omit [LinearOrder ι] in
lemma clear_faces (A : Sample p) :
    IsSES (⊤ : F.Cut A).manifest.arrow (Functor.whiskerLeft A.stars F.q) := by
  refine IsSES.of_app fun i => ?_
  let a := A.stars.obj i
  let X := F.sky a
  let Y := (⊤ : F.Cut A).manifest.post ((evaluation _ _).obj i)
  let f : X.Hom Y :=
    { left := fun _ => 𝟙 _
      right := 𝟙 _
      comm := fun v => (Category.id_comp _).trans (Category.comp_id (X.map v)).symm }
  have e : IsIso f.total := X.parts.isIso_diag Y.parts (fun _ => .refl _) f.ι_total
  exact (sky a).of_iso (without_expected_type asIso f.total) (.refl _) (.refl _) f.square
    ((Category.id_comp _).trans (Category.comp_id _).symm)

lemma clear_simplex (A : Sample p) :
    IsSES (⊤ : F.Cut A).simplexManifest.arrow ((A.cochain (-1)).map F.q) :=
  (sky.clear_faces A).map ((simplex A.block).offset (-1)).cochainFunctor

def π (A : Sample p) (k : ℤ) :
    (⊤ : F.Cut A).Q k ⟶ ((A.cochain (-1)).obj F.Z).homology (k-1) :=
  Manifest.out (sky.clear_simplex A).zero k

instance (A : Sample p) (k : ℤ) : IsIso (sky.π A k) :=
  Manifest.iso_out _ (sky.clear_simplex A) k

@[reassoc]
lemma δ_π (A : Sample p) (k : ℤ) :
    (⊤ : F.Cut A).δ k ≫ sky.π A k = homologyMap ((A.cochain (-1)).map F.q) (k-1) :=
  Manifest.δ_out (sky.clear_simplex A).zero k

lemma string_zero {j : Join A B} (s : Stroke (F:=F) j ⊤ ⊤) :
    s.manifest.arrow ≫ s.y.map (-1) s.z F.q = 0 := by
  refine s.manifest.parts.ι_ext fun v => ?_
  rw [comp_zero, Manifest.ι_arrow_assoc, s.map]
  change ((s.guard v).arrow (s.read v) ≫ (s.read v).map (-1) s.y (F.arrow v)) ≫
    s.y.map (-1) s.z F.q = 0
  rw [Category.assoc, view_map_comp]
  exact Depth.Guarded.kills (s.read v) (s.guard v) (F.arrow v ≫ F.q) (fun i => by
    have e := congrArg ((F.sky i).parts.ι v ≫ ·) (sky i).zero
    rw [Manifest.ι_arrow_assoc, comp_zero] at e
    exact (Category.assoc ((F.tide v).J i ⊤).arrow ((F.arrow v).app i) (F.q.app i)).symm.trans e) s.z

end Clear

namespace Run

omit [Abelian C] in
private lemma cross {P X X' Q Y Y' : C} {u : P ⟶ X} {v : P ⟶ X'}
    {s : Q ⟶ Y} {t : Q ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : u ≫ f = v) (k : s ≫ g = t) (e : Epi u) (i : P ⟶ Q)
    {a : X ⟶ Y} {b : X' ⟶ Y'} (l : u ≫ a = i ≫ s) (r : v ≫ b = i ≫ t) :
    f ≫ b = a ≫ g := by
  rw [← cancel_epi u, ← Category.assoc, h, r, ← Category.assoc, l, Category.assoc, k]

variable {base : Base ι G}
variable {A₀ B₀ : Sample base.Valid} {j : Join A₀ B₀}
variable {F : Coast base.Valid V C} {a : F.Cut A₀} {b : F.Cut B₀}
variable {σ : Station A₀ ℓ bw} {k : ℤ}

@[reassoc]
lemma send_π (s : Run (F:=F) j ⊤ ⊤ k) (sky : F.Clear) (likes : σ.likes j)
    (z : LargeIso A₀ ℓ bw (-1) (homologyFunctor C _ (k-1)) F.Z) :
    s.send ≫ sky.π B₀ k = sky.π A₀ k ≫ σ.transfer z B₀ :=
  have := s.iso
  cross s.source_send (σ.transfer_of_arrow z likes s.z j.refl) (by infer_instance)
    (Manifest.out (sky.string_zero s.toStroke) k)
    (Manifest.out_natural _ _ s.source _ (s.y.map_source (-1) s.z F.q).symm _)
    (Manifest.out_natural _ _ s.target _ (s.y.map_target (-1) s.z F.q).symm _)

lemma δ_send (s : Run j a b k) (t : Tests13 F.Y ℓ bw)
    (many : k+3 ≤ A₀.block.card) (likes : σ.likes j)
    (y : LargeIso A₀ ℓ bw (-1) (homologyFunctor C _ (k-1)) F.Y) :
    a.δ k ≫ s.send = σ.transfer y B₀ ≫ b.δ k :=
  (cross (σ.transfer_of_arrow y likes s.y j.refl) s.source_send
    (s.y.edges (σ.large likes) t (-1) k (by omega)).2
    (mappingFiber.δ' s.manifest.arrow (k-1) k (by omega))
    (mappingFiber.δ'_natural _ _ _ _ s.source.square _ _ _)
    (mappingFiber.δ'_natural _ _ _ _ s.target.square _ _ _)).symm

end Run
end Coast
end BSD.P3.Stable

namespace BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {ι G : Type} [Group G] {base : Base ι G}
variable {C : Type*} [Category* C] [Abelian C]
variable {A : Sample base.Valid}

attribute [local instance] Abelian.hasFiniteBiproducts

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
variable {V : Type}

variable [LinearOrder ι] [Finite V]
variable {ℓ : ℝ} {bw : ι → ℝ} {fee : V → ℝ → ℝ → ℝ} {U W Fin : C → Prop}

namespace Coast.Fair

variable {F : Coast base.Valid V C} {k : ℤ}

open Filter

omit [LinearOrder ι] in
private lemma dive_exists (P : F.Cut A → Prop)
    (h : ∀ r : ℝ, ∃ c, c.Real ∧ c.Deep (fun _ => r) ∧ P c) :
    ∃ D : F.Dive A, ∀ n, P (D.cut n) := by
  choose c real deep ok using h
  have step (n : ℕ) (r : ℝ) : ∃ s : ℝ, n ≤ s ∧ c r ≤ c s := by
    have e : ∀ᶠ s in atTop, c r ≤ c s := by
      change ∀ᶠ s in atTop, ∀ v i, ((c r).level v).d i ≤ ((c s).level v).d i
      refine eventually_all.2 fun v => eventually_all.2 fun i => ?_
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (real r v i).ne
      exact (eventually_ge_atTop t).mono fun s le =>
        ht.ge.trans ((WithTop.coe_le_coe.mpr le).trans (deep s v i))
    exact ((eventually_ge_atTop (n:ℝ)).and e).exists
  choose s big inc using step
  let g : ℕ → ℝ := Nat.rec 0 s
  refine ⟨⟨c ∘ g, monotone_nat_of_le_succ (fun n => inc n (g n)), fun _ => real _, ?_⟩,
    fun _ => ok _⟩
  intro r
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact ⟨n+1, fun v i =>
    (WithTop.coe_le_coe.mpr (hn.le.trans (big n (g n)))).trans (deep (g (n+1)) v i)⟩

variable (h : F.Fair ℓ bw fee U W Fin) (c : Convoy A ℓ bw) (many : k+3 ≤ A.block.card)
variable (a : F.Cut A) (deep : a.Deep (fun v => fee v c.U c.H))

include h c in
lemma source_exists (r : V → ℝ) : ∃ a : F.Cut A, a.Real ∧ a.Deep r := by
  choose b real deep _ using fun v => (h.motion v).late A c.U c.H c.η c.pos (r v)
  exact ⟨⟨b⟩, real, deep⟩

include h c many deep in
private lemma dive_runs :
    ∃ D : F.Dive A, ∀ n, ∃ f : a.Q k ⟶ (D.cut n).Q k,
      ∀ᶠ l in atTop, ∃ s : Run (c.join l) a (D.cut n) k, s.send = f := by
  have bound : k < bnd A A - 1 := by unfold bnd; split <;> omega
  apply dive_exists (fun b => ∃ f, ∀ᶠ l in atTop, ∃ s : Run (c.join l) a b k, s.send = f)
  intro r
  choose bs real low g using fun v => (h.motion v).late A c.U c.H c.η c.pos r
  let b : F.Cut A := ⟨bs⟩
  obtain ⟨l, hl⟩ := (eventually_all.2 g).exists
  have run {j} (d : Drift ℓ bw c.U c.H c.η l j) : Nonempty (Run j a b k) :=
    h.run (.long base) bound d (fun v => hl v j d _ (deep v))
  obtain ⟨s⟩ := run (c.drift l)
  refine ⟨b, real, low, s.send, (eventually_ge_atTop l).mono fun m le => ?_⟩
  obtain ⟨j, d, left, right⟩ := c.pair le
  obtain ⟨t⟩ := run d
  obtain ⟨u⟩ := run ((c.drift m).mono le)
  exact ⟨u, (t.eq_of_direct u right).symm.trans (t.eq_of_direct s left)⟩

private lemma ext_lim {D : F.Dive A} {P X : C}
    {legs : ∀ n, X ⟶ (D.cut n).Q k} (lim : D.Lim U k legs)
    (compat : ∀ {i j} (le : i ≤ j), legs j ≫ Cut.resQ (D.mono le) k = legs i)
    (hp : U P) {f g : P ⟶ X} (e : ∀ n, f ≫ legs n = g ≫ legs n) :
    f = g :=
  (lim P hp (fun n => g ≫ legs n) (by intro i j h; rw [Category.assoc, compat h])).unique e fun _ => rfl

omit [Abelian C] in
private lemma solve {X Y Z : C} (u : Y ⟶ Z) [IsIso u] (v : X ⟶ Z) : ∃ p, p ≫ u = v :=
  ⟨v ≫ inv u, by simp⟩

include h c many deep

/-- The self-projector on Y factors through this cutoff. Moreover, on coming
from a roof class and then descending to Z, we get the Z projector. -/
lemma lift (real : a.Real)
    (y : LargeIso A ℓ bw (-1) (homologyFunctor C _ (k-1)) F.Y)
    (z : LargeIso A ℓ bw (-1) (homologyFunctor C _ (k-1)) F.Z) :
    ∃ u, a.δ k ≫ u = c.station.transfer y A ∧
      Cut.resQ le_top k ≫ u ≫ homologyMap ((A.cochain (-1)).map F.q) (k-1) =
        h.clear.π A k ≫ c.station.transfer z A := by
  obtain ⟨D, ok⟩ := h.dive_runs c many a deep
  choose f rend using ok
  have compat {i j} (le : i ≤ j) : f j ≫ Cut.resQ (D.mono le) k = f i := by
    obtain ⟨l, ⟨s, es⟩, t, et⟩ := ((rend i).and (rend j)).exists
    rw [← es, ← et, t.natural s (fun _ v => ⟨v, le_rfl⟩) le_rfl, Cut.resQ_id, Category.id_comp]
  have lim := h.calm.lim_center D k
  obtain ⟨u, hu⟩ := (lim _ (h.calm.small _ (h.calm.finite a real k)) f @compat).exists
  refine ⟨u, ext_lim lim (fun _ => Cut.δ_resQ _ _) (h.calm.center A _) (fun n => ?_), ?_⟩
  · obtain ⟨l, s, es⟩ := (rend n).exists
    erw [Category.assoc, hu, ← es]
    exact s.δ_send h.tested.toTests13 many (c.likes l) y
  · obtain ⟨p, hp⟩ : ∃ p, p ≫ h.clear.π A k = h.clear.π A k ≫ c.station.transfer z A :=
      solve _ _
    suffices g : Cut.resQ le_top k ≫ u ≫ (⊤ : F.Cut A).δ k = p by
      rw [← hp, ← g, Category.assoc, Category.assoc, Clear.δ_π]
    refine ext_lim (h.calm.lim_roof D k) (fun _ => Cut.resQ_comp ..) (h.calm.roof A k) (fun n => ?_)
    obtain ⟨l, s, es⟩ := (rend n).exists
    have bound : k < bnd A A - 1 := by unfold bnd; split <;> omega
    obtain ⟨t⟩ : Nonempty (Run (F:=F) (c.join l) ⊤ ⊤ k) :=
      h.run (.long base) bound (c.drift l) (fun v => (h.motion v).roof _)
    have tp : t.send = p := by
      rw [← cancel_mono (h.clear.π A k), t.send_π h.clear (c.likes l) z, hp]
    rw [Category.assoc, Category.assoc, Cut.δ_resQ, hu, ← es, ← tp]
    exact (t.natural s (fun _ v => ⟨v, le_rfl⟩) le_top le_top).symm

end Coast.Fair
end BSD.P3.Stable

end OAI.NumberTheory.BirchSwinnertonDyer
