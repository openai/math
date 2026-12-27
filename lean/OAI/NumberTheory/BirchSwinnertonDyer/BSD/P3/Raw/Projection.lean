module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Parcel.Assignment


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits Stars SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {n m : Node} {live : Set ℝ}
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {F : C ⥤ D}

namespace geographic

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) (M : FRep (GalS K S))

open Parcel

abbrev parcel : Parcel S :=
  ⟨GalS K S, GalS.restrict S i, GalRam.restrict_isOpenEmbedding i h, M⟩

local notation "pkg" => parcel i h M
local notation "src" => Atlas.M (rational S) (FRep.coindRam i h M)
local notation "dst" => Atlas.M (geographic i h r) M

local notation "blank" => fun _ : ℝ => o (parcel i h M)

variable {s : Finset ℝ} {j : ℝ} {x : Paint}

lemma admits_hit (hj : j ∈ s) (hit : (geoGlob i h).Hit s x) :
    (pkg).admits blank s j x (pkg).o := by
  intro k hk
  rw [smul_o, rel, map_mul, map_inv]
  exact (hit_glob_iff_proj i h hj).mp hit k hk

lemma admits_iff (hj : j ∈ s) (σ) :
    (pkg).admits blank s j x σ ↔ (geoGlob i h).Hit s x ∧ σ = (pkg).o := by
  constructor
  · intro k
    obtain rfl : σ = (pkg).o := by exact (pkg).admits_root blank hj k
    refine ⟨(hit_glob_iff_proj i h hj).mpr fun b hb => ?_, rfl⟩
    have := k b hb
    rw [smul_o, rel, map_mul, map_inv] at this
    exact this
  · rintro ⟨hit, rfl⟩
    exact admits_hit i h M hj hit

lemma coeff (hj : j ∈ s) (x) :
    (globRoute i h r M).transport.coeff s j x =
      (pkg).ev 1 ≫ (geoGlob i h).marker s M.ab x :=
  turn_glob i h r M hj x

lemma selected (s : Finset ℝ) (j) (hj : j ∈ s) (x) :
    (pkg).stamp blank s j x ≫ (globRoute i h r M).transport.coeff s j x =
      (globRoute i h r M).transport.coeff s j x := by
  rw [coeff i h r M hj]
  by_cases hit : (geoGlob i h).Hit s x
  · rw [Seat.marker_hit _ hit, Category.comp_id]
    exact (pkg).cut_ev (admits_hit i h M hj hit)
  · rw [Seat.marker_miss _ hit, comp_zero, comp_zero]

abbrev cutGeo : ((pkg).mixed blank).Hom (dst).transport :=
  (pkg).factor blank (globRoute i h r M).transport (selected i h r M)

lemma selected_comp (P : Venue live C (.glob S)) :
    ((pkg).select blank).send P ≫ (cutGeo i h r M).send P =
      (globRoute i h r M).transport.send P :=
  Transport.Hom.send_comp _ _ _ _ (selected i h r M)

lemma cutGeo_iso (P : Venue live C (.glob S)) (a : (Node.glob S).Site live) :
    IsIso (((cutGeo i h r M).send P).app a) := by
  have hj := a.val.root_mem
  have eq (x) : (cutGeo i h r M).coeff a.val.face a.val.root x = _ := coeff i h r M hj x
  refine (cutGeo i h r M).send_isIso P a (pkg).incl ?_ ?_
  · intro x
    rw [eq, Parcel.fixed _ _ hj]
    by_cases hit : (geoGlob i h).Hit a.val.face x
    · rw [Seat.marker_hit _ hit, Category.comp_id, ev_incl]
      exact congrArg _ (funext fun σ => propext (by rw [admits_iff i h M hj, and_iff_right hit]))
    · rw [Seat.marker_miss _ hit, comp_zero, zero_comp]
      exact ((pkg).cut_none (fun σ k => hit ((admits_iff i h M hj σ).mp k).1)).symm
  · intro x
    rw [eq, Station.transport_turn _ hj,
      ← Category.assoc (pkg).incl, incl_ev, Category.id_comp]
    exact Seat.marker_idem _

variable (J : Finset ℝ)
variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [HasLimitsOfSize.{0, 0} D] [AB5StarOfSize.{0, 0} D]

/-- Geometric Shapiro for the global station. -/
theorem projection (hj : (J : Set ℝ) ⊆ live) (hl : live.Infinite)
    {P : Venue live C (.glob S)} (rich : P.Rich)
    (a : Fold F ((src).transport.system P))
    (b : Fold F ((dst).transport.system P)) (z : ℤ) :
    let f := (collect J z).map (a.go b ((globRoute i h r M).transport.send P))
    Epi f ∧ (z < J.card - 1 → IsIso f) := by
  let c σ : Fold F (((pkg).mixed σ).system P) :=
    Classical.choice (rich.fold F _)
  dsimp only
  rw [← selected_comp, Fold.go_comp a (c blank) b, Functor.map_comp]
  have k := (pkg).shapiro a c rich hj hl z
  have iso : IsIso ((c blank).go b ((cutGeo i h r M).send P)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun s =>
      (c blank).map_isIso b _ _ s fun _ _ => cutGeo_iso ..
  change Epi ((collect J z).map ((pkg).read a (c blank)) ≫ _) ∧
    (_ → IsIso ((collect J z).map ((pkg).read a (c blank)) ≫ _))
  constructor
  · have := k.1
    infer_instance
  · intro hz
    have := k.2 hz
    infer_instance

end geographic

section

variable {I J : Type*} {k : J → I}

private lemma rebase {X X₀ : I → D} {Y : J → D} {f : ∀ j, X₀ (k j) ⟶ Y j}
    (split : SplitsOver X₀ k f) (e : ∀ i, X i ⟶ X₀ i) (iso : ∀ i, IsIso (e i))
    (g : ∀ j, X (k j) ⟶ Y j) (h : ∀ j, e (k j) ≫ f j = g j) :
    SplitsOver X k g := by
  intro i
  have := iso i
  obtain ⟨p, hp⟩ := split i
  refine ⟨⟨fun j => p.ι j ≫ inv (e i), fun j => e i ≫ p.π j,
    fun j => by simp, fun hj => by simp [p.ι_π_ne hj], ?_⟩, ?_⟩
  · refine ⟨p.support, ?_⟩
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc _ _ (inv (e i)), ← Preadditive.sum_comp,
      p.total_support]
    simp
  · funext j
    change e i ≫ p.π j = _
    rw [hp]
    clear hp p
    rcases j with ⟨j, rfl⟩
    simpa using h j

lemma Fold.splitsOver [F.Additive] {X : I → n.Site live ⥤ C} {Y : J → n.Site live ⥤ C}
    (a : ∀ i, Fold F (X i)) (b : ∀ j, Fold F (Y j))
    {f : ∀ j, X (k j) ⟶ Y j} (split : SplitsOver X k f) :
    SplitsOver (fun i => (a i).faces) k (fun j => (a _).go (b j) (f j)) := by
  intro i
  refine ⟨(a i).parts (fun j : {j // k j = i} => b j.val) (split i).parts, ?_⟩
  funext j
  rcases j with ⟨j, rfl⟩
  change (a (k j)).go (b j) (𝟙 _ ≫ f j) = 𝟙 _ ≫ _
  rw [Category.id_comp, Category.id_comp]

/-- A splitting up to first passing through epimorphisms (isomorphisms
when `low`). Thus over each i the source maps epically to the direct sum;
it already identifies with that sum when `low`. -/
def ProjectsOver (low : Prop) (X : I → D) (k : J → I) {Y : J → D} (g : ∀ j, X (k j) ⟶ Y j) : Prop :=
  ∃ (Z : I → D) (e : ∀ i, X i ⟶ Z i) (f : ∀ j, Z (k j) ⟶ Y j),
    (∀ i, Epi (e i)) ∧ (low → ∀ i, IsIso (e i)) ∧ SplitsOver Z k f ∧ ∀ j, e (k j) ≫ f j = g j

lemma ProjectsOver.splits {low : Prop} {X : I → D} {Y : J → D} {g : ∀ j, X (k j) ⟶ Y j}
    (h : ProjectsOver low X k g) (hl : low) :
    SplitsOver X k g := by
  obtain ⟨_, _, _, _, hi, s, e⟩ := h
  exact rebase s _ (hi hl) g e

end

section

variable {S : Finset Nat.Primes} (Q : ∀ v : Place ℚ, Venue live C (.laur v))

lemma rational.pick_iso (B : FRep (GalS ℚ S)) (v) (a) :
    IsIso (((rational S).pick Q B v).app a) := by
  have hf (x) : ((rational S).laur v).marker a.val.face B.ab x =
      ((rational S).M B).transport.turn a.val.face a.val.root a.val.root x :=
    (Seat.marker_hit _ (Seat.hit_full rfl)).trans
      (((rational S).M B).transport.full_turn rfl a.val.root_mem x).symm
  have k := (rational S).pick_slot Q B v a
  rw [funext hf] at k
  exact k.isIso

end

section

variable {P : Venue live C n} {Q : Venue live C m}
  {X X' : Station n} {Y Y' : Station m}

lemma Route.send_square (v : P.Flow Q)
    (r : Route X X') (s : Route Y Y') (f : Route X Y) (g : Route X' Y')
    (h : ∀ (B : Finset ℝ) i, i ∈ B → ∀ x, (r.trans g).turn B i i x = (f.trans s).turn B i i x) :
    r.transport.send P ≫ g.transport.systemMap v =
      f.transport.systemMap v ≫ (narrow v.le).map (s.transport.send Q) := by
  have e : (Venue.Flow.refl P).trans v = v :=
    Venue.Flow.ext (fun _ _ => Category.id_comp _)
  have d : v.trans (.refl Q) = v :=
    Venue.Flow.ext (fun _ _ => Category.comp_id _)
  have k := r.systemMap_trans g (.refl P) v
  rw [e] at k
  have w := f.systemMap_trans s v (.refl Q)
  rw [d] at w
  exact k.symm.trans (((r.trans g).transport.systemMap_ext _ _ h).trans w)

end

namespace geographic
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) (M : FRep (GalS K S))

variable (Q : ∀ v : Place ℚ, Venue live C (.laur v))

local notation "B" => FRep.coindRam i h M
local notation "R" => rational S
local notation "A" => geographic i h r
variable {T : Finset Nat.Primes}
local notation "k" => SPlace.below (K := K) (S := T) ℚ

/-- The dock splitting also outside S (as in Partitions.pick_split). -/
lemma pick_fiber :
    SplitsOver (fun v => (A).dock Q M v.val) k (fun w => (A).pick Q M w.val) := by
  refine SplitsOver.of_app fun a v => ?_
  refine Transport.Slot.presents_disjoint
    (X := ((A).M M).transport) (Q := Q v.val) (h := Node.toLaur ..) (a := a)
    (fun j => ((A).laur j.val.val).marker a.val.face M.ab) ?_ ?_ ?_
  · rintro ⟨w,rfl⟩
    rw [eqToHom_refl, Category.id_comp]
    exact (A).pick_slot Q M w.val a
  · rintro ⟨w,rfl⟩; exact Seat.label_marker ..
  · intro x
    rw [Station.transport_turn _ a.val.root_mem]
    by_cases e : (A).glob.Hit a.val.face x
    · obtain ⟨s,hi,u⟩ := hit_partition i h r (Above.fiberS K v) a.val.nonempty e
      exact .inr ⟨s,(Seat.marker_hit _ hi).trans (Seat.marker_hit _ e).symm,
        fun j ne => Seat.marker_miss _ (fun hj => ne (u j hj))⟩
    exact .inl ⟨Seat.marker_miss _ e,
      fun j => Seat.marker_miss _ (fun hj => e (((A).locChange _).hit hj))⟩

abbrev dockArrow (v : SPlace ℚ T) : (R).dock Q B v.val ⟶ (A).dock Q M v.val :=
  (globRoute i h r M).transport.send ((Q v.val).narrowTo (Node.toLaur ..))

-- Abbreviations for alignment of nodes at both ends of Laurent arrows
-- (avoids an elaborator timeout).
abbrev leftSystem (v : SPlace ℚ T) : (Node.laur v.val).Site live ⥤ C :=
  ((R).L B v.val).transport.system (Q v.val)

abbrev rightSystem (w : SPlace K T) : (Node.laur (k w).val).Site live ⥤ C :=
  ((A).L M w.val).transport.system (Q (k w).val)

abbrev locArrow (w : SPlace K T) :
    leftSystem i h M Q (k w) ⟶
      rightSystem i h r M Q w :=
  (locRoute i h r M (w := w.val) rfl).transport.send (Q (k w).val)

lemma pick_square (w : SPlace K T) :
    dockArrow i h r M Q (k w) ≫ (A).pick Q M w.val =
      (R).pick Q B (k w).val ≫ (narrow (Node.toLaur ..)).map (locArrow i h r M Q w) :=
  Route.send_square ((Q (k w).val).widenFlow _) _ _ _ _
    (fun _ _ => turn_square i h r M (w := w.val) rfl)

variable
    (a : ∀ v : SPlace ℚ T, Fold F (leftSystem i h M Q v))
    (b : ∀ w : SPlace K T, Fold F (rightSystem i h r M Q w))
    (J : Finset ℝ)


lemma pick_faces_iso (v : SPlace ℚ T) (c : Fold F ((R).dock Q B v.val)) :
    IsIso (c.go ((a v).narrowTo (Node.toLaur S _)) ((R).pick Q B v.val)) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun _ =>
    c.map_isIso ((a v).narrowTo _) _ _ _ fun _ _ => rational.pick_iso ..

lemma pick_faces (w : SPlace K T)
    (c : Fold F ((R).dock Q B (k w).val)) (d : Fold F ((A).dock Q M (k w).val)) :
    c.go d (dockArrow i h r M Q (k w)) ≫
      d.go ((b w).narrowTo (Node.toLaur S _)) ((A).pick Q M w.val) =
    c.go ((a (k w)).narrowTo (Node.toLaur S _)) ((R).pick Q B (k w).val) ≫
      (a (k w)).go (b w) (locArrow i h r M Q w) := by
  let a' v := (a v).narrowTo (Node.toLaur S _)
  let b' w := (b w).narrowTo (Node.toLaur S _)
  rw [show (a (k w)).go (b w) _ =
    (a' (k w)).go (b' w) ((narrow _).map (locArrow i h r M Q w)) from
      ((a (k w)).map_narrowTo (b w) (Node.toLaur S _) le_rfl (locArrow i h r M Q w)).symm]
  rw [← Fold.go_comp, ← Fold.go_comp, pick_square]

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [HasLimitsOfSize.{0, 0} D] [AB5StarOfSize.{0, 0} D]

theorem projection_local (rich : ∀ v : SPlace ℚ T, (Q v.val).Rich)
    (hj : (J : Set ℝ) ⊆ live) (hl : live.Infinite)
    (z : ℤ) :
    ProjectsOver (z < J.card - 1) (fun v => (collect J z).obj (a v).faces) k
      (fun w => (collect J z).map ((a (k w)).go (b w) (locArrow i h r M Q w))) := by
  let a' v := (a v).narrowTo (Node.toLaur S _)
  let b' w := (b w).narrowTo (Node.toLaur S _)
  have rich' := fun v => (rich v).narrow (Node.toLaur S _)
  let c (v : SPlace ℚ T) : Fold F ((R).dock Q B v.val) :=
    Classical.choice ((rich' v).fold F _)
  let d (v : SPlace ℚ T) : Fold F ((A).dock Q M v.val) :=
    Classical.choice ((rich' v).fold F _)
  let u v := (c v).go (a' v) ((R).pick Q B v.val)
  let g v := (c v).go (d v) (dockArrow i h r M Q v)
  have ui v : IsIso (u v) := pick_faces_iso i h M Q a v _
  have gp v := projection i h r M J hj hl (rich' v) (c v) (d v) z
  refine ⟨_, fun v => inv ((collect J z).map (u v)) ≫ (collect J z).map (g v), _,
    fun v => ?_, fun hz v => ?_,
    (Fold.splitsOver d b' (pick_fiber i h r M Q)).map (collect J z), fun w => ?_⟩
  · have : Epi ((collect J z).map (g v)) := (gp v).1
    infer_instance
  · have : IsIso ((collect J z).map (g v)) := (gp v).2 hz
    infer_instance
  rw [Category.assoc, IsIso.inv_comp_eq, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (pick_faces i h r M Q a b w _ _)

end geographic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
