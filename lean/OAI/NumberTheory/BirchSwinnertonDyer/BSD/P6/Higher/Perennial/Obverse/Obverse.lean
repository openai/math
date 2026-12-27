module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Incidence

/-!
# Matrix coordinates on a projective incidence affine
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Common AlgebraicGeometry CategoryTheory Function LineBundle Incidence

namespace Perennial

namespace Obverse

variable {R S T A : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A]

variable {I : Type} [Fintype I]

local notation "Away" => Localization.Away

/-- Generation criterion: descent through subrings, locally where a diagonal is a unit. -/
lemma generates (ι : R →+* A) (e : I → I → A) (he : ∑ i, e i i = 1)
    (h : ∀ {S T : Type} [CommRing S] [CommRing T] (f : S →+* T), Injective f →
      ∀ (a : R →+* S) (x : A →+* T), x.comp ι = f.comp a →
        ∀ (d : I → I → S), (∀ i j, f (d i j) = x (e i j)) →
          ∀ p, IsUnit (d p p) → ∃ y : A →+* S, f.comp y = x) :
    Subring.closure (Set.range ι ∪ {z | ∃ i j, z = e i j}) = ⊤ := by
  let B := Subring.closure (Set.range ι ∪ {z | ∃ i j, z = e i j})
  let g := B.subtype
  have inj : Injective g := Subtype.val_injective
  let b := ι.codRestrict B fun r => Subring.subset_closure (.inl ⟨r, rfl⟩)
  let c (i j : I) : B := ⟨e i j, Subring.subset_closure (.inr ⟨i, j, rfl⟩)⟩
  suffices Function.Surjective g from top_unique fun z _ => by
    obtain ⟨u, rfl⟩ := this z
    exact u.prop
  refine RingHom.surjective_ofLocalizationSpan g (Set.range fun i => c i i) ?_ ?_
  · have : ∑ i, c i i = 1 := inj (by rw [map_sum, map_one]; exact he)
    exact (Ideal.eq_top_iff_one _).mpr (this ▸ Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨i, rfl⟩)
  rintro ⟨_, p, rfl⟩
  let r := c p p
  let f := Localization.awayMap g r
  have hf : Injective f :=
    Localization.awayMap_injective_iff.mpr fun t ht =>
      ⟨0, by rw [_root_.pow_zero, _root_.one_mul]; exact inj (ht.trans (map_zero g).symm)⟩
  let x := algebraMap A (Away (g r))
  let k := algebraMap B (Away r)
  have hk (t) : f (k t) = x (g t) := IsLocalization.map_eq _ _
  have un : IsUnit (k r) := IsLocalization.Away.algebraMap_isUnit r
  obtain ⟨y, hy⟩ := h f hf (k.comp b) x (RingHom.ext fun t => (hk (b t)).symm)
    (fun i j => k (c i j)) (fun i j => hk (c i j)) p un
  have uy : IsUnit (y (g r)) := by
    have : y (g r) = k r := hf ((DFunLike.congr_fun hy _).trans (hk r).symm)
    exact this.symm ▸ un
  have : f.comp (IsLocalization.Away.lift _ uy) = RingHom.id (Away (g r)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (g r))
    refine RingHom.ext fun z => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.lift_eq]
    exact DFunLike.congr_fun hy z
  exact fun z => ⟨_, DFunLike.congr_fun this z⟩

section Plane

variable {X : Sch R} {L : LineBundle X} {s : I → L.Section}
variable {a : R →+* S} {E : Set (MvPolynomial I R)}

def entry (z : (plane s).pt a) (i j : I) : S :=
  (pairing s j i).app a z

lemma column_frame (z : (plane s).pt a) (f : (L.fiber z.val.1).Frame) (i j : I) :
    f.coord ((s i).app z.val.1) * L.pair _ (z.val.2 j) f.val = entry z i j :=
  (map_smul (L.pair _ (z.val.2 j)) _ f.val).symm.trans
    (congrArg _ (f.coord_smul_val _))

lemma column (z : (plane s).pt a) (p : I) (hz : (s p).SpansAt z.val.1) (i j : I) :
    hz.frame.coord ((s i).app z.val.1) * entry z p j = entry z i j :=
  column_frame z hz.frame i j

omit [Fintype I] in
lemma descends (hs : Presents s E) (f : S →+* T) (hf : Injective f)
    (u : L.Total (f.comp a)) (v : I → S)
    (hv : ∀ i, f (v i) = u.coord (s i)) (p : I) (hp : v p = 1) :
    ∃ x : X.pt a, X.map f rfl x = u.point ∧ (s p).SpansAt x := by
  have hv' : (fun i => f (v i)) = _ := funext hv
  have g : Ideal.span (Set.range v) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨p, hp⟩)
  have h (q) (hq : q ∈ E) : MvPolynomial.eval₂ a v q = 0 := by
    apply hf
    rw [map_zero, MvPolynomial.hom_eval₂, hv']
    exact hs.vanishes u q hq
  obtain ⟨w, hw, _⟩ := hs.lift v g h
  have he (i) : w.coord (s i) = v i := congrFun hw i
  have hu : L.mapTotal f rfl w = u :=
    hs.ext _ _ (fun i => by rw [mapTotal_coord, he, hv])
  have hp' : (s p).app w.point = w.frame.val :=
    w.frame.coord.injective ((he p).trans (hp.trans w.frame.coord_val.symm))
  refine ⟨w.point, congrArg TotalRaw.point hu, ?_⟩
  exact (LineMod.isFrame_iff_exists _ _).mpr ⟨_, hp'.symm⟩

lemma descends_plane (hs : Presents s E) (f : S →+* T) (hf : Injective f)
    (z : (plane s).pt (f.comp a)) (d : I → I → S)
    (hd : ∀ i j, f (d i j) = entry z i j) (p : I) (hp : IsUnit (d p p)) :
    ∃ y : (plane s).pt a, (plane s).map f rfl y = z := by
  have un : IsUnit (entry z p p) := hd p p ▸ hp.map f
  have hz : (s p).SpansAt z.val.1 :=
    (LineMod.isFrame_iff_coeff _ _).mpr
      (Ideal.eq_top_of_isUnit_mem _ ((LineMod.mem_coeff _).mpr ⟨z.val.2 p, rfl⟩) un)
  obtain ⟨t, ht⟩ := hp.exists_right_inv
  have ht' : entry z p p * f t = 1 := by rw [← hd, ← map_mul, ht, map_one]
  have hd' (i) : f (d i p * t) = hz.frame.coord ((s i).app z.val.1) := by
    rw [map_mul, hd, ← column z p hz, mul_assoc, ht', mul_one]
  obtain ⟨x, e, hx⟩ := descends hs f hf ⟨_, hz.frame⟩ _ hd' p ht
  obtain ⟨y, rfl, hy⟩ := exists_coords s p x hx (fun i => d p i)
  refine ⟨y, (unique_coords s p _ _ hz e.symm ?_).symm⟩
  rw [(coords s p).naturality, hy]
  exact funext fun i => (hd p i).symm

lemma fiber (x : L.Total a) (u : I → S) (hx : ∀ i, x.coord (s i) = u i) :
    (∀ z : (plane s).pt a, z.val.1 = x.point →
      ∃ v : I → S, (∑ i, u i * v i) = 1 ∧ ∀ i j, entry z i j = u i * v j) ∧
    ∀ v : I → S, (∑ i, u i * v i) = 1 →
      ∃ z : (plane s).pt a, z.val.1 = x.point ∧ ∀ i j, entry z i j = u i * v j := by
  constructor
  · obtain ⟨p, f⟩ := x
    intro z e
    change z.val.1 = p at e
    subst p
    let v j := L.pair _ (z.val.2 j) f.val
    have hv (i j) : u i * v j = entry z i j := by rw [← hx]; exact column_frame z f i j
    exact ⟨v, (Finset.sum_congr rfl fun i _ => hv i i).trans (valid s z), fun i j => (hv i j).symm⟩
  intro v hv
  let d (j : I) : ((L⁻¹).fiber x.point).carrier := v j • x.frame.dual.val
  have hd (i j) : L.pair _ (d j) ((s i).app x.point) = u i * v j := by
    dsimp only [d]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, _root_.mul_comm, ← hx]
    exact congrArg (· * v j) (x.frame.pair_dual _)
  exact ⟨⟨⟨_, d⟩, sub_eq_zero.mpr ((Finset.sum_congr rfl fun i _ => hd i i).trans hv)⟩, rfl, hd⟩

lemma saturated (hs : Generated s) [IsLocalRing S] (z : (plane s).pt a) :
    ∃ u v : I → S, (∑ i, u i * v i) = 1 ∧ (∀ i j, entry z i j = u i * v j) ∧
      ∀ w : I → S, (∑ i, u i * w i) = 1 →
        ∃ y : (plane s).pt a, ∀ i j, entry y i j = u i * w j := by
  obtain ⟨p, hp⟩ := hs.exists_spansAt z.val.1
  obtain ⟨fromPt, toPt⟩ := fiber (s := s) ⟨_, hp.frame⟩ _ (fun _ => rfl)
  obtain ⟨v, hv, he⟩ := fromPt z rfl
  refine ⟨_, v, hv, he, fun w hw => ?_⟩
  obtain ⟨y, -, hy⟩ := toPt w hw
  exact ⟨y, hy⟩

variable {ι : R →+* A} (g : Sch.spec ι ⟶ plane s)

def matrix : I → I → A :=
  entry (g.app ι ⟨RingHom.id A, rfl⟩)

lemma eval_matrix (x : A →+* S) (hx : x.comp ι = a) (i j) :
    x (matrix g i j) = entry (g.app a ⟨x, hx⟩) i j :=
  ((g ≫ pairing s j i).naturality x hx ⟨RingHom.id A, rfl⟩).symm

lemma generates_matrix (hg : IsIso g) (hs : Presents s E) :
    Subring.closure (Set.range ι ∪ {z | ∃ i j, z = matrix g i j}) = ⊤ := by
  apply generates _ _ (valid s _)
  intro S T _ _ f hf b x hx d hd p hp
  obtain ⟨z, hz⟩ := descends_plane hs f hf _ d
    (fun i j => (hd i j).trans (eval_matrix g x hx i j)) p hp
  obtain ⟨y, rfl⟩ := ((Sch.isIso_iff_app _).mp hg b).surjective z
  exact ⟨y.val, congrArg Subtype.val (((Sch.isIso_iff_app _).mp hg _).injective
    ((g.naturality f rfl y).trans hz))⟩

end Plane

end Obverse
end Perennial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
