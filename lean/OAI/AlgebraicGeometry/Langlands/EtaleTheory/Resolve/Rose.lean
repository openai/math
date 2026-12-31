module

public import OAI.NumberTheory.Langlands.AG.Rose
public import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Comparing local models of rose blowup
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolve

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space Blowup QC

variable {k : Type} [CommRing k] {X Y : Space k} {M : QC X} {N : QC Y}

/-- After changing base, suppose we present `M` by a quotient from `N`.
In general this induces only a closed immersion into the model presented
by `N`. But if the stamp there is regular, then this is an isomorphism. -/
lemma rose_sq {c : M ⟶ unit X} {b : N ⟶ unit Y} {i : Y ⟶ X}
    (p : N ⟶ (pull i).obj M) (hp : Surjective p) (he : p ≫ (pull i).map c = b)
    (h : (Rose.stamp b).Regular) :
    ∃ g, IsPullback g (Rose.π b) (Rose.π c) i := by
  have ht : (imageIdeal c).pull (Rose.π b ≫ i) = (Rose.stamp b).ideal := by
    rw [Rose.ideal_stamp]
    have : imageIdeal b = imageIdeal ((pull i).map c) :=
      (congrArg imageIdeal he.symm).trans (hp.imageIdeal_comp _)
    rw [this]; rfl
  let r := Route.ofRegular _ h ht
  have hpq : (pull (Rose.π b)).map p ≫ r.q = (Rose.route b).q := h.hom_ext <| by
    exact (congrArg ((pull (Rose.π b)).map p ≫ ·) r.fac).trans <|
      (congrArg ((pull (Rose.π b)).map) he).trans (Rose.route b).fac.symm
  have ker {A} (y : Rose b A) : y.1.pt.kernel =
      ((Rose.lift r).app y).1.pt.kernel.comap (p.appL y.1.base) := by
    rw [← Grass.ker_q]
    change ((Rose.route b).q.appL y).ker = _
    rw [← hpq]
    rfl
  refine ⟨Rose.lift r, Space.isPullback_of_app rfl ?_ ?_⟩
  · rintro A ⟨⟨y,v⟩,hv⟩ ⟨⟨y',w⟩,hw⟩ eq eq'
    obtain rfl : y = y' := eq'
    refine Subtype.ext (congrArg (Grass.Point.mk y) (QuotientPoint.ext ?_))
    refine (ker ⟨_,hv⟩).trans (Eq.trans ?_ (ker ⟨_,hw⟩).symm)
    have heq := congrArg Subtype.val eq
    apply congrArg (fun z : QuotientPoint A (M.obj (i.app y)) 1 => z.kernel.comap (p.appL y))
    exact eq_of_heq (Grass.Point.mk.inj heq).2
  · rintro A ⟨⟨x,v⟩,hv⟩ y eq
    obtain rfl : x = i.app y := eq
    let q := v.kernel.mkQ.comp (p.appL y)
    let w : QuotientPoint A (N.obj y) 1 := ⟨q.ker, v.hasRank.equiv
      (q.quotKerEquivOfSurjective (v.kernel.mkQ_surjective.comp (hp y))).symm⟩
    have ke : w.kernel = v.kernel.comap (p.appL y) :=
      (LinearMap.ker_comp ..).trans (congrArg _ v.kernel.ker_mkQ)
    have hw : (Rose.locus b).mem (A:=A) ⟨y,w⟩ := (Rose.mem ..).mpr <| by
      intro m hm
      change m ∈ w.kernel at hm
      rw [ke] at hm
      change b.app y m = 0
      exact (congrArg (fun f : N ⟶ unit Y => f.app y m) he.symm).trans ((Rose.mem ..).mp hv hm)
    refine ⟨⟨_,hw⟩,Subtype.ext (congrArg (Grass.Point.mk _) (QuotientPoint.ext ?_)),rfl⟩
    exact Submodule.comap_injective_of_surjective (f := p.appL y) (hp y)
      ((ker ⟨_,hw⟩).symm.trans ke)

lemma rose_off {c : M ⟶ unit X} {i : Y ⟶ X} (h : (imageIdeal c).pull i = ⊤) :
    ∃ g, IsPullback g (𝟙 Y) (Rose.π c) i := by
  let t (Z : Space k) : QIdeal.Stamp Z := ⟨Line.one Z,𝟙 (unit Z)⟩
  have ht (Z) : (t Z).ideal = ⊤ :=
    imageIdeal_eq_top.mpr (Surjective.of_isIso (𝟙 (unit Z)))
  have reg (Z) : (t Z).Regular :=
    ⟨inferInstanceAs (Mono (𝟙 (unit Z))), fun f _ => ⟨f,rfl⟩,
      fun g eq => imageIdeal_eq_top.mp (eq.trans (ht Z))⟩
  let r := Route.ofRegular (t Y) (reg Y) (h.trans (ht Y).symm)
  refine ⟨Rose.lift r, IsPullback.mk' rfl (fun _ _ _ _ h => h) ?_⟩
  exact fun T a b w => ⟨b,(Rose.eq_lift (r.pull b) a w (reg T)).symm,rfl⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolve
