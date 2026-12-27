module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Divisor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CrossSmooth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory
open Sch Cut IsLocalRing

section
variable {R : Type} [CommRing R] {X : Sch R} {c : Cut X}

lemma regular_cartier [Smooth X.scheme.hom] (h : c.Regular) :
    (sign c.s).Cartier := by
  refine Idl.cartier_of_chart (fun p => ?_)
  obtain ⟨s,d,m⟩ := (single_cross.mpr h).exists_chart p
  exact ⟨_,m,_,sign_coord c.s (d.frame ()),d.regular_equation ()⟩

end

variable {k K : Type} [Field k] [Field K] {X : Sch k}

lemma through (c : Cut X) {f : k →+* K} (x : X.pt f) :
    X.support x ∈ (sign c.s).V ↔ c.Zero x := by
  rw [Idl.mem, ← Idl.support, Cut.Zero, ← sign_zero]
  exact ⟨fun h => (Ideal.eq_bot_or_top _).resolve_right h, fun h => h.trans_ne bot_ne_top⟩

lemma ac_support [IsAlgClosed K] [LocallyOfFiniteType X.scheme.hom] (f : k →+* K)
    {Z : Set X.scheme.left} (ne : Z.Nonempty) (lc : IsLocallyClosed Z) :
    ∃ x : X.pt f, X.support x ∈ Z := by
  have : LocallyOfFiniteType (X.bc f).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc f) inferInstance
  have : Surjective (X.bcProj f) := MorphismProperty.of_isPullback
    (X.isPullback_bc f).flip ⟨fun x => ⟨closedPoint K, Subsingleton.elim _ _⟩⟩
  have := LocallyOfFiniteType.jacobsonSpace (X.bc f).scheme.hom
  obtain ⟨_,m,c⟩ := nonempty_inter_closedPoints (ne.preimage (X.bcProj f).surjective)
    (lc.preimage (X.bcProj f).continuous)
  obtain ⟨x,rfl⟩ := (range_support (X:=X.bc f)).ge c
  exact ⟨x,(support_bc f (.id K) x) ▸ m⟩

lemma Idl.of_V [CharZero k] [Smooth X.scheme.hom]
    (I : Idl X) (h : ∀ p, p ∈ I.V) : I = ⊥ := by
  refine ext fun p => ?_
  have : IsDomain (X.stalk p) := domain k
  let i := algebraMap (X.stalk p) (FractionRing (X.stalk p))
  have ne : (I.st p).map i ≠ ⊤ := by rw [st,nat _ _ _ rfl,support]; exact h _
  have le := (Ideal.map_eq_bot_iff_le_ker _).mp ((Ideal.eq_bot_or_top _).resolve_right ne)
  exact bot_unique (le.trans_eq ((RingHom.injective_iff_ker_eq_bot i).mp
    (IsFractionRing.injective _ _)))

lemma cut_le {c d : Cut X} [CharZero k] [Smooth X.scheme.hom]
    (r : c.Regular) (h : (sign c.s).V ⊆ (sign d.s).V) :
    sign d.s ≤ sign c.s := by
  have := r.smooth
  rw [(defines_zero c).le]
  exact Idl.of_V _ fun q => (Idl.mem_pull ..).mpr (h ((defines_zero c).mem q))

section

variable [IsAlgClosed K] {c d : Cut X}

lemma cut_unit_ac [LocallyOfFiniteType X.scheme.hom] (f : k →+* K)
    (h : ∀ x : X.pt f, ¬ c.Zero x) : Nonempty (c.Iso 1) :=
  cut_unit (Idl.ext fun p => by
    apply (Idl.not_mem _ _).mp
    intro m
    obtain ⟨x,hx⟩ := ac_support f ⟨p,m⟩ (Idl.closed _).isLocallyClosed
    exact h x ((through _ _).mp hx))

lemma cut_le_ac [CharZero k] [Smooth X.scheme.hom] (f : k →+* K)
    (r : c.Regular) (h : ∀ x : X.pt f, c.Zero x → d.Zero x) :
    sign d.s ≤ sign c.s := by
  apply cut_le r
  intro p hp
  by_contra ne
  obtain ⟨x,s,t⟩ := ac_support f (Z:=(sign c.s).V ∩ (sign d.s).Vᶜ) ⟨p,hp,ne⟩
    ((sign c.s).closed.isLocallyClosed.inter (sign d.s).closed.isOpen_compl.isLocallyClosed)
  exact t ((through d x).mpr (h x ((through c x).mp s)))

lemma cut_div_ac [CharZero k] [Smooth X.scheme.hom] (f : k →+* K)
    (r : c.Regular) (h : ∀ x : X.pt f, c.Zero x → d.Zero x) :
    ∃ a : Cut X, Nonempty (d.Iso (c*a)) := by
  obtain ⟨a,⟨e⟩⟩ := cut_div (regular_cartier r) (cut_le_ac f r h)
  exact ⟨a,⟨e.symm⟩⟩

end

section

variable {S : Type} [CommRing S] [Algebra k S] {p : X.scheme.left}
    {j : X.stalk p →ₐ[k] S}

abbrev forget (k S : Type) [Field k] [CommRing S] [Algebra k S] :
    DualNumber S →ₐ[k] S :=
  TrivSqZeroExt.fstHom k S S

def alongTangent (d : Along j) : X.Tangent (X.mapPts j (X.localPt p)) :=
  ⟨X.mapPts d.dual (X.localPt p),
    (show X.mapPts (forget k S) _ = _ from X.mapPts_mapPts ..)⟩

omit [Algebra k S] in
lemma dual_local [IsLocalRing S] : IsLocalRing (DualNumber S) where
  isUnit_or_isUnit_of_add_one {a b} e := by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst e)

lemma forget_local : IsLocalHom (forget k S).toRingHom :=
  ⟨fun _ => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr⟩

lemma jet [IsLocalRing S] (y : X.pts (DualNumber S))
    (e : X.mapPts (forget k S) y = X.mapPts j (X.localPt p)) :
    ∃ d : Along j, X.mapPts d.dual (X.localPt p) = y := by
  have := dual_local (S:=S)
  have := forget_local (k:=k) (S:=S)
  obtain ⟨g,rfl⟩ := exists_mapPts_localPt (p:=p) (x:=y) (by
    rw [← support_map (forget k S).toRingHom (forget k S).comp_algebraMap y]
    change X.support (X.mapPts (forget k S) y) ⤳ p
    rw [e]; exact specializes_support_map_localPt _ _)
  rw [mapPts_mapPts] at e
  have hj := X.localPt_inj' p e
  let d := Along.ofDual g (p:=j) (fun x => congr($(hj) x))
  have : d.dual = g := AlgHom.ext fun x =>
    TrivSqZeroExt.ext (congr($(hj) x)).symm rfl
  exact ⟨d, by rw [this]⟩

lemma tangent_surj [IsLocalRing S] :
    Function.Surjective (alongTangent (j:=j)) := by
  intro v
  obtain ⟨d,w⟩ := jet (j:=j) v.val v.reduce
  exact ⟨d,Subtype.ext w⟩

end

variable [Algebra k K] {p : X.scheme.left}

lemma at_zero (c : Cut X) (j : X.stalk p →ₐ[k] K) [IsLocalHom j] :
    (sign c.s).st p ≠ ⊤ ↔ c.Zero (X.mapPts j (X.localPt p)) := by
  rw [← map_ne j]
  have e := (sign c.s).nat _ j.comp_algebraMap (x:=X.localPt p)
  rw [show ((sign c.s).st p).map j = _ from e]
  exact ((sign c.s).support _).trans (through c _)

lemma blind_iff (c : Cut X) {j : X.stalk p →ₐ[k] K} [IsLocalHom j]
    (h : c.Zero (X.mapPts j (X.localPt p)))
    (d : VF k (X.stalk p)) (t : Along j) (e : ∀ x, j (d x) = t x) :
    Blind d ((sign c.s).st p) ↔ h.diff (alongTangent t) = 0 := by
  rw [h.diff_zero]
  change _ ↔ c.Zero (X.map _ t.dual.comp_algebraMap _)
  rw [Cut.Zero, ← sign_zero, ← Idl.nat, Ideal.map_eq_bot_iff_le_ker]
  have n := le_maximalIdeal ((at_zero _ _).mpr h)
  have mem (x) : x ∈ maximalIdeal (X.stalk p) ↔ j x = 0 := by
    rw [← map_mem_max j,IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]
  constructor
  · intro b x hx
    exact RingHom.mem_ker.mpr (TrivSqZeroExt.ext ((mem x).mp (n hx))
      ((e x).symm.trans ((mem _).mp (b x hx))))
  · exact fun b x hx => (mem _).mpr
      ((e x).trans (congrArg TrivSqZeroExt.snd (RingHom.mem_ker.mp (b hx))))

variable {ι : Type} {C : ι → Cut X}

lemma axes_cut [Smooth X.scheme.hom]
    (j : X.stalk p →ₐ[k] K) [IsLocalHom j] (sur : Function.Surjective j)
    (h : CrossAt C (X.mapPts j (X.localPt p))) :
    Axes k ⊥ (fun i => (sign (C i).s).st p) Set.univ := by
  classical
  rintro s hs ⟨i,hi⟩
  let f (l : ι) : ((C l).L.fiber (X.mapPts j (X.localPt p))).Frame :=
    Classical.ofNonempty
  obtain ⟨v,r⟩ := h (fun l => if l = i then (f l).val else 0)
  obtain ⟨t,rfl⟩ := tangent_surj v
  obtain ⟨d,e⟩ := Along.lift sur (AlgHom.id _ _) t
  have b (l) (hl : l ∈ s) : Blind d ((sign (C l).s).st p) ↔ l ≠ i := by
    rw [blind_iff _ ((at_zero _ j).mp (hs l hl).2) _ _ e,r]
    simp [(f l).generates.ne_zero]
  exact ⟨i,hi,d,.bot _,fun g => (b i hi).mp g rfl,fun l hl => (b l hl).mpr⟩

lemma axes_cross [Finite ι]
    (a : Axes k ⊥ (fun i => (sign (C i).s).st p) Set.univ)
    (j : X.stalk p →ₐ[k] K) [IsLocalHom j] :
    CrossAt C (X.mapPts j (X.localPt p)) := by
  classical
  let x := X.mapPts j (X.localPt p)
  let f (l : ι) : ((C l).L.fiber x).Frame := Classical.ofNonempty
  let m (l : ι) : X.Tangent x →ₗ[K] K :=
    if h : (C l).Zero x then (f l).coord.toLinearMap.comp h.diff else 0
  intro g
  obtain ⟨v,-,r⟩ := solve_of_pivots m ⊤ (Set.toFinite {l | (C l).Zero x})
    (fun s hs ne => by
      obtain ⟨i,hi,d,-,n,b⟩ := a s (fun i hi => ⟨trivial,(at_zero _ j).mpr (hs hi)⟩) ne
      let t : Along j := d.post j
      have eq (l) (hl : l ∈ s) :
          m l (alongTangent t) ∈ maximalIdeal K ↔ Blind d ((sign (C l).s).st p) := by
        have e : (C l).Zero x := hs hl
        rw [blind_iff _ e d t (fun _ => rfl),maximalIdeal_eq_bot,Ideal.mem_bot]
        dsimp only [m]
        rw [_root_.dite_eq_left e]
        exact map_eq_zero_iff (f l).coord (f l).coord.injective
      exact ⟨i,hi,alongTangent t,trivial,mt (eq i hi).mp n,
        fun l hl ne => (eq l hl).mpr (b l hl ne)⟩) (fun i => (f i).coord (g i))
  exact ⟨v,fun i h => (f i).coord.injective (by
    change (C i).Zero x at h; simpa [m,h] using r i h)⟩

lemma cross_iff [Smooth X.scheme.hom] [Finite ι] :
    Cross C ↔ ∀ p, Axes k ⊥ (fun i => (sign (C i).s).st p) Set.univ := by
  constructor
  · intro h p
    let j : _ →ₐ[k] ResidueField (X.stalk p) := Ideal.Quotient.mkₐ k (maximalIdeal (X.stalk p))
    have : IsLocalHom j := ⟨(inferInstance : IsLocalHom (residue (X.stalk p))).1⟩
    exact axes_cut j residue_surjective (h.atPt _)
  · intro h
    constructor
    intro K _ f x
    let := f.toAlgebra
    let p := X.support x
    obtain ⟨j,e⟩ := exists_mapPts_localPt (x:=x) (p:=p) (by rfl)
    have : IsLocalHom j.toRingHom := (support_map_localPt_iff _ j.comp_algebraMap).mp
      (congrArg X.support e)
    have : IsLocalHom j := ⟨this.1⟩
    exact e ▸ axes_cross (h _) j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
