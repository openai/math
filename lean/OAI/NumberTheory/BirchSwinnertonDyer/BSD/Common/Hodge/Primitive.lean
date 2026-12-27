module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi

/-!
# Period primitives

Equation form of the part of Bloch–Kato theory used here. If `c` is a cocycle,
a primitive over a period ring is a period with coefficients there whose
Galois coboundary is `c`. For a *crystalline, Frobenius-fixed* primitive,
one can further ask that its **negative** polar part is represented
by a logarithm `u` in the tangent (the `HasLog` relation). Then in
an extension with `c` as the difference on a lift, shifting the
lift by minus this primitive gives a Frobenius-fixed lift whose tangent
is `u` pushed to the extension.

Here we also prove a way of showing admissibility of extensions, given
primitives on a spanning set.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Module

namespace BSD.Common.Hodge

variable (k : Kind) {p : Nat.Primes} (K : Base p)
  (V W T : CRep ℚ_[p] (GalAbs K))

/-- The period b has coefficients in the given ring and satisfies
(g−1)b = c(g). -/
structure Primitive (c : GalAbs K → V) (b : Periods p V) : Prop where
  coeff (l) : b l ∈ k.ring p
  coboundary (g) : Periods.gal K V g b - b = Periods.pure p V (c g)

def HasPrimitive (c : GalAbs K → V) : Prop :=
  ∃ b, Primitive k K V c b

/-- u represents the polar part of -b. -/
def ReadsLog (b : Periods p V) (u : Tangent K V) : Prop :=
  ∃ d : DR K V, Tangent.mk K V d = u ∧ b + d.val ∈ Periods.fil p V 0

def HasLog (c : GalAbs K → V) (u : Tangent K V) : Prop :=
  ∃ b, Primitive .cris K V c b ∧ Periods.phi p V b = b ∧ ReadsLog K V b u

/-- No Frobenius-fixed vectors. -/
def NoCrisFixed : Prop :=
  ∀ d : Cris K V, Cris.phi K V d = d → d = 0

lemma Primitive.pure (e : V) :
    Primitive k K V (fun g => V.ρ g e - e) (Periods.pure p V e) where
  coeff _ := (k.ring p).algebraMap_mem _
  coboundary g := by rw [Periods.gal_pure, map_sub]

lemma periods_phi_pure (e : V) :
    Periods.phi p V (Periods.pure p V e) = Periods.pure p V e :=
  Periods.ext (fun _ => BDR.phi_padic _)

lemma periods_pure_fil (e : V) :
    Periods.pure p V e ∈ Periods.fil p V 0 := by
  intro l
  rw [Periods.pure_apply, BDR.mem_fil_zero]
  exact (BDR.plus p).algebraMap_mem _

lemma HasLog.pure (e : V) :
    HasLog K V (fun g => V.ρ g e - e) 0 :=
  ⟨_, .pure .., periods_phi_pure K V e,
    0, map_zero _, by rw [D.val_zero, add_zero]; exact periods_pure_fil K V e⟩

variable {k K V W T}
  {c c' : GalAbs K → V} {b b' : Periods p V} {u u' : Tangent K V}

namespace Primitive

lemma add (h : Primitive k K V c b) (h' : Primitive k K V c' b') :
    Primitive k K V (c + c') (b + b') where
  coeff l := (k.ring p).add_mem (h.coeff l) (h'.coeff l)
  coboundary g := by
    rw [map_add, add_sub_add_comm, h.coboundary, h'.coboundary, Pi.add_apply, map_add]

lemma smul (h : Primitive k K V c b) (a : ℚ_[p]) :
    Primitive k K V (a • c) (a • b) where
  coeff l := (k.ring p).smul_mem (h.coeff l) _
  coboundary g := by
    rw [LinearMap.map_smul_of_tower, ← smul_sub, h.coboundary, Pi.smul_apply, map_smul]

lemma sub (h : Primitive k K V c b) (h' : Primitive k K V c' b') :
    Primitive k K V (c - c') (b - b') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

lemma map (h : Primitive k K V c b) (f : V ⟶ W) :
    Primitive k K W (fun g => f (c g)) (Periods.map p f.hom b) where
  coeff _ := h.coeff _
  coboundary g := by
    rw [Periods.gal_map K V W g f.hom (f.comm g), ← map_sub, h.coboundary, Periods.map_pure]

lemma unique (h : Primitive .cris K V c b) (h' : Primitive .cris K V c b')
    (hb : Periods.phi p V b = b) (hb' : Periods.phi p V b' = b')
    (hV : NoCrisFixed K V) : b = b' := by
  have hsub := h.sub h'
  have hx (g) : Periods.gal K V g (b - b') = b - b' := by
    rw [← sub_eq_zero, hsub.coboundary, Pi.sub_apply, sub_self, map_zero]
  apply sub_eq_zero.mp
  exact congrArg D.val (hV ⟨_, hx, hsub.coeff⟩ (D.ext (by
    rw [Cris.val_phi]; dsimp
    rw [map_sub, hb, hb'])))

end Primitive

namespace HasPrimitive

lemma add (h : HasPrimitive k K V c) (h' : HasPrimitive k K V c') :
    HasPrimitive k K V (c + c') :=
  let ⟨_, hb⟩ := h
  let ⟨_, hb'⟩ := h'
  ⟨_, hb.add hb'⟩

lemma smul (h : HasPrimitive k K V c) (a : ℚ_[p]) :
    HasPrimitive k K V (a • c) :=
  let ⟨_, hb⟩ := h
  ⟨_, hb.smul a⟩

lemma map (h : HasPrimitive k K V c) (f : V ⟶ W) :
    HasPrimitive k K W (fun g => f (c g)) :=
  let ⟨_, hb⟩ := h
  ⟨_, hb.map f⟩

lemma mono (h : HasPrimitive k K V c) {k' : Kind} (h' : k.ring p ≤ k'.ring p) :
    HasPrimitive k' K V c :=
  let ⟨_, hb⟩ := h
  ⟨_, (fun l => h' (hb.coeff l)), hb.coboundary⟩

lemma st (h : HasPrimitive .cris K V c) : HasPrimitive .st K V c :=
  h.mono (BDR.cris_le_st p)

lemma res (h : HasPrimitive k K V c) (L : Base p) (hl : K ≤ L) :
    HasPrimitive k L (V.res (K.res L hl)) (fun g => c (K.res L hl g)) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, hb.coeff, fun g => ?_⟩
  rw [Periods.gal_res]
  exact hb.coboundary _

end HasPrimitive

namespace ReadsLog

lemma add (h : ReadsLog K V b u) (h' : ReadsLog K V b' u') :
    ReadsLog K V (b + b') (u + u') := by
  obtain ⟨d, rfl, h⟩ := h
  obtain ⟨d', rfl, h'⟩ := h'
  refine ⟨d + d', map_add .., ?_⟩
  rw [D.val_add, add_add_add_comm]
  exact Submodule.add_mem _ h h'

lemma smul (h : ReadsLog K V b u) (a : ℚ_[p]) :
    ReadsLog K V (a • b) (a • u) := by
  obtain ⟨d, rfl, h⟩ := h
  refine ⟨a • d, LinearMap.map_smul_of_tower .., ?_⟩
  rw [D.val_smul, ← smul_add]
  exact Submodule.smul_of_tower_mem _ a h

lemma unique (h : ReadsLog K V b u) (h' : ReadsLog K V b u') : u = u' := by
  obtain ⟨d, rfl, h⟩ := h
  obtain ⟨d', rfl, h'⟩ := h'
  rw [← sub_eq_zero, ← map_sub, Tangent.mk_eq_zero, DR.mem_fil, D.val_sub]
  simpa only [add_sub_add_left_eq_sub] using Submodule.sub_mem _ h h'

end ReadsLog

namespace HasLog

lemma hasPrimitive (h : HasLog K V c u) : HasPrimitive .cris K V c :=
  let ⟨_, hb, _⟩ := h
  ⟨_, hb⟩

lemma add (h : HasLog K V c u) (h' : HasLog K V c' u') :
    HasLog K V (c + c') (u + u') := by
  obtain ⟨_, hb, hp, hu⟩ := h
  obtain ⟨_, hb', hp', hu'⟩ := h'
  exact ⟨_, hb.add hb', by rw [map_add, hp, hp'], hu.add hu'⟩

lemma smul (h : HasLog K V c u) (a : ℚ_[p]) :
    HasLog K V (a • c) (a • u) := by
  obtain ⟨_, hb, hp, hu⟩ := h
  exact ⟨_, hb.smul a, by rw [map_smul, hp], hu.smul a⟩

lemma map (h : HasLog K V c u) (f : V ⟶ W) :
    HasLog K W (fun g => f (c g)) (Tangent.map K f u) := by
  obtain ⟨b, hb, hp, d, rfl, hd⟩ := h
  refine ⟨_, hb.map f, ?_, _, (Tangent.map_mk ..).symm, ?_⟩
  · change Periods.map p f.hom (Periods.phi p V b) = _
    rw [hp]
  · rw [D.val_map, ← map_add]
    exact Periods.map_mem_fil _ hd

lemma unique (h : HasLog K V c u) (h' : HasLog K V c u') (hV : NoCrisFixed K V) :
    u = u' := by
  obtain ⟨b, hb, hp, hu⟩ := h
  obtain ⟨b', hb', hp', hu'⟩ := h'
  obtain rfl := hb.unique hb' hp hp' hV
  exact hu.unique hu'

end HasLog

/-! ### Extensions -/

lemma Primitive.sub_pure_mem (h : Primitive k K V c b) (e : V)
    (hc : ∀ g, V.ρ g e - e = c g) :
    Periods.pure p V e - b ∈ D.space k K V := by
  have h' := (Primitive.pure k K V e).sub h
  refine ⟨fun g => ?_, h'.coeff⟩
  rw [← sub_eq_zero, h'.coboundary, Pi.sub_apply, hc, sub_self, map_zero]

/-- The primitive supplies a Frobenius-fixed lift in any corresponding extension germ. -/
lemma HasLog.lift (h : HasLog K V c u) (i : V ⟶ W) (e : W)
    (hc : ∀ g, W.ρ g e - e = i (c g))
    (π : W ⟶ T) (hi : i ≫ π = 0) :
    ∃ d : Cris K W, Cris.phi K W d = d ∧
      (Cris.map K π d).val = Periods.pure p T (π e) ∧
      Tangent.mk K W (Cris.toDR K W d) = Tangent.map K i u := by
  obtain ⟨b, hb, hp, d, rfl, hd⟩ := h
  refine ⟨⟨_, (hb.map i).sub_pure_mem e hc⟩, D.ext ?_, ?_, ?_⟩
  · rw [Cris.val_phi]
    dsimp
    rw [map_sub, periods_phi_pure]
    change _ - Periods.map p i.hom (Periods.phi p V b) = _
    rw [hp]
  · rw [D.val_map]
    dsimp
    rw [map_sub, Periods.map_pure, ← Periods.map_comp, ← CRep.hom_comp, hi,
      CRep.hom_zero, Periods.map_zero_left, sub_zero]
  · rw [Tangent.map_mk, ← sub_eq_zero, ← map_sub, Tangent.mk_eq_zero, DR.mem_fil,
      D.val_sub, D.val_map]
    change Periods.pure p W e - Periods.map p i.hom b - _ ∈ Periods.fil p W 0
    rw [sub_sub, ← map_add]
    exact Submodule.sub_mem _ (periods_pure_fil K W e) (Periods.map_mem_fil _ hd)

lemma Periods.expansion {E : Type*} [AddCommGroup E] [Module ℚ_[p] E] (b : Periods p E)
    {ι : Type*} [Fintype ι] (m : Basis ι ℚ_[p] E) :
    ∑ j, b (m.coord j) • pure p E (m j) = b := by
  classical
  ext l
  rw [Periods.sum_apply]
  have h := congrArg b (m.dualBasis.sum_repr l)
  rw [map_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Periods.smul_apply, smul_eq_mul, Periods.pure_apply, map_smul, Algebra.smul_def,
    mul_comm, m.coe_dualBasis]
  simp

lemma D.span_smul {a} (ha : a ∈ k.ring p) (hb : b ∈ D.span k K V) :
    a • b ∈ D.span k K V := by
  let l := (LinearMap.lsmul (BDR p) (Periods p V) a).restrictScalars ℚ_[p]
  have hi : D.span k K V ≤ (D.span k K V).comap l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, d, hd, rfl⟩
    change a • d • x ∈ D.span k K V
    rw [← mul_smul]
    exact D.smul_mem_span _ _ _ hx ((k.ring p).mul_mem ha hd)
  exact hi hb

lemma IsAdm.mem_span (h : IsAdm k K V) (hb : ∀ l, b l ∈ k.ring p) :
    b ∈ D.span k K V := by
  have := h.finite
  rw [← b.expansion (finBasis ℚ_[p] V)]
  exact Submodule.sum_mem _ fun _ _ => D.span_smul (hb _) (h.spans _)

lemma D.span_map (f : V ⟶ W) (hb : b ∈ D.span k K V) :
    Periods.map p f.hom b ∈ D.span k K W := by
  have h : D.span k K V ≤ (D.span k K W).comap
      ((Periods.map p f.hom).restrictScalars ℚ_[p]) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, a, ha, rfl⟩
    exact D.smul_mem_span k K W (D.map_mem _ _ _ f.comm hx) ha
  exact h hb

lemma HasPrimitive.spans (h : HasPrimitive k K V c) (hv : IsAdm k K V)
    (i : V ⟶ W) (e : W) (hc : ∀ g, W.ρ g e - e = i (c g)) :
    Periods.pure p W e ∈ D.span k K W := by
  obtain ⟨b, hb⟩ := h
  have hx := D.smul_mem_span _ _ _ ((hb.map i).sub_pure_mem e hc) (k.ring p).one_mem
  rw [one_smul] at hx
  simpa using Submodule.add_mem _ hx (D.span_map i (hv.mem_span hb.coeff))

variable [FiniteDimensional ℚ_[p] W]

/-- Extension criterion: over a spanning set of the quotient, there are vectors
whose shifts come from cocycles with period primitives. No need that i be
injective or π equivariant. -/
lemma IsAdm.extension (hv : IsAdm k K V) (i : V ⟶ W)
    {U : Type*} [AddCommGroup U] [Module ℚ_[p] U] (π : W →ₗ[ℚ_[p]] U)
    (hex : LinearMap.ker π ≤ LinearMap.range i.hom)
    {s : Set U} (hs : Submodule.span ℚ_[p] s = ⊤)
    (h : ∀ x ∈ s, ∃ e c, π e = x ∧ (∀ g, W.ρ g e - e = i (c g)) ∧ HasPrimitive k K V c) :
    IsAdm k K W where
  finite := inferInstance
  spans w := by
    have hx : (⊤ : Submodule ℚ_[p] U) ≤
        Submodule.map π ((D.span k K W).comap (Periods.pure p W)) := by
      rw [← hs]
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨e, c, he, hc, hh⟩ := h x hx
      exact ⟨e, hh.spans hv i e hc, he⟩
    obtain ⟨e, he, he'⟩ := hx (show π w ∈ (⊤ : Submodule ℚ_[p] U) from trivial)
    have hn : w - e ∈ LinearMap.ker π := by rw [LinearMap.mem_ker, map_sub, he', sub_self]
    obtain ⟨v, hv'⟩ := hex hn
    rw [← sub_add_cancel w e, ← hv', map_add]
    exact Submodule.add_mem _ (D.span_map i (hv.spans v)) he

lemma IsPotST.extension (hv : IsPotST K V) (i : V ⟶ W)
    {U : Type*} [AddCommGroup U] [Module ℚ_[p] U] (π : W →ₗ[ℚ_[p]] U)
    (hex : LinearMap.ker π ≤ LinearMap.range i.hom)
    {s : Set U} (hs : Submodule.span ℚ_[p] s = ⊤)
    (h : ∀ x ∈ s, ∃ e c, π e = x ∧ (∀ g, W.ρ g e - e = i (c g)) ∧ HasPrimitive .st K V c) :
    IsPotST K W := by
  obtain ⟨L, hl, hv⟩ := hv
  have : FiniteDimensional ℚ_[p] (W.res (K.res L hl)) :=
    inferInstanceAs (FiniteDimensional ℚ_[p] W)
  refine ⟨L, hl, hv.extension (i.res _) π hex hs ?_⟩
  intro x hx
  obtain ⟨e, c, he, hc, hh⟩ := h x hx
  exact ⟨e, _, he, fun _ => hc _, hh.res L hl⟩

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
