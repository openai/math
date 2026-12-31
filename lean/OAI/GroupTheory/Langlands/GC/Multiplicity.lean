module

public import OAI.GroupTheory.Langlands.GC.Projective
public import OAI.GroupTheory.Langlands.GC.Restriction

/-!
# Projective multiplicity formulas

With a splitting cover, and a projective Fₚ-representation V of the
deck group, the low cohomology of the Cartier dual of V is obtained by
taking Hom from V to the low cohomology residual module on the cover.
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {G J Δ : Type} [Group G] [Group J] [Group Δ]
  [TopologicalSpace G] [TopologicalSpace J] {p : ℕ}
  {D A M : GMod G} {c : Cover G Δ} {j : Incl J G}

namespace Incl

section

variable (j) [Fintype j.Cos]

/-- Higman identity. -/
@[expose] def Higman (A : GMod G) :=
  ∃ t : A →+ A, ∀ x, ∑ i, A.ρ (j.rep i)⁻¹ (t (A.ρ (j.rep i) x)) = x

variable {j}

theorem Higman.retract [IsTopologicalGroup G] [DiscreteTopology A] (h : j.Higman A)
    (triv : (A.res j.r).Triv) : j.Retract A := by
  obtain ⟨t,ht⟩ := h
  let f : GMod.Hom (A.res j.r) (A.res j.r) :=
    ⟨t, continuous_of_discreteTopology, fun _ _ ↦ by rw [triv,triv]⟩
  exact ⟨(j.trace A).comp (j.map f), fun x ↦ by
    rw [GMod.Hom.comp_f,j.trace_apply]; exact ht x⟩

theorem Higman.transpose (X : DM p D) (h : j.Higman X.A) : j.Higman X.B := by
  obtain ⟨t,ht⟩ := h
  refine ⟨X.adj X t, fun y ↦ X.ext_right fun x ↦ ?_⟩
  rw [map_sum]
  suffices e : ∀ g, X.e.mul x (X.B.ρ g⁻¹ (X.adj X t (X.B.ρ g y))) =
      X.e.mul (X.A.ρ g⁻¹ (t (X.A.ρ g x))) y by
    simp_rw [e]
    change ∑ i, X.e.mul.flip y (X.A.ρ (j.rep i)⁻¹ (t (X.A.ρ (j.rep i) x))) = X.e.mul.flip y x
    rw [← map_sum, ht]
  intro g
  apply D.act_injective g
  rw [← X.e.comm, ← X.e.comm, X.B.act_act_inv, X.A.act_act_inv, DM.mul_adj]

end

namespace Over

variable (o : Over c ⊥ j)

include o

theorem bijective : Function.Bijective (fun i ↦ (c.q (j.rep i))⁻¹) := by
  refine inv_bijective.comp ?_
  constructor
  · intro i k e
    rw [← j.cos_rep i, ← j.cos_rep k, cos_eq]
    change c.q (j.rep i) = _ at e
    obtain ⟨x,h⟩ := (o (j.rep i * (j.rep k)⁻¹)).mpr
      (show c.q _ = 1 by rw [map_mul,map_inv,e,mul_inv_cancel])
    exact ⟨_, (eq_mul_inv_iff_mul_eq.mp h).symm⟩
  · intro d
    obtain ⟨g,rfl⟩ := c.surj d
    have e := congrArg c.q (j.decomp g)
    rw [map_mul,o.one,one_mul] at e
    exact ⟨_,e⟩

variable [IsTopologicalGroup G] [Fact p.Prime] [Finite Δ]
  {V : FRep (ZMod p) Δ}

theorem higman [Fintype j.Cos] (pr : V.Proj) : j.Higman (c.infRep V) := by
  let := Fintype.ofFinite Δ
  obtain ⟨t,ht⟩ := pr
  refine ⟨t.toAddMonoidHom, fun x ↦ ?_⟩
  have e : V.transfer V t x = x := by rw [ht]; rfl
  rw [FRep.transfer_apply] at e
  refine Eq.trans (Fintype.sum_bijective _ o.bijective _ _ ?_) e
  intro i
  change V.ρ (c.q (j.rep i)⁻¹) _ = _
  rw [map_inv,inv_inv]
  rfl

theorem retract (pr : V.Proj) : j.Retract (c.infRep V) := by
  let := Fintype.ofFinite j.Cos
  exact @Higman.retract _ _ _ _ _ _ _ _ _ _ (c.finiteP_infRep V).discrete
    (o.higman pr) (o.triv (c.split_infRep V))

end Over
end Incl

variable [Fact p.Prime] {V : FRep (ZMod p) Δ}

/-- Perfect multiplicity problem. -/
structure MultPair (c : Cover G Δ) (A M : GMod G) (V : FRep (ZMod p) Δ) where
  e : A →+ V →+ M
  bij : Function.Bijective e
  comm : ∀ g x y, e (A.ρ g x) (V.ρ (c.q g) y) = M.ρ g (e x y)

namespace MultPair

variable (b : MultPair c A M V)

theorem ext {x y} (h : ∀ z, b.e x z = b.e y z) : x = y :=
  b.bij.injective (AddMonoidHom.ext h)

theorem ext_at (g : G) {x y}
    (h : ∀ z, b.e x (V.ρ (c.q g) z) = b.e y (V.ρ (c.q g) z)) : x = y :=
  b.ext fun z ↦ by
    have e := h (V.ρ (c.q g)⁻¹ z)
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel,map_one] at e

end MultPair

/-- Residual module at the cover, degree zero (split M). -/
abbrev R0 [Finite M] (s : c.Split M) (k : Kills p M) :=
  repAdd k _ s.act_one s.act_mul

variable [IsTopologicalGroup G]

private abbrev homAdd (V W : FRep (ZMod p) Δ) (f : V →+ W)
    (h : ∀ d y, f (V.ρ d y) = W.ρ d (f y)) : V.Hom W :=
  FRep.Hom.mk' V W (f.toZModLinearMap _) h

theorem MultPair.zero (b : MultPair c A M V) [Finite M]
    (s : c.Split M) (k : Kills p M) :
    len p (A.H 0) = V.homDim (R0 s k) := by
  let := (R0 s k).module'
  let f (x : A.invariants) : V.Hom (R0 s k) :=
    homAdd _ _ (b.e x) (fun d y ↦ by
      obtain ⟨g,rfl⟩ := c.surj d
      change _ = c.act M _ _
      rw [s.act_q, ← b.comm, x.2 g])
  rw [len_eq p (Nat.card_congr A.h0Equiv.toEquiv), ← len_hom]
  refine len_eq p (Nat.card_eq_of_bijective f ⟨?_, ?_⟩)
  · exact fun _ _ e ↦ Subtype.ext (b.ext (fun _ ↦ DFunLike.congr_fun e _))
  · intro u
    obtain ⟨x,h⟩ := b.bij.surjective u.toLinearMap.toAddMonoidHom
    have eq (y) : b.e x y = u y := DFunLike.congr_fun h y
    refine ⟨⟨x,fun g ↦ b.ext_at g (fun y ↦ ?_)⟩, DFunLike.ext _ _ eq⟩
    rw [b.comm,eq,eq,FRep.Hom.comm]
    exact (s.act_q _ _).symm

variable [IsTopologicalGroup J]

/-- Degree one. -/
abbrev R1 (o : Incl.Over c ⊥ j) (s : c.Split M) (k : Kills p M)
    [Finite ((M.res j.r).H 1)] : FRep (ZMod p) Δ :=
  repAdd (Kills.H (A := M.res j.r) k 1) _ (o.deck_one s) (o.deck_mul s)

namespace MultPair

variable (b : MultPair c A M V) (o : Incl.Over c ⊥ j) (s : c.Split M)
  (k : Kills p M) (a : c.Split A)

section

variable [DiscreteTopology A]

include a in
private theorem forward (x) (hx : o.Compatible a x) [Finite ((M.res j.r).H 1)] :
    ∃ f : V.Hom (R1 o s k), ∀ y t,
      b.e ((o.triv a).ev t x) y = (o.triv s).ev t (f y) := by
  let := (R1 o s k).module'
  let pair (y : V) : GMod.Hom (A.res j.r) (M.res j.r) :=
    ⟨b.e.flip y,continuous_of_discreteTopology,fun _ _ ↦ by rw [o.triv a,o.triv s]⟩
  let f y := (pair y).H 1 x
  have eq (t y) : (o.triv s).ev t (f y) = b.e ((o.triv a).ev t x) y :=
    (o.triv a).ev_map _ (pair y) _ _
  have add y z : f (y+z) = f y + f z :=
    (o.triv s).ext fun t ↦ by rw [eq,map_add,map_add,eq,eq]

  refine ⟨homAdd _ _ (AddMonoidHom.mk' f add) ?_, fun _ _ ↦ (eq _ _).symm⟩
  intro d y
  obtain ⟨g,rfl⟩ := c.surj d
  change f _ = o.deck s _ (f y)
  rw [o.deck_q]
  refine (o.triv s).ext fun t ↦ ?_
  rw [o.shift_ev s _ _ _ _ (o.back_comm g t),eq,eq,hx _ _ _ (o.back_comm g t),b.comm]

end

variable [DiscreteTopology M]

private theorem backward [Finite ((M.res j.r).H 1)] (f : V.Hom (R1 o s k)) :
    ∃ x, o.Compatible a x ∧ ∀ y t,
      b.e ((o.triv a).ev t x) y = (o.triv s).ev t (f y) := by
  let := (R1 o s k).module'
  choose z hz using fun t ↦ b.bij.surjective
    (((o.triv s).ev t).comp f.toLinearMap.toAddMonoidHom)
  have eq (t y) : b.e (z t) y = (o.triv s).ev t (f y) :=
    DFunLike.congr_fun (hz t) y
  have cont : Continuous z := by
    obtain ⟨r,hr⟩ := (show Function.Injective (fun x y ↦ b.e x y) from
      fun _ _ h ↦ b.ext (congrFun h)).hasLeftInverse
    have := fin_rep V
    have h : Continuous (fun t y ↦ b.e (z t) y) :=
      continuous_pi fun y ↦ ((o.triv s).continuous_ev (f y)).congr (fun t ↦ (eq t y).symm)
    exact ((show Continuous r from continuous_of_discreteTopology).comp h).congr
      (fun t ↦ hr (z t))

  obtain ⟨x,hx⟩ := (o.triv a).exists_ev z cont (fun t u ↦ b.ext fun y ↦ by
    rw [eq, map_add, AddMonoidHom.add_apply, eq, eq, GMod.Triv.ev_mul])
  refine ⟨x, fun g t u h ↦ b.ext_at g (fun y ↦ ?_), fun y t ↦ by rw [hx,eq]⟩
  rw [b.comm,hx,hx,eq,eq,FRep.Hom.comm]
  change (o.triv s).ev t (o.deck s _ _) = _
  rw [o.deck_q,o.shift_ev s _ _ _ _ h]

include b a in
theorem one [Finite ((M.res j.r).H 1)] [DiscreteTopology A] (r : j.Retract A) :
    len p (A.H 1) = V.homDim (R1 o s k) := by
  let := (R1 o s k).module'
  choose f eq using fun x ↦ b.forward o s k a _ (o.compatible_res a x)
  rw [← len_hom]
  refine len_eq p (Nat.card_eq_of_bijective f ⟨?_, ?_⟩)
  · intro x z e
    exact r.injective 1 ((o.triv a).ext fun t ↦ b.ext fun y ↦ by rw [eq,eq,e])
  · intro g
    obtain ⟨z,hz,e⟩ := b.backward o s k a g
    obtain ⟨x,rfl⟩ := o.exists_res a r z hz
    exact ⟨x, DFunLike.ext _ _ fun y ↦ (o.triv s).ext fun t ↦ by rw [← eq,e]⟩

end MultPair

variable [Finite Δ] [Finite (D.tor p)] [Finite (((D.tor p).res j.r).H 1)]
  (o : Incl.Over c ⊥ j) (s : c.Split (D.tor p))

theorem multiplicity (d : Dualizing p D) (pr : V.Proj) :
    len p ((dualRep d c V).A.H 0) = V.homDim (R0 s (D.kills_tor p)) ∧
    len p ((dualRep d c V).A.H 1) = V.homDim (R1 o s (D.kills_tor p)) := by
  have := d.discrete
  let X := dualRep d c V
  let e : X.A →+ V →+ D.tor p :=
    biadd (fun x y ↦ ⟨X.e.mul x y,X.flip.kills_mul (c.kills_infRep V) y x⟩)
      (fun _ _ _ ↦ Subtype.ext (AddMonoidHom.map_mul₂ _ _ _ _))
      (fun _ _ _ ↦ Subtype.ext (map_add _ _ _))
  have bij : Function.Bijective e := by
    constructor
    · exact fun _ _ h ↦ X.ext_left fun y ↦ congrArg Subtype.val (DFunLike.congr_fun h y)
    · intro t
      obtain ⟨x,h⟩ := X.bijective.surjective ((D.torIncl p).f.comp t)
      exact ⟨x,AddMonoidHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun h y)⟩
  let b : MultPair c X.A (D.tor p) V :=
    ⟨e, bij, fun g x y ↦ Subtype.ext (X.e.comm g x y)⟩
  have a : c.Split X.A := X.flip.split s (c.kills_infRep V) (c.split_infRep V)
  have := X.hA.discrete
  let := Fintype.ofFinite j.Cos
  have r : j.Retract X.A :=
    Incl.Higman.retract (Incl.Higman.transpose X.flip (o.higman pr)) (o.triv a)
  exact ⟨b.zero s _, b.one o s _ a r⟩

theorem len_pi (q : ℕ) {ι : Type} [Fintype ι] (β : ι → Type)
    [∀ i, Finite (β i)] [∀ i, Nonempty (β i)] :
    len q (∀ i, β i) = ∑ i, len q (β i) := by
  rw [len,Nat.card_pi]
  exact Nat.factorization_prod_apply (fun _ _ ↦ Nat.card_pos.ne')

namespace Test.Core

variable [Duality.ProjectiveDevissage]

theorem ordinary_euler (inv : D.H 2 →+ QZ) (w : ℕ)
    (b : (ordinary p inv).Core c) (d : Dualizing p D)
    (formula : ∀ V : FRep (ZMod p) Δ, V.Proj →
      V.homDim (R1 o s (D.kills_tor p)) =
      V.homDim (R0 s (D.kills_tor p)) + V.h0 + w * V.dim) :
    (ordinary p inv).Euler c w := by
  refine b.euler d s ?_
  intro V pr
  obtain ⟨h,k⟩ := multiplicity o s d pr
  rw [defect_ordinary,h,k,len_eq p (dualRep d c V).card]
  change _ - len p ((c.infRep V).H 0) - (w : ℤ) * len p V = 0
  rw [c.h0_infRep,len_dim,formula V pr,← Int.natCast_mul]
  omega

theorem compact_euler (L : Loc G) [Fintype L.I] [Nonempty L.I] (tr : L.Hc D 3 →+ QZ)
    (b : (compact L p tr).Core c) (d : Dualizing p D)
    (inj : ∀ V : FRep (ZMod p) Δ, V.Proj → Function.Injective (L.locH (c.infRep V) 1))
    (formula : ∀ V : FRep (ZMod p) Δ, V.Proj →
      V.homDim (R1 o s (D.kills_tor p)) + V.h0 =
      V.homDim (R0 s (D.kills_tor p)) +
        ∑ v, (V.comp (c.q.comp (L.r v).toMonoidHom)).h0) :
    (compact L p tr).Euler c 0 := by
  refine b.euler d s ?_
  intro V pr
  obtain ⟨h,k⟩ := multiplicity o s d pr
  rw [defect_compact,h,k]
  change (_ : ℤ) - len p (L.Hc (c.infRep V) 1) = 0
  have := (c.finiteP_infRep V).finite
  have fin v := ((c.infRep V).res (L.r v)).finite_H_zero
  have e := L.len_Hc_one (c.infRep V) p (inj V pr)
  rw [Loc.P,len_pi,c.h0_infRep] at e
  rw [Finset.sum_congr rfl (fun v _ ↦ c.h0_res V (L.r v))] at e
  specialize formula V pr
  omega

end Test.Core

end OAI.GroupTheory.Langlands.GC
