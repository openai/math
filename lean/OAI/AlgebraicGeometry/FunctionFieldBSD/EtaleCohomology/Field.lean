module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Galois

import OAI.NumberTheory.Transcendence.Deep.CD.Field


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge.Gen

open CategoryTheory _root_.AlgebraicGeometry Topology

noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

lemma sp_etale {L : Type} [Field L] [Algebra k L]
    [FiniteDimensional k L] [Algebra.IsSeparable k L] :
    Etale (Sp.map (algebraMap k L)) := Deep.CD.sp_etale

abbrev chart (k L : Type) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [Algebra.IsSeparable k L] : (site k).Obj :=
  ⟨Sp L, Sp.map (algebraMap k L), sp_etale⟩

lemma chart_refine {U : (site k).Obj} {p : (site k).pt} (u : (site k).ptOver U p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (_ : Algebra.IsSeparable k L)
      (v : (site k).ptOver (chart k L) p) (i : chart k L ⟶ U),
      (site k).map i p v = u := by
  obtain ⟨L,_,_,_,_,i,_,hi,e⟩ := Deep.CD.chart U.hom u.up.center
  have : Etale (i ≫ U.hom) := e.symm ▸ sp_etale
  have := Etale.of_comp i U.hom
  obtain ⟨v⟩ := (OverPoint.nonempty_lift_iff u.up i).mpr hi
  have w : v.hom ≫ Sp.map (algebraMap k L) = p.hom := by
    rw [← e, ← Category.assoc, v.fac]; exact u.fac
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨v.hom,w⟩, ⟨i,e⟩, OverPoint.Lift.ext v.fac⟩

variable {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L] [Algebra.IsSeparable k L]

def mark (a : L →ₐ[k] Ω) : (site k).ptOver (chart k L) (pt k Ω) :=
  ⟨Sp.map a.toRingHom, by
    change _ ≫ Sp.map (algebraMap k L) = _
    rw [pt_hom, ← Sp.map_comp]
    exact congrArg _ (RingHom.ext a.commutes)⟩

lemma gen_mark (σ : Gal(Ω/k)) (a : L →ₐ[k] Ω) :
    (gen σ).on (mark a) = mark (σ.toAlgHom.comp a) := by
  ext
  rw [gen_on]
  exact (Sp.map_comp σ.toRingEquiv.toRingHom a.toRingHom).symm

lemma mark_injective : Function.Injective (mark (k := k) (L := L) (Ω := Ω)) := by
  intro a b h
  have e : a.toRingHom = b.toRingHom := sp_inj (congrArg (·.hom) h)
  exact AlgHom.ext fun x => by exact DFunLike.congr_fun (F := L →+* Ω) e x

lemma mark_surjective : Function.Surjective (mark (k := k) (L := L) (Ω := Ω)) := by
  intro t
  let a : L →+* Ω := Sp.pre t.hom
  have e : a.comp (algebraMap k L) = algebraMap k Ω := sp_inj (by
    rw [Sp.map_comp, show Sp.map a = t.hom from Sp.map_pre _, ← pt_hom k Ω]
    exact t.fac)
  exact ⟨{ a with commutes' := DFunLike.congr_fun e }, OverPoint.Lift.ext (Sp.map_pre _)⟩

variable [Algebra.IsAlgebraic k Ω]

lemma transitive (u v : (site k).ptOver (chart k L) (pt k Ω)) :
    ∃ σ : Gal(Ω/k), (gen σ).on u = v := by
  obtain ⟨a,rfl⟩ := mark_surjective u
  obtain ⟨b,rfl⟩ := mark_surjective v
  let := a.toRingHom.toAlgebra
  have : IsScalarTower k L Ω := .of_algebraMap_eq fun x => (a.commutes x).symm
  have : IsAlgClosure k Ω := ⟨inferInstance, inferInstance⟩
  refine ⟨AlgEquiv.ofBijective (b.liftNormal Ω) (AlgHom.normal_bijective ..), ?_⟩
  rw [gen_mark]
  exact congrArg _ (AlgHom.ext (b.liftNormal_commutes Ω))

variable {U V : (site k).Obj} {A : (site k).pt → Type*}

omit [Algebra.IsAlgebraic k Ω] in
lemma lc_on (u : (site k).ptOver U (pt k Ω)) :
    IsLocallyConstant (fun σ : Gal(Ω/k) => (gen σ).on u) := by
  obtain ⟨F,_,_,_,_,v,i,rfl⟩ := chart_refine u
  obtain ⟨a,rfl⟩ := mark_surjective v
  have : FiniteDimensional k a.fieldRange :=
    Module.Finite.equiv a.equivFieldRange.toLinearEquiv
  refine (IsLocallyConstant.iff_exists_open _).mpr fun σ =>
    ⟨_, a.fieldRange.fixingSubgroup_isOpen.preimage
      (continuous_const (y := σ⁻¹) |>.mul continuous_id), ?_, fun τ hτ => ?_⟩
  · change _ * σ ∈ a.fieldRange.fixingSubgroup
    simp
  · rw [Site.Gen.nat, Site.Gen.nat, gen_mark, gen_mark]
    refine congrArg _ (congrArg _ (AlgHom.ext fun x => ?_))
    change τ (a x) = σ (a x)
    exact (σ.symm_apply_eq).mp ((a.fieldRange.mem_fixingSubgroup_iff (σ⁻¹ * τ)).mp hτ
      (a x) ⟨x,rfl⟩)

omit [Algebra.IsAlgebraic k Ω] in
theorem lc (a : Sheets A) (x : A (pt k Ω)) :
    IsLocallyConstant (fun σ : Gal(Ω/k) => (gen σ).act a x) := by
  obtain ⟨Z,u,s,hs,rfl⟩ := a.exists_good x
  simp_rw [Site.Gen.act_good _ hs]
  exact (lc_on u).comp _
variable {ρ : Gal(Ω/k) → A (pt k Ω) → A (pt k Ω)} {e : ∀ p, A (pt k Ω) ≃ A p}

lemma all_eq {s t : (site k).Fam A (chart k L)} (hs : Tuple ρ e s)
    (ht : Tuple ρ e t) {p} (u) (h : s p u = t p u) (q v) : s q v = t q v := by
  obtain ⟨u,rfl⟩ := path_surj (Ω := Ω) u
  obtain ⟨v,rfl⟩ := path_surj (Ω := Ω) v
  obtain ⟨σ,rfl⟩ := transitive u v
  rw [hs.along, ht.along] at h
  rw [hs.along, ht.along, hs.moves, ht.moves, (e p).injective h]


lemma local_eq {s t : (site k).Fam A U} (hs : Tuple ρ e s) (ht : Tuple ρ e t)
    {p} (u) (h : s p u = t p u) :
    ∃ (V : (site k).Obj) (v : (site k).ptOver V p) (i : V ⟶ U),
      (site k).map i p v = u ∧
      ∀ q w, s q ((site k).map i q w) = t q ((site k).map i q w) := by
  obtain ⟨F,_,_,_,_,v,i,rfl⟩ := chart_refine u
  exact ⟨_, v, i, rfl, all_eq (hs.res i) (ht.res i) v h⟩

variable (Ω) in
/-- The tuples are precisely the sections. -/
theorem good_iff (a : Sheets A) (s : (site k).Fam A U) :
    a.Good s ↔ Tuple (fun σ => (gen σ).act a) (coord Ω a) s := by
  refine ⟨tuple_good Ω _, fun hs => a.locality fun p u => ?_⟩
  obtain ⟨V,v,t,ht,h⟩ := a.exists_good (s p u)
  obtain ⟨W,w,i,j,rfl,rfl⟩ := (site k).refine_pair u v
  obtain ⟨Z,z,l,rfl,hl⟩ := local_eq ((tuple_good Ω _ ht).res j) (hs.res i) w h
  exact ⟨Z,z,l ≫ i, (site k).map_comp ..,
    (a.res l (a.res j ht)).congr fun q x => by rw [Site.map_comp]; exact hl q x⟩

/-! ### Sections and Hom -/

theorem sections (a : Sheets A) (x : A (pt k Ω)) :
    (∀ σ, (gen σ).act a x = x) ↔ ∃! s : a.Sections, s (pt k Ω) () = x := by
  constructor
  · intro hx
    let s := fun p => coord Ω a p x
    have val : s (pt k Ω) = x := congrArg (fun u : _ ≃ _ => u x) (coord_self a)
    have hs : a.Global s := fun _ => (good_iff Ω _ _).mpr
      ⟨fun σ _ => by rw [val, hx], fun p _ => by rw [val]⟩
    refine ⟨a.mkGlobal _ hs, val, fun t ht => ?_⟩
    ext p
    change _ = coord Ω a p x
    change t _ () = x at ht
    rw [← ht]
    exact ((path Ω p).act_global t.isGlobal).symm
  · rintro ⟨s, h, -⟩ σ
    change _ = x at h
    subst x
    exact (gen σ).act_global s.isGlobal

theorem hom (M : AbSh (site k)) (N : AbSh (site k))
    (f : M.stalk (pt k Ω) →+ N.stalk (pt k Ω)) :
    (∀ σ x, f ((gen σ).act M.sheets x) = (gen σ).act N.sheets (f x)) ↔
      ∃! u : M.Hom N, u.app (pt k Ω) = f := by
  constructor
  · intro hf
    let g := fun p => (pathAdd Ω N p).toAddMonoidHom.comp
      (f.comp (pathAdd Ω M p).symm.toAddMonoidHom)
    have nat (p x) : g p (coord Ω M.sheets p x) = coord Ω N.sheets p (f x) := by
      change (pathAdd Ω N p) (f ((pathAdd Ω M p).symm ((pathAdd Ω M p) x))) = _
      rw [AddEquiv.symm_apply_apply]; rfl
    have val : g (pt k Ω) = f := AddMonoidHom.ext fun x => by
      have := nat (pt k Ω) x
      rw [coord_self, coord_self] at this
      exact this

    have good : M.sheets.Map N.sheets (fun p => g p) := by
      intro U s hs
      rw [good_iff Ω] at hs ⊢
      exact ⟨fun σ x => by beta_reduce; rw [hs.moves, val, hf],
        fun p x => by beta_reduce; rw [hs.along, val, nat]⟩
    exact ⟨⟨g,good⟩, val, fun v hv => AbSh.Hom.ext (funext fun p =>
      AddMonoidHom.ext (eq (Ω := Ω) _ _ v.map good (congrArg _ (hv.trans val.symm)) p))⟩
  · rintro ⟨u,h,-⟩ σ x
    change _ = f at h
    subst f
    exact ((gen σ).act_map u.map x).symm


omit [Algebra.IsAlgebraic k Ω] in
lemma act_pow (a : Sheets A) (σ : Gal(Ω/k)) (n : ℕ) (x : A (pt k Ω)) :
    (gen (σ ^ n)).act a x = ((gen σ).act a)^[n] x := by
  induction n with
  | zero => rw [pow_zero, gen_one, Site.Gen.id_act]; rfl
  | succ n ih =>
    rw [pow_succ', gen_mul, Site.Gen.comp_act, ih, Function.iterate_succ_apply']

omit [Algebra.IsAlgebraic k Ω] in
lemma finite_on (u : (site k).ptOver U (pt k Ω)) :
    (Set.range (fun σ : Gal(Ω/k) => (gen σ).on u)).Finite := by
  obtain ⟨F,_,_,_,_,v,i,rfl⟩ := chart_refine u
  have : Finite ((site k).ptOver (chart k F) (pt k Ω)) :=
    Finite.of_surjective mark mark_surjective
  exact (Set.finite_range ((site k).map i (pt k Ω))).subset (by
    rintro _ ⟨σ,rfl⟩
    beta_reduce
    rw [Site.Gen.nat]; exact Set.mem_range_self _)

omit [Algebra.IsAlgebraic k Ω] in
lemma finite_act (a : Sheets A) (x : A (pt k Ω)) :
    (Set.range (fun σ : Gal(Ω/k) => (gen σ).act a x)).Finite := by
  obtain ⟨Z,u,s,hs,rfl⟩ := a.exists_good x
  simp_rw [Site.Gen.act_good _ hs]
  simpa only [← Set.range_comp, Function.comp_def] using (finite_on u).image (s (pt k Ω))

omit [Algebra.IsAlgebraic k Ω] in
lemma periodic (a : Sheets A) (σ : Gal(Ω/k)) (x : A (pt k Ω)) :
    ∃ n : ℕ, 0 < n ∧ ((gen σ).act a)^[n] x = x := by
  let f := fun τ : Gal(Ω/k) => (gen τ).act a x
  have : Finite (Set.range f) := finite_act a x
  obtain ⟨m,n,h,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => Set.rangeFactorization f (σ ^ n))
  have eq : ((gen σ).act a)^[m] x = ((gen σ).act a)^[n] x := by
    rw [← act_pow, ← act_pow]; exact congrArg Subtype.val e
  have inj := ((all_iso (gen σ)).act_bijective a).injective
  obtain lt|lt := lt_or_gt_of_ne h
  · exact ⟨_,Nat.sub_pos_of_lt lt,Function.iterate_cancel inj eq.symm⟩
  · exact ⟨_,Nat.sub_pos_of_lt lt,Function.iterate_cancel inj eq⟩

lemma sections_dense (a : Sheets A) {σ : Gal(Ω/k)} (h : DenseRange (fun n : ℕ => σ ^ n))
    (x : A (pt k Ω)) :
    (gen σ).act a x = x ↔ ∃! s : a.Sections, s (pt k Ω) () = x := by
  rw [← sections]
  refine ⟨fun hx τ => ?_, fun hx => hx _⟩
  refine h.induction_on τ ((lc a x).isClosed_fiber x) (fun n => ?_)
  rw [act_pow]
  exact Function.IsFixedPt.iterate hx n

omit [Algebra.IsAlgebraic k Ω] in
lemma sections_ext {a : Sheets A} {s t : a.Sections} (h : s (pt k Ω) () = t (pt k Ω) ()) :
    s = t := by
  ext p
  exact ((path Ω p).act_global s.isGlobal).symm.trans
    ((congrArg _ h).trans ((path Ω p).act_global t.isGlobal))

omit [Algebra.IsAlgebraic k Ω] in
lemma hom_ext {M : AbSh (site k)} {N : AbSh (site k)} {u v : M.Hom N}
    (h : u.app (pt k Ω) = v.app (pt k Ω)) : u = v :=
  AbSh.Hom.ext (funext fun p => AddMonoidHom.ext (eq (Ω := Ω) _ _ u.map v.map (congrArg _ h) p))

end

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge.Gen
