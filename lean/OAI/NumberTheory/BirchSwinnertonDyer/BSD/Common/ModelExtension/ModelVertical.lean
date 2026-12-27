module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.ModelBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.Vertical

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false

namespace ModelExtension

open LineBundle AlgebraicGeometry CategoryTheory

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

lemma pid_frame (L : LineMod R) : Nonempty L.Frame := by
  have : Module.Free R L := by infer_instance
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp this
  exact ⟨.ofEquiv e.symm⟩

/-- Vanishing of a section in this vertical bundle propagates on special fibres. -/
def Flush (G : GS R) (p : G.space.Pics) : Prop :=
  ∀ (L : LineBundle G.space), L.cl = p →
    ∀ s : L.Section, s.app (0 : G.pt (RingHom.id R)) ≠ 0 →
      ∀ {π : R}, Prime π → ∀ {k : Type} [Field k] {f : R →+* k}, f π = 0 →
        s.app (0 : G.pt f) = 0 → ∀ x : G.pt f, s.app x = 0

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
variable (G : GS R) [G.IsSmooth] [(G.bc (algebraMap R K)).IsAV]
variable {L : LineBundle G.space}

local notation "a" => algebraMap R K
local notation "o" => (0 : G.pt (RingHom.id R))

lemma anchor [G.FiniteType] (h : G.space.bcCls a L.cl = 0) :
    ∃ s : L.Section, s.app o ≠ 0 := by
  obtain ⟨d⟩ := (L.bc a).cl_eq_zero.mp h
  obtain ⟨r,ne,s,e⟩ := section_clear K G L d.frameSection
  let z : (G.space.bc a).pt (.id K) := G.map a rfl o
  have hn := (((L.bc a).fiber z).isFrame_field _).mp (d.frameSection_isFrame.app z)
  refine ⟨s,fun hz => ?_⟩
  have : (s.bc a).app z = 0 :=
    (s.naturality a rfl rfl (x := o)).symm.trans (by rw [hz,map_zero])
  rw [e] at this
  change a r • d.frameSection.app z = 0 at this
  exact smul_ne_zero ((IsFractionRing.injective R K).ne ne |>.trans_eq (map_zero _)) hn this

include K in
lemma pair_eq (s : L.Section) (t : (L⁻¹).Section)
    {S : Type} [CommRing S] {f : R →+* S} (x : G.pt f) :
    L.pair x (t.app _) (s.app _) = f (L.pair o (t.app _) (s.app _)) := by
  obtain ⟨u,hu⟩ := G.space.exists_func (fun x => L.pair x (t.app _) (s.app _))
    (fun i h x => by rw [← L.pair_map i h rfl,t.naturality,s.naturality])
  have eu : u = algebraMap R _ (L.pair o (t.app _) (s.app _)) :=
    origin K G (by rw [hu, Sch.eval_algebraMap]; rfl)
  rw [← hu,eu,Sch.eval_algebraMap]

include K in
omit [G.IsSmooth] [(G.bc (algebraMap R K)).IsAV] [IsPrincipalIdealRing R] in
lemma ff_ne [AlgebraicGeometry.IsIntegral G.space.scheme.left] {π : R} (hp : Prime π) :
    algebraMap R G.space.ff π ≠ 0 := by
  obtain ⟨w,e,_⟩ := (center K G).some
  have : a π ≠ 0 := (IsFractionRing.injective R K).ne hp.ne_zero |>.trans_eq (map_zero _)
  rw [e]
  exact (map_ne_zero w).mpr this

omit [IsDomain R] [IsPrincipalIdealRing R]
  [G.IsSmooth] [(G.bc (algebraMap R K)).IsAV] in
lemma anchor_map (e : (L.fiber o).Frame) (s : L.Section)
    {S : Type} [CommRing S] {f : R →+* S} :
    s.app (0 : G.pt f) = 0 ↔ f (e.coord (s.app o)) = 0 := by
  rw [(L.map f rfl (map_zero (G.map f rfl))).coord,s.naturality,
    map_eq_zero_iff _ (LinearEquiv.injective _)]

variable [G.FiniteType]

private lemma normalize (e : (L.fiber o).Frame)
    (h : G.space.bcCls a L.cl = 0) (hf : Flush G L.cl) :
    ∃ s : L.Section, s.app o = e.val := by
  have := integral K G
  suffices ∀ r : R, r ≠ 0 → ∀ t : L.Section, e.coord (t.app o) = r →
      ∃ s : L.Section, s.app o = e.val by
    obtain ⟨t,ht⟩ := anchor K G h
    exact this _ ((map_ne_zero_iff _ e.coord.injective).mpr ht) t rfl
  intro r
  induction r using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu =>
    intro _ t ht
    refine ⟨(↑(hu.unit⁻¹) : R) • t, e.coord.injective ?_⟩
    change e.coord (_ • t.app o) = _
    rw [map_smul,ht,e.coord_val]
    exact hu.unit.inv_val
  | mul r π hr hp ih =>
    intro ne t ht
    have nt : t.app o ≠ 0 := fun z => ne (by rw [← ht,z,map_zero])
    obtain ⟨s,rfl⟩ := vertical_divisible hp.prime (ff_ne K G hp.prime) t
      (fun {_} _ {_} hz => hf L rfl t nt hp.prime hz
        ((anchor_map G e t).mpr (by rw [ht,map_mul,hz,zero_mul])))
    refine ih hr s (mul_left_cancel₀ hp.ne_zero ?_)
    rw [← ht, ← smul_eq_mul, ← map_smul]
    rfl

lemma kernel_test (p : G.space.Pics) (h : G.space.bcCls a p = 0)
    (hf : Flush G p) (hf' : Flush G (-p)) :
    p = 0 := by
  induction p using Sch.Pics.induction with
  | _ L =>
    obtain ⟨e⟩ := pid_frame (L.fiber o)
    obtain ⟨s,hs⟩ := normalize K G e h hf
    obtain ⟨t,ht⟩ := normalize K G (L := L⁻¹) e.dual
      (by rw [cl_inv,map_neg,h,neg_zero]) (by rw [cl_inv]; exact hf')
    suffices s.IsFrame from this.trivialize.cl
    rw [Section.isFrame_iff]
    intro S _ f x
    have ep := pair_eq K G s t x
    rw [hs,ht] at ep
    have v : L.pair x (t.app _) (s.app _) = 1 :=
      ep.trans ((congrArg f e.coord_val).trans (map_one f))
    exact ((L.fiber x).isFrame_iff_exists _).mpr (LineMod.Frame.of_pair v)

omit [IsPrincipalIdealRing R] in
private lemma ctx_pair_ne {M : LineMod R} (e : M.Frame)
    {x : M} {y : (M⁻¹).carrier} (hx : x ≠ 0) (hy : y ≠ 0) : M.pair y x ≠ 0 := by
  rw [← e.coord_smul_val x, map_smul, ← e.dual_coord]
  exact mul_ne_zero ((map_ne_zero_iff _ e.coord.injective).mpr hx)
    ((map_ne_zero_iff _ e.dual.coord.injective).mpr hy)

lemma travels (h : G.space.bcCls a L.cl = 0)
    {π : R} (hp : Prime π) (s : L.Section) (hs : s.app o ≠ 0)
    {k : Type} [Field k] {f : R →+* k} (hf : f π = 0)
    {Y : Sch k} [AlgebraicGeometry.IsIntegral Y.scheme.left]
    (u : Y ⟶ G.space.bc f) (y z : Y.pt (.id k))
    (he : s.app (f := f) (u.app _ y) = 0) :
    s.app (f := f) (u.app _ z) = 0 := by
  obtain ⟨t,ht⟩ := anchor K G (L := L⁻¹) (by rw [cl_inv,map_neg,h,neg_zero])
  have := integral K G
  obtain ⟨e⟩ := pid_frame (L.fiber o)
  exact spread hp (ff_ne K G hp) s t (ctx_pair_ne e hs ht)
    (fun _ => pair_eq K G s t _) hf u y he z

lemma connected_injective [G.GeomConnected] :
    Function.Injective (G.space.bcCls a) := by
  have v (p) (h : G.space.bcCls a p = 0) : Flush G p := by
    rintro L rfl s hs π hp k _ f hf e x
    have : AlgebraicGeometry.IsIntegral (G.space.bc f).scheme.left :=
      (G.bc f).integral_of_smooth_conn
    exact travels K G h hp s hs hf (𝟙 _) (0 : G.pt f) x e
  rw [injective_iff_map_eq_zero]
  intro p hp
  exact kernel_test K G p hp (v p hp) (v _ (by rw [map_neg,hp,neg_zero]))

lemma anchor_unique (h : G.space.bcCls a L.cl = 0) (s t : L.Section)
    (e : s.app o = t.app o) : s = t := by
  obtain ⟨u,hu⟩ := anchor K G (L := L⁻¹) (by rw [cl_inv,map_neg,h,neg_zero])
  have := integral K G
  by_contra hne
  have us : u ≠ 0 := by rintro rfl; exact hu rfl
  let z := s - t
  have hz : z.app o = 0 := sub_eq_zero.mpr e
  exact ctx_pair_ne Classical.ofNonempty (Section.eta_ne_zero (s := z) (sub_ne_zero.mpr hne))
    (Section.eta_ne_zero us) ((pair_eq K G z u _).trans (by rw [hz,map_zero,map_zero]))

omit [IsDomain R] [IsPrincipalIdealRing R] [G.IsSmooth] [G.FiniteType]
  [(G.bc (algebraMap R K)).IsAV] in
private lemma doubled_origin (s : L.Section) (e : (L.fiber o).Frame)
    {x} (he : x = o)
    (i : ((L.fiber o) * (L.fiber o)).carrier ≃ₗ[R] (L.fiber x)) :
    ∃ b : R, i ((s.mul s).app o) = (e.coord (s.app o) * b) • s.app x := by
  subst x
  let v := e.mul e
  have h : v.coord ((s.mul s).app o) = e.coord (s.app o) * e.coord (s.app o) :=
    LineMod.Frame.coord_mul ..
  refine ⟨e.coord (i v.val), e.coord.injective ?_⟩
  rw [← v.coord_smul_val ((s.mul s).app o), h,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

private lemma flush_double (u : G ⟶ G) (p : G.space.Pics) (h : G.space.bcCls a p = 0)
    (hp : u.space.pullCls p = p + p) : Flush G p := by
  rintro L rfl s _ π _ k _ f _ he x
  have : (L*L).cl = (L.pull u.space).cl := by rw [cl_mul,cl_pull,hp]
  obtain ⟨d⟩ := cl_eq.mp this
  obtain ⟨e⟩ := pid_frame (L.fiber o)
  obtain ⟨b,hb⟩ := doubled_origin G s e (map_zero (u.app _)) (d.app o)
  have eq : d.sections (s.mul s) =
      (e.coord (s.app o) * b) • (s.pull u.space) :=
    anchor_unique K G (by rw [cl_pull,hp,map_add,h,add_zero]) _ _ hb
  have v : (s.mul s).app x = 0 := by
    apply (d.app x).injective
    rw [map_zero]
    change (d.sections (s.mul s)).app x = 0
    rw [eq]
    change f _ • _ = _
    rw [map_mul, (anchor_map G e s).mp he, zero_mul,zero_smul]
  let w : (L.fiber x).Frame := Classical.ofNonempty
  apply w.coord.injective
  rw [map_zero,← mul_self_eq_zero]
  exact (w.coord_mul w _ _).symm.trans ((congrArg (w.mul w).coord v).trans (map_zero _))

lemma doubled (u : G ⟶ G) (p : G.space.Pics) (h : G.space.bcCls a p = 0)
    (hp : u.space.pullCls p = p + p) : p = 0 :=
  kernel_test K G p h (flush_double K G u p h hp)
    (flush_double K G u _ (by rw [map_neg,h,neg_zero]) (by rw [map_neg,hp,neg_add]))

include K in
private lemma trivial_zero (h : L.cl = 0) (s : L.Section)
    {S : Type} [CommRing S] {f : R →+* S} (he : s.app (0 : G.pt f) = 0)
    (x : G.pt f) : s.app x = 0 := by
  obtain ⟨d⟩ := L.cl_eq_zero.mp h
  let e : (L.fiber o).Frame :=
    ⟨_, d.frameSection_isFrame.app o⟩
  have eq : e.coord (s.app o) • d.frameSection = s :=
    anchor_unique K G (by rw [h,map_zero]) _ _ (e.coord_smul_val _)
  rw [← eq]
  change f _ • _ = 0
  rw [(anchor_map G e s).mp he,zero_smul]

variable (H : GS R) [H.IsSmooth] [H.FiniteType] [(H.bc (algebraMap R K)).IsAV]
  [H.GeomConnected]
open GS.Var

private lemma flush_axis (p : (G.space.prod H.space).Pics)
    (h : (G.space.prod H.space).bcCls a p = 0)
    (hp : pairCls (gen G) 0 p = 0) : Flush (G.prod H) p := by
  have := prod_av K G H
  rintro M rfl s hs π hπ k _ f hf e ⟨x,y⟩
  have sx : s.app (x,0) = 0 := by
    apply trivial_zero K G _ (s.pull (pair (gen G) 0)) e x
    exact (M.cl_pull ..).trans hp
  let U : (H.bc f).space ⟶ (G.prod H).space.bc f :=
    pair (G := G.bc f) (GS.Var.const x) (gen (H.bc f))
  have ez (z : H.pt f) : U.app (.id k) z = (x,z) :=
    congrArg (fun b => (b,z)) (G.map_id x)
  have := (H.bc f).integral_of_smooth_conn
  have t := travels K (G.prod H) h hπ s hs hf U (0 : H.pt f) y
  rw [ez,ez] at t
  exact t sx

lemma axis (p : (G.space.prod H.space).Pics)
    (h : (G.space.prod H.space).bcCls a p = 0)
    (hp : pairCls (gen G) 0 p = 0) : p = 0 := by
  have := prod_av K G H
  exact kernel_test K (G.prod H) p h (flush_axis K G H p h hp)
    (flush_axis K G H (-p) (by rw [map_neg,h,neg_zero]) (by rw [map_neg,hp,neg_zero]))

end ModelExtension
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
