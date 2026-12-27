module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Projective
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Affine fibers and exact bundles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X : QP ℚ} {F G H : Fabric X} {x : X.space.All} {c : X.space.AffChart}
variable {W : Type} [AddCommGroup W] [Module ℂ W]

private def ReadsOn (t : F.Raw → W) (hx : x ∈ c.region) (p : F.Sect c →ₛₗ[c.lift hx] W) :
    Prop :=
  ∀ ⦃v⦄, F.Valid v x → ∀ (s : F.Sect c) a, s.val = c.value a • v →
    c.value a x • t v = p s

private theorem exists_readsOn (h : F.Quasi) (hx : x ∈ c.region) (p : F.Sect c →ₛₗ[c.lift hx] W) :
    ∃ t, ReadsOn t hx p := by
  classical
  choose a ha s _ e using fun (v : F.Raw) (hv : F.Valid v x) ↦ h.absorb hx hv
  refine ⟨fun v ↦ if hv : F.Valid v x then (c.value (a v hv) x)⁻¹ • p (s v hv) else 0, ?_⟩
  intro v hv t b r
  have k : b • s v hv = a v hv • t := Sect.val_injective (by
    rw [Sect.val_smul,Sect.val_smul,e,r,smul_comm])
  simp only [_root_.dite_eq_left hv]
  rw [smul_comm,c.value_eq hx b,←p.map_smulₛₗ,k,p.map_smulₛₗ,
    ←c.value_eq hx, inv_smul_smul₀ (ha v hv)]

private theorem reads_of_readsOn (h : F.Quasi) {hx : x ∈ c.region}
    {p : F.Sect c →ₛₗ[c.lift hx] W} {t} (k : ReadsOn t hx p) :
    F.Reads x t := by
  have clear {v} (hv : F.Valid v x) (s : F.Sect c) (b a)
      (e : s.val = c.value a • v) :
      (c.value b x * c.value a x) • t v = p (b • s) :=
    by rw [mul_smul,k hv s a e,p.map_smulₛₗ,← c.value_eq hx]
  constructor
  · intro v w hv e
    obtain ⟨a,ha,s,_,r⟩ := h.absorb hx hv
    obtain ⟨b,hb,H⟩ := bump hx e
    apply smul_right_injective W (mul_ne_zero hb ha)
    dsimp only
    rw [clear hv s _ _ r, ←Pi.mul_apply, ←c.value_mul]
    refine (k (F.cong hv e) (b • s) (b*a) ?_).symm
    rw [Sect.val_smul,r,c.value_mul,mul_smul]
    funext y
    by_cases hy : c.value b y = 0
    · simp [hy]
    · simp [H y hy]
  · intro v w hv hw
    obtain ⟨a,ha,s,_,r⟩ := h.absorb hx hv
    obtain ⟨b,hb,z,_,e⟩ := h.absorb hx hw
    apply smul_right_injective W (mul_ne_zero hb ha)
    dsimp only
    rw [smul_add,clear hv s _ _ r,mul_comm,clear hw z _ _ e,←Pi.mul_apply,← c.value_mul,
      ←map_add]
    refine k (F.add hv hw) _ _ ?_
    rw [Sect.val_add,Sect.val_smul,Sect.val_smul,r,e,c.value_mul,mul_smul,
      smul_add,smul_add,smul_comm _ _ v]
  · intro f v hf hv
    obtain ⟨a,ha,s,_,r⟩ := h.absorb hx hv
    obtain ⟨b,d,hb,e⟩ := denom hx hf
    apply smul_right_injective W (mul_ne_zero ha hb)
    dsimp only
    rw [←mul_smul,mul_assoc,←Pi.mul_apply (c.value b) f x,e,mul_comm _ (c.value d x),
      clear hv s _ _ r, ←Pi.mul_apply, ←c.value_mul]
    refine k (F.smul hf hv) _ _ ?_
    rw [Sect.val_smul,r,←mul_smul,c.value_mul,←mul_smul,mul_assoc,e,mul_comm]

theorem Quasi.lift_shine (h : F.Quasi) (hx : x ∈ c.region)
    (p : F.Sect c →ₛₗ[c.lift hx] W) :
    ∃ f : F.polish.fiber x →ₗ[ℂ] W, ∀ s : F.Sect c, f (F.shine s.val x) = p s := by
  obtain ⟨_,k⟩ := exists_readsOn h hx p
  refine ⟨specialize (reads_of_readsOn h k),fun s ↦ ?_⟩
  rw [specialize_shine _ (s.valid hx)]
  simpa only [c.value_one hx,one_smul] using k (s.valid hx) s 1
    (congrArg Sect.val (one_smul c.S s).symm)

/-- Existence in the fiber base-change property. -/
theorem Ribbon.lift (h : F.Ribbon) (hx : x ∈ c.region)
    (p : F.Sect c →ₛₗ[c.lift hx] W) :
    ∃ f : F.fiber x →ₗ[ℂ] W, ∀ s : F.Sect c, f (s.val x) = p s := by
  obtain ⟨f,k⟩ := h.pack.co.quasi.lift_shine hx p
  let e := LinearEquiv.ofBijective _ (h.glean x)
  refine ⟨f ∘ₗ e.symm.toLinearMap,fun s ↦ ?_⟩
  change f (e.symm _) = _
  rw [show s.val x = e (F.shine s.val x) from (F.glean_shine (s.valid hx)).symm,
    e.symm_apply_apply,k]

theorem Ribbon.sect_span (h : F.Ribbon) (hx : x ∈ c.region) (M : Submodule ℂ (F.fiber x))
    (k : ∀ s : F.Sect c, s.val x ∈ M) : M = ⊤ := by
  refine h.span M fun v hv ↦ ?_
  obtain ⟨s,a,_,e⟩ := h.pack.co.quasi.repr hx hv
  rw [←e.self_of_nhds]
  exact M.smul_mem _ (k s)

theorem Ribbon.sect_ext (h : F.Ribbon) (hx : x ∈ c.region)
    {f g : F.fiber x →ₗ[ℂ] W}
    (k : ∀ s : F.Sect c, f (s.val x) = g (s.val x)) : f = g :=
  have e := h.sect_span hx (LinearMap.eqLocus f g) k
  LinearMap.ext fun v ↦ show v ∈ LinearMap.eqLocus f g from e.symm ▸ Submodule.mem_top

theorem Ribbon.extend (h : F.Ribbon) (hx : x ∈ c.region)
    (p : F.Sect c →ₗ[c.S] G.Sect c) :
    ∃ f : F.fiber x →ₗ[ℂ] G.fiber x, ∀ s : F.Sect c, f (s.val x) = (p s).val x :=
  h.lift hx (Sect.eval hx ∘ₛₗ p)

private theorem tot (c : X.space.AffChart) {A : Type} [AddCommGroup A] [Module c.S A]
    [Module.Finite c.S A] (M : Submodule c.S A)
    (h : ∀ x (hx : x ∈ c.region) (p : A →ₛₗ[c.lift hx] ℂ), (∀ s ∈ M, p s = 0) → ∀ s, p s = 0) :
    M = ⊤ := by
  obtain e|⟨m,hm,k⟩ := eq_top_or_exists_le_coatom M
  · exact e
  obtain ⟨I,hi,⟨E⟩⟩ := isSimpleModule_iff_quot_maximal.mp
    (isSimpleModule_iff_isCoatom.mpr hm)
  have := c.goodBase
  obtain ⟨i,r⟩ := GoodBase.exists_ker I
  have hx := c.allPoint_mem i
  let l : c.S →ₛₗ[c.lift hx] ℂ := {
    toFun := i
    map_add' := map_add i
    map_smul' a b := by
      rw [smul_eq_mul,smul_eq_mul,map_mul,←c.value_eq hx,c.value_allPoint]
  }
  let j := I.liftQ l (fun _ ha ↦ (r.symm ▸ ha : _ ∈ RingHom.ker i))
  let p := j ∘ₛₗ (E.toLinearMap ∘ₗ m.mkQ)
  obtain ⟨s,es⟩ := m.mkQ_surjective (E.symm (I.mkQ 1))
  have z := h _ hx p (fun a ha ↦ by
    change j (E (m.mkQ a)) = _
    rw [show m.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (k ha), map_zero,map_zero]) s
  change j (E (m.mkQ s)) = _ at z
  rw [es,E.apply_symm_apply] at z
  exact (one_ne_zero ((map_one i).symm.trans z)).elim

variable {f : F ⟶ G} {g : G ⟶ H}

theorem Thick.surj (h : Thick f) (k : G.Ribbon) (x) : Function.Surjective (f.atPt x) := by
  rw [←LinearMap.range_eq_top]
  refine k.span _ fun _ hv ↦ ?_
  obtain ⟨v,_,e⟩ := h hv
  exact ⟨_,e.self_of_nhds⟩

theorem thick_of_surj (a : F.Ribbon) (b : G.Ribbon)
    (h : ∀ x, Function.Surjective (f.atPt x)) : Thick f := by
  refine thick_of_sect b.pack.co.quasi fun x ↦ ?_
  obtain ⟨c,hx,_⟩ := AffChart.exists_region (x := x) (P := fun _ ↦ True) (by simp)
  have := b.pack.co.finite c
  refine ⟨c,hx,LinearMap.range_eq_top.mp (tot c _ ?_)⟩
  intro y hy p hp t
  obtain ⟨q,e⟩ := b.lift hy p
  have z : q ∘ₗ f.atPt y = 0 :=
    a.sect_ext hy (fun s ↦ (e (f.sect c s)).trans (hp _ ⟨s,rfl⟩))
  obtain ⟨v,r⟩ := h y (t.val y)
  rw [←e,←r]
  exact DFunLike.congr_fun z v

theorem Ribbon.iso_of_bijective (a : F.Ribbon) (b : G.Ribbon)
    (h : ∀ x, Function.Bijective (f.atPt x)) : IsIso f :=
  (thick_of_surj a b (fun x ↦ (h x).2)).iso h

theorem Short.point (s : Short f g) (a : F.Ribbon) (b : G.Ribbon) (k : H.Ribbon) (x) :
    SES (f.atPt x) (g.atPt x) := by
  obtain ⟨c,hx,_⟩ := AffChart.exists_region (x := x) (P := fun _ ↦ True) (by simp)
  have := k.pack.projective c
  obtain ⟨r,u,hr,_,e⟩ := (s.sect b.pack.co.quasi c).splitting
  obtain ⟨R,eR⟩ := b.extend hx r
  obtain ⟨U,eU⟩ := k.extend hx u
  have i : R ∘ₗ f.atPt x = LinearMap.id :=
    a.sect_ext hx fun v ↦ (eR (f.sect c v)).trans (congrArg (fun s ↦ s.val x) (hr v))
  have j : (f.atPt x ∘ₗ R) + (U ∘ₗ g.atPt x) = LinearMap.id := by
    refine b.sect_ext hx fun v ↦ ?_
    change f.atPt x (R _) + U ((g.sect c v).val x) = _
    rw [eR,eU]
    exact congrArg (fun s ↦ s.val x) (e v)
  have z : g.atPt x ∘ₗ f.atPt x = 0 :=
    a.sect_ext hx fun v ↦ s.cancel (v.valid hx)
  refine ⟨Function.LeftInverse.injective (g := R) (DFunLike.congr_fun i),
    s.thick.surj k x, fun w ↦ ⟨fun hw ↦ ⟨R w,?_⟩, ?_⟩⟩
  · simpa [hw] using DFunLike.congr_fun j w
  · rintro ⟨v,rfl⟩
    exact DFunLike.congr_fun z v

theorem thin_of_inj (h : ∀ x, Function.Injective (f.atPt x)) : Thin f :=
  fun _ _ _ e ↦ e.mono fun y k ↦ h y (k.trans (map_zero _).symm)

theorem short_of_point (a : F.Ribbon) (b : G.Ribbon) (k : H.Ribbon)
    (h : ∀ x, SES (f.atPt x) (g.atPt x)) : Short f g := by
  have s := (thick_of_surj b k (fun x ↦ (h x).surj)).short
  let l : F ⟶ ker g :=
    ⟨f.atPt,fun hv ↦ ⟨f.valid hv, .of_forall fun x ↦ (h x).cancel _⟩⟩
  let u := rise a l
  let v := (ker g).glean ≫ inc g
  have e : u ≫ v = f := (Category.assoc ..).symm.trans (by rw [show u ≫ _ = l from rise_glean a l]; rfl)
  have r := (s.pack b.pack k.pack).ribbon
  have t : Short v g := (clean_short (ker g).clean_glean clean_id clean_id (by rfl) (by rfl)).mpr s
  have i (x) : v.atPt x ∘ₗ u.atPt x = f.atPt x := congrArg (fun w ↦ w.atPt x) e
  have cu : Clean u := by
    refine ⟨thin_of_inj (fun x _ _ e' ↦ (h x).inj ?_), thick_of_surj a r (fun x w ↦ ?_)⟩
    · rw [←i,LinearMap.comp_apply,LinearMap.comp_apply,e']
    · have z := t.point r b k x
      obtain ⟨p,hp⟩ := ((h x).exact _).mp (z.cancel w)
      rw [←i] at hp
      exact ⟨p, z.inj hp⟩
  exact (clean_short cu clean_id clean_id (by exact e.symm) (by rfl)).mpr t

theorem Short.ribbon_pull {Z : QP ℚ} (s : Short f g)
    (a : F.Ribbon) (b : G.Ribbon) (k : H.Ribbon) (u : Z ⟶ X) :
    Short (f.pull u) (g.pull u) :=
  short_of_point (a.pull u) (b.pull u) (k.pull u) (fun _ ↦ s.point a b k _)

theorem Ribbon.sect_map_injective (a : F.Ribbon) (hc : ∀ x, x ∈ c.region) :
    Function.Injective (fun f : F ⟶ G ↦ f.sect c) :=
  fun _ _ e ↦ Hom.ext (funext fun x ↦ a.sect_ext (hc x)
    (fun s ↦ congrArg (fun t ↦ t.val x) (DFunLike.congr_fun e s)))

theorem Ribbon.sect_map (a : F.Ribbon) (hc : ∀ x, x ∈ c.region) :
    Function.Bijective (fun f : F ⟶ G ↦ f.sect c) := by
  refine ⟨a.sect_map_injective hc,fun p ↦ ?_⟩
  choose t e using fun x ↦ a.extend (hc x) p
  let f : F ⟶ G := ⟨t,by
    intro v x hv
    obtain ⟨s,r,hr,k⟩ := a.pack.co.quasi.repr (hc x) hv
    refine G.cong (G.smul hr ((p s).valid (hc x))) ?_
    filter_upwards [k] with y hy
    rw [Pi.smul_apply',←e,←map_smul,hy]⟩
  exact ⟨f,LinearMap.ext fun s ↦ Sect.ext (fun x _ ↦ e x s)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
