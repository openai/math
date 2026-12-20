module
public import OAI.NumberTheory.BSD.AG.QC.Square
public import OAI.NumberTheory.BSD.AG.Space.OpenMap

/-!
# Open restrictions and locality
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Sh

open Filter Topology

variable {X Y Z : Space} {M : Sh X} {N : Sh Y} {f : Hom Y X}

namespace Map
variable {φ : Map f M N}

theorem IsPull.bijective (h : φ.IsPull) (hf : f.IsOpenImmersion) : φ.Bijective :=
  (isPull_iff_bijective hf.bijective_germ).mp h

theorem Injective.reg_iff_open (h : φ.Injective) (hf : f.IsOpenImmersion)
    (y) (s) : N.RegAt y (φ.act s) ↔ M.RegAt (f.point y) s := by
  refine ⟨fun hs => ?_, fun hs => φ.reg_act hs⟩
  obtain ⟨t, ht, e⟩ := M.repr (s (f.point y))
  apply ht.congr
  rw [← hf.map_nhds, eventually_map]
  exact ((φ.reg_act ht).determines hs (congrArg (φ.app y) e)).mono fun z e => h z e

theorem IsPull.reg_iff (h : φ.IsPull) (hf : f.IsOpenImmersion) (y) (s) :
    N.RegAt y (φ.act s) ↔ M.RegAt (f.point y) s :=
  (h.bijective hf).1.reg_iff_open hf y s

theorem Surjective.act (h : φ.Surjective) (hf : Function.Injective f.point) :
    Function.Surjective φ.act := by
  intro t
  have H (y) : ∃ s : M.Raw, φ.app y (s (f.point y)) = t y := by
    obtain ⟨a, ha⟩ := h y (t y)
    obtain ⟨s, -, rfl⟩ := M.repr a
    exact ⟨s, ha⟩
  choose s hs using H
  obtain ⟨u, hu⟩ := hf.surjective_comp_right s
  refine ⟨fun x => u x x, funext fun y => ?_⟩
  have e : u (f.point y) = s y := congrFun hu y
  rw [act_apply, e, hs]

theorem IsPull.act_surjective (h : φ.IsPull) (hf : f.IsOpenImmersion) :
    Function.Surjective φ.act :=
  (h.bijective hf).2.act hf.injective_point

theorem above_open (hf : f.IsOpenImmersion) (y) :
    above f (f.point y) = 𝓝 y := by
  rw [above, ← hf.map_nhds]
  exact comap_map hf.injective_point

/-- Pointwise version of IsPush. -/
structure IsPushAt (φ : Map f M N) (x : Point X) : Prop where
  inj {s t} : M.RegAt x s → M.RegAt x t →
    (∀ᶠ y in above f x, φ.act s y = φ.act t y) →
    s x = t x
  surj {t} : (∀ᶠ y in above f x, N.RegAt y t) →
    ∃ s, M.RegAt x s ∧ ∀ᶠ y in above f x, φ.act s y = t y

theorem isPush_iff : φ.IsPush ↔ ∀ x, φ.IsPushAt x :=
  ⟨fun h _ => ⟨h.inj, h.surj⟩, fun h => ⟨fun {x} => (h x).inj, fun {x} => (h x).surj⟩⟩

theorem isPushAt_open_iff (hf : f.IsOpenImmersion) (y) :
    φ.IsPushAt (f.point y) ↔ Function.Bijective (φ.app y) := by
  constructor
  · intro h
    constructor
    · intro a b e
      obtain ⟨s, hs, rfl⟩ := M.repr a
      obtain ⟨t, ht, rfl⟩ := M.repr b
      apply h.inj hs ht
      rw [above_open hf]
      exact (φ.reg_act hs).determines (φ.reg_act ht) e
    · intro b
      obtain ⟨t, ht, rfl⟩ := N.repr b
      obtain ⟨s, -, e⟩ := h.surj (t := t) (by rw [above_open hf]; exact ht.spread)
      rw [above_open hf] at e
      exact ⟨_, e.self_of_nhds⟩

  · intro h
    constructor
    · intro s t _ _
      rw [above_open hf]
      exact fun e => h.1 e.self_of_nhds
    · intro t
      rw [above_open hf]
      intro ht
      obtain ⟨a, e⟩ := h.2 (t y)
      obtain ⟨s, hs, rfl⟩ := M.repr a
      exact ⟨s, hs, (φ.reg_act hs).determines ht.self_of_nhds e⟩

theorem IsPush.isPull_open (h : φ.IsPush) (hf : f.IsOpenImmersion) :
    φ.IsPull := fun y =>
  (BC.iff_bijective (hf.bijective_germ y)).mpr
    ((isPushAt_open_iff hf y).mp (isPush_iff.mp h _))

theorem IsPull.isPush_iso (h : φ.IsPull) (hf : f.IsIso) : φ.IsPush := by
  rw [isPush_iff]
  intro x
  obtain ⟨y, rfl⟩ := hf.surjective_point x
  exact (isPushAt_open_iff hf.isOpenImmersion y).mpr ((h.bijective hf.isOpenImmersion).app y)

section cart

variable {X' Y' : Space} {M' : Sh X'} {N' : Sh Y'}
variable {g : Hom Y' X'} {i : Hom X' X} {j : Hom Y' Y}

theorem above_base_open (c : Cart j g f i) (hi : i.IsOpenImmersion)
    (x) (P : Point Y → Prop) :
    (∀ᶠ y in above f (i.point x), P y) ↔ ∀ᶠ y in above g x, P (j.point y) := by
  have e (y) : f.point (j.point y) = i.point (g.point y) :=
    congrArg (fun k => k.point y) c.comm
  constructor
  · rintro ⟨U, hU, h⟩
    exact ⟨i.point ⁻¹' U, (i.continuous_point.tendsto x) hU,
      fun y hy => h (show f.point (j.point y) ∈ U by rw [e]; exact hy)⟩
  · rintro ⟨U, hU, h⟩
    refine ⟨i.point '' U, ?_, ?_⟩
    · rw [← hi.map_nhds]
      exact image_mem_map hU
    · rintro y ⟨x', hx', e'⟩
      obtain ⟨y, rfl⟩ : y ∈ Set.range j.point := by rw [c.range_point]; exact ⟨x', e'⟩
      obtain rfl : x' = g.point y := hi.injective_point (e'.trans (e y))
      exact h (show g.point y ∈ U from hx')

theorem isPushAt_base_open_iff (c : Cart j g f i) (hi : i.IsOpenImmersion)
    {p : Map i M M'} (hp : p.IsPull) {q : Map j N N'} (hq : q.IsPull)
    {ψ : Map g M' N'} (e : ∀ s, ψ.act (p.act s) = q.act (φ.act s)) (x) :
    φ.IsPushAt (i.point x) ↔ ψ.IsPushAt x := by
  have hj := c.isOpenImmersion hi
  have eg (s t : N.Raw) :
      (∀ᶠ y in above g x, q.act s y = q.act t y) ↔
        ∀ᶠ y in above f (i.point x), s y = t y := by
    rw [above_base_open c hi]
    simp only [act_apply, (hq.bijective hj).1 _ |>.eq_iff]
  have er (s : N.Raw) :
      (∀ᶠ y in above g x, N'.RegAt y (q.act s)) ↔
        ∀ᶠ y in above f (i.point x), N.RegAt y s := by
    rw [above_base_open c hi]
    simp only [hq.reg_iff hj]
  constructor
  · intro h
    constructor
    · intro s t
      obtain ⟨s, rfl⟩ := hp.act_surjective hi s
      obtain ⟨t, rfl⟩ := hp.act_surjective hi t
      rw [hp.reg_iff hi, hp.reg_iff hi, e, e, eg]
      exact fun hs ht he => congrArg (p.app x) (h.inj hs ht he)
    · intro t
      obtain ⟨t, rfl⟩ := hq.act_surjective hj t
      rw [er]
      intro ht
      obtain ⟨s, hs, he⟩ := h.surj ht
      exact ⟨p.act s, p.reg_act hs, by rw [e, eg]; exact he⟩

  · intro h
    constructor
    · intro s t hs ht he
      apply (hp.bijective hi).1 x
      apply h.inj (p.reg_act hs) (p.reg_act ht)
      rw [e, e, eg]
      exact he
    · intro t ht
      obtain ⟨s, hs, he⟩ := h.surj ((er t).mpr ht)
      obtain ⟨s, rfl⟩ := hp.act_surjective hi s
      rw [hp.reg_iff hi] at hs
      rw [e, eg] at he
      exact ⟨s, hs, he⟩

theorem IsPush.base_open (h : φ.IsPush) (c : Cart j g f i) (hi : i.IsOpenImmersion)
    {p : Map i M M'} (hp : p.IsPull) {q : Map j N N'} (hq : q.IsPull)
    {ψ : Map g M' N'} (e : ∀ s, ψ.act (p.act s) = q.act (φ.act s)) :
    ψ.IsPush := isPush_iff.mpr fun x =>
  (isPushAt_base_open_iff c hi hp hq e x).mp (isPush_iff.mp h _)

theorem IsPush.pullSq_open (h : φ.IsPush) (c : Cart j g f i) (hi : i.IsOpenImmersion) :
    (φ.pullSq i j g c.comm).IsPush :=
  h.base_open c hi (M.isPull i) (N.isPull j) (φ.pullSq_act i j g c.comm)

end cart
end Map

/-! ### Locality via open coverage -/

/-- To check QC we may check it on an open cover. -/
theorem qc_local (h : ∀ x, ∃ (Y : Space) (i : Hom Y X), i.IsOpenImmersion ∧
    x ∈ Set.range i.point ∧ ∃ (N : Sh Y) (p : Map i M N), p.IsPull ∧ N.QC) :
    M.QC := by
  intro x
  obtain ⟨Y, i, hi, ⟨y, rfl⟩, N, p, hp, hN⟩ := h x
  obtain ⟨U, hy, hU⟩ := hN y
  refine ⟨⟨_, hi.isOpenMap _ U.isOpen⟩, ⟨y, hy, rfl⟩, ?_⟩
  intro Z f hf K φ hφ
  obtain ⟨g, hg⟩ := hi.exists_lift f (by
    intro R z
    obtain ⟨_, -, e⟩ := hf ⟨R, z⟩
    exact (i.point_mem_range _).mp ⟨_, e⟩)
  subst f
  obtain ⟨v, hv, -⟩ := hp.unique _ φ
  apply hU g _ v ((hp.comp_iff v).mp (hv.symm ▸ hφ))
  intro z
  obtain ⟨y, hy, e⟩ := hf z
  obtain rfl : y = g.point z := hi.injective_point e
  exact hy

theorem IsFrame.of_iso {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : R →+* S}
    {V W : Type*} [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module S W]
    {ι : Type*} {s : ι → V} (u : V →ₛₗ[σ] W) (hσ : Function.Bijective σ)
    (hu : Function.Bijective u) (h : IsFrame S (fun i => u (s i))) :
    IsFrame R s := by
  let e := RingEquiv.ofBijective σ hσ
  let p := Equiv.ofBijective u hu
  have hp (w) : u (p.symm w) = w := p.apply_symm_apply w
  have he (b) : σ (e.symm.toRingHom b) = b := e.apply_symm_apply b
  let g : W →ₛₗ[e.symm.toRingHom] V :=
    { toFun := p.symm
      map_add' := fun a b => hu.1 (by rw [hp, map_add, hp, hp])
      map_smul' := fun b w => hu.1 (by rw [hp, u.map_smulₛₗ, he, hp]) }
  have eg : (fun i => g (u (s i))) = s := funext fun i => p.symm_apply_apply _
  exact eg ▸ (h.bc_iff g).mp ((BC.iff_bijective e.symm.bijective).mpr p.symm.bijective)

theorem locallyFree_local {ι : Type}
    (h : ∀ x, ∃ (Y : Space) (i : Hom Y X), i.IsOpenImmersion ∧
      x ∈ Set.range i.point ∧ ∃ (N : Sh Y) (p : Map i M N), p.IsPull ∧ N.LocallyFree ι) :
    M.LocallyFree ι := by
  intro x
  obtain ⟨Y, i, hi, ⟨y, rfl⟩, N, p, hp, hN⟩ := h x
  obtain ⟨s, hs⟩ := hN y
  choose t ht using fun j => hp.act_surjective hi (s j)
  obtain rfl : (fun j => p.act (t j)) = s := funext ht
  refine ⟨t, ?_⟩
  rw [← hi.map_nhds, eventually_map]
  exact hs.mono fun z hz => ⟨fun j => (hp.reg_iff hi z _).mp (hz.1 j),
    IsFrame.of_iso (p.semi z) (hi.bijective_germ z) ((hp.bijective hi).app z) hz.2⟩

namespace Map

section stalk

variable {L K : Sh X} {L' K' : Sh Y}
variable {p : Map f M N} {q : Map f L L'} {r : Map f K K'}
variable {u : Arrow M L} {v : Arrow L K} {u' : Arrow N L'} {v' : Arrow L' K'}

theorem square_app (e : q.comp u = u'.comp p) (y) (a) :
    q.app y (u.app (f.point y) a) = u'.app y (p.app y a) :=
  congrArg (fun k : Map f M L' => k.app y a) e

theorem injective_app_iff (hp : p.Bijective) (hq : q.Bijective)
    (e : q.comp u = u'.comp p) (y) :
    Function.Injective (u.app (f.point y)) ↔ Function.Injective (u'.app y) := by
  constructor
  · intro h a b
    obtain ⟨a, rfl⟩ := hp.2 y a
    obtain ⟨b, rfl⟩ := hp.2 y b
    rw [← square_app e, ← square_app e]
    exact fun k => congrArg (p.app y) (h (hq.1 y k))
  · intro h a b k
    exact hp.1 y (h (by rw [← square_app e, ← square_app e, k]))

theorem range_app_iff (hp : p.Bijective) (hq : q.Bijective)
    (e : q.comp u = u'.comp p) (y) (b) :
    b ∈ Set.range (u.app (f.point y)) ↔ q.app y b ∈ Set.range (u'.app y) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, (square_app e y a).symm⟩
  · rintro ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := hp.2 y a
    exact ⟨a, hq.1 y ((square_app e y a).trans ha)⟩

theorem surjective_app_iff (hp : p.Bijective) (hq : q.Bijective)
    (e : q.comp u = u'.comp p) (y) :
    Function.Surjective (u.app (f.point y)) ↔ Function.Surjective (u'.app y) :=
  ⟨fun h b => by
    obtain ⟨b, rfl⟩ := hq.2 y b
    exact (range_app_iff hp hq e y b).mp (h b),
   fun h b => (range_app_iff hp hq e y b).mpr (h _)⟩

theorem exact_app_iff (hp : p.Bijective) (hq : q.Bijective) (hr : r.Bijective)
    (e : q.comp u = u'.comp p) (d : r.comp v = v'.comp q) (y) :
    Function.Exact (u.app (f.point y)) (v.app (f.point y)) ↔
    Function.Exact (u'.app y) (v'.app y) := by
  unfold Function.Exact
  refine Iff.trans ?_ (hq.2 y).forall.symm
  apply forall_congr'
  intro b
  rw [range_app_iff hp hq e y b, ← square_app d, ← r.map_zero y, (hr.1 y).eq_iff]

theorem Injective.pull_open (h : u.Injective) (hf : f.IsOpenImmersion) :
    (u.pull f).Injective :=
  fun y => (injective_app_iff ((M.isPull f).bijective hf) ((L.isPull f).bijective hf)
    (u.pull_comp_toPull f).symm y).mp (h _)

theorem Exact.pull_open (h : u.Exact v) (hf : f.IsOpenImmersion) :
    (u.pull f).Exact (v.pull f) :=
  fun y => (exact_app_iff ((M.isPull f).bijective hf) ((L.isPull f).bijective hf)
    ((K.isPull f).bijective hf) (u.pull_comp_toPull f).symm (v.pull_comp_toPull f).symm y).mp
      (h _)

end stalk
end Map

/-! ### Chosen restrict -/

abbrev restrict (M : Sh X) (U : Open X) := M.pull U.incl
abbrev toRestrict (M : Sh X) (U : Open X) := M.toPull U.incl

theorem toRestrict_bijective (M : Sh X) (U : Open X) : (M.toRestrict U).Bijective :=
  (M.isPull _).bijective U.isOpenImmersion_incl

def between (M : Sh X) {U V : Open X} (h : U ≤ V) :
    Map (Open.map h) (M.restrict V) (M.restrict U) :=
  (M.isPull _).desc _ (M.toRestrict U)

theorem between_toRestrict (M : Sh X) {U V : Open X} (h : U ≤ V) :
    (M.between h).comp (M.toRestrict V) = M.toRestrict U :=
  (M.isPull V.incl).desc_comp _ _

theorem between_isPull (M : Sh X) {U V : Open X} (h : U ≤ V) :
    (M.between h).IsPull := by
  apply ((M.isPull V.incl).comp_iff _).mp
  rw [between_toRestrict]
  exact M.isPull _

namespace Map

def restrict (φ : Map f M N) (U : Open X) :
    Map (f.restrict U) (M.restrict U) (N.restrict (f.pre U)) :=
  φ.pullSq _ _ _ rfl

theorem restrict_toRestrict (φ : Map f M N) (U : Open X) :
    (φ.restrict U).comp (M.toRestrict U) = (N.toRestrict (f.pre U)).comp φ :=
  ext_act (φ.pullSq_act U.incl (f.pre U).incl (f.restrict U) rfl)

theorem IsPull.restrict {φ : Map f M N} (h : φ.IsPull) (U : Open X) :
    (φ.restrict U).IsPull :=
  h.pullSq _ _ _ _

theorem IsPush.restrict {φ : Map f M N} (h : φ.IsPush) (U : Open X) :
    (φ.restrict U).IsPush :=
  h.pullSq_open (f.cart_restrict U) U.isOpenImmersion_incl

abbrev onOpen {L : Sh X} (u : Arrow M L) (U : Open X) :
    Arrow (M.restrict U) (L.restrict U) :=
  u.pull U.incl

end Map

theorem SES.pull_open {L K : Sh X} {u : Arrow M L} {v : Arrow L K}
    (h : SES u v) (hf : f.IsOpenImmersion) : SES (u.pull f) (v.pull f) :=
  ⟨h.1.pull_open hf, h.2.1.pull_open hf, h.2.2.pull _⟩

theorem qc_iff : M.QC ↔ ∀ x, ∃ U : Open X, x ∈ U ∧ (M.restrict U).Charted := by
  constructor
  · intro h x
    obtain ⟨U, hx, hU⟩ := h x
    exact ⟨U, hx, hU U.incl (fun y => y.x.property) _ (M.isPull U.incl)⟩
  · intro h x
    obtain ⟨U, hx, hU⟩ := h x
    refine ⟨U, hx, ?_⟩
    intro Y g hg N φ hφ
    exact hU.factor (M.isPull U.incl) hφ (U.lift g hg) rfl

theorem locallyFree_iff_frame {ι : Type} :
    M.LocallyFree ι ↔ ∀ x, ∃ U : Open X, x ∈ U ∧
      ∃ s : ι → (M.restrict U).Γ, Frame s := by
  constructor
  · intro h x
    obtain ⟨U, hx, hU⟩ := h.locally_frame x
    exact ⟨U, hx, hU U.incl (fun y => y.x.property) _ (M.isPull U.incl)⟩
  · intro h
    apply locallyFree_local
    intro x
    obtain ⟨U, hx, s, hs⟩ := h x
    exact ⟨_, U.incl, U.isOpenImmersion_incl, by rw [Open.range_incl]; exact hx,
      _, _, M.isPull U.incl, hs.locallyFree⟩

theorem Map.restrict_square {L : Sh X} {K : Sh Y}
    {φ : Map f M N} {ψ : Map f L K} {u : Arrow M L} {v : Arrow N K}
    (e : ψ.comp u = v.comp φ) (U : Open X) :
    (ψ.restrict U).comp (u.onOpen U) = (v.onOpen (f.pre U)).comp (φ.restrict U) := by
  apply (M.isPull U.incl).cancel
  rw [Map.onOpen, Map.onOpen, Map.comp_assoc, Map.pull_comp_toPull, ← Map.comp_assoc,
    Map.restrict_toRestrict, Map.comp_assoc, e, ← Map.comp_assoc, ← Map.pull_comp_toPull,
    Map.comp_assoc, ← Map.restrict_toRestrict]
  rfl

/-- Turn a raw section regular on an open into a bundled section. -/
def onOpen (M : Sh X) (U : Open X) (s : M.Raw) (h : ∀ x ∈ U, M.RegAt x s) :
    (M.restrict U).Γ :=
  ⟨(M.toRestrict U).act s, fun x => (M.toRestrict U).reg_act (h _ x.x.property)⟩

theorem reg_restrict_iff (U : Open X) (s : M.Raw) :
    (∀ x, (M.restrict U).RegAt x ((M.toRestrict U).act s)) ↔
      ∀ x ∈ U, M.RegAt x s := by
  simp_rw [(M.isPull U.incl).reg_iff U.isOpenImmersion_incl]
  exact ⟨fun h x hx => h ⟨x.R, x.x, hx⟩, fun h x => h _ x.x.property⟩

theorem onOpen_surjective (U : Open X) (t : (M.restrict U).Γ) :
    ∃ s h, M.onOpen U s h = t := by
  obtain ⟨s, e⟩ := (M.isPull _).act_surjective U.isOpenImmersion_incl t.val
  exact ⟨s, (reg_restrict_iff _ _).mp (e.symm ▸ t.property), Subtype.ext e⟩

theorem onOpen_eq {U : Open X} {s t : M.Raw} {hs ht} :
    M.onOpen U s hs = M.onOpen U t ht ↔ ∀ x ∈ U, s x = t x := by
  constructor
  · intro h x hx
    let y : Point U.space := ⟨x.R, x.x, hx⟩
    exact (M.toRestrict_bijective U).1 y (congrArg (fun z => z.val y) h)
  · exact fun h => Γ.ext fun y => congrArg ((M.toRestrict U).app y) (h _ y.x.property)

theorem Map.restrict_onOpen (φ : Map f M N) (U : Open X) (s : M.Raw)
    (hs : ∀ x ∈ U, M.RegAt x s) :
    (φ.restrict U).Γ (M.onOpen U s hs) =
      N.onOpen (f.pre U) (φ.act s) (fun _ hy => φ.reg_act (hs _ hy)) :=
  Subtype.ext (φ.pullSq_act U.incl (f.pre U).incl (f.restrict U) rfl s)

theorem between_onOpen {U V : Open X} (h : U ≤ V) (s : M.Raw)
    (hs : ∀ x ∈ V, M.RegAt x s) :
    (M.between h).Γ (M.onOpen V s hs) =
      M.onOpen U s (fun x hx => hs x (h hx)) :=
  Subtype.ext (congrArg (fun k : Map U.incl M (M.restrict U) => k.act s)
    (M.between_toRestrict h))

theorem Map.isPush_of_basis {φ : Map f M N}
    (h : ∀ x V, V ∈ 𝓝 x → ∃ U : Open X, x ∈ U ∧ (U : Set (Point X)) ⊆ V ∧
      Function.Bijective (φ.restrict U).Γ) :
    φ.IsPush := by
  constructor
  · intro x s t hs ht e
    obtain ⟨V, hV, he⟩ := e
    obtain ⟨U, hx, hU, hb⟩ := h x _ (hs.spread.and (ht.spread.and
      (show ∀ᶠ z in 𝓝 x, z ∈ V from hV)))
    have e : M.onOpen U s (fun _ hz => (hU hz).1) =
        M.onOpen U t (fun _ hz => (hU hz).2.1) := by
      apply hb.1
      rw [restrict_onOpen, restrict_onOpen, onOpen_eq]
      exact fun y hy => he (hU hy).2.2
    exact onOpen_eq.mp e x hx
  · intro x t ht
    obtain ⟨V, hV, ht⟩ := ht
    obtain ⟨U, hx, hU, hb⟩ := h x V hV
    obtain ⟨s, e⟩ := hb.2 (N.onOpen (f.pre U) t (fun _ hy => ht (hU hy)))
    obtain ⟨s, hs, rfl⟩ := onOpen_surjective U s
    rw [restrict_onOpen, onOpen_eq] at e
    exact ⟨s, hs x hx, U, U.isOpen.mem_nhds hx, e⟩

theorem Map.isPush_iff_restrict {φ : Map f M N} :
    φ.IsPush ↔ ∀ U : Open X, Function.Bijective (φ.restrict U).Γ :=
  ⟨fun h U => (h.restrict U).Γ, fun h => isPush_of_basis (by
    intro x V hV
    obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp hV
    exact ⟨⟨U, op⟩, hx, hU, h _⟩)⟩

end OAI.NumberTheory.BSD.AG.Sh
