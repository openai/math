import OAI.Geometry.ExoticSphere.Diagram.GenericProjection

/-!
Small perturbations of the page projection extend to motions of the link and put its diagram in
general position.
-/

/-! ## Arranging generic diagrams -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory

namespace FamilyEmbeddings

section

variable {n : ℕ} {M : OpenManifold n}

def Pass (t : Ribbon M) (f : ℝ → M.X) (a : ℝ) : Prop :=
  ImmersionAt R M f a ∧ _root_.Filter.map f (𝓝 a) = 𝓝[t.s] (f a)

lemma Pass.near {t : Ribbon M} {f a} (h : Pass t f a) :
    ∀ᶠ b in 𝓝 a, Pass t f b := by
  have m : ∀ᶠ b in 𝓝 a, f b ∈ t.s := h.2.le self_mem_nhdsWithin
  filter_upwards [h.1.near, m.eventually_nhds] with b ib mb
  exact ⟨ib, (t.curveSet.curve _ mb.self_of_nhds).full ib
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ib.continuous mb)⟩

lemma passages (t : Ribbon M) :
    ∃ (I : Type) (_ : Finite I) (f : I → ℝ → M.X),
      ∀ x ∈ t.s, ∃ i a, Pass t (f i) a ∧ f i a = x := by
  classical
  have aux (x : M.X) :
      ∃ f : ℝ → M.X, x ∈ t.s → ∀ᶠ y in 𝓝[t.s] x, ∃ a, Pass t f a ∧ f a = y := by
    by_cases hx : x ∈ t.s
    · obtain ⟨f, a, rfl, i, e⟩ := t.interiorPoint x hx
      refine ⟨f, fun _ => ?_⟩
      rw [← e]
      exact (Pass.near ⟨i, e⟩).mono fun b h => ⟨b, h, rfl⟩
    · exact ⟨fun _ => x, fun k => (hx k).elim⟩
  choose f hf using aux
  obtain ⟨I, _, c⟩ := t.compact.elim_nhdsWithin_subcover _ hf
  refine ⟨I, inferInstance, fun i => f i, ?_⟩
  intro x hx
  obtain ⟨i, m, v⟩ := mem_iUnion₂.mp (c hx)
  exact ⟨⟨i, m⟩, v⟩

end

section Tests

local instance : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
local instance : SecondCountableTopology (R.prod R).X :=
  inferInstanceAs (SecondCountableTopology (ℝ × ℝ))
local instance : SecondCountableTopology (R.prod (R.prod R)).X :=
  inferInstanceAs (SecondCountableTopology (ℝ × ℝ × ℝ))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (M : OpenManifold n) (A : OpenManifold 2) (s : Set M.X)
variable (g : E → M.X → A.X)

lemma immersion_after_perturbation (f : ℝ → M.X) :
    ∀ᶠ p in haarAE E, PerturbationAt M A s 2 g p →
      ∀ a, f a ∈ s → ImmersionAt R M f a → ImmersionAt R A (g p ∘ f) a := by
  let add (z : ℝ × ℝ) := z.1 + z.2 • (1 : ℝ)
  filter_upwards [haarAE_varyDerivative M A R s 2 (by decide) g (f ∘ add)] with p hp
  intro r a ha i
  have e : add (a,0) = a := by simp [add]
  have sa : SmoothAt (R.prod R) R add (a, 0) := smoothAt_line smoothAt_id (smoothAt_const (1 : ℝ)) _
  have si : SmoothAt R M f (add (a, 0)) := e.symm ▸ i.smoothAt
  have v := sa.speed_comp si
  have w : speed R add a = (1 : ℝ) :=
    speed_line (A := R) (fun x : ℝ => x) (fun _ => (1 : ℝ)) R.atlas.dim
  erw [e, w] at v
  have k := hp r a (by simpa only [comp_apply, e]) (si.comp sa)
      (by rw [v]; exact fun h => (one_ne_zero (α := ℝ)) (i.inj (h.trans (map_zero _).symm)))

  rw [v, comp_apply, e] at k
  have sg : SmoothAt M A (g p) (f a) := (r.smoothAt _ ha).slice
  have nz : derivAt R A (g p ∘ f) a (1 : ℝ) ≠ 0 := by
    rw [sg.d_comp i.smoothAt]
    exact k
  refine ⟨sg.comp i.smoothAt, ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have : (show ℝ from x) • derivAt R A (g p ∘ f) a (1 : ℝ) = 0 := by
    rw [← map_smul]
    simpa using! hx
  exact (smul_eq_zero.mp this).resolve_right nz

lemma doubles (f h : ℝ → M.X) :
    ∀ᶠ p in haarAE E, PerturbationAt M A s 2 g p →
      ∀ a b, f a ∈ s → h b ∈ s → SmoothAt R M f a → SmoothAt R M h b →
        f a ≠ h b → g p (f a) = g p (h b) →
        Transverse A (g p ∘ f) (g p ∘ h) a b := by
  filter_upwards [haarAE_pair M A (R.prod R) s 2 (by decide) g (f ∘ Prod.fst) (h ∘ Prod.snd)]
    with p hp
  intro r a b ha hb sf sh ne e v
  obtain ⟨z, k⟩ :=
    hp r (a, b) ha ne (smoothAt_fst.comp_smoothMap sf) (smoothAt_snd.comp_smoothMap sh)
      (r.smoothAt _ hb) e v
  have pf : SmoothAt (R.prod R) R Prod.fst (a, b) := smoothAt_fst
  have ph : SmoothAt (R.prod R) R Prod.snd (a, b) := smoothAt_snd
  have sgf : SmoothAt R A (g p ∘ f) a := sf.comp_smoothMap (r.smoothAt _ ha).slice
  have sgh : SmoothAt R A (g p ∘ h) b := sh.comp_smoothMap (r.smoothAt _ hb).slice
  change derivAt _ A ((g p ∘ f) ∘ Prod.fst) (a, b) z - derivAt _ A ((g p ∘ h) ∘ Prod.snd) (a, b) z =
    v at k
  rw [sgf.d_comp pf, sgh.d_comp ph, d_fst, d_snd] at k
  exact ⟨z.1, z.2, k⟩

lemma triples (f h k : ℝ → M.X) :
    ∀ᶠ p in haarAE E, PerturbationAt M A s 2 g p →
      ∀ a b c, f a ∈ s → h b ∈ s → k c ∈ s →
        SmoothAt R M f a → SmoothAt R M h b → SmoothAt R M k c →
        f a ≠ h b → g p (f a) = g p (h b) → g p (k c) = g p (f a) →
        k c = f a ∨ k c = h b := by
  filter_upwards [haarAE_triple M A (R.prod (R.prod R)) s 2 (by decide) (by decide) g
      (f ∘ Prod.fst) (h ∘ (Prod.fst ∘ Prod.snd)) (k ∘ (Prod.snd ∘ Prod.snd))]
    with p hp
  intro r a b c ha hb hc sf sh sk ne e l
  by_contra! q
  exact hp r (a, b, c) ha hb ne q.1.symm q.2.symm
    (smoothAt_fst.comp_smoothMap sf) (smoothAt_snd.fst.comp_smoothMap sh) (smoothAt_snd.snd.comp_smoothMap sk)
    (r.smoothAt _ hc) l.symm (l.trans e).symm

end Tests

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Diagram

variable (A : OpenManifold 2) (Z : OpenManifold 1)
variable [T2Space (A.prod Z).X] {s : Set (A.prod Z).X}

theorem genericProjection (t : Ribbon (A.prod Z)) (sub : t.s ⊆ s)
    (g : E → (A.prod Z).X → A.X) :
    ∀ᶠ p in haarAE E, PerturbationAt (A.prod Z) A s 2 g p →
      ∀ H : (A.prod Z).X → (A.prod Z).X, Prod.fst ∘ H = g p →
        (∀ x ∈ t.s, SmoothAt (A.prod Z) (A.prod Z) H x) → InjOn H t.s →
        GenericProjection A Z (H '' t.s) := by
  obtain ⟨I, _, f, cover⟩ := passages t
  filter_upwards [eventually_all.mpr (fun i => immersion_after_perturbation _ A s g (f i)),
      eventually_all.mpr (fun i => eventually_all.mpr (fun j => doubles _ A s g (f i) (f j))),
      eventually_all.mpr (fun i => eventually_all.mpr (fun j => eventually_all.mpr
        (fun k => triples _ A s g (f i) (f j) (f k))))]
    with p kick double triple
  intro r H hg hs inj
  have c : ContinuousOn H t.s := fun x m => (hs x m).continuous.continuousWithinAt
  have aux i a (h : Pass t (f i) a) (m : f i a ∈ t.s) :
      RegularArc A Z (H '' t.s) (H ∘ f i) a :=
    ⟨(hs _ m).comp h.1.smoothAt, by rw [← map_map, h.2, compact_map t.compact c inj m]; rfl⟩
  refine ⟨⟨t.compact.image_of_continuousOn c, ?_⟩, ?_, ?_⟩

  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨i, a, h, rfl⟩ := cover x m
    refine ⟨H ∘ f i, a, rfl, (aux _ _ h m).smooth, ?_, (aux _ _ h m).traces⟩
    rw [← comp_assoc, hg]
    exact kick i r a (sub m) h.1
  · rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩ e ne
    obtain ⟨i, a, h, rfl⟩ := cover x m
    obtain ⟨j, b, k, rfl⟩ := cover y n
    refine ⟨_, _, a, b, aux _ _ h m, aux _ _ k n, rfl, rfl, ?_⟩
    rw [← comp_assoc, ← comp_assoc, hg]
    exact double i j r a b (sub m) (sub n) h.1.smoothAt k.1.smoothAt
      (fun l => ne (congrArg H l)) (by rw [← hg]; exact e)
  · rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩ e ne _ ⟨z, w, rfl⟩ e'
    obtain ⟨i, a, h, rfl⟩ := cover x m
    obtain ⟨j, b, k, rfl⟩ := cover y n
    obtain ⟨l, c, u, rfl⟩ := cover z w
    exact (triple i j l r a b c (sub m) (sub n) (sub w) h.1.smoothAt k.1.smoothAt u.1.smoothAt
      (fun l => ne (congrArg H l)) (by rw [← hg]; exact e)
      (by rw [← hg]; exact e')).imp (congrArg H) (congrArg H)

end Diagram

section Stability

variable {k m n : ℕ} {P : OpenManifold k} {M : OpenManifold m} {N : OpenManifold n}
variable {f : P.X → M.X → N.X} {p : P.X} {s : Set M.X} {u : Set N.X}

structure Maps (P : OpenManifold k) (M : OpenManifold m) (N : OpenManifold n)
    (s : Set M.X) (u : Set N.X) (f : P.X → M.X → N.X) (p : P.X) : Prop where
  smoothAt : ∀ x ∈ s, SmoothAt (P.prod M) N (uncurry f) (p, x)
  imm : ∀ x ∈ s, ImmersionAt M N (f p) x
  inj : InjOn (f p) s
  maps : MapsTo (f p) s u

lemma Maps.near [T2Space P.X] [T2Space N.X]
    (h : Maps P M N s u f p) (hs : IsCompact s) (op : IsOpen u) :
    ∀ᶠ q in 𝓝 p, Maps P M N s u f q := by
  let : T2Space (P.prod N).X := inferInstanceAs (T2Space (P.X × N.X))
  let i := «over» (uncurry f)
  have im : ∀ x ∈ s, ImmersionAt (P.prod M) (P.prod N) i (p, x) :=
    fun x hx => imm_over (h.smoothAt x hx) (h.imm x hx)
  obtain ⟨w, hw, j⟩ := immersion_inj_near
    (isCompact_singleton (x := p) |>.prod hs)
    (A := P.prod M) (B := P.prod N)
    (f := i) (by rintro ⟨_, x⟩ ⟨rfl, hx⟩; exact im x hx)
    (by rintro ⟨_, x⟩ ⟨rfl, hx⟩ ⟨_, y⟩ ⟨rfl, hy⟩ e; exact Prod.ext rfl (h.inj hx hy (congrArg Prod.snd e)))

  have ok : ∀ᶠ q in 𝓝 p, ∀ x ∈ s, ImmersionAt (P.prod M) (P.prod N) i (q, x) ∧
      (q, x) ∈ w ∧ f q x ∈ u := by
    apply hs.eventually_forall_of_forall_eventually
    intro x hx
    exact (im x hx).near.and ((show ∀ᶠ z in 𝓝 (p, x), z ∈ w from
      mem_nhdsSet_iff_forall.mp hw _ ⟨rfl, hx⟩).and
      ((h.smoothAt x hx).continuous.eventually (op.mem_nhds (h.maps hx))))
  filter_upwards [ok] with q k
  refine ⟨fun x hx => (k x hx).1.smoothAt.snd,
    fun x hx => imm_slice (k x hx).1,
    fun x hx y hy e => congrArg Prod.snd (j (k x hx).2.1 (k y hy).2.1 (Prod.ext rfl e)),
    fun x hx => (k x hx).2.2⟩

lemma Maps.move {N : OpenManifold 3} [T2Space N.X]
    {t : Ribbon M} {u : Set N.X} {f : ℝ → M.X → N.X}
    (h : ∀ r ∈ seg, Maps R M N t.s u f r) :
    MotionIn u (t.map _ (h 0 seg_zero).imm (h 0 seg_zero).inj)
      (t.map _ (h 1 seg_one).imm (h 1 seg_one).inj) := by
  obtain ⟨b, k, e⟩ := (Ribbon.smoothFamily_const (P := R) compact_seg t).map
    (fun r m => (h r m).smoothAt) (fun r m => (h r m).imm) (fun r m => (h r m).inj)
  refine ⟨b, e _ seg_zero, e _ seg_one, k, ?_⟩
  intro r m
  rw [e r m]
  exact (h r m).maps.image_subset

lemma map_id [T2Space M.X] {t : Ribbon M} {g : M.X → M.X} (e : g = id) {i j} :
    t.map g i j = t := by
  subst g
  apply Ribbon.ext (image_id _)
  rintro _ ⟨x, hx, rfl⟩
  rw [Ribbon.map_v hx, d_id]; rfl

lemma Maps.motionIn {M : OpenManifold 3} [T2Space M.X]
    {t : Ribbon M} {u : Set M.X} {f : E → M.X → M.X}
    (h : Maps (vec E) M M t.s u f (0 : E)) (z : f 0 = id) (op : IsOpen u) :
    ∀ᶠ q : E in 𝓝 (0 : E), Maps (vec E) M M t.s u f q ∧
      ∃ a : Ribbon M, MotionIn u t a ∧ a.s = f q '' t.s := by
  let : T2Space (vec E).X := inferInstanceAs (T2Space E)
  have k := h.near t.compact op
  have d : ∀ᶠ q : E in 𝓝 (0 : E), ∀ r ∈ seg, Maps (vec E) M M t.s u f (r • q) := by
    apply compact_seg.eventually_forall_of_forall_eventually
    intro r _
    have c : ContinuousAt (fun v : E × ℝ => v.2 • v.1) (0,r) := by fun_prop
    exact c.eventually (by simpa using! k)
  filter_upwards [k, d] with q k d
  have l : ∀ r ∈ seg, Maps R M M t.s u (fun r : ℝ => f (r • q)) r := by
    intro r m
    refine ⟨?_, (d r m).imm, (d r m).inj, (d r m).maps⟩
    intro x hx
    have sq : SmoothAt (R.prod M) (vec E)
        (fun v : ℝ × M.X => v.1 • q) (r, x) :=
      smoothAt_fst.smul (smoothAt_const (B := vec E) q)
    exact (sq.pair smoothAt_snd).comp_smoothMap ((d r m).smoothAt x hx)
  have m := Maps.move l
  rw [FamilyEmbeddings.map_id (by simp [z])] at m
  exact ⟨k, _, m, by rw [Ribbon.map_s]; simp⟩

end Stability

lemma arrange {A : OpenManifold 2} {Z : OpenManifold 1} [T2Space (A.prod Z).X]
    {t : Ribbon (A.prod Z)} {s w : Set (A.prod Z).X}
    (op : IsOpen w) (sub : t.s ⊆ w) (inS : t.s ⊆ s)
    {g : E → (A.prod Z).X → A.X} (r : Perturbation (A.prod Z) A Prod.fst s 2 g) :
    ∃ t', MotionIn w t t' ∧ GenericProjection A Z t'.s := by
  let H := fun p x => (g p x, x.2)
  have z : H 0 = id := by
    funext x; unfold H; rw [r.zero]; rfl
  have m : Maps (vec E) (A.prod Z) (A.prod Z) t.s w H (0 : E) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
    · exact (r.perturbation.self_of_nhds.smoothAt x (inS hx)).pair smoothAt_snd.snd
    · rw [z]; exact localDiffeoAt_id.immersionAt
    · rw [z]; exact injOn_id _
    · rw [z]; exact sub
  obtain ⟨p, gen, rp, k, a, l, e⟩ :=
    ((haarAE_frequently (genericProjection A Z t inS g) 0).and_eventually
    (r.perturbation.and (m.motionIn z op))).exists
  refine ⟨a, l, ?_⟩
  rw [e]
  exact gen rp (H p) rfl (fun x hx => (k.imm x hx).smoothAt) k.inj

end FamilyEmbeddings

theorem generalPosition : GeneralPosition where
  arrange := by
    intro A Z _ _ _ _ w t op sub
    let : T2Space (A.prod Z).X := inferInstanceAs (T2Space (A.X × Z.X))
    let : SecondCountableTopology (A.prod Z).X :=
      inferInstanceAs (SecondCountableTopology (A.X × Z.X))
    let := locallyCompact (A.prod Z)
    obtain ⟨L, c, h⟩ := exists_compact_superset t.compact
    have k : IsCompact (closure (interior L)) :=
      c.of_isClosed_subset isClosed_closure (closure_minimal interior_subset c.isClosed)
    obtain ⟨n, g, r⟩ :=
      exists_perturbation (A.prod Z) A isOpen_interior k (fun _ _ => smoothAt_fst) 2
    exact FamilyEmbeddings.arrange op sub h r

theorem diagramInduction : DiagramInduction := generalPosition.diagramInduction

end Diagram

end

end OAI.Geometry.ExoticSphere
