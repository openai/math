import OAI.Geometry.Skein.FramedFamily.GenericPerturbations

/-!
Velocity along a family relates derivatives in a parameter to transversality of slices.
-/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

open Skein TangleCategory
open scoped ContDiff _root_.Manifold
variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m} {x : A.X}
  {s : Set A.X}

/-- A smooth vector field along f. -/
def VelocityAlong (A : OpenManifold k) (B : OpenManifold l) (f : A.X → B.X) (v : A.X → ModelSpace B)
    (s : Set A.X) (x : A.X) : Prop :=
  ∃ g, SmoothAt (A.prod R) B g (x, 0) ∧
    ∀ᶠ y in 𝓝[s] x, g (y, 0) = f y ∧ speed B g y = v y

lemma SmoothAt.comp_smoothMap {f : A.X → B.X} (h : SmoothAt A B f x) {g}
    (k : SmoothAt B C g (f x)) : SmoothAt A C (g ∘ f) x :=
  k.comp h

variable {f : A.X → B.X} {v : A.X → ModelSpace B}

lemma SmoothAt.velocityAlong {g : A.X × ℝ → B.X} (h : SmoothAt (A.prod R) B g (x, 0)) :
    VelocityAlong A B (fun y => g (y, 0)) (speed B g) s x :=
  ⟨_, h, Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩

namespace VelocityAlong

lemma smoothGermWithin (h : VelocityAlong A B f v s x) : SmoothGermWithin A B f s x :=
  let ⟨_, h, e⟩ := h
  ⟨_, h.slice_left, e.mono fun _ => And.left⟩

lemma congr (h : VelocityAlong A B f v s x) {g w}
    (e : f =ᶠ[𝓝[s] x] g) (d : v =ᶠ[𝓝[s] x] w) :
    VelocityAlong A B g w s x :=
  let ⟨_, h, r⟩ := h
  ⟨_, h, (r.and (e.and d)).mono fun _ h => ⟨h.1.1.trans h.2.1, h.1.2.trans h.2.2⟩⟩

lemma mono (h : VelocityAlong A B f v s x) {t} (ht : s ∈ 𝓝[t] x) :
    VelocityAlong A B f v t x :=
  let ⟨_, h, r⟩ := h
  ⟨_, h, r.filter_mono (nhdsWithin_le_of_mem ht)⟩

lemma zero (h : SmoothGermWithin A B f s x) : VelocityAlong A B f 0 s x :=
  let ⟨g, h, r⟩ := h
  ⟨_, h.comp (f := Prod.fst) (A := A.prod R) (x := (x, 0)) smoothAt_fst,
    r.mono fun _ h => ⟨h, speed_zero g⟩⟩

lemma pre {z : C.X} {g : C.X → A.X} (h : VelocityAlong A B f v s (g z))
    {t : Set C.X} (hg : SmoothGermWithin C A g t z) (hz : z ∈ t) (ht : ∀ᶠ y in 𝓝[t] z, g y ∈ s) :
    VelocityAlong C B (f ∘ g) (v ∘ g) t z := by
  have d := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g (hg.continuous hz) ht
  obtain ⟨q, h, r⟩ := h
  obtain ⟨a, hg, e⟩ := hg
  have sa : SmoothAt (C.prod R) (A.prod R) (fun y => (a y.1, y.2)) (z, 0) :=
    (hg.comp (f := Prod.fst) smoothAt_fst).pair smoothAt_snd
  rw [← e.eq_of_nhdsWithin hz] at h
  refine ⟨fun y => q (a y.1, y.2), sa.comp_smoothMap h, ?_⟩
  filter_upwards [d.eventually r, e] with y hy ey
  change q (a y, 0) = _ ∧ speed B q (a y) = _
  rw [ey]
  exact hy

lemma post (h : VelocityAlong A B f v s x) (hx : x ∈ s) {g}
    (hg : SmoothAt B C g (f x)) :
    VelocityAlong A C (g ∘ f) (fun y => derivAt B C g (f y) (v y)) s x := by
  have c := h.smoothGermWithin.continuous hx
  obtain ⟨q, h, r⟩ := h
  have eq := mem_of_mem_nhdsWithin hx r
  refine ⟨_, SmoothAt.comp (by rwa [eq.1]) h (g := g), ?_⟩
  filter_upwards [r, c.tendsto.eventually hg.near,
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually h.near]
      with y e k sq
  rw [← e.1] at k
  exact ⟨congrArg g e.1, (sq.speed_comp k).trans (by rw [id_eq, e.1, e.2])⟩

lemma pair (h : VelocityAlong A B f v s x) {g w} (k : VelocityAlong A C g w s x) :
    VelocityAlong A (B.prod C) (fun y => (f y, g y)) (fun y => (v y, w y)) s x := by
  obtain ⟨p, h, r⟩ := h
  obtain ⟨q, k, d⟩ := k
  refine ⟨_, h.pair k, ?_⟩
  filter_upwards [r, d,
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      (h.near.and k.near)] with y e g hk
  exact ⟨Prod.ext e.1 g.1, (hk.1.speed_pair hk.2).trans (Prod.ext e.2 g.2)⟩

lemma peel (hf : SmoothGermWithin A B f s x) (hx : x ∈ s) {g}
    (hg : ImmersionAt B C g (f x))
    (h : VelocityAlong A C (g ∘ f) (fun y => derivAt B C g (f y) (v y)) s x) :
    VelocityAlong A B f v s x := by
  obtain ⟨r, hr, e⟩ := hg.ret
  refine (h.post hx hr).congr (e.comp_tendsto (hf.continuous hx)) ?_
  refine ((hf.continuous hx).tendsto.eventually
    ((hg.smoothAt.near.and (hg.continuous.eventually hr.near)).and e.eventually_nhds)).mono ?_
  rintro y ⟨⟨k, m⟩, q⟩
  exact DFunLike.congr_fun
    ((m.d_comp k).symm.trans ((d_congr q).trans d_id)) (v y)

end VelocityAlong

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {e : Module.finrank ℝ E = n}
local notation "E'" => OpenManifold.self E e

lemma SmoothAt.speed_vec {f} (hf : SmoothAt (A.prod R) E' f (x, 0)) :
    SmoothAt A E' (speed E' f) x := by
  refine ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hf).mono ?_
  intro y h
  have g := ContMDiffAt.mfderiv_apply (J := A.atlas.I)
    (M := ℝ) (M' := E) (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (m := ∞)
    (x₀ := y) (fun y (t : ℝ) => (f (y, t) : E)) (fun _ => 0) id (fun _ => 1)
    h contMDiffAt_const contMDiffAt_id contMDiffAt_const (by simp)
  simp only [inTangentCoordinates_model_space] at g
  exact g

lemma VelocityAlong.vec {f v : A.X → E} (h : VelocityAlong A E' f v s x) :
    SmoothGermWithin A E' v s x :=
  let ⟨_, h, r⟩ := h
  ⟨_, h.speed_vec, r.mono fun _ => And.right⟩

lemma smoothAt_line {f v : A.X → E} (hf : SmoothAt A E' f x) (hv : SmoothAt A E' v x) (t : ℝ) :
    SmoothAt (A.prod R) E' (fun y : A.X × ℝ => f y.1 + (y.2 : ℝ) • v y.1) (x, t) :=
  (smoothAt_fst.comp_smoothMap hf).add (smoothAt_snd.smul (smoothAt_fst.comp_smoothMap hv))

lemma velocityAlong_vec {f v : A.X → E} (hf : SmoothGermWithin A E' f s x)
    (hv : SmoothGermWithin A E' v s x) :
    VelocityAlong A E' f v s x := by
  obtain ⟨g, hf, ef⟩ := hf
  obtain ⟨w, hv, ev⟩ := hv
  change A.X → E at g w
  refine ⟨_, smoothAt_line hf hv 0, (ef.and ev).mono fun y h => ⟨?_, (speed_line g w e).trans h.2⟩⟩
  exact (show g y + (0 : ℝ) • w y = g y by simp).trans h.1

end

namespace VelocityAlong
variable {w : A.X → ModelSpace B}

lemma add (h : VelocityAlong A B f v s x) (k : VelocityAlong A B f w s x) (hx : x ∈ s) :
    VelocityAlong A B f (fun y => v y + w y) s x := by
  obtain ⟨c, hc⟩ : ∃ c : PartialDiffeo B (TangleCategory.Euclidean l), f x ∈ c.source :=
    B.atlas.exists_euclidean_chart _
  have r := localDiffeoAt_partialDiffeo c hc
  have u := h.post hx r.smoothAt
  refine peel h.smoothGermWithin hx r.immersionAt (velocityAlong_vec u.smoothGermWithin ?_)
  simp_rw [map_add]
  exact u.vec.add (k.post hx r.smoothAt).vec

lemma smul (h : VelocityAlong A B f v s x) {r : A.X → ℝ}
    (k : SmoothGermWithin A R r s x) (hx : x ∈ s) :
    VelocityAlong A B f (fun y => r y • v y) s x := by
  obtain ⟨c, hc⟩ : ∃ c : PartialDiffeo B (TangleCategory.Euclidean l), f x ∈ c.source :=
    B.atlas.exists_euclidean_chart _
  have i := localDiffeoAt_partialDiffeo c hc
  have u := h.post hx i.smoothAt
  refine peel h.smoothGermWithin hx i.immersionAt (velocityAlong_vec u.smoothGermWithin ?_)
  simp_rw [map_smul]
  exact k.smul u.vec

end VelocityAlong

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology
open scoped ContDiff
open Skein TangleCategory

variable {a b c : ℕ} (A : OpenManifold a) (B : OpenManifold b) (C : OpenManifold c)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma change_cross {X Y : A.X → B.X} {x : A.X}
    (sx : SmoothAt A B X x) (sy : SmoothAt A B Y x) (he : X x = Y x)
    {h : B.X → Skein.Euclidean b} (hh : LocalDiffeoAt B (TangleCategory.Euclidean b) h (X x)) :
    Surjective (derivAt A (TangleCategory.Euclidean b) (fun z => h (X z) - h (Y z)) x) ↔
      Surjective ⇑(derivAt A B X x - derivAt A B Y x) := by
  have hx := hh.smoothAt
  have hy := he ▸ hx
  erw [ (hx.comp sx).d_sub (hy.comp sy), hx.d_comp sx, hy.d_comp sy, ← he]
  have eq (z) :
      ((derivAt B (TangleCategory.Euclidean b) h (X x)).comp (derivAt A B X x) -
        (derivAt B (TangleCategory.Euclidean b) h (X x)).comp (derivAt A B Y x)) z =
      derivAt B (TangleCategory.Euclidean b) h (X x) ((derivAt A B X x - derivAt A B Y x) z) := (map_sub (derivAt B (TangleCategory.Euclidean b) h (X x)) ((derivAt A B X x) z) ((derivAt A B Y x) z)).symm
  constructor
  · intro s v
    obtain ⟨z, hz⟩ := s (derivAt B (TangleCategory.Euclidean b) h (X x) v)
    exact ⟨z, hh.bij.1 ((eq z).symm.trans hz)⟩
  intro s v
  obtain ⟨w, rfl⟩ := hh.bij.2 v
  obtain ⟨z, rfl⟩ := s w
  exact ⟨z, eq z⟩

/-- Parametric transversality for equality. -/
theorem haarAE_cross [SecondCountableTopology C.X] (X Y : E × C.X → B.X) :
    ∀ᶠ p in haarAE E, ∀ x,
      SmoothAt ((vec E).prod C) B X (p, x) → SmoothAt ((vec E).prod C) B Y (p, x) →
      X (p, x) = Y (p, x) →
      Surjective ⇑(derivAt ((vec E).prod C) B X (p, x) - derivAt ((vec E).prod C) B Y (p, x)) →
      Surjective ⇑(derivAt C B (fun y => X (p, y)) x - derivAt C B (fun y => Y (p, y)) x) := by
  apply haarAE_patch (E := E)
  intro p x bad
  push Not at bad
  obtain ⟨h, hh⟩ : ∃ h : PartialDiffeo B (TangleCategory.Euclidean b), X (p, x) ∈ h.source :=
    B.atlas.exists_euclidean_chart _
  refine ⟨_, bad.1.continuous.eventually (localDiffeoAt_partialDiffeo h hh).near, ?_⟩
  filter_upwards [haarAE_slice (E := E) rfl C (TangleCategory.Euclidean b) (fun z => h (X z) -
        h (Y z)) 0] with q hq
  intro y hy sx sy he su
  apply (change_cross C B sx.slice sy.slice he hy).mp
  refine hq y (sub_eq_zero.mpr (congrArg _ he)) ?_ ((change_cross _ B sx sy he hy).mpr su)
  exact (hy.smoothAt.comp sx).sub (((show LocalDiffeoAt _ _ h (Y (q, y)) from he ▸
          hy).smoothAt).comp sy)

private lemma velocity_affine {m : ℕ} (r : Module.finrank ℝ E = m) (p q : E) :
    derivAt R (.self E r) (fun t : ℝ => p+t • q) (0 : ℝ) (1 : ℝ) = q :=
  speed_line (A := R) (x := 0) (fun _ => p) (fun _ => q) r

private lemma deriv_eq_velocity {f : E → B.X} {p : E} (sf : SmoothAt (vec E) B f p) (q : E) :
    derivAt (vec E) B f p q = derivAt R B (fun t : ℝ => f (p+t • q)) (0 : ℝ) (1 : ℝ) := by
  let l := fun t : ℝ => p+t • q
  have sl : SmoothAt R (vec E) l (0 : ℝ) :=
    (smoothAt_const _).add (smoothAt_id.smul (smoothAt_const _))
  have lp : l 0 = p := by simp [l]
  have sf' : SmoothAt (vec E) B f (l 0) := lp.symm ▸ sf
  have dfl := SmoothAt.d_comp sf' sl
  change _ = derivAt R B (f ∘ l) 0 _
  erw [dfl, ContinuousLinearMap.comp_apply, velocity_affine rfl p q, lp]

private def composeFamily (g : E → A.X → B.X) (f : C.X → A.X) :=
  fun z : E × C.X => g z.1 (f z.2)

private lemma smoothAt_composeFamily {g : E → A.X → B.X} {f : C.X → A.X} {x : C.X} {p : E}
    (sg : SmoothAt ((vec E).prod A) B (uncurry g) (p, f x))
    (sf : SmoothAt C A f x) :
    SmoothAt ((vec E).prod C) B (composeFamily A B C g f) (p, x) :=
  ((smoothAt_fst (A := vec E) (B := C) (z := (p, x))).pair (smoothAt_snd.comp_smoothMap
        (g := f) sf)).comp_smoothMap (g := uncurry g) sg

variable [SecondCountableTopology C.X]

omit [SecondCountableTopology C.X] in
private lemma fixed {g : E → A.X → B.X} {f : C.X → A.X} {x : C.X} {p q : E}
    (sf : SmoothAt ((vec E).prod C) B (composeFamily A B C g f) (p, x))
    (h : ∀ t : ℝ, g (p+t • q) (f x) = g p (f x)) :
    derivAt ((vec E).prod C) B (composeFamily A B C g f) (p, x) (q, 0) = 0 := by
  have e : (fun t : ℝ => composeFamily A B C g f (p+t • q, x)) = fun _ => g p (f x) := funext h
  erw [← sf.d_slice_left, deriv_eq_velocity B sf.slice_left q, e, d_const]
  rfl

theorem haarAE_pair (s : Set A.X) (n : ℕ) (hn : 1 ≤ n) (g : E → A.X → B.X)
    (f h : C.X → A.X) :
    ∀ᶠ p in haarAE E, PerturbationAt A B s n g p → ∀ x,
      f x ∈ s → f x ≠ h x → SmoothAt C A f x → SmoothAt C A h x →
      SmoothAt ((vec E).prod A) B (uncurry g) (p, h x) →
      g p (f x) = g p (h x) →
      Surjective ⇑(derivAt C B (g p ∘ f) x - derivAt C B (g p ∘ h) x) := by
  filter_upwards [haarAE_cross B C (composeFamily A B C g f) (composeFamily A B C g h)] with p hp
  intro hr x hx ne sf sh sg eq
  have ha := smoothAt_composeFamily A B C (hr.smoothAt _ hx) sf
  have hb := smoothAt_composeFamily A B C sg sh
  refine hp x ha hb eq ?_
  intro v
  obtain ⟨q, hq, stay⟩ := hr.move _ hx {h x} (by simpa) (by simpa) v
  refine ⟨(q, 0), ?_⟩
  have ebb := fixed A B C hb (fun t => (stay t (h x) (by simp)).1)
  erw [sub_apply, ebb, ← ha.d_slice_left, sub_zero]
  exact hq

theorem haarAE_two (s : Set A.X) (n : ℕ) (dim : c < b+b)
    (g : E → A.X → B.X) (f₁ f₂ h₁ h₂ : C.X → A.X) [DecidableEq A.X] :
    ∀ᶠ p in haarAE E, PerturbationAt A B s n g p → ∀ x,
      f₁ x ∈ s → f₂ x ∈ s →
      ({f₂ x, h₁ x, h₂ x} : Finset A.X).card ≤ n → f₁ x ∉ ({f₂ x, h₁ x, h₂ x} : Finset A.X) →
      ({f₁ x, h₁ x, h₂ x} : Finset A.X).card ≤ n → f₂ x ∉ ({f₁ x, h₁ x, h₂ x} : Finset A.X) →
      SmoothAt C A f₁ x → SmoothAt C A f₂ x → SmoothAt C A h₁ x → SmoothAt C A h₂ x →
      SmoothAt ((vec E).prod A) B (uncurry g) (p, h₁ x) →
      SmoothAt ((vec E).prod A) B (uncurry g) (p, h₂ x) →
      g p (f₁ x) = g p (h₁ x) → g p (f₂ x) ≠ g p (h₂ x) := by
  let X z := (composeFamily A B C g f₁ z, composeFamily A B C g f₂ z)
  let Y z := (composeFamily A B C g h₁ z, composeFamily A B C g h₂ z)
  filter_upwards [haarAE_cross (B.prod B) C X Y] with p hp
  intro hr x hx₁ hx₂ c₁ n₁ c₂ n₂ f₁s f₂s h₁s h₂s s₁ s₂ e₁ e₂
  have fa := smoothAt_composeFamily A B C (hr.smoothAt _ hx₁) f₁s
  have fb := smoothAt_composeFamily A B C (hr.smoothAt _ hx₂) f₂s
  have ha := smoothAt_composeFamily A B C s₁ h₁s
  have hb := smoothAt_composeFamily A B C s₂ h₂s
  have no : ¬ Surjective ⇑(derivAt C (B.prod B) (fun y => X (p, y)) x -
      derivAt C (B.prod B) (fun y => Y (p,y)) x) := by
    intro sur
    have j := LinearMap.finrank_le_finrank_of_surjective
      (show Surjective (derivAt C (B.prod B) (fun y => X (p, y)) x -
        derivAt C (B.prod B) (fun y => Y (p, y)) x).toLinearMap from sur)
    rw [(B.prod B).atlas.dim, C.atlas.dim] at j
    exact dim.not_ge j
  refine no (hp x (fa.pair fb) (ha.pair hb) (Prod.ext e₁ e₂) ?_)
  rintro ⟨v, w⟩
  obtain ⟨q, hq, sq⟩ := hr.move _ hx₁ _ c₁ n₁ v
  obtain ⟨r, hr, sr⟩ := hr.move _ hx₂ _ c₂ n₂ w
  let u : ModelSpace ((vec E).prod C) := (q, 0)
  let z : ModelSpace ((vec E).prod C) := (r, 0)
  refine ⟨u+z, ?_⟩
  let dg (f : C.X → A.X) := derivAt ((vec E).prod C) B (composeFamily A B C g f) (p, x)
  erw [fa.d_pair fb, ha.d_pair hb]
  have F₁ : dg f₁ (u+z) = v := by
    have e : dg f₁ z = 0 := fixed A B C fa (fun t => (sr t _ (by simp)).1)
    rw [map_add, e, add_zero]
    exact (fa.d_slice_left q).symm.trans hq
  have F₂ : dg f₂ (u+z) = w := by
    have e : dg f₂ u = 0 := fixed A B C fb (fun t => (sq t _ (by simp)).1)
    rw [map_add, e, zero_add]
    exact (fb.d_slice_left r).symm.trans hr
  have H₁ : dg h₁ (u+z) = 0 := by
    have eu : dg h₁ u = 0 := fixed A B C ha (fun t => (sq t _ (by simp)).1)
    have ez : dg h₁ z = 0 := fixed A B C ha (fun t => (sr t _ (by simp)).1)
    rw [map_add, eu, ez, add_zero]
  have H₂ : dg h₂ (u+z) = 0 := by
    have eu : dg h₂ u = 0 := fixed A B C hb (fun t => (sq t _ (by simp)).1)
    have ez : dg h₂ z = 0 := fixed A B C hb (fun t => (sr t _ (by simp)).1)
    rw [map_add, eu, ez, add_zero]
  change (dg f₁ (u+z) - dg h₁ (u+z), dg f₂ (u+z) - dg h₂ (u+z)) = (v, w)
  rw [H₁, H₂, F₁, F₂, sub_zero, sub_zero]

theorem haarAE_triple (s : Set A.X) (n : ℕ) (hn : 2 ≤ n) (dim : c < b+b)
    (g : E → A.X → B.X) (f₁ f₂ h : C.X → A.X) :
    ∀ᶠ p in haarAE E, PerturbationAt A B s n g p → ∀ x,
      f₁ x ∈ s → f₂ x ∈ s → f₁ x ≠ f₂ x → f₁ x ≠ h x → f₂ x ≠ h x →
      SmoothAt C A f₁ x → SmoothAt C A f₂ x → SmoothAt C A h x →
      SmoothAt ((vec E).prod A) B (uncurry g) (p, h x) →
      g p (f₁ x) = g p (h x) → g p (f₂ x) ≠ g p (h x) := by
  classical
  filter_upwards [haarAE_two A B C s n dim g f₁ f₂ h h] with p hp
  intro hr x hx₁ hx₂ n₀ n₁ n₂ s₁ s₂ sh sg
  exact hp hr x hx₁ hx₂ (by simpa [n₂]) (by simp [n₀, n₁])
    (by simpa [n₁]) (by simp [n₀.symm, n₂]) s₁ s₂ sh sh sg sg

private def variationVelocity (h : B.X → Skein.Euclidean b) (g : E → A.X → B.X)
    (f : C.X × ℝ → A.X) (z : E × C.X) :=
  speed (TangleCategory.Euclidean b) (h ∘ (g z.1 ∘ f)) z.2

omit [SecondCountableTopology C.X] in
private lemma smoothAt_variation
    {h : B.X → Skein.Euclidean b} {g : E → A.X → B.X} {f : C.X × ℝ → A.X}
    {p : E} {x : C.X}
    (sf : SmoothAt (C.prod R) A f (x, 0))
    (sg : SmoothAt ((vec E).prod A) B (uncurry g) (p, f (x, 0)))
    (sh : SmoothAt B (TangleCategory.Euclidean b) h (g p (f (x, 0)))) :
    SmoothAt ((vec E).prod C) (TangleCategory.Euclidean b) (variationVelocity A B C h g f)
      (p, x) := by
  let N := ((vec E).prod C).prod R
  let F (y : N.X) := f (y.1.2, y.2)
  let z : N.X := ((p, x), (0 : ℝ))
  have hf : SmoothAt N A F z :=
    ((smoothAt_fst (z := z)).snd.pair smoothAt_snd).comp_smoothMap (g := f) sf
  have hp : SmoothAt N (vec E) (fun y => y.1.1) z := smoothAt_fst.fst
  have hl :=
    ((hp.pair hf).comp_smoothMap (g := uncurry g) sg).comp_smoothMap
      (C := TangleCategory.Euclidean b) (g := h) sh
  exact hl.speed_vec

omit [SecondCountableTopology C.X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] in
private lemma velocity_comp
    {h : B.X → Skein.Euclidean b} {g : E → A.X → B.X} {f : C.X × ℝ → A.X}
    {p : E} {x : C.X}
    (sf : SmoothAt (C.prod R) A f (x, 0))
    (sg : SmoothAt A B (g p) (f (x, 0)))
    (sh : SmoothAt B (TangleCategory.Euclidean b) h (g p (f (x, 0)))) :
    variationVelocity A B C h g f (p, x) =
      derivAt B (TangleCategory.Euclidean b) h (g p (f (x, 0))) (derivAt A B (g p) (f (x, 0))
          (speed A f x)) := by
  change speed (TangleCategory.Euclidean b) (h ∘ (g p ∘ f)) x = _
  rw [(sg.comp sf).speed_comp sh, sf.speed_comp sg]
  rfl

omit [SecondCountableTopology C.X] in
private lemma deriv_variation
    {h : B.X → Skein.Euclidean b} {g : E → A.X → B.X} {f : C.X × ℝ → A.X}
    {p q : E} {x : C.X}
    (sf : SmoothAt (C.prod R) A f (x, 0))
    (sg : SmoothAt ((vec E).prod A) B (uncurry g) (p, f (x, 0)))
    (sh : SmoothAt B (TangleCategory.Euclidean b) h (g p (f (x, 0))))
    (eq : ∀ t : ℝ, g (p+t • q) (f (x, 0)) = g p (f (x, 0)))
    {v : ModelSpace B}
    (tilt : ∀ t : ℝ, derivAt A B (g (p+t • q)) (f (x, 0)) (speed A f x) =
      derivAt A B (g p) (f (x, 0)) (speed A f x) + t • v) :
    derivAt ((vec E).prod C) (TangleCategory.Euclidean b) (variationVelocity A B C h g f) (p, x)
      (q, 0) =
      derivAt B (TangleCategory.Euclidean b) h (g p (f (x, 0))) v := by
  have hsmooth := smoothAt_variation A B C sf sg sh
  have near : ∀ᶠ t : ℝ in 𝓝 0, SmoothAt ((vec E).prod A) B (uncurry g) (p+t • q, f (x, 0)) := by
    have l : ContinuousAt (fun t : ℝ => (p+t • q,f (x,0))) 0 := by fun_prop
    exact l.eventually (by simp only [zero_smul, add_zero]; exact sg.near)
  let L := derivAt B (TangleCategory.Euclidean b) h (g p (f (x, 0)))
  let w := L (derivAt A B (g p) (f (x, 0)) (speed A f x))
  have comp : (fun t : ℝ => variationVelocity A B C h g f (p+t • q, x)) =ᶠ[𝓝 0]
      (fun t => w + t • L v) := by
    filter_upwards [near] with t ht
    rw [velocity_comp A B C sf ht.slice (by rw [eq]; exact sh), eq, tilt, map_add, map_smul]
  erw [← hsmooth.d_slice_left, deriv_eq_velocity _ hsmooth.slice_left q, d_congr comp]
  exact velocity_affine (TangleCategory.Euclidean b).atlas.dim _ _

theorem haarAE_varyDerivative (s : Set A.X) (n : ℕ) (dim : c < b)
    (g : E → A.X → B.X) (f : C.X × ℝ → A.X) :
    ∀ᶠ p in haarAE E, PerturbationAt A B s n g p → ∀ x,
      f (x, 0) ∈ s → SmoothAt (C.prod R) A f (x, 0) → speed A f x ≠ 0 →
      derivAt A B (g p) (f (x, 0)) (speed A f x) ≠ 0 := by
  suffices ∀ᶠ p in haarAE E, ∀ x, PerturbationAt A B s n g p →
      f (x, 0) ∈ s → SmoothAt (C.prod R) A f (x, 0) → speed A f x ≠ 0 →
      derivAt A B (g p) (f (x, 0)) (speed A f x) ≠ 0 from
    this.mono fun _ hp hr x => hp x hr
  apply haarAE_avoid (E := E) rfl C
  intro p x bad
  push Not at bad
  obtain ⟨hr, hx, sf, ne, zero⟩ := bad
  have sg := hr.smoothAt _ hx
  obtain ⟨h, hh⟩ : ∃ h : PartialDiffeo B (TangleCategory.Euclidean b), g p (f (x, 0)) ∈ h.source :=
    B.atlas.exists_euclidean_chart _
  have sh := (localDiffeoAt_partialDiffeo h hh).smoothAt
  refine ⟨b, dim, TangleCategory.Euclidean b, variationVelocity A B C h g f,
      smoothAt_variation A B C sf sg sh, ?_, ?_⟩
  · intro v
    obtain ⟨w, rfl⟩ := (localDiffeoAt_partialDiffeo h hh).bij.2 v
    obtain ⟨q, hq⟩ := hr.varyDerivative _ hx ∅ (by simp) (by simp) _ ne w
    exact ⟨(q, 0), deriv_variation A B C sf sg sh (fun t => (hq t).1) (fun t => (hq t).2.1)⟩
  have ss : SmoothAt C A (fun y => f (y, 0)) x := sf.slice_left
  have hc : ContinuousAt (composeFamily A B C g (fun y => f (y, 0))) (p, x) :=
    (smoothAt_composeFamily A B C sg ss).continuous
  filter_upwards [hc.eventually sh.near] with ⟨r, y⟩ sh' bad
  push Not at bad
  obtain ⟨hr', hy, sf', _, zero'⟩ := bad
  rw [velocity_comp A B C sf' (hr'.smoothAt _ hy).slice sh', velocity_comp A B C sf sg.slice sh,
      zero', zero]
  rw [map_zero, map_zero]

theorem haarAE_velocity (s : Set A.X) (n : ℕ) (hn : 1 ≤ n) (dim : c < b+b)
    (g : E → A.X → B.X) (f j : C.X × ℝ → A.X) :
    ∀ᶠ p in haarAE E, PerturbationAt A B s n g p → ∀ x,
      f (x, 0) ∈ s → f (x, 0) ≠ j (x, 0) →
      SmoothAt (C.prod R) A f (x, 0) → SmoothAt (C.prod R) A j (x, 0) →
      SmoothAt ((vec E).prod A) B (uncurry g) (p, j (x, 0)) → speed A f x ≠ 0 →
      g p (f (x, 0)) = g p (j (x, 0)) →
      derivAt A B (g p) (f (x, 0)) (speed A f x) ≠ derivAt A B (g p) (j (x, 0)) (speed A j x) := by
  suffices ∀ᶠ p in haarAE E, ∀ x, PerturbationAt A B s n g p →
      f (x, 0) ∈ s → f (x, 0) ≠ j (x, 0) →
      SmoothAt (C.prod R) A f (x, 0) → SmoothAt (C.prod R) A j (x, 0) →
      SmoothAt ((vec E).prod A) B (uncurry g) (p, j (x, 0)) → speed A f x ≠ 0 →
      g p (f (x, 0)) = g p (j (x, 0)) →
      derivAt A B (g p) (f (x, 0)) (speed A f x) ≠ derivAt A B (g p) (j (x, 0)) (speed A j x) from
    this.mono fun _ hp hr x => hp x hr
  apply haarAE_patch (E := E)
  intro p₀ x₀ bad
  push Not at bad
  obtain ⟨hr, hx, _, sf, _⟩ := bad
  have start := smoothAt_composeFamily A B C (hr.smoothAt _ hx) sf.slice_left
  obtain ⟨h, hh⟩ :
      ∃ h : PartialDiffeo B (TangleCategory.Euclidean b), g p₀ (f (x₀, 0)) ∈ h.source :=
    B.atlas.exists_euclidean_chart _
  refine ⟨_, start.continuous.eventually (localDiffeoAt_partialDiffeo h hh).near, ?_⟩
  let F := composeFamily A B C g (fun y => f (y, 0))
  let J := composeFamily A B C g (fun y => j (y, 0))
  let U := variationVelocity A B C h g f
  let V' := variationVelocity A B C h g j
  let D := B.prod (TangleCategory.Euclidean b)
  filter_upwards [haarAE_cross (E := E) D C (fun z => (F z, U z)) (fun z => (J z, V' z))] with p hp
  intro x hy hr hx ne sf sj sg nv eq ev
  have hv : LocalDiffeoAt B (TangleCategory.Euclidean b) h (g p (f (x, 0))) := hy
  have sh := hv.smoothAt
  have sh' : SmoothAt B (TangleCategory.Euclidean b) h (g p (j (x, 0))) := eq ▸ sh
  have sa := hr.smoothAt _ hx
  have sF := smoothAt_composeFamily A B C sa sf.slice_left
  have sJ := smoothAt_composeFamily A B C sg sj.slice_left
  have sU := smoothAt_variation A B C sf sa sh
  have sV := smoothAt_variation A B C sj sg sh'
  have suv : U (p, x) = V' (p, x) := by
    unfold U V'
    rw [velocity_comp A B C sf sa.slice sh, velocity_comp A B C sj sg.slice sh', eq, ev]
  have no (T : ModelSpace C →L[ℝ] ModelSpace D) : ¬ Surjective T := by
    intro sur
    have d := LinearMap.finrank_le_finrank_of_surjective
      (show Surjective T.toLinearMap from sur)
    rw [C.atlas.dim, D.atlas.dim] at d
    exact dim.not_ge d
  apply no _ (hp x (sF.pair sU) (sJ.pair sV) (Prod.ext eq suv) ?_)
  let N := (vec E).prod C
  let df := derivAt N B F (p, x)
  let dj := derivAt N B J (p, x)
  let du := derivAt N (TangleCategory.Euclidean b) U (p, x)
  let dv := derivAt N (TangleCategory.Euclidean b) V' (p, x)
  rintro ⟨v, w⟩
  obtain ⟨q, hq, sq⟩ := hr.move _ hx {j (x, 0)} (by simpa) (by simpa) v
  let z : ModelSpace N := (q, 0)
  have qf : df z = v := (sF.d_slice_left q).symm.trans hq
  have qj : dj z = 0 := fixed A B C sJ (fun t => (sq t _ (by simp)).1)
  obtain ⟨e, he⟩ := hv.bij.2 (w - (du z - dv z))
  obtain ⟨r, sr⟩ := hr.varyDerivative _ hx {j (x, 0)} (by simpa) (by simpa) _ nv e
  have freeze t := (sr t).2.2 _ (show j (x, 0) ∈ ({j (x, 0)} : Finset A.X) from by simp)
  let y : ModelSpace N := (r, 0)
  have yf : df y = 0 := fixed A B C sF (fun t => (sr t).1)
  have yj : dj y = 0 := fixed A B C sJ (fun t => (freeze t).1)
  have yu : du y = w - (du z - dv z) :=
    (deriv_variation A B C sf sa sh (fun t => (sr t).1) (fun t => (sr t).2.1)).trans he
  have yv : dv y = 0 := by
    refine (deriv_variation A B C sj sg sh' (fun t => (freeze t).1) (v := 0) ?_).trans (map_zero _)
    intro t
    rw [(freeze t).2 sg.slice, smul_zero, add_zero]
  refine ⟨z+y, ?_⟩
  erw [sF.d_pair sU, sJ.d_pair sV]
  change (df (z+y) - dj (z+y), du (z+y) - dv (z+y)) = (v, w)
  rw [map_add, map_add, map_add, map_add, qf, yf, qj, yj, yu, yv]
  congr 1 <;> abel

end

end OAI.Geometry.Skein.FramedFamily
