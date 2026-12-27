module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Torus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Along

/-!
# Leaves

A leaf packages an elliptic Weierstrass curve over a ring (the ring of
functions on a modular curve base), with complex uniformization data.

Here we construct the schemes `X` used in the Eisenstein argument,
as powers over the base. We give their charts and prove elementary
properties of these charts (holomorphicity and local inversion elsewhere).
We construct the operations of combining coordinates via the group law.
Also morphisms between two such families from maps on base and cubic fibers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology
open BSD.Common BSD.Common.Cubic

namespace BSD.P6.Esis.Y

open Edge
open scoped Matrix

variable {D t : ℕ} {A : Type} [CommRing A] [Algebra ℚ A]
variable (W : WeierstrassCurve A) [W.IsElliptic]

/-- Projection to the torus. -/
def per (z : ℂ) : ℂ →+ Tor := proj.comp (pair z).toAddMonoidHom

lemma per_coord {z : ℂ} (hz : 0 < z.im) (x : Row ℝ) : per z (coord z x) = proj x :=
  congrArg proj (pair_coord hz _)

abbrev base (A : Type) [CommRing A] [Algebra ℚ A] : Sch ℚ :=
  Sch.spec (algebraMap ℚ A)


structure Leaf (D : ℕ) [NeZero D] (W : WeierstrassCurve A) [W.IsElliptic] where
  base_dim : SmoothOfRelativeDimension 1 (base A).scheme.hom
  pt : Label D → ℂ → (base A).pts ℂ
  fib (M : Label D) (z : ℂ) : Tor →+ (grp W).pt (pt M z).val
  sec : Row (ZMod D) → (grp W).pt (.id A)
  x : Label D → ℂ → Tor → ℂ
  y : Label D → ℂ → Tor → ℂ
  -- Uniformization
  pt_onto (q : (base A).pts ℂ) : ∃ M z, 0 < z.im ∧ pt M z = q
  pt_inj (M) {z} : 0 < z.im → ∃ s ∈ 𝓝 z, Set.InjOn (pt M) s
  pt_hol (M) {z : ℂ} : 0 < z.im → ∀ a, AnalyticAt ℂ (fun w => (pt M w).val a) z
  fib_bij (M) {z} : 0 < z.im → Function.Bijective (fib M z)
  sec_eval (M) {z : ℂ} (hz : 0 < z.im) (P) :
    (grp W).map (pt M z).val rfl (sec P) = fib M z (spot M P)
  -- Modular transformations
  pt_match {M M'} {z z' : ℂ} : 0 < z.im → 0 < z'.im →
    pt M z = pt M' z' → ∃ γ : Mob, tag γ M = M' ∧ mz γ z = z'
  pt_switch (γ : Mob) (M) {z : ℂ} (hz : 0 < z.im) :
    pt (tag γ M) (mz γ z) = pt M z

  fib_switch (γ : Mob) (M) {z : ℂ} (hz : 0 < z.im) (w : ℂ) :
    (grp W).map (.id ℂ) (congrArg Subtype.val (pt_switch γ M hz))
        (fib (tag γ M) (mz γ z) (per (mz γ z) (w / md γ z))) =
      fib M z (per z w)
  -- Coordinates
  fib_aff (M) {z : ℂ} (hz : 0 < z.im) {a} (ha : a ≠ 0) :
    ∃ h, fib M z a = aff W (pt M z).val (x M z a) (y M z a) h
  xy_hol (M) {z : ℂ} (hz : 0 < z.im) {w : ℂ} (hw : per z w ≠ 0) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => x M v.1 (per v.1 v.2)) (z,w) ∧
    AnalyticAt ℂ (fun v : ℂ × ℂ => y M v.1 (per v.1 v.2)) (z,w)
  frame (M) {p : Tor} (hp : p + p ≠ 0) :
    Frame p (fun z a => x M z a - x M z p)

/-! ### The power X -/

abbrev X (t : ℕ) : Sch ℚ :=
  (Sch.pi (fun _ : Fin t => space W)).restrict (algebraMap ℚ A)

abbrev π (t : ℕ) : X W t ⟶ base A :=
  (Sch.pi (fun _ : Fin t => space W)).projRestrict _

abbrev C : Sch ℚ := (space W).restrict (algebraMap ℚ A)

section

variable {R : Type} [CommRing R] {s : ℚ →+* R} {W}

omit [W.IsElliptic]

lemma Xeq {a b : (base A).pt s} {x : Fin t → (space W).pt a.val}
    {y : Fin t → (space W).pt b.val}
    (e : a = b) (h : ∀ i, (space W).map (.id R) (congrArg Subtype.val e) (x i) = y i) :
    (⟨a,x⟩ : (X W t).pt s) = ⟨b,y⟩ := by
  subst b
  exact congrArg _ (funext (fun i => ((space W).map_id _).symm.trans (h i)))

lemma Ceq {a b : (base A).pt s} {x : (space W).pt a.val} {y : (space W).pt b.val}
    (e : a = b) (h : (space W).map (.id R) (congrArg Subtype.val e) x = y) :
    (⟨a,x⟩ : (C W).pt s) = ⟨b,y⟩ := by
  subst b
  exact congrArg _ (((space W).map_id _).symm.trans h)

end

namespace Leaf
variable {W} [NeZero D] (L : Leaf D W)

/-- Flat uniformization chart. -/
def ch (M : Label D) (q : Plane t) : (X W t).pts ℂ :=
  ⟨L.pt M q.1,fun i => L.fib M q.1 (positions q.2 i)⟩

theorem π_ch (M) (q : Plane t) :
    (π W t).onPts ℂ (L.ch M q) = L.pt M q.1 := rfl

theorem ch_add (M) (n) (q : Plane t) : L.ch M (addL n q) = L.ch M q := by
  simp [ch, addL]

lemma per_toHol {q : Plane t} (hq : 0 < q.1.im) (i : Fin t) :
    per q.1 ((toHol q).2 i) = positions q.2 i :=
  per_coord hq (row _ i)

theorem ch_switch (γ : Mob) (M) {q : Plane t} (hq : 0 < q.1.im) :
    L.ch (tag γ M) (move γ q) = L.ch M q := by
  refine Xeq (L.pt_switch γ M hq) (fun i => ?_)
  rw [← per_toHol hq, ← per_toHol (move_pos γ hq), toHol_move γ hq]
  exact L.fib_switch γ M hq _

theorem ch_onto (p : (X W t).pts ℂ) :
    ∃ M, ∃ (q : Plane t), 0 < q.1.im ∧ L.ch M q = p := by
  obtain ⟨p,x⟩ := p
  obtain ⟨M,z,hz,rfl⟩ := L.pt_onto p
  choose a ha using fun i => (L.fib_bij M hz).2 (x i)
  obtain ⟨u,rfl⟩ := positions_surjective a
  exact ⟨M,(z,u),hz,congrArg (Sigma.mk _) (funext ha)⟩

theorem ch_match {M M'} {q q' : Plane t} (hq : 0 < q.1.im) (hq' : 0 < q'.1.im)
    (e : L.ch M q = L.ch M' q') :
    ∃ (γ : Mob) (n : FCoord t ℤ), tag γ M = M' ∧ addL n (move γ q) = q' := by
  obtain ⟨z',x⟩ := q'
  obtain ⟨γ,rfl,rfl⟩ := L.pt_match hq hq' (congrArg ((π W t).onPts ℂ) e)
  rw [← L.ch_switch γ M hq] at e
  have h : positions (x - (move γ q).2) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact funext fun i => (L.fib_bij (tag γ M) hq').1
      (congrFun (Sigma.mk.inj_iff.mp e.symm).2.eq i)
  obtain ⟨n,hn⟩ := (positions_eq_zero _).mp h
  exact ⟨γ,n,rfl,Prod.ext rfl (by simp [addL,← hn])⟩

section Linear

variable (v : Fin t → ℤ) (P : Row (ZMod D))

/-- Linear combination and translation by a marked section. -/
def rowRel : Sch.pi (fun _ : Fin t => space W) ⟶ space W where
  app f x := (∑ i, v i • (show (grp W).pt f from x i)) + (grp W).map f rfl (L.sec P)
  naturality := by
    intro S T _ _ f g r hr x
    let φ := (grp W).map r hr
    change (∑ i, v i • φ (x i)) + _ = φ ((∑ i, v i • (show (grp W).pt f from x i)) + _)
    rw [map_add, map_sum]
    simp only [map_zsmul]
    exact congrArg (_ + ·) ((grp W).map_map_eq hr _).symm

abbrev rowMap : X W t ⟶ C W := (L.rowRel v P).restrict _

theorem rowRel_fib (M) {z : ℂ} (hz : 0 < z.im) (x : Fin t → Tor) :
    (L.rowRel v P).app _ (fun i => L.fib M z (x i)) =
      L.fib M z ((∑ i, v i • x i) + spot M P) := by
  rw [map_add, map_sum, ← L.sec_eval M hz]
  simp only [map_zsmul]
  rfl

theorem rowMap_ch (M) {q : Plane t} (hq : 0 < q.1.im) :
    (L.rowMap v P).onPts ℂ (L.ch M q) =
      ⟨L.pt M q.1,L.fib M q.1 ((∑ i, v i • positions q.2 i) + spot M P)⟩ :=
  congrArg (Sigma.mk _) (L.rowRel_fib v P M hq _)

variable {t' : ℕ} (B : Fin t' → Fin t → ℤ) (p : Fin t' → Row (ZMod D))

abbrev matrixRel :
    Sch.pi (fun _ : Fin t => space W) ⟶ Sch.pi (fun _ : Fin t' => space W) :=
  Sch.piLift (fun i => L.rowRel (B i) (p i))

/-- Linear combinations and translations. -/
abbrev matrixMap : X W t ⟶ X W t' := (L.matrixRel B p).restrict _

theorem matrixMap_ch (M) {z : ℂ} (hz : 0 < z.im) {x : Fiber t} {y : Fiber t'}
    (h : ∀ i, positions y i = (∑ j, B i j • positions x j) + spot M (p i)) :
    (L.matrixMap B p).onPts ℂ (L.ch M (z,x)) = L.ch M (z,y) :=
  congrArg (Sigma.mk _) (funext fun i => (L.rowRel_fib _ _ M hz _).trans
    (congrArg (L.fib M z) (h i).symm))

end Linear

section Reread

variable {D' : ℕ} [NeZero D'] {A' : Type} [CommRing A'] [Algebra ℚ A']
variable {V : WeierstrassCurve A'} [V.IsElliptic]
variable (L' : Leaf D' V) (d : Label D → Label D')

/-- Map between two cubic families, compatible with charts.
We use this for the deck action, and for reduction in level. -/
structure Turn where
  baseMap : A' →+* A
  rel : space W ⟶ (space V).bc baseMap
  base_eq (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    (L.pt M z).val.comp baseMap = (L'.pt (d M) z).val
  rel_eq (M) {z : ℂ} (hz : 0 < z.im) (x : Tor) :
    (space V).map (.id ℂ) (base_eq M hz) (rel.app _ (L.fib M z x)) = L'.fib (d M) z x

variable {L L' d} (u : L.Turn L' d)

namespace Turn

def down : base A ⟶ base A' := Sch.specMap u.baseMap (Subsingleton.elim _ _)

theorem down_pt (M) {z : ℂ} (hz : 0 < z.im) :
    u.down.onPts ℂ (L.pt M z) = L'.pt (d M) z :=
  Subtype.ext (u.base_eq M hz)

def hom (t) : X W t ⟶ X V t where
  app s x := ⟨u.down.app s x.1,fun i => u.rel.app _ (x.2 i)⟩
  naturality j _ x :=
    congrArg (Sigma.mk _) (funext fun i => u.rel.naturality j rfl (x.2 i))

theorem hom_ch (M) {q : Plane t} (hq : 0 < q.1.im) :
    (u.hom t).onPts ℂ (L.ch M q) = L'.ch (d M) q :=
  Xeq (u.down_pt M hq) (fun _ => u.rel_eq M hq _)

end Turn

end Reread

end Leaf

/-! ### Discreteness -/

variable {z : ℂ}

lemma near_pos {z : ℂ} (hz : 0 < z.im) : ∀ᶠ z' in 𝓝 z, 0 < z'.im :=
  Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)

lemma pair_cont (hz : 0 < z.im) (w : ℂ) :
    ContinuousAt (fun q : ℂ × ℂ => pair q.1 q.2) (z,w) := by
  rw [continuousAt_pi]
  intro i
  fin_cases i <;> simp [pair_apply] <;> fun_prop (disch := exact hz.ne')

lemma per_cont (hz : 0 < z.im) (w : ℂ) :
    ContinuousAt (fun q : ℂ × ℂ => per q.1 q.2) (z,w) :=
  continuous_proj.continuousAt.comp (pair_cont hz _)

lemma row_near (n : Row ℤ) :
    ∀ᶠ x in 𝓝 (rowCast ℝ n), ∀ m : Row ℤ, rowCast ℝ m = x → m = n := by
  have h (i : Fin 2) : ∀ᶠ x in 𝓝 (rowCast ℝ n), |x i - (n i : ℝ)| < 1 :=
    ((continuous_apply i).sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [eventually_all.mpr h] with x hx
  rintro m rfl
  funext i
  simp only [rowCast_apply] at hx
  have : |m i - n i| < 1 := by exact_mod_cast hx i
  rw [abs_lt] at this
  omega

lemma vz_near (hz : 0 < z.im) (n : Row ℤ) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (z,vz n z), ∀ m : Row ℤ, vz m q.1 = q.2 → m = n := by
  have h : pair z (vz n z) = rowCast ℝ n := by rw [← coord_cast,pair_coord hz]
  filter_upwards [continuous_fst.continuousAt.eventually (near_pos hz),
    (pair_cont hz _).eventually (h.symm ▸ row_near n)] with q hq hv m e
  exact hv m (by rw [← e,← coord_cast,pair_coord hq])

lemma per_near_zero (hz : 0 < z.im) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (z,0), per q.1 q.2 = 0 → q.2 = 0 := by
  have h := vz_near hz 0
  rw [show vz 0 z = 0 by simp [vz]] at h
  filter_upwards [continuous_fst.continuousAt.eventually (near_pos hz), h]
    with q hq hv e
  obtain ⟨m,hm⟩ := (proj_eq_zero (pair q.1 q.2)).mp e
  have f : vz m q.1 = q.2 := by rw [← coord_cast,← hm,coord_pair hq]
  rw [← f,hv m f]
  simp [vz]

lemma per_inj (hz : 0 < z.im) (w : ℂ) : ∃ s ∈ 𝓝 w, Set.InjOn (per z) s := by
  have h : Tendsto (fun p : ℂ × ℂ => (z,p.1 - p.2)) (𝓝 (w,w)) (𝓝 (z,0)) := by
    simpa using tendsto_const_nhds (x := z) |>.prodMk_nhds
      ((continuous_fst.sub continuous_snd).tendsto (w,w))
  have h' := h.eventually (per_near_zero hz)
  rw [nhds_prod_eq] at h'
  obtain ⟨s,hs,hs'⟩ := mem_prod_same_iff.mp h'
  exact ⟨s,hs,fun x hx y hy e => sub_eq_zero.mp
    (hs' (a := (x,y)) ⟨hx,hy⟩ (by simp [e]))⟩

end BSD.P6.Esis.Y

end OAI.NumberTheory.BirchSwinnertonDyer
