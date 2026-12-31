module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.HoloSpec
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Generate
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Propagate
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

open Filter Topology Set
open scoped ContDiff Matrix.Norms.Operator

variable {P : Dock}

section Joins

/-- Fix a leading coefficient function in the shear law, and scaling exponent. -/
structure Setup (P : Dock) where
  rules : IsDock P
  l : ℕ
  odd : Odd l
  f : ℝ → ℝ
  sf : CAt ∞ f 0
  lead : f 0 ≠ 0
  eq : ∀ y > 0, P.shear y = f y / Real.sqrt y ^ 3

lemma setup (h : IsDock P) {l} (hl : Odd l) :
    ∃ S : Setup P, S.l = l := by
  obtain ⟨f, hs, hn, he⟩ := h.shear_law
  exact ⟨⟨h, l, hl, f, hs, hn, he⟩, rfl⟩

namespace Setup

variable (S : Setup P)

def r (s : ℝ) := s ^ (2 * S.l)
def k (s : ℝ) := s ^ (3 * S.l)

lemma r_sq (s : ℝ) : S.r s = (s ^ 2) ^ S.l := pow_mul ..
@[simp] lemma r_zero : S.r 0 = 0 := zero_pow (mul_ne_zero (by decide) S.odd.pos.ne')
@[simp] lemma r_neg (s : ℝ) : S.r (-s) = S.r s := by rw [r_sq, neg_sq, r_sq]

lemma odd_k : Odd (3 * S.l) := (by decide : Odd 3).mul S.odd
@[simp] lemma k_zero : S.k 0 = 0 := zero_pow S.odd_k.pos.ne'

lemma sr : CAt ∞ S.r 0 := CAt.id.pow _
lemma sk : CAt ∞ S.k 0 := CAt.id.pow _

/-- Extended rescaled shear; agrees for positive s. -/
def U (s a : ℝ) : ℝ := S.f (S.r s * a) / Real.sqrt a ^ 3

variable {a : ℝ}

lemma smooth (ha : 0 < a) : CAt ∞ (Function.uncurry S.U) (0, a) := by
  have hs : CAt ∞ Real.sqrt a :=
    (eventually_ne_nhds ha.ne').mono fun _ h => contDiffAt_id.sqrt h
  unfold Function.uncurry U
  cd [S.sf, S.sr, hs]
  · simp
  · positivity

lemma slope (ha : 0 < a) : deriv (S.U 0) a ≠ 0 := by
  unfold U
  simp only [r_zero, zero_mul]
  have hd : Dx a 1 (fun x => S.f 0 / Real.sqrt x ^ 3)
      (-(3 * S.f 0) / (2 * Real.sqrt a ^ 5)) := by
    cd
    · positivity
    · positivity
    · norm_num; vector [show Real.sqrt a ≠ 0 by positivity]
  change fderiv ℝ _ a 1 ≠ 0
  rw [hd.eq]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) S.lead)) (by positivity)

lemma tendsto_binding (ha : 0 < a) :
    Tendsto (fun p => S.r p.1 * p.2) (plus a) (𝓝[>] (0 : ℝ)) := by
  have hp : ∀ᶠ p in plus a, 0 < p.2 := tendsto_snd (Ioi_mem_nhds ha)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, (plus_pos.and hp).mono fun _ h =>
    mul_pos (pow_pos h.1 _) h.2⟩
  have h : CAt ∞ (fun p => S.r p.1 * p.2) (0, a) := by cd [S.sr]
  simpa only [r_zero, zero_mul] using h.continuousAt.tendsto.mono_left plus_le

lemma scale {s : ℝ} (hs : 0 < s) (ha : 0 < a) :
    S.U s a = S.k s * P.shear (S.r s * a) := by
  have hr : 0 < S.r s := pow_pos hs _
  rw [U, S.eq _ (mul_pos hr ha), Real.sqrt_mul hr.le]
  have hk : Real.sqrt (S.r s) ^ 3 = S.k s := by
    rw [r, mul_comm, pow_mul, Real.sqrt_sq (pow_pos hs _).le, k, ← pow_mul, mul_comm]
  rw [mul_pow, hk]
  vector [show S.k s ≠ 0 from (pow_pos hs _).ne']

end Setup

/-!
## Tiles and joins

For a passage, `tile` collects its first order jet at one point:
* transport T, end phases φ (input) and ψ (output);
* logarithmic transport derivatives X, Y;
* phase derivatives.

All x/input derivatives taken in direction d, y/output in direction e.
These scales will be 1 (derivative in physical binding coordinates) or r
(derivative w.r.t. scaled binding = binding/r, at the gates resolved by scaling).

`head`: just T, φ, φx and X. We'll compute it for a chain
by successively adding passages on the left, keeping track of how it
changes — i.e., of backreaction of the winding condition as well.
-/

@[ext] structure Head where
  T : Mat
  φ : ℝ
  φx : ℝ
  X : Mat

@[ext] structure Tile extends Head where
  ψ : ℝ
  ψx : ℝ
  ψy : ℝ
  φy : ℝ
  Y : Mat

def T (f : Passage) (z : Plane) : Mat := (f z).2
def φ (f : Passage) (z : Plane) : ℝ := (f z).1.1
def ψ (f : Passage) (z : Plane) : ℝ := (f z).1.2

def head (f : Passage) (z : Plane) (d : ℝ) : Head where
  T := T f z
  φ := φ f z
  φx := fderiv ℝ (φ f) z (d, 0)
  X := rate (T f) z (d, 0)

def tile (f : Passage) (z : Plane) (d e : ℝ) : Tile where
  toHead := head f z d
  ψ := ψ f z
  ψx := fderiv ℝ (ψ f) z (d, 0)
  ψy := fderiv ℝ (ψ f) z (0, e)
  φy := fderiv ℝ (φ f) z (0, e)
  Y := rate (T f) z (0, e)

/-- Realizability of these head data by an actual passage. -/
def Valid (P : Dock) (z : Plane) (d : ℝ) (h : Head) : Prop :=
  ∃ f, P.valid f z ∧ h = head f z d

/-- Realizability of these tile data by an actual passage. -/
def Live (P : Dock) (z : Plane) (d e : ℝ) (t : Tile) : Prop :=
  ∃ f, P.valid f z ∧ t = tile f z d e

variable {z : Plane} {d e : ℝ} {t : Tile} {h : Head}

lemma Live.head (ht : Live P z d e t) : Valid P z d t.toHead := by
  obtain ⟨f, hf, rfl⟩ := ht
  exact ⟨f, hf, rfl⟩

lemma Valid.value (hh : Valid P 0 d h) : h.T ∈ P.values := by
  obtain ⟨f, hf, rfl⟩ := hh
  exact ⟨f, hf, rfl⟩

lemma Valid.special (hh : Valid P z d h) (hP : IsDock P) : Special h.T := by
  obtain ⟨f, hf, rfl⟩ := hh
  exact hP.special hf

lemma IsDock.cAt (hP : IsDock P) {f} (hf : P.valid f z) : CAt ∞ f z :=
  (hP.persists hf).mono fun _ h => hP.smooth h

/-- Rate of change of composite transport as the middle binding varies,
in its chosen scale. -/
def dial (t : Tile) (h : Head) : Mat := adj t.T⁻¹ h.X + t.Y

namespace Setup

variable (S : Setup P)

def step (s : ℝ) : ℝ := S.k s * P.period
def Round (s v : ℝ) : Prop := ∃ n : ℤ, v = n * S.step s

/-- Scaled winding mismatch (to be an integer times `step`). -/
def A (s a : ℝ) (t : Tile) (h : Head) :=
  S.U s a + S.k s * (t.ψ - h.φ)

/-- Its derivative in the internal binding in the scaled coordinate. -/
def D (s a : ℝ) (t : Tile) (h : Head) :=
  deriv (S.U s) a + S.k s * (t.ψy - h.φx)

/-- Minus the response of this coordinate to varying the input binding,
at fixed winding. -/
def δ (s a : ℝ) (t : Tile) (h : Head) :=
  S.k s * (t.ψx / S.D s a t h)

def join (s a : ℝ) (t : Tile) (h : Head) : Head where
  T := h.T * t.T
  φ := t.φ
  φx := t.φx - S.δ s a t h * t.φy
  X := t.X - S.δ s a t h • dial t h

/-- Implicit equation with computed first derivative in a chosen direction. -/
private lemma solve {F : Plane × ℝ → ℝ} {a k B D : ℝ} {u : Plane}
    (hf : CAt ∞ F (z, a)) (h0 : F (z, a) = 0) (hne : D ≠ 0)
    (hd : ∀ c v : ℝ, Dx (z, a) (c • u, v) F (c * k * B + v * D)) :
    ∃ b, b z = a ∧ CAt ∞ b z ∧ Dx z u b (-(k * (B / D))) ∧
      ∀ᶠ x in 𝓝 z, F (x, b x) = 0 := by
  have hi : Dx (z, a) (0, 1) F D := by simpa using hd 0 1
  have eq : fderiv ℝ (fun s => F (z, s)) a 1 = D :=
    (hi.comp ((Dx.const a 1 z).prodMk (Dx.id ..))).eq
  obtain ⟨b, rfl, hb, he, -⟩ := hf.exists_implicit (by simp) h0
    (isInvertible_real (eq.trans_ne hne))
  refine ⟨b, rfl, hb, ?_, he⟩
  have db := Dx.fderiv (hb.differentiableAt (by simp)) u
  have h := hd 1 (fderiv ℝ b z u)
  rw [one_smul] at h
  have hv := derivative_constant (h.comp (f := fun y => (y, b y)) ((Dx.id z u).prodMk db)) 0 he
  exact db.congr (by vector [hne, hv])

/-- The head of a composition. -/
private lemma glued (hP : IsDock P) {f g} {y : Plane → ℝ} {w : ℝ}
    (hf : P.valid f (z.1, y z)) (hg : P.valid g (y z, z.2))
    (dy : Dx z (d, 0) y (e * -w)) :
    let t := tile f (z.1, y z) d e
    let h := head g (y z, z.2) e
    head (glue f g y) z d =
      ⟨h.T * t.T, t.φ, t.φx - w * t.φy, t.X - w • dial t h⟩ := by
  let l : Plane → Plane := fun x => (x.1, y x)
  let r : Plane → Plane := fun x => (y x, x.2)
  have dl : Dx z (d, 0) l (d, e * -w) := (Dx.id z (d, 0)).fst.prodMk dy
  have dr : Dx z (d, 0) r (e * -w, 0) := dy.prodMk (Dx.id z (d, 0)).snd
  have df : DifferentiableAt ℝ (T f) (l z) :=
    (hP.smooth hf).snd.differentiableAt (by simp)
  have dg : DifferentiableAt ℝ (T g) (r z) :=
    (hP.smooth hg).snd.differentiableAt (by simp)
  have dp : DifferentiableAt ℝ (φ f) (l z) :=
    (hP.smooth hf).fst.fst.differentiableAt (by simp)
  simp only [tile, dial, head]
  refine Head.ext rfl rfl ?_ ?_
  · refine ((Dx.fderiv dp _).comp dl).eq.trans ?_
    dsimp only [l]
    vector
  · refine (rate_mul (dg.comp z dr.diff) (df.comp z dl.diff)
      (hP.special hg).unit (hP.special hf).unit _).trans ?_
    rw [rate_comp dg dr, rate_comp df dl]
    simp only [Function.comp_apply, l, r]
    vector

/-- Realizability of a joined head, when joining at the binding r*a
(with scale r) and the phases align. -/
lemma valid {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hm : CAt ∞ (S.U s) a)
    (ht : Live P (z.1, S.r s * a) d (S.r s) t) (hh : Valid P (S.r s * a, z.2) (S.r s) h)
    (hne : S.D s a t h ≠ 0) (round : S.Round s (S.A s a t h)) :
    Valid P z d (S.join s a t h) := by
  obtain ⟨f, hf, rfl⟩ := ht
  obtain ⟨g, hg, rfl⟩ := hh
  obtain ⟨n, hn⟩ := round
  -- Solve the matching equation and compute variation in the internal binding.
  let F (p : Plane × ℝ) :=
    S.U s p.2 + S.k s * (ψ f (p.1.1, S.r s * p.2) - φ g (S.r s * p.2, p.1.2)) - n * S.step s
  have sf : CAt ∞ (ψ f) (z.1, S.r s * a) := (S.rules.cAt hf).fst.snd
  have sg : CAt ∞ (φ g) (S.r s * a, z.2) := (S.rules.cAt hg).fst.fst
  have hF : CAt ∞ F (z, a) := by unfold F; cd [hm, sf, sg]
  obtain ⟨b, rfl, hb, db, he⟩ := solve (u := (d, 0)) (k := S.k s)
    (B := fderiv ℝ (ψ f) (z.1, S.r s * a) (d, 0)) hF (sub_eq_zero.mpr hn) hne (by
      intro c v
      unfold F
      cd [hm, sf, sg]
      simp only [D, tile, head, deriv]
      vector)
  -- The joined head now comes from an actual composition.
  let y (x : Plane) := S.r s * b x
  refine ⟨glue f g y, S.rules.compose (mul_pos (pow_pos hs _) ha) hf hg
    (CAt.const.mul hb) n ?_, (glued S.rules (y := y) hf hg (db.const_mul _)).symm⟩
  filter_upwards [he, hb.continuousAt.eventually (lt_mem_nhds ha)] with x hx hpos
  simp only [F, S.scale hs hpos, step, φ, ψ] at hx
  unfold matchAngle y
  vector [hx, show S.k s ≠ 0 from (pow_pos hs _).ne']

end Setup

/-! ## Smooth families

Package smoothness of tile (head) data and invertibility of T at the center.
No winding or realizability conditions at this stage. -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure HeadOK (h : E → Head) (x : E) : Prop where
  T : CAt ∞ (fun p => (h p).T) x
  φ : CAt ∞ (fun p => (h p).φ) x
  φx : CAt ∞ (fun p => (h p).φx) x
  X : CAt ∞ (fun p => (h p).X) x
  unit : UnitMat (h x).T

structure TileOK (t : E → Tile) (x : E) : Prop extends HeadOK (fun p => (t p).toHead) x where
  ψ : CAt ∞ (fun p => (t p).ψ) x
  ψx : CAt ∞ (fun p => (t p).ψx) x
  ψy : CAt ∞ (fun p => (t p).ψy) x
  φy : CAt ∞ (fun p => (t p).φy) x
  Y : CAt ∞ (fun p => (t p).Y) x

section

variable {t : E → Tile} {h : E → Head} {x : E} {v : F → E} {y : F}

lemma HeadOK.comp (hh : HeadOK h x) (hv : CAt ∞ v y) (he : v y = x) :
    HeadOK (fun p => h (v p)) y := by
  subst x
  exact ⟨hh.T.comp y hv, hh.φ.comp y hv, hh.φx.comp y hv, hh.X.comp y hv, hh.unit⟩

lemma TileOK.comp (ht : TileOK t x) (hv : CAt ∞ v y) (he : v y = x) :
    TileOK (fun p => t (v p)) y := by
  subst x
  exact ⟨ht.toHeadOK.comp hv rfl, ht.ψ.comp y hv, ht.ψx.comp y hv,
    ht.ψy.comp y hv, ht.φy.comp y hv, ht.Y.comp y hv⟩

lemma UnitMat.smooth {f : E → Mat} (hf : CAt ∞ f x) (hu : UnitMat (f x)) :
    CAt ∞ (fun p => (f p)⁻¹) x :=
  (AnalyticAt.cAt hu.analytic).comp x hf

lemma TileOK.adj (ht : TileOK t x) {f : E → Mat} (hf : CAt ∞ f x) :
    CAt ∞ (fun p => adj (t p).T⁻¹ (f p)) x := by
  have hi := ht.unit.smooth ht.T
  exact (hi.mul hf).mul (ht.unit.inv.smooth hi)

lemma TileOK.dial (ht : TileOK t x) (hh : HeadOK h x) :
    CAt ∞ (fun p => dial (t p) (h p)) x :=
  (ht.adj hh.X).add ht.Y

end

/-- Data for joining in a smooth family. `x` is the central auxiliary parameter;
`a` selects the internal binding coordinate. -/
structure Hinge (S : Setup P) (x : E) where
  a : E → ℝ
  t : ℝ × E → Tile
  h : ℝ × E → Head
  pos : 0 < a x
  sa : CAt ∞ a x
  st : TileOK t (0, x)
  sh : HeadOK h (0, x)

namespace Hinge

variable {S : Setup P} {x : E} (J : Hinge S x)

def angle (p : ℝ × E) := S.A p.1 (J.a p.2) (J.t p) (J.h p)
def den (p : ℝ × E) := S.D p.1 (J.a p.2) (J.t p) (J.h p)
def out (p : ℝ × E) := S.join p.1 (J.a p.2) (J.t p) (J.h p)

lemma axis (y : E) : J.angle (0, y) = S.U 0 (J.a y) := by
  simp [angle, Setup.A]

lemma ne : J.den (0, x) ≠ 0 := by
  simpa [den, Setup.D] using S.slope J.pos

lemma smooth : CAt ∞ J.angle (0, x) := by
  exact ((S.smooth J.pos).comp (0, x) (cAt_fst.prodMk (J.sa.comp (0, x) cAt_snd))).add
    ((S.sk.comp (0, x) cAt_fst).mul (J.st.ψ.sub J.sh.φ))

lemma sd : CAt ∞ J.den (0, x) := by
  have h := smooth_auxD (S.smooth J.pos) 1
  exact (h.comp (0, x) (cAt_fst.prodMk (J.sa.comp (0, x) cAt_snd))).add
    ((S.sk.comp (0, x) cAt_fst).mul (J.st.ψy.sub J.sh.φx))

lemma coeff : CAt ∞ (fun p => (J.t p).ψx / J.den p) (0, x) :=
  J.st.ψx.div J.sd J.ne

lemma ok : HeadOK J.out (0, x) := by
  have hδ := (S.sk.comp (0, x) cAt_fst).mul J.coeff
  exact ⟨J.sh.T.mul J.st.T, J.st.φ, J.st.φx.sub (hδ.mul J.st.φy),
    J.st.X.sub (hδ.smul (J.st.dial J.sh)), J.sh.unit.mul J.st.unit⟩

/-- In a neighborhood, realizability passes through joins at alignment.
The denominator stays nonzero due to positivity of the central scaled binding
and the limiting mismatch formula there. -/
lemma valid : ∀ᶠ p in plus x, ∀ {z : Plane} {d},
    Live P (z.1, S.r p.1 * J.a p.2) d (S.r p.1) (J.t p) →
    Valid P (S.r p.1 * J.a p.2, z.2) (S.r p.1) (J.h p) →
    S.Round p.1 (J.angle p) →
    Valid P z d (J.out p) := by
  have h : Tendsto (fun p => (p.1, J.a p.2)) (plus x) (𝓝 (0, J.a x)) :=
    (cAt_fst.prodMk (J.sa.comp (0, x) cAt_snd)).continuousAt.tendsto.mono_left plus_le
  filter_upwards [plus_pos, h.eventually (S.smooth J.pos).eventually,
    (J.sa.continuousAt.tendsto.comp tendsto_snd).eventually (lt_mem_nhds J.pos),
    (J.sd.continuousAt.eventually_ne J.ne).filter_mono plus_le] with p hp hm ha hn z d ht hh
  exact S.valid hp ha (hm.comp _ (CAt.const.prodMk CAt.id)) ht hh hn

end Hinge

lemma tile_ok {f : E → Passage} {u : E → Plane} {d e : E → ℝ} {x : E}
    (hu : CAt ∞ u x) (hd : CAt ∞ d x) (he : CAt ∞ e x)
    (hf : CAt ∞ (Function.uncurry f) (x, u x)) (un : UnitMat (T (f x) (u x))) :
    TileOK (fun p => tile (f p) (u p) (d p) (e p)) x := by
  have h := hf.comp x (CAt.id.prodMk hu)
  have hi := un.smooth h.snd
  have hf' := hf.of_le (m := ∞ + 1) (by simp)
  have t := CAt.fderiv_joint (f := fun p => T (f p)) hf'.snd hu
  have a := CAt.fderiv_joint (f := fun p => φ (f p)) hf'.fst.fst hu
  have b := CAt.fderiv_joint (f := fun p => ψ (f p)) hf'.fst.snd hu
  have d' := hd.prodMk (CAt.const (c := (0 : ℝ)))
  have e' := (CAt.const (c := (0 : ℝ))).prodMk he
  exact ⟨⟨h.snd, h.fst.fst, a.clm_apply d', hi.mul (t.clm_apply d'), un⟩,
    h.fst.snd, b.clm_apply d', b.clm_apply e', a.clm_apply e', hi.mul (t.clm_apply e')⟩

/-!
## Sources of smooth tiles

* Given a `Scaled` family, get smooth tiles with scales r,r.
* Given a cap (parabolic passage), get smooth tiles with scales 1,r on
  the left and smooth heads with scale r on the right (to use with a
  nearby small binding).

In both cases we have realizability for s > 0 near the center.
-/

/-- Re-express a tile in scaled coordinates. -/
lemma IsDock.scale (hP : IsDock P) (f : Passage) {r : ℝ} (hr : r ≠ 0)
    (hg : P.valid (fun x => f (r⁻¹ • x)) (r • z)) :
    Live P (r • z) r r (tile f z 1 1) := by
  let g (x : Plane) := f (r⁻¹ • x)
  let u (x : Plane) := r • x
  have dg : DifferentiableAt ℝ g (u z) :=
    (hP.smooth hg).differentiableAt (by simp)
  have dt : DifferentiableAt ℝ (T g) (u z) := dg.snd
  have da : DifferentiableAt ℝ (φ g) (u z) := dg.fst.fst
  have db : DifferentiableAt ℝ (ψ g) (u z) := dg.fst.snd
  have dx : Dx z (1, 0) u (r, 0) :=
    ((Dx.id ..).const_smul r).congr (by vector)
  have dy : Dx z (0, 1) u (0, r) :=
    ((Dx.id ..).const_smul r).congr (by vector)
  rw [show f = g ∘ u by funext; simp [g, u, hr]]
  exact ⟨g, hg, Tile.ext
    rfl rfl ((Dx.fderiv da _).comp dx).eq (rate_comp dt dx) rfl
    ((Dx.fderiv db _).comp dx).eq ((Dx.fderiv db _).comp dy).eq
    ((Dx.fderiv da _).comp dy).eq (rate_comp dt dy)⟩

/-- A tile from a family in already-scaled coordinates. -/
def middle (f : ℝ → Passage) (p : ℝ × Plane) : Tile :=
  tile (f (p.1 ^ 2)) p.2 1 1

lemma middle_even (f : ℝ → Passage) (s : ℝ) (z : Plane) :
    middle f (-s, z) = middle f (s, z) := by simp [middle]

namespace Setup
variable (S : Setup P) {f : ℝ → Passage}

lemma live (hf : Scaled P S.l f z) : ∀ᶠ p in plus z,
    Live P (S.r p.1 • p.2) (S.r p.1) (S.r p.1) (middle f p) := by
  have ht : Tendsto (fun p => (p.1 ^ 2, p.2)) (plus z) (plus z) := by
    exact (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using! ((continuousAt_fst.pow 2).tendsto.mono_left (plus_le (z := z))),
      plus_pos.mono fun _ h => pow_pos h _⟩).prodMk tendsto_snd
  filter_upwards [ht.eventually hf.2, plus_pos] with p hp hs
  apply S.rules.scale (r := S.r p.1) _ (pow_pos hs _).ne'
  rw [r_sq]
  exact hp

lemma middle_ok (hf : Scaled P S.l f z) : TileOK (middle f) (0, z) := by
  have h : CAt ∞ (Function.uncurry f) (0, z) := hf.1
  have h' : CAt ∞ (fun p => f (p.1.1 ^ 2) p.2) ((0, z), z) := by
    change CAt ∞ (fun p => Function.uncurry f (p.1.1 ^ 2, p.2)) ((0, z), z)
    cd [h]
    simp
  refine tile_ok cAt_snd CAt.const CAt.const h' ?_
  apply Special.unit
  exact isClosed_special.mem_of_tendsto
    ((h'.snd.comp (0, z) (CAt.id.prodMk cAt_snd)).continuousAt.tendsto.mono_left plus_le)
    ((S.live hf).mono fun _ hp => hp.head.special S.rules)

end Setup

/-- Parabolic cap. -/
structure Cap (P : Dock) where
  pass : Passage
  ok : P.valid pass 0

def Cap.T (f : Cap P) := Hol.T f.pass 0
def Cap.X (f : Cap P) := rate (Hol.T f.pass) 0 (1, 0)

lemma Cap.smooth (f : Cap P) (hP : IsDock P) {u : E → Plane} {d e : E → ℝ} {x : E}
    (hu : CAt ∞ u x) (heq : u x = 0) (hd : CAt ∞ d x) (he : CAt ∞ e x) :
    TileOK (fun p => tile f.pass (u p) (d p) (e p)) x := by
  apply tile_ok hu hd he
  · rw [heq]
    exact (hP.cAt f.ok).comp (x, 0) cAt_snd
  · rw [heq]
    exact (hP.special f.ok).unit

namespace Setup
variable (S : Setup P)

def lp (p : Plane) : Plane := (0, S.r p.1 * p.2)
def rp (p : Plane) : Plane := (S.r p.1 * p.2, 0)

@[simp] lemma lp_zero (a : ℝ) : S.lp (0, a) = 0 := by simp [lp]
@[simp] lemma rp_zero (a : ℝ) : S.rp (0, a) = 0 := by simp [rp]

variable {a : ℝ}

lemma slp : CAt ∞ S.lp (0, a) := by unfold lp; cd [S.sr]
lemma srp : CAt ∞ S.rp (0, a) := by unfold rp; cd [S.sr]

variable (f : Cap P)

def left (p : Plane) : Tile := tile f.pass (S.lp p) 1 (S.r p.1)
def right (p : Plane) : Head := head f.pass (S.rp p) (S.r p.1)

lemma left_even (s a : ℝ) : S.left f (-s, a) = S.left f (s, a) := by simp [left, lp]
lemma right_even (s a : ℝ) : S.right f (-s, a) = S.right f (s, a) := by simp [right, rp]

lemma cross : (S.left f (0, a)).ψx ≠ 0 := by
  rw [left, lp_zero]
  exact S.rules.cross f.ok

lemma left_ok : TileOK (S.left f) (0, a) := by
  exact f.smooth S.rules S.slp (S.lp_zero a) CAt.const (S.sr.comp (0, a) cAt_fst)

lemma right_ok : HeadOK (S.right f) (0, a) := by
  exact (f.smooth S.rules S.srp (S.rp_zero a) (S.sr.comp (0, a) cAt_fst)
    (CAt.const (c := 1))).toHeadOK

lemma left_pass : ∀ᶠ p in plus a, P.valid f.pass (S.lp p) := by
  refine (S.slp.continuousAt.tendsto.mono_left plus_le).eventually ?_
  rw [lp_zero]
  exact S.rules.persists f.ok

lemma left_live : ∀ᶠ p in plus a, Live P (S.lp p) 1 (S.r p.1) (S.left f p) :=
  (S.left_pass f).mono fun _ hp => ⟨_, hp, rfl⟩

lemma right_valid : ∀ᶠ p in plus a, Valid P (S.rp p) (S.r p.1) (S.right f p) := by
  have ht := (S.srp (a := a)).continuousAt.tendsto.mono_left plus_le
  rw [rp_zero] at ht
  exact (ht.eventually (S.rules.persists f.ok)).mono fun _ hp => ⟨_, hp, rfl⟩

end Setup

end Joins

/-! ## Rounding -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {g : ℝ × E → Head} {d : ℝ → ℝ}

/-- A smooth family of heads which come from actual parabolic passages
frequently approaching s=0, locally in the other parameters. -/
structure Echo (P : Dock) (d : ℝ → ℝ) (g : ℝ × E → Head) (x : E) : Prop where
  ok : HeadOK g (0, x)
  often : ∀ᶠ y in 𝓝 x, ∃ᶠ p in plus y, Valid P 0 (d p.1) (g p)

lemma Echo.value (e : Echo P d g x) : (g (0, x)).T ∈ closure P.values :=
  mem_closure_of_frequently_of_tendsto
    (e.often.self_of_nhds.mono fun _ hp => hp.value)
    (e.ok.T.continuousAt.tendsto.mono_left plus_le)

lemma Echo.nonempty (e : Echo P d g x) : Nonempty (Cap P) := by
  obtain ⟨_, f, hf, -⟩ := e.often.self_of_nhds.exists
  exact ⟨⟨f, hf⟩⟩

/-- Recover an echo by rounding the angle(s). -/
private lemma rounding [CompleteSpace E] {A : ℝ × E → E} {R : ℝ → E → Prop}
    (ok : HeadOK g (0, x))
    (grid : ∀ v, ∃ r, Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 v) ∧ ∀ s, R s (r s))
    (ha : CAt ∞ A (0, x))
    (hi : (fderiv ℝ (fun y => A (0, y)) x).IsInvertible)
    (hv : ∀ᶠ p in plus x, R p.1 (A p) → Valid P 0 (d p.1) (g p)) :
    Echo P d g x := by
  have h : CAt ∞ (fun p => A (p.1.1, p.2) - p.1.2) ((0, A (0, x)), x) :=
    (ha.comp ((0, A (0, x)), x) (cAt_fst.fst.prodMk cAt_snd)).sub cAt_fst.snd
  obtain ⟨u, -, hu, he, hye⟩ := h.exists_implicit (by simp) (sub_self _) (by
    dsimp only
    rw [fderiv_sub_const]
    exact hi)
  refine ⟨ok, ?_⟩
  have ht : Tendsto (fun y => ((0 : ℝ), A (0, y))) (𝓝 x) (𝓝 (0, A (0, x))) :=
    tendsto_const_nhds.prodMk_nhds (ha.continuousAt.tendsto.comp tendsto_axis)
  filter_upwards [plus_near hv, ht.eventually hu.eventually, ht.eventually he.eventually_nhds,
    (ht.prodMk_nhds tendsto_id).eventually hye] with y hv hu he hy
  have uy := hy.mp (sub_self _)
  obtain ⟨r, tr, hr⟩ := grid (A (0, y))
  have tp := nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)
  have tq := (tendsto_id.mono_right tp).prodMk_nhds tr
  have tu := hu.continuousAt.tendsto.comp tq
  rw [uy] at tu
  intro bad
  obtain ⟨s, he, hv, bad⟩ :=
    ((tq.eventually he).and ((tendsto_id.prodMk tu).eventually (hv.and bad))).exists
  exact bad (hv ((sub_eq_zero.mp he).symm ▸ hr s))

end

namespace Setup

variable (S : Setup P) {a : ℝ}

lemma grid (v : ℝ) : ∃ r, Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 v) ∧ ∀ s, S.Round s (r s) := by
  have ht : Tendsto S.step (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [k_zero, zero_mul] using!
      (S.sk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const P.period
  have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < S.step s :=
    mem_of_superset self_mem_nhdsWithin fun _ h => mul_pos (pow_pos h _) S.rules.period_pos
  exact ⟨_, round_tends ht hp v, fun _ => ⟨_, rfl⟩⟩

private lemma echo_one (J : Hinge S a) (hj : J.a = id) {d : ℝ → ℝ}
    (ht : ∀ᶠ p in plus a, Live P (S.lp p) (d p.1) (S.r p.1) (J.t p))
    (hh : ∀ᶠ p in plus a, Valid P (S.rp p) (S.r p.1) (J.h p)) :
    Echo P d J.out a := by
  apply rounding J.ok S.grid J.smooth
  · have ha := J.pos
    simp only [J.axis, hj, id_eq] at ha ⊢
    exact isInvertible_real (S.slope ha)
  filter_upwards [J.valid, ht, hh] with p hv ht hh
  rw [hj] at hv
  exact hv ht hh

/-- Join from zero to binding near r, then to zero (`d` must be r at
the input too this time). Thus we have a first parabolic passage. -/
lemma exists_cap {L R} (hl : Scaled P S.l L (0, 1)) (hr : Scaled P S.l R (1, 0)) :
    Nonempty (Cap P) := by
  let J : Hinge S (1 : ℝ) :=
    { a := id
      t := fun p => middle L (p.1, 0, p.2)
      h := fun p => (middle R (p.1, p.2, 0)).toHead
      pos := zero_lt_one
      sa := CAt.id
      st := (S.middle_ok hl).comp (cAt_fst.prodMk (CAt.const.prodMk cAt_snd)) rfl
      sh := ((S.middle_ok hr).comp (cAt_fst.prodMk (cAt_snd.prodMk CAt.const)) rfl).toHeadOK }
  refine (S.echo_one (d := S.r) J rfl ?_ ?_).nonempty
  · have ht : Tendsto (fun p => (p.1, 0, p.2)) (plus 1) (plus ((0, 1) : Plane)) :=
      tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)
    filter_upwards [ht.eventually (S.live hl)] with p hp
    rw [show S.lp p = S.r p.1 • ((0, p.2) : Plane) by simp [lp]]
    exact hp
  · have ht : Tendsto (fun p => (p.1, p.2, 0)) (plus 1) (plus ((1, 0) : Plane)) :=
      tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
    filter_upwards [ht.eventually (S.live hr)] with p hp
    rw [show S.rp p = S.r p.1 • ((p.2, 0) : Plane) by simp [rp]]
    exact hp.head

def pair (f g : Cap P) (ha : 0 < a) : Hinge S a where
  a := id
  t := S.left f
  h := S.right g
  pos := ha
  sa := CAt.id
  st := S.left_ok f
  sh := S.right_ok g

lemma echo_pair (f g : Cap P) (ha : 0 < a) :
    Echo P (fun _ => 1) (S.pair f g ha).out a :=
  S.echo_one _ rfl (S.left_live f) (S.right_valid g)

include S in
lemma mul_closure : ∀ a ∈ closure P.values, ∀ b ∈ closure P.values,
    a * b ∈ closure P.values := by
  apply mulClosure
  rintro _ ⟨g, hg, rfl⟩ _ ⟨f, hf, rfl⟩
  have h : T g (S.rp (0, 1)) * T f (S.lp (0, 1)) ∈ closure P.values :=
    (S.echo_pair ⟨f, hf⟩ ⟨g, hg⟩ zero_lt_one).value
  rw [rp_zero, lp_zero] at h
  exact h

lemma grid_two (v : Plane) :
    ∃ r, Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 v) ∧
      ∀ s, S.Round s (r s).1 ∧ S.Round s (r s).2 := by
  obtain ⟨_, t, h⟩ := S.grid v.1
  obtain ⟨_, u, g⟩ := S.grid v.2
  exact ⟨_, t.prodMk_nhds u, fun _ => ⟨h _, g _⟩⟩

lemma diagonal {z : Plane} (ha : 0 < z.1) (hb : 0 < z.2) :
    (fderiv ℝ (Prod.map (S.U 0) (S.U 0)) z).IsInvertible := by
  have d {a} (ha : 0 < a) : DifferentiableAt ℝ (S.U 0) a :=
    ((S.smooth ha).comp a (CAt.const.prodMk CAt.id)).differentiableAt (by simp)
  obtain ⟨A, hA⟩ := isInvertible_real (S.slope ha)
  obtain ⟨B, hB⟩ := isInvertible_real (S.slope hb)
  rw [((d ha).hasFDerivAt.prodMap z (d hb).hasFDerivAt).fderiv, ← hA, ← hB]
  exact ⟨A.prodCongr B, rfl⟩

end Setup

/-- Final sandwich. Both caps can be taken the same. -/
structure Stage (S : Setup P) where
  z : Plane
  pos : 0 < z.1
  pos' : 0 < z.2
  F : ℝ → Passage
  scaled : Scaled P S.l F z
  test : Test
  nonflat : ¬ Flat (testCurve test (fun s => T (F (s ^ 2)))) z
  cap : Cap P

namespace Stage
variable {S : Setup P} (b : Stage S)

def L (p : ℝ × Plane) := S.left b.cap (p.1, p.2.1)
def M := middle b.F
def R (p : ℝ × Plane) := S.right b.cap (p.1, p.2.2)

/-- Second join coordinate: middle and right. -/
def snd : Hinge S b.z where
  a := Prod.snd
  t := b.M
  h := b.R
  pos := b.pos'
  sa := cAt_snd
  st := S.middle_ok b.scaled
  sh := (S.right_ok _).comp (cAt_fst.prodMk cAt_snd.snd) rfl

/-- First join coordinate: left with composite. -/
def fst : Hinge S b.z where
  a := Prod.fst
  t := b.L
  h := b.snd.out
  pos := b.pos
  sa := cAt_fst
  st := (S.left_ok _).comp (cAt_fst.prodMk cAt_snd.fst) rfl
  sh := b.snd.ok

private lemma tleft :
    Tendsto (fun p => (p.1, p.2.1)) (plus b.z) (plus b.z.1) :=
  tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)

private lemma tright :
    Tendsto (fun p => (p.1, p.2.2)) (plus b.z) (plus b.z.2) :=
  tendsto_fst.prodMk (continuousAt_snd.tendsto.comp tendsto_snd)

/-- Simultaneously round the mismatch angles at both internal vertices.
The central angles decouple as a product of the two leading shear terms. -/
lemma echo : Echo P (fun _ => 1) b.fst.out b.z := by
  apply rounding (R := fun s (v : Plane) => S.Round s v.1 ∧ S.Round s v.2)
    b.fst.ok S.grid_two (b.fst.smooth.prodMk b.snd.smooth)
  · simp only [Hinge.axis]
    exact S.diagonal b.pos b.pos'
  filter_upwards [b.fst.valid, b.snd.valid, b.tleft.eventually (S.left_live b.cap),
    S.live b.scaled, b.tright.eventually (S.right_valid b.cap)]
    with p h₁ h₂ l m r h
  exact h₁ l (h₂ m r h.2) h.1

/-- Transport of the triple. -/
def W (s : ℝ) (z : Plane) := (b.fst.out (s, z)).T

lemma family : Family b.W b.z := ⟨b.fst.ok.T, b.fst.ok.unit⟩

/-- Dial at first join if one ignores second winding equation.
(The right cap doesn't enter: depends only on second join coordinate.) -/
def signal (p : ℝ × Plane) := dial (b.L p) (b.M p).toHead

private lemma family_M : Family (fun s => T (b.F (s ^ 2))) b.z :=
  ⟨b.snd.st.T, b.snd.st.unit⟩

/-- Sandwiching acts by a change of frames. -/
private lemma gauge : ∀ᶠ p in plus b.z,
    testCurve b.test b.W p = testCurve b.test (fun s => T (b.F (s ^ 2))) p ∧
    rateCurve b.W p = b.signal p := by
  have h : ∀ᶠ p in plus b.z, ∀ᶠ z in 𝓝 p.2, Special (T (b.F (p.1 ^ 2)) z) := by
    obtain ⟨_, hs, _, hz, h⟩ := eventually_prod_iff.mp (S.live b.scaled)
    filter_upwards [tendsto_fst.eventually hs, tendsto_snd.eventually hz.eventually_nhds]
      with _ hs hz using hz.mono fun _ hy => (h hs hy).head.special S.rules
  filter_upwards [h, b.family_M.smooth.ev.filter_mono plus_le,
    b.tleft.eventually (S.left_pass b.cap), b.tright.eventually (S.right_valid b.cap),
    b.tright.eventually ((S.right_ok b.cap).T.ev.filter_mono plus_le)]
    with p hπ hm hl hr hs
  let u (a : ℝ) := S.lp (p.1, a)
  let L := T b.cap.pass ∘ u
  let R (a : ℝ) := (S.right b.cap (p.1, a)).T
  have ml : ContDiffAt ℝ ∞ (T b.cap.pass) (u p.2.1) := (S.rules.smooth hl).snd
  have hu : ContDiffAt ℝ ∞ u p.2.1 :=
    contDiffAt_const.prodMk (contDiffAt_id.const_smul (S.r p.1))
  have sl := S.rules.special hl
  have hc : Change (T (b.F (p.1 ^ 2))) (b.W p.1) L R p.2 :=
    ⟨ml.comp _ hu, hs.comp p.2.2 (contDiffAt_const.prodMk contDiffAt_id), sl.unit,
      (hr.special S.rules).unit, .of_forall fun _ => rfl⟩
  have hm' : ContDiffAt ℝ ∞ (T (b.F (p.1 ^ 2))) p.2 :=
    hm.comp (f := fun z => (p.1, z)) p.2 (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨hc.gauge sl hm' hπ _, (vel_transform (hm'.differentiableAt (by simp))
    (hc.first.differentiableAt (by simp)) (hc.second.differentiableAt (by simp))
    hπ.self_of_nhds.unit hc.unit_first hc.unit_second hc.eq).trans ?_⟩
  have du : Dx p.2.1 1 u (0, S.r p.1) :=
    (Dx.const ..).prodMk (((Dx.id ..).const_mul (S.r p.1)).congr (mul_one _))
  exact congrArg (_ + ·) (rate_comp (ml.differentiableAt (by simp)) du)

lemma active : ¬ Flat (testCurve b.test b.W) b.z :=
  fun h => b.nonflat (h.congr_plus (b.family_M.smooth_test _)
    (b.gauge.mono fun _ h => h.1.symm))

lemma rate_eq : ∀ᶠ p in plus b.z, rateCurve b.W p = b.signal p :=
  b.gauge.mono fun _ h => h.2

end Stage

/-! ## Input log derivatives

Suppose after applying a linear projection these are constant for all caps.
Apply to joins; reflect in the parameter to separate two terms.
The odd power in the rescaled matching equation is crucial here!
-/

namespace Hinge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Setup P} {x : E} (J : Hinge S x)

def motion (p : ℝ × E) := S.k p.1 * ((J.t p).ψx / J.den p)

/-- Given X - motion • Y flat, if both X and Y are even in s and the
first tile is even in s, then X itself is flat. The motion need not
be odd (clear the denominator, which is a unit). -/
lemma isolate {X Y : ℝ × E → Mat}
    (ht : ∀ s y, J.t (-s, y) = J.t (s, y))
    (hx : ∀ s y, X (-s, y) = X (s, y)) (hy : ∀ s y, Y (-s, y) = Y (s, y))
    (h : Flat (fun p => X p - J.motion p • Y p) x) :
    Flat X x := by
  let g (p : ℝ × E) := (S.k p.1 * (J.t p).ψx) • Y p
  have hg (s y) : g (-s, y) = -g (s, y) := by
    simp only [g, Setup.k, ht, hy, S.odd_k.neg_pow, neg_mul, neg_smul]
  refine (Flat.parity J.sd J.ne hx hg ((h.smul J.sd).congr ?_)).1
  filter_upwards [J.sd.continuousAt.eventually_ne J.ne] with p hp
  unfold motion g
  vector [hp]

variable {π : Mat →L[ℝ] Mat} {c : Mat}

lemma equation (hπ : ∀ f : Cap P, π f.X = c) (echo : Echo P (fun _ => 1) J.out x) :
    Flat (fun p => π (J.t p).X - c - J.motion p • π (dial (J.t p) (J.h p))) x := by
  have h : Flat (fun p => π (J.out p).X - c) x := by
    refine Flat.of_frequently (((ContDiff.cAt π.contDiff).comp (0, x) J.ok.X).sub CAt.const) ?_
    refine echo.often.mono fun _ hy => hy.mono ?_
    rintro p ⟨f, hf, he⟩
    rw [he]
    exact sub_eq_zero.mpr (hπ ⟨f, hf⟩)
  apply h.congr
  exact .of_forall fun p => by
    change _ = π ((J.t p).X - J.motion p • _) - c
    vector

/-- If the first term of the equation is flat and crossing is nonzero,
the dial term is flat even after dividing out the motion. -/
lemma dial_flat (hπ : ∀ f : Cap P, π f.X = c) (echo : Echo P (fun _ => 1) J.out x)
    (cross : (J.t (0, x)).ψx ≠ 0)
    (hx : Flat (fun p => π (J.t p).X - c) x) :
    Flat (fun p => π (dial (J.t p) (J.h p))) x := by
  apply Flat.of_smul J.coeff (div_ne_zero cross J.ne)
  apply Flat.cancel_pow _ (3 * S.l)
  · refine (hx.sub (J.equation hπ echo)).congr (.of_forall fun p => ?_)
    simp only [sub_sub_cancel, motion, Setup.k, mul_smul]
  · exact J.coeff.smul ((ContDiff.cAt π.contDiff).comp (0, x) (J.st.dial J.sh))

end Hinge

/-- Physical dial at zero intermediate binding. -/
def bearing (f g : Cap P) := adj f.T⁻¹ g.X + rate (T f.pass) 0 (0, 1)

namespace Setup

variable (S : Setup P) {π : Mat →L[ℝ] Mat} {c : Mat} {a : ℝ}

lemma first_flat (hπ : ∀ f : Cap P, π f.X = c) (f : Cap P) (ha : 0 < a) :
    Flat (fun p => π (S.left f p).X - c) a := by
  let J := S.pair f f ha
  refine J.isolate (S.left_even f) ?_ ?_ (J.equation hπ (S.echo_pair f f ha))
  · intro s y; rw [left_even]
  · have t : ∀ s y, J.t (-s, y) = J.t (s, y) := S.left_even f
    have h : ∀ s y, J.h (-s, y) = J.h (s, y) := S.right_even f
    intro s y; rw [t, h]

include S in
lemma physical (hπ : ∀ f : Cap P, π f.X = c) (f g : Cap P) :
    π (bearing f g) = 0 := by
  have h : Flat (fun p => π (dial (S.left f p) (S.right g p))) 1 :=
    (S.pair f g zero_lt_one).dial_flat hπ (S.echo_pair f g _) (S.cross f)
      (S.first_flat hπ f zero_lt_one)
  -- After factoring out the power, this dial is simply
  -- its counterpart in physical units.
  let Q (p : Plane) :=
    π (dial (tile f.pass (S.lp p) 1 1) (head g.pass (S.rp p) 1))
  have hz : Q (0, 1) = 0 := by
    apply h.coeff_zero (n := 2 * S.l)
    refine ⟨(ContDiff.cAt π.contDiff).comp (0, 1) ?_, ?_⟩
    · have h₁ := f.smooth S.rules S.slp (S.lp_zero 1) (CAt.const (c := 1)) (CAt.const (c := 1))
      have h₂ := g.smooth S.rules S.srp (S.rp_zero 1) (CAt.const (c := 1)) (CAt.const (c := 1))
      exact h₁.dial h₂.toHeadOK
    · exact .of_forall fun p => by
        simp only [left, right, Q, dial, tile, head, r]
        vector
  simp only [Q, lp_zero, rp_zero] at hz
  exact hz

end Setup

lemma Stage.flat {S : Setup P} (b : Stage S) {π : Mat →L[ℝ] Mat} {c : Mat}
    (hπ : ∀ f : Cap P, π f.X = c) :
    Flat (fun p => π (rateCurve b.W p)) b.z := by
  -- The adjusted first dial (honoring second matching equation)
  -- is flat after applying π.
  have hd : Flat (fun p => π (dial (b.L p) (b.snd.out p))) b.z :=
    b.fst.dial_flat hπ b.echo (S.cross b.cap)
      ((S.first_flat hπ b.cap b.pos).param cAt_fst)
  have l (s y) : b.L (-s, y) = b.L (s, y) := S.left_even ..
  have m (s y) : b.M (-s, y) = b.M (s, y) := middle_even ..
  have r (s y) : b.R (-s, y) = b.R (s, y) := S.right_even ..
  -- By parity so is the unadjusted one.
  have hs : Flat (fun p => π (dial (b.L p) (b.M p).toHead)) b.z := by
    apply b.snd.isolate (Y := fun p => π (adj (b.L p).T⁻¹ (dial (b.M p) (b.R p)))) m
    · intro s y; rw [l, m]
    · intro s y; rw [l, m, r]
    · refine hd.congr (.of_forall fun p => ?_)
      have hx : (b.snd.out p).X =
          (b.M p).X - b.snd.motion p • dial (b.M p) (b.R p) := rfl
      unfold dial at hx ⊢
      rw [hx]
      vector
  exact hs.congr_plus ((ContDiff.cAt π.contDiff).comp (0, b.z) b.family.smooth_rate)
    (b.rate_eq.mono fun _ h => congrArg π h)

/-
The same physical dial has a second role. It is the rate of the transport
as the internal binding varies; the actual wound passages already detect
this as a secant, constraining any closed subgroup containing all
parabolic transports.
-/

lemma Setup.tangent (S : Setup P) {G} (H : GroupData G) (sub : P.values ⊆ G)
    (f g : Cap P) : bearing f g ∈ H.space := by
  let l (y : ℝ) := T f.pass (0, y)
  let r (y : ℝ) := T g.pass (y, 0)
  have df (f : Cap P) : DifferentiableAt ℝ (T f.pass) 0 :=
    (S.rules.smooth f.ok).snd.differentiableAt (by simp)
  have dl : DifferentiableAt ℝ l 0 :=
    (df _).comp (f := fun y => (0, y)) 0 ((differentiableAt_const _).prodMk differentiableAt_id)
  have dr : DifferentiableAt ℝ r 0 :=
    (df _).comp (f := fun y => (y, 0)) 0 (differentiableAt_id.prodMk (differentiableAt_const _))
  have eq : rate (fun y => r y * l y) 0 1 = bearing f g := by
    rw [rate_mul dr dl (S.rules.special g.ok).unit (S.rules.special f.ok).unit]
    have el : rate l 0 1 = rate (T f.pass) 0 (0, 1) :=
      rate_comp (f := T f.pass) (u := fun y => (0, y)) (df f) ((Dx.const ..).prodMk (Dx.id ..))
    have er : rate r 0 1 = g.X :=
      rate_comp (f := T g.pass) (u := fun y => (y, 0)) (df g) ((Dx.id ..).prodMk (Dx.const ..))
    rw [el, er]; rfl
  rw [← eq]
  apply H.tangent ((Dx.fderiv dr 1).mul (Dx.fderiv dl 1)).diff
  have ht := S.tendsto_binding zero_lt_one
  intro bad
  obtain ⟨_, h, bad⟩ := ((S.echo_pair f g zero_lt_one).often.self_of_nhds.and_eventually
    (ht.eventually bad)).exists
  exact bad (sub h.value)

namespace Stage

variable {S : Setup P} (b : Stage S)

private lemma sp (S : Setup P) : P.values ⊆ {g | Special g} := by
  rintro _ ⟨f, hf, rfl⟩
  exact S.rules.special hf

def differences (P : Dock) : Submodule ℝ Mat :=
  Submodule.span ℝ {v | ∃ f g : Cap P, v = f.X - g.X}

private lemma adj_diff {V : Submodule ℝ Mat} (hv : ∀ f g : Cap P, bearing f g ∈ V)
    (f : Cap P) :
    ∀ v ∈ differences P, adj f.T⁻¹ v ∈ V := by
  change differences P ≤ V.comap (adj f.T⁻¹).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨g, h, rfl⟩
  change adj f.T⁻¹ (g.X - h.X) ∈ V
  rw [map_sub, ← add_sub_add_right_eq_sub _ _ (rate (T f.pass) 0 (0, 1))]
  exact V.sub_mem (hv f g) (hv f h)

/-- The two uses of physical dials give the key Lie algebra inclusions;
then the nonflat test forces full dimension. -/
private lemma conclusion (b : Stage S) :
    lieSpace ≤ differences P ∧ GenDense P.values := by
  let D := differences P
  have sub : D ≤ lieSpace := by
    have mem (f : Cap P) : f.X ∈ lieSpace := rate_mem
      ((S.rules.persists f.ok).mono fun _ h => S.rules.special h) _
    apply Submodule.span_le.mpr
    rintro _ ⟨f, g, rfl⟩
    exact lieSpace.sub_mem (mem f) (mem g)
  obtain ⟨L, hL, fix⟩ := projection_exists D
  change Mat →L[ℝ] Mat at L
  let π := ContinuousLinearMap.id ℝ Mat - L
  have constant (f : Cap P) : π f.X = π b.cap.X := by
    rw [← sub_eq_zero, ← map_sub]
    exact sub_eq_zero.mpr (fix _ (Submodule.subset_span ⟨_, _, rfl⟩)).symm
  -- By the two-edge parity argument, D contains all physical dials.
  have bearings (f g : Cap P) : bearing f g ∈ D := by
    have eq : bearing f g = _ := sub_eq_zero.mp (S.physical constant f g)
    rw [eq]; exact hL _
  -- So conjugation by any parabolic transport preserves D.
  have stable (f : Cap P) : Stable D f.T⁻¹ := adj_diff bearings f
  -- Any closed subgroup containing the transports must contain these
  -- dials in its Lie algebra. Thus (by stability) also all of D.
  have tangent {G} (H : GroupData G) (hs : P.values ⊆ G) : D ≤ H.space := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := (stable b.cap).surj (S.rules.special b.cap.ok).inv v hv
    exact adj_diff (S.tangent H hs) b.cap w hw
  -- In particular this holds for the stabilizer of D. So D is Lie closed.
  have closed : LieClosed D := by
    refine (stabilizer D).lieClosed_of_stable (tangent _ ?_) (fun _ hg => hg.2)
    rintro _ ⟨p, hp, rfl⟩
    let f : Cap P := ⟨p, hp⟩
    have sp : Special f.T := S.rules.special hp
    refine ⟨sp, ?_⟩
    change Stable D f.T
    exact sp.unit.inv_inv ▸ (stable f).inv sp.inv
  -- Now the triple rules out a proper Lie algebra.
  have blur : Blurs (rateCurve b.W) (fun p => L (rateCurve b.W p)) b.z :=
    ⟨b.family.smooth_rate, (ContDiff.cAt L.contDiff).comp (0, b.z) b.family.smooth_rate, b.flat constant⟩
  have full := full_of_rate sub closed blur (fun _ => hL _) b.active
  refine ⟨full, ?_⟩
  intro G closed hs special one inv mul
  have H : GroupData G := ⟨closed, fun h => special h, one, fun h => mul _ h _, inv _⟩
  exact fun _ => H.full (full.trans (tangent H hs))

include b in
theorem rich : Rich P where
  generates := b.conclusion.2
  mul := S.mul_closure
  unbounded := b.conclusion.2.unbounded (fun _ h => sp S h) ⟨_, _, b.cap.ok, rfl⟩
    (fun _ ha _ hb => S.mul_closure _ (subset_closure ha) _ (subset_closure hb))
  moves := by
    rintro L ⟨d, hd, ne⟩ c
    by_contra bad
    have constant (f : Cap P) : L f.X = c := by
      by_contra h
      exact bad ⟨_, f.ok, h⟩
    have sub : differences P ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f, g, rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [map_sub, constant, constant, sub_self])
    exact ne (LinearMap.mem_ker.mp (sub (b.conclusion.1 hd)))

end Stage

/-- Abstract holonomy proposition. -/
public theorem spec [QALaws] : Spec := by
  intro A P h p a rules neg w path
  obtain ⟨z, l, F, L, R, τ, hx, hy, odd, hf, hl, hr, hn⟩ := prize a neg w path
  obtain ⟨S, rfl⟩ := setup rules odd
  obtain ⟨cap⟩ := S.exists_cap hl hr
  exact Stage.rich (S := S) ⟨z, hx, hy, F, hf, τ, hn, cap⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol
