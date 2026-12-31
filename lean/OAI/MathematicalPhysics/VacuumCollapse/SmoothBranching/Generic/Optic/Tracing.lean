module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic.Activate

/-!
# Tracing through connectors

Three tests on pairs of leaf graphs, at rational fractions of the
period:

* Both labels free. Test 2-jet equality.
* Left label from previous tracing, right free. Test value, gradient,
  Hessian difference of rank ≤ one.
* Both labels prescribed by tracing. Test value and gradient.

On an unmarked connector we can probe on the right. Tests apply
if the prescribed quantities are quiet for this probe.

The second test lets us continue tracing: the equality of first
jets determines right label and common coordinates locally.
The connector DAG makes such traced labels quiet for probes
downstream; they are also quiet for probes on lone flights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Hb hiding Phase Program
open Code Bichar Geometry Cal Stab Kick Filter Topology Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

open scoped Hall Battery
open Leaf Function

/-! ## First and second jets -/

namespace Shape

section
variable {s : Shape} (f : U → ℝ) (r : U)

lemma table_val (h : 0 < s.pure) : s.table f r (.inl ⟨0,h⟩) = f r :=
  iteratedFDeriv_zero_apply ..

lemma table_y (h : 1 < s.pure) :
    s.table f r (.inl ⟨1,h⟩) = fderiv ℝ f r ey :=
  iteratedFDeriv_one_apply _

lemma table_yy (h : 2 < s.pure) :
    s.table f r (.inl ⟨2,h⟩) = fderiv ℝ (fderiv ℝ f) r ey ey :=
  iteratedFDeriv_two_apply ..

lemma table_x (h : 0 < s.mixed) :
    s.table f r (.inr (.inl ⟨0,h⟩)) = fderiv ℝ f r ex :=
  iteratedFDeriv_one_apply _

lemma table_yx (h : 1 < s.mixed) :
    s.table f r (.inr (.inl ⟨1,h⟩)) = fderiv ℝ (fderiv ℝ f) r ey ex :=
  iteratedFDeriv_two_apply ..

lemma table_xx (i : Fin s.xx.toNat) :
    s.table f r (.inr (.inr i)) = fderiv ℝ (fderiv ℝ f) r ex ex :=
  iteratedFDeriv_two_apply ..

end

def small : Shape := ⟨2, 1, false⟩
def large : Shape := ⟨3, 2, true⟩

lemma small_fits : small.Fits := ⟨by decide, by decide⟩
lemma large_fits : large.Fits := ⟨by decide, by decide⟩

def jet (z : ℝ) (d : U) (xx xy yy : ℝ) : large.Row :=
  Sum.elim ![z, d.2, yy] (Sum.elim ![d.1, xy] fun _ => xx)

lemma table_large (f : U → ℝ) (r : U) :
    let D := fderiv ℝ f r
    let B := fderiv ℝ (fderiv ℝ f) r
    large.table f r = jet (f r) (D ex, D ey) (B ex ex) (B ey ex) (B ey ey) := by
  dsimp only
  funext i
  rcases i with i | (i|i)
  · fin_cases i
    exact table_val ..
    exact table_y ..
    exact table_yy ..
  · fin_cases i
    exact table_x ..
    exact table_yx ..
  · exact table_xx ..

lemma small_eq {f g : U → ℝ} {r t : U} (e : f r = g t)
    (h : fderiv ℝ f r = fderiv ℝ g t) :
    small.table f r = small.table g t := by
  funext i
  rcases i with i | (i|i)
  · fin_cases i
    · rw [table_val, table_val, e]
    · erw [table_y, table_y, h]
  · fin_cases i; erw [table_x, table_x, h]
  · fin_cases i

lemma jet_zero : jet 0 0 0 0 0 = 0 := by
  funext i; rcases i with i | (i|i) <;> fin_cases i <;> rfl

lemma jet_gap (z : ℝ) (d : U) (xx xy yy a b c : ℝ) :
    jet z d xx xy yy - jet z d a b c = jet 0 0 (xx - a) (xy - b) (yy - c) := by
  funext i
  rcases i with i | (i|i)
  · fin_cases i
    exact sub_self z
    exact sub_self d.2
    rfl
  · fin_cases i
    exact sub_self d.1
    rfl
  · rfl

open scoped ContDiff in
lemma cd_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z xx xy yy : E → ℝ}
    {d : E → U} {x : E} {k : ℕ∞ω}
    (hz : ContDiffAt ℝ k z x) (hd : ContDiffAt ℝ k d x)
    (ha : ContDiffAt ℝ k xx x) (hb : ContDiffAt ℝ k xy x) (hc : ContDiffAt ℝ k yy x) :
    ContDiffAt ℝ k (fun y => jet (z y) (d y) (xx y) (xy y) (yy y)) x := by
  apply contDiffAt_pi.mpr
  rintro (i|(i|i))
  · fin_cases i
    exact hz
    exact hd.snd
    exact hc
  · fin_cases i
    exact hd.fst
    exact hb
  · exact ha

end Shape

abbrev Grad := U →L[ℝ] ℝ
abbrev Hess := U →L[ℝ] Grad

lemma grad_dim : Module.finrank ℝ Grad = Module.finrank ℝ U :=
  LinearMap.toContinuousLinearMap.finrank_eq.symm.trans Subspace.dual_finrank_eq

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma bijective (A : E →L[ℝ] F) (d : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : ∀ v, A v = 0 → v = 0) : Bijective A :=
  have w := (injective_iff_map_eq_zero A).mpr h
  ⟨w, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) d).mp w⟩

lemma invertible (A : E →L[ℝ] F) (d : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : ∀ v, A v = 0 → v = 0) : A.IsInvertible :=
  ⟨(LinearEquiv.ofBijective A.toLinearMap (bijective A d h)).toContinuousLinearEquiv, rfl⟩
end

open Optic.Shape

def quadratic (H : Hess) : large.Row :=
  jet 0 0 (H ex ex) (H ey ex) (H ey ey)

def irregular : Bool → U → large.Row
  | false, (x,b) => jet 0 0 b (x*b) (x^2*b)
  | true, (_,b) => jet 0 0 0 0 b

lemma cd_irregular (i : Bool) : ContDiff ℝ 3 (irregular i) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  cases i <;> unfold irregular <;> apply cd_jet <;> fun_prop

lemma irregular_of (H : Hess) (e : H ex ey = H ey ex) (k : ¬ Bijective H) :
    ∃ i w, quadratic H = irregular i w := by
  have n := mt (bijective H grad_dim.symm) k
  simp only [not_forall] at n
  obtain ⟨⟨x,y⟩, h, ne⟩ := n
  rw [show (x,y) = x • ex + y • ey by ext <;> simp [ex, ey],
    map_add, map_smul, map_smul] at h
  have hx := DFunLike.congr_fun h ex
  have hy := DFunLike.congr_fun h ey
  simp [e] at hx hy
  by_cases z : y = 0
  · subst y
    have nx : x ≠ 0 := fun hx => ne (Prod.ext hx rfl)
    simp [nx] at hx hy
    exact ⟨true, (0, H ey ey), by rw [quadratic, hx, hy]; rfl⟩
  · have a : H ey ex = (-x / y) * H ex ex := by field_simp; linarith
    have b : H ey ey = (-x / y)^2 * H ex ex := by
      rw [sq, mul_assoc, ← a]; field_simp; linarith
    exact ⟨false, (-x / y, H ex ex), by rw [quadratic, a, b]; rfl⟩

lemma block_inv (B : ℝ × U →L[ℝ] ℝ × Grad) (h : (B (1,0)).1 ≠ 0)
    {H : Hess} (hi : Bijective H) (k : ∀ v, B (0,v) = (0,H v)) :
    B.IsInvertible := by
  apply invertible B (by simp only [Module.finrank_prod, grad_dim])
  rintro ⟨r,v⟩ e
  rw [show (r,v) = r • ((1,0) : ℝ × U) + (0,v) by simp,
    map_add, map_smul, k] at e
  have f := congrArg Prod.fst e
  have : r = 0 := by simpa [h] using f
  subst r
  simp at e
  rw [hi.1 (e.trans (map_zero H).symm)]
  rfl

/-- Value and leaf gradient. -/
def Stamp.first (σ : Stamp) (u : Arena) (v : u.panel.Space) (y : Y) : ℝ × Grad :=
  (σ.height u v y, fderiv ℝ (slice (σ.height u v) y) y.2.2)

variable [Battery] {u : Arena}

namespace Place.Print

variable {a : Place u} {b : End} {x : Generic.Shot} {σ : Stamp} {p : Patch}
  (h : a.Print b x p σ)
include h

lemma cd_first :
    ContDiffAt ℝ 3 (uncurry (σ.first u)) (a.e, a.seed b x p) :=
  (h.cd.of_le (by decide)).prodMk
    (Patch.cd_du (f := σ.height u) (k := 3) h.cd (by decide))

lemma base_first :
    let f := p.leaf (a.book b x.node)
    let r := a.root b x p
    σ.first u a.e (a.seed b x p) = (f r, fderiv ℝ f r) :=
  Prod.ext h.leaf.self_of_nhds h.leaf.fderiv_eq

lemma quiet_first {c y} (g : a.Guards c y b x) :
    ∀ᶠ v in a.silence c y,
      σ.first u v (a.seed b x p) = σ.first u a.e (a.seed b x p) :=
  (h.quiet g).mono fun _ e => Prod.ext e.self_of_nhds e.fderiv_eq

lemma diff_first : DifferentiableAt ℝ (σ.first u a.e) (a.seed b x p) :=
  (h.cd_first.differentiableAt (by decide)).comp _
    (differentiableAt_const a.e |>.prodMk differentiableAt_id)

lemma across :
    0 < (fderiv ℝ (σ.first u a.e) (a.seed b x p) (0,1,0)).1 := by
  have e : (fderiv ℝ (σ.first u a.e) (a.seed b x p) (0,1,0)).1 =
      fderiv ℝ (σ.height u a.e) (a.seed b x p) (0,1,0) :=
    DFunLike.congr_fun h.diff_first.hasFDerivAt.fst.fderiv.symm _
  rw [e, h.base.fderiv_eq, ← h.seed]
  exact h.opens.across

lemma along (v : U) :
    fderiv ℝ (σ.first u a.e) (a.seed b x p) (0,0,v) =
      (fderiv ℝ (p.leaf (a.book b x.node)) (a.root b x p) v, p.hess (a.book b x.node) v) := by
  have g := h.diff_first.hasFDerivAt.comp (f := fun w => (x.time, a.mark b x, w)) (a.root b x p)
    ((hasFDerivAt_const x.time _).prodMk
      ((hasFDerivAt_const (a.mark b x) _).prodMk (hasFDerivAt_id _)))
  refine Prod.ext ?_ ?_
  · rw [← h.leaf.fderiv_eq]
    exact DFunLike.congr_fun g.fst.fderiv.symm v
  · rw [Patch.hess, h.root, ← h.leaf.fderiv.fderiv_eq]
    exact DFunLike.congr_fun g.snd.fderiv.symm v

end Place.Print

/-! ## Pair of graphs -/

def Frame := Stamp × Stamp × ℚ

instance : Countable Frame := by unfold Frame; infer_instance

abbrev Data := ℝ × ℝ × U

namespace Frame

def left (p : Frame) : Stamp := p.1
def right (p : Frame) : Stamp := p.2.1
def t (p : Frame) (u : Arena) := p.2.2 * u.panel.j.P

def fstPt (p : Frame) (u : Arena) (d : Data) : Y := (p.t u, d.1, d.2.2)
def sndPt (p : Frame) (u : Arena) (d : Data) : Y := (p.t u, d.2)

/-- First-jet difference, right minus left. -/
def contact (p : Frame) (u : Arena) (v : u.panel.Space) (d : Data) :=
  p.right.first u v (p.sndPt u d) - p.left.first u v (p.fstPt u d)

/-- Table difference. -/
def table (p : Frame) (u : Arena) (s : Shape) (v : u.panel.Space) (d : Data) :=
  p.right.row u s v (p.sndPt u d) - p.left.row u s v (p.fstPt u d)

end Frame

def graph (f : Face) (x : Generic.Shot) : Patch :=
  ⟨f, false, .graph, x.a⟩

namespace Place

structure Pair (a : Place u) where
  F : Frame
  f : Face
  b : End
  x : Generic.Shot
  y : Generic.Shot
  step : a.d.Step b x y
  time : F.t u = x.time
  left : a.Print b x (graph f x) F.left
  right : a.Print (flipEnd b) y (graph f y) F.right

variable {a : Place u} {b : End} {x y : Generic.Shot}

lemma not_center (h : a.d.Step b x y) : central x = false := by
  have s := h.join.left.valid.sign
  apply decide_eq_false
  intro e
  change 0 < signed b x.wing.1 at s
  rw [e] at s
  cases b <;> simp [signed] at s

lemma graph_step (h : a.d.Step b x y) {f : Face}
    (hv : (front f).Valid (a.d.dir b x)) :
    a.Image b x (graph f x) := by
  have k := (a.fighter h).toFlight
  have v := k.visible h.left
  refine ⟨k, rfl, (not_center h).symm, (k.laws.graph ?_ rfl).mpr
    ((k.laws.regular_iff v.valid).mpr v)⟩
  have face := k.face hv .graph
  rw [not_center h] at face
  exact face

lemma pair (h : a.d.Step b x y) : ∃ p : Pair a, b = p.b ∧ x = p.x ∧ y = p.y := by
  obtain ⟨f, hv⟩ := (a.fighter h).front
  obtain ⟨σ, l⟩ := (graph_step h hv).stamp
  rw [h.join.dir] at hv
  obtain ⟨τ, r⟩ := (graph_step h.flip hv).stamp
  obtain ⟨q, e⟩ := h.rational
  refine ⟨⟨⟨σ,τ,q⟩, f, b, x, y, h, ?_, l, r⟩, rfl, rfl, rfl⟩
  erw [Frame.t, a.period, e]; rfl

lemma Image.here {f : Face} (h : a.Image b x (graph f x)) :
    Patch.GraphHere 10 (graph f x) (a.book b x.node) :=
  ⟨rfl, rfl, h.opens, a.pos_book ..⟩

lemma Image.symm {p} (h : a.Image b x p) (v w : U) :
    p.hess (a.book b x.node) v w = p.hess (a.book b x.node) w v :=
  (h.opens.cd_leaf.isSymmSndFDerivAt (by simp; decide)).eq v w

lemma ferry {p q full} (h : a.Image b x p) (k : a.Image (flipEnd b) y q)
    (test : p.RankTest (a.book b x.node) q (a.book (flipEnd b) y.node) full) :
    a.d.RankTest b x y full := by
  intro f g hf hg χ z cd i e
  apply test f g (h.phase h.center f hf) (k.phase k.center g hg) χ z cd i
  rw [e, h.dir]

namespace Pair

variable (p : Pair a)

abbrev c := flipEnd p.b
abbrev l := a.mark p.b p.x
abbrev r := a.mark p.c p.y
abbrev w := a.root p.b p.x (graph p.f p.x)
def data : Data := (p.l, p.r, p.w)

def gap : Hess :=
  (graph p.f p.y).hess (a.book p.c p.y.node) - (graph p.f p.x).hess (a.book p.b p.x.node)

lemma symm (v w : U) : p.gap v w = p.gap w v :=
  congrArg₂ (· - ·) (p.right.symm v w) (p.left.symm v w)

lemma rank {full} (h : p.gap ≠ 0) (k : full → Bijective p.gap) :
    a.d.RankTest p.b p.x p.y full ∧ a.d.RankTest p.c p.y p.x full := by
  have eq := p.right.dir.trans (p.left.dir.trans p.step.join.dir).symm
  obtain ⟨t, s⟩ := Patch.rank_of_graph (by decide) p.right.here p.left.here rfl eq h k
  refine ⟨ferry p.left.toImage p.right.toImage s,
    ferry (q := graph p.f p.x) p.right.toImage ?_ ?_⟩
  · rw [flipEnd_flipEnd]; exact p.left.toImage
  · rw [flipEnd_flipEnd]; exact t

lemma fst :
    p.F.fstPt u p.data = a.seed p.b p.x (graph p.f p.x) := Prod.ext p.time rfl

lemma snd :
    p.F.sndPt u p.data = a.seed p.c p.y (graph p.f p.y) := by
  refine Prod.ext (p.time.trans p.step.join.time) (Prod.ext rfl ?_)
  change p.w = a.root p.c p.y (graph p.f p.y)
  rw [w, Place.root, p.step.join.dir]
  rfl

lemma val :
    (graph p.f p.y).leaf (a.book p.c p.y.node) (a.root p.c p.y (graph p.f p.y)) =
      (graph p.f p.x).leaf (a.book p.b p.x.node) p.w := by
  rw [p.right.value, p.left.value, p.step.join.dir]
  rfl

lemma grad :
    fderiv ℝ ((graph p.f p.y).leaf (a.book p.c p.y.node)) (a.root p.c p.y (graph p.f p.y)) =
      fderiv ℝ ((graph p.f p.x).leaf (a.book p.b p.x.node)) p.w := by
  refine DFunLike.ext _ _ fun v => ?_
  rw [p.right.gradient, p.left.gradient, p.step.join.dir]
  rfl

lemma contact : p.F.contact u a.e p.data = 0 := by
  rw [Frame.contact, p.fst, p.snd, p.left.base_first, p.right.base_first,
    sub_eq_zero]
  exact Prod.ext p.val p.grad

lemma table_small : p.F.table u small a.e p.data = 0 := by
  rw [Frame.table, p.fst, p.snd, p.left.base_row, p.right.base_row, sub_eq_zero]
  exact small_eq p.val p.grad

lemma table_large : p.F.table u large a.e p.data = quadratic p.gap := by
  rw [Frame.table, p.fst, p.snd, p.left.base_row, p.right.base_row,
    Shape.table_large, Shape.table_large, p.val, p.grad, jet_gap,
    quadratic, gap, Patch.hess, Patch.hess, p.left.root, p.right.root]
  rfl

private lemma cd_delta {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : u.panel.Space → Y → E}
    (hf : ContDiffAt ℝ 3 (uncurry f) (a.e, a.seed p.b p.x (graph p.f p.x)))
    (hg : ContDiffAt ℝ 3 (uncurry g) (a.e, a.seed p.c p.y (graph p.f p.y))) :
    ContDiffAt ℝ 3 (fun z => g z.1 (p.F.sndPt u z.2) - f z.1 (p.F.fstPt u z.2))
      (a.e, p.data) := by
  rw [← p.fst] at hf
  rw [← p.snd] at hg
  exact (hg.comp (a.e, p.data) (f := fun z => (z.1, p.F.sndPt u z.2))
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd.snd))).sub
    (hf.comp (a.e, p.data) (f := fun z => (z.1, p.F.fstPt u z.2))
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk
        (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.snd))))

lemma cd_contact : ContDiffAt ℝ 3 (uncurry (p.F.contact u)) (a.e, p.data) :=
  p.cd_delta p.left.cd_first p.right.cd_first

lemma cd_table {s : Shape} (hs : s.Fits) :
    ContDiffAt ℝ 3 (uncurry (p.F.table u s)) (a.e, p.data) :=
  p.cd_delta (p.left.cd_row hs) (p.right.cd_row hs)

lemma inv_contact (h : Bijective p.gap) :
    (fderiv ℝ (fun z => p.F.contact u a.e (p.l,z)) (p.r,p.w)).IsInvertible := by
  have d := p.right.diff_first.hasFDerivAt
  have e := p.left.diff_first.hasFDerivAt
  rw [← p.snd] at d
  rw [← p.fst] at e
  let B := fderiv ℝ (fun z => p.F.contact u a.e (p.l,z)) (p.r,p.w)
  have eq (v : ℝ × U) : B v =
      fderiv ℝ (p.F.right.first u a.e) (a.seed p.c p.y (graph p.f p.y)) (0,v) -
      fderiv ℝ (p.F.left.first u a.e) (a.seed p.b p.x (graph p.f p.x)) (0,0,v.2) := by
    rw [← p.snd, ← p.fst]
    exact DFunLike.congr_fun ((d.comp (p.r,p.w) (f := fun z => p.F.sndPt u (p.l,z))
      ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).sub
        (e.comp (p.r,p.w) (f := fun z => p.F.fstPt u (p.l,z))
          ((hasFDerivAt_const ..).prodMk
            ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _).snd)))).fderiv v
  refine block_inv B ?_ h ?_
  · rw [eq, show (0,0,0) = (0 : Y) from rfl, map_zero, sub_zero]
    exact p.right.across.ne'
  · intro v
    rw [eq, p.right.along, p.left.along, p.grad]
    exact Prod.ext (sub_self _) rfl

lemma quiet_contact {b x} (h : ¬ a.Echo (a.pin b x) (a.pin p.b p.x)) :
    ∀ᶠ v in a.silence b x, p.F.contact u v p.data = 0 := by
  have k := a.guards h
  rw [a.same p.step] at h
  filter_upwards [p.left.quiet_first k, p.right.quiet_first (a.guards h)] with v l r
  rw [← p.contact, Frame.contact, Frame.contact, p.fst, p.snd, l, r]

lemma signal (s : Shape) : ∃ c, ∀ᶠ v in a.silence p.c p.y,
    p.F.table u s v p.data = p.F.right.row u s v (a.seed p.c p.y (graph p.f p.y)) - c := by
  have k := a.guards_step p.step.flip
  rw [flipEnd_flipEnd] at k
  refine ⟨p.F.left.row u s a.e (a.seed p.b p.x (graph p.f p.x)),
    (p.left.quiet_row s k).mono fun v e => ?_⟩
  rw [Frame.table, p.fst, p.snd, e]

end Pair

end Place

/-! ## Countable names for labels -/

def Letter := ℤ ⊕ (Node × End × Bool) ⊕ (Frame × ℕ)

open scoped Hb.CountableKeys in
instance : Countable Letter := by unfold Letter; infer_instance

def Frame.solve (p : Frame) (u : Arena) (L : u.panel.Space → ℝ) :=
  Optic.solve (fun z => p.contact u z.1 (L z.1, z.2))

def Letter.act (u : Arena) : Letter → (u.panel.Space → ℝ) → u.panel.Space → ℝ
  | .inl i, L, v => L v + i
  | .inr (.inl (n,b,true)), L, v => L v + u.panel.z v (.offset n b)
  | .inr (.inl (n,b,false)), L, v => L v - u.panel.z v (.offset n b)
  | .inr (.inr (p,i)), L, v => (p.solve u L i v).1

abbrev Label := List Letter

def Label.value (L : Label) (u : Arena) := L.foldr (Letter.act u) (fun _ => 0)

namespace Place

abbrev Listeners := End → Generic.Shot → Prop

structure Name (a : Place u) (Q : Listeners) (l : ℝ) (L : Label) : Prop where
  eq : L.value u a.e = l
  cd : ContDiffAt ℝ 3 (L.value u) a.e
  quiet {b x} : Q b x → ∀ᶠ v in a.silence b x, L.value u v = l

/-- Name for a label with specified quiet. -/
def Named (a : Place u) (Q : Listeners) (l : ℝ) := ∃ L, a.Name Q l L

variable {a : Place u} {Q : Listeners} {l : ℝ}

namespace Named

lemma mono (h : a.Named Q l) {R : Listeners} (k : ∀ b x, R b x → Q b x) :
    a.Named R l :=
  let ⟨L, s⟩ := h
  ⟨L, s.eq, s.cd, fun e => s.quiet (k _ _ e)⟩

lemma zero : a.Named Q 0 :=
  ⟨[], rfl, contDiffAt_const, fun _ => Eventually.of_forall fun _ => rfl⟩

lemma add (h : a.Named Q l) (i : ℤ) : a.Named Q (l + i) :=
  let ⟨L, s⟩ := h
  ⟨.inl i :: L, congrArg (· + (i : ℝ)) s.eq, s.cd.add contDiffAt_const,
    fun k => (s.quiet k).mono fun _ e => congrArg (· + (i : ℝ)) e⟩

lemma integer (i : ℤ) : a.Named Q i := by
  simpa using (zero (a := a) (Q := Q)).add i

private lemma offset_cd (n : Node) (b : End) :
    ContDiffAt ℝ 3 (fun v => u.panel.z v (.offset n b)) a.e :=
  (a.screen.toBase.z_cd _).contDiffAt.of_le (by
    have := high (u := u)
    norm_cast; omega)

lemma add_offset (h : a.Named Q l) (n b) : a.Named Q (l + a.d.offset n b) := by
  obtain ⟨L, s⟩ := h
  refine ⟨.inr (.inl (n,b,true)) :: L, congrArg (· + a.d.offset n b) s.eq,
    s.cd.add (offset_cd n b), ?_⟩
  intro _ _ k
  filter_upwards [s.quiet k, a.fixed] with v e fix
  exact congrArg₂ (· + ·) e (congrFun fix (.offset n b))

lemma sub_offset (h : a.Named Q l) (n b) : a.Named Q (l - a.d.offset n b) := by
  obtain ⟨L, s⟩ := h
  refine ⟨.inr (.inl (n,b,false)) :: L, congrArg (· - a.d.offset n b) s.eq,
    s.cd.sub (offset_cd n b), ?_⟩
  intro _ _ k
  filter_upwards [s.quiet k, a.fixed] with v e fix
  exact congrArg₂ (· - ·) e (congrFun fix (.offset n b))

variable {b : End} {x : Generic.Shot}

lemma mark (h : x.wing.1 ≠ 0 → a.Named Q (a.d.label b x)) :
    a.Named Q (a.mark b x) := by
  simp only [Place.mark, central, decide_eq_true_eq]
  split
  · exact zero
  · exact (h ‹_›).sub_offset ..

lemma of_mark (h : a.Named Q (a.mark b x)) (ne : central x = false) :
    a.Named Q (a.d.label b x) := by
  simpa [Place.mark, ne] using h.add_offset x.node b

end Named

/-- Continue through a nondegenerate connection via the implicit
function theorem on contact. -/
lemma Pair.extend (p : Pair a) (hi : Bijective p.gap) (h : a.Named Q p.l)
    (k : ∀ b x, Q b x → ¬ a.Echo (a.pin b x) (a.pin p.b p.x)) :
    a.Named Q p.r := by
  obtain ⟨L, s⟩ := h
  let G (z : u.panel.Space × ℝ × U) := p.F.contact u z.1 (L.value u z.1, z.2)
  have cd : ContDiffAt ℝ 3 G (a.e,p.r,p.w) := by
    have c := p.cd_contact
    unfold data at c
    rw [← s.eq] at c
    exact c.comp (a.e,p.r,p.w) (f := fun z => (z.1, L.value u z.1, z.2))
      (contDiffAt_fst.prodMk
        ((s.cd.comp (a.e,p.r,p.w) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd))
  obtain ⟨i, val, d, settle⟩ := solve_here (by decide) cd
    (by dsimp only [G]; rw [s.eq]; exact p.contact)
    (by dsimp only [G]; rw [s.eq]; exact p.inv_contact hi)
  refine ⟨.inr (.inr (p.F,i)) :: L, congrArg Prod.fst val, d.fst, ?_⟩
  intro b x q
  filter_upwards [s.quiet q, settle.filter_mono a.near, p.quiet_contact (k b x q)]
    with v e y c
  refine congrArg Prod.fst (y ?_)
  dsimp only [G]
  rw [e]
  exact c

/-! ## Generic tests -/

/-- Right is among listeners. -/
def Pair.hear (p : Pair a) : Listeners := fun b x => b = p.c ∧ x = p.y

lemma Named.hear {p : Pair a} (h : a.Named Q l) (k : Q p.c p.y) :
    a.Named p.hear l :=
  h.mono (by rintro _ _ ⟨rfl,rfl⟩; exact k)

/-- Three levels of general position for connectors. -/
structure Sharp (a : Place u) : Prop where
  coarse (p : Pair a) : p.gap ≠ 0
  fine (p : Pair a) : a.Named p.hear p.l → Bijective p.gap
  exclude (p : Pair a) : a.Named p.hear p.l → ¬ a.Named p.hear p.r

end Place

private lemma pair_test {s : Shape} (hs : s.Fits)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (g : u.panel.Space × A → Data) (f : A → s.Row) (cf : ContDiff ℝ 3 f)
    (big : Module.finrank ℝ A < s.pure + s.mixed + s.xx.toNat) :
    ∀ᶠ a in typical u, ∀ (p : a.Pair) y,
      g (a.e, y) = p.data → ContDiffAt ℝ 3 g (a.e, y) →
      (∀ᶠ v in a.silence p.c p.y, g (v,y) = p.data) →
      p.F.table u s a.e p.data ≠ f y := by
  filter_upwards [eventually_countable_forall.mpr fun F : Frame =>
    tested (u := u) (fun z => F.table u s z.1 (g z) - f z.2)]
    with a h p y e cd q eq
  obtain ⟨c, signal⟩ := p.signal s
  refine (h p.F).single (y := y) (a.fighter p.step.flip) p.right hs big ?_ ?_ (c + f y) ?_
  · have d := p.cd_table hs
    rw [← e] at d
    exact (d.comp (a.e, y) (f := fun z => (z.1,g z))
      (contDiffAt_fst.prodMk cd)).sub (cf.comp contDiff_snd).contDiffAt
  · rw [e, eq, sub_self]
  · filter_upwards [q, signal] with v d k
    rw [d, k, sub_add_eq_sub_sub]

lemma Place.Name.cd_prod {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {a : Place u} {Q l L} (h : a.Name Q l L) (x : A) :
    ContDiffAt ℝ 3 (fun z => L.value u z.1) (a.e, x) :=
  h.cd.comp _ (f := Prod.fst) contDiffAt_fst

theorem sharp : ∀ᶠ a in typical u, a.Sharp := by
  filter_upwards [
    pair_test (u := u) large_fits Prod.snd (fun _ => 0) contDiff_const (by
      simp [Data, large]),
    eventually_countable_forall.mpr fun L : Label =>
      eventually_countable_forall.mpr fun i =>
        pair_test (u := u) large_fits (A := (ℝ × U) × U)
          (fun z => (L.value u z.1, z.2.1)) (fun y => irregular i y.2)
          ((cd_irregular i).comp contDiff_snd) (by simp [large]),
    eventually_countable_forall.mpr fun L : Label =>
      eventually_countable_forall.mpr fun R : Label =>
        pair_test (u := u) small_fits (fun z => (L.value u z.1, R.value u z.1, z.2))
          (fun _ => 0) contDiff_const (by simp [small])
  ] with a h k t
  constructor
  · intro p e
    refine h p p.data rfl contDiffAt_snd (.of_forall fun _ => rfl) ?_
    rw [p.table_large, e]
    exact jet_zero
  · rintro p ⟨L, s⟩
    by_contra bad
    obtain ⟨i, w, e⟩ := irregular_of p.gap (p.symm _ _) bad
    refine k L i p ((p.r,p.w),w) (Prod.ext s.eq rfl)
      ((s.cd_prod _).prodMk contDiffAt_snd.fst)
      ((s.quiet ⟨rfl,rfl⟩).mono fun _ e => Prod.ext e rfl) (p.table_large.trans e)
  · rintro p ⟨L, l⟩ ⟨R, r⟩
    refine t L R p p.w (Prod.ext l.eq (Prod.ext r.eq rfl))
      ((l.cd_prod _).prodMk ((r.cd_prod _).prodMk contDiffAt_snd)) ?_ p.table_small
    filter_upwards [l.quiet ⟨rfl,rfl⟩, r.quiet ⟨rfl,rfl⟩] with v e f
    exact Prod.ext e (Prod.ext f rfl)

/-! ## Tracing -/

namespace Place

def listeners (a : Place u) (b : End) (n : Node) : Listeners :=
  fun c x => a.Skips b n (a.pin c x)

namespace Sharp

variable {a : Place u} (sharp : a.Sharp) {b : End} {x y : Generic.Shot}
include sharp

/-- Continue through a traced step. Specify listener condition,
so this works for both tracing itself and the last step in the
uniqueness test. -/
lemma via (h : a.d.Step b x y)
    (t : a.Named (a.listeners b x.node) (a.d.label b x))
    (Q : Listeners) (k : ∀ c z, Q c z →
      a.listeners b x.node c z ∧ ¬ a.Echo (a.pin c z) (a.pin b x)) :
    a.Named Q (a.d.label (flipEnd b) y) := by
  obtain ⟨p, rfl, rfl, rfl⟩ := pair h
  have n := Named.mark fun _ => t
  have hi := sharp.fine p (n.hear (a.skips_left h))
  exact (p.extend hi (n.mono (R := Q) fun _ _ e => (k _ _ e).1)
    (fun _ _ e => (k _ _ e).2)).of_mark (not_center h.flip)

lemma trace {n l} (t : a.d.Trace b n l) : a.Named (a.listeners b n) l := by
  induction t with
  | mark => exact Named.integer _
  | via h _ i ih =>
    exact (sharp.via h ih _ fun _ _ k => Skips.step k h).add i

/-- Names for launches, quiet for lone flights. -/
lemma launch (h : a.d.Launched b x) : a.Named a.Lone (a.mark b x) :=
  Named.mark fun k => (sharp.trace (h.traced k)).mono fun _ _ f => f.skips b x.node

lemma hear (p : a.Pair) (t : a.d.Trace p.b p.x.node (a.d.label p.b p.x)) :
    a.Named p.hear p.l :=
  Named.mark fun _ => (sharp.trace t).hear (a.skips_left p.step)

/-- Connector conditions for the scene. -/
theorem tracing : a.d.Tracing := by
  constructor
  · intro b x y h
    obtain ⟨p,rfl,rfl,rfl⟩ := pair h
    exact p.rank (sharp.coarse p) (fun t => sharp.fine p (sharp.hear p t))
  · intro b x y h t i e
    obtain ⟨p,rfl,rfl,rfl⟩ := pair h
    refine sharp.exclude p (sharp.hear p t) (Named.mark fun _ => ?_)
    exact e.symm ▸ Named.integer i
  intro b x y x' y' h h' t t' same i e
  suffices echo : a.Echo (a.pin b x) (a.pin b x') by
    obtain ⟨k,m⟩ := echo
    have key := m
    rw [a.same h, a.same h'] at key
    have ek := key.label h.join.right h'.join.right
    have : i = k := by exact_mod_cast add_left_cancel (e.symm.trans ek)
    subst k
    exact ⟨m.lives, m.eq⟩
  by_contra ne
  obtain ⟨p,rfl,rfl,rfl⟩ := pair h
  refine sharp.exclude p (sharp.hear p t) (Named.mark fun _ => ?_)
  change a.Named p.hear (a.d.label (flipEnd p.b) p.y)
  rw [e]
  refine (sharp.via h' (sharp.trace t') p.hear ?_).add i
  rintro _ _ ⟨rfl,rfl⟩
  rw [a.same h] at ne
  refine ⟨a.skips_of_tail (a.tail h.join.right.peels) ?_, ne⟩
  rw [same]
  exact (a.step_up h').2

end Sharp

end Place

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic
