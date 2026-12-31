module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Packet

/-!
# Magnification and phase regularity

Here we develop order calculus under the magnification x + a² ξ.
This includes Taylor expansion (once), zoomed phases and the
wall grade filtration. At this level the base point x is arbitrary;
in applications it will be on the wall.

* Mesh for the zoom variable ξ: `lensMesh`, a disc.
* `Shows.on_film`, `Shows.on_lens`: evaluation at zoom points doesn't
  change the leading term, on "wide" cozy meshes.
* `Shows.film_sub`, `Shows.lens_sub`: difference gains two orders.
* `Tempo` condition on phases; this enables rebasing in a zoom.
* `Grade` calculation: differentiation; undoing oscillations;
  polynomiality via vanishing of high derivatives (`Shows.zoom_nil`).

In the second part we work with the phases of the packet.
The raw phase estimates are inputs at this point (`Clef`).
Some API:
* `p.pitch` for phase facts like the wall datum (`wall_pot`), collapse of
  phases on the wall (`wall_leg`), slow variation of the sum (`total`).
* `p.phase_tempo`, `p.phase_order`, `p.phase_vs_fold`.
* `p.stripped`, `p.strip_fold` for regularity (at the "solo" width,
  narrower than the packet's) of the amplitudes at each dilation sample.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FastAdd
section

open ZoomCalc

variable [Zoom]

open Set

variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

variable {S : Samples} {m n : ℤ}

/-! ## A difference quotient lemma -/

section

variable {X X₀ : Type} [Reps X X₀] [Prices X] [Arcs X] [AddCommGroup X] [Module K X]
  [Cart X] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
variable [ArcTheory]

theorem slope_fringe {I I₀ : Type} [Reps I I₀] {P : Pad I} {M : Mesh X}
    {p : ℝ} {f : I → X → A} {x v : I → X} {t : I → K}
    (h : Fringe (P.prod M.pad) p (Function.uncurry f)) (c : M.Cozy)
    (hx : P.Map M.pad x) (hv : Fringe P M.cost v) (ht : P.Map disk t) :
    Fringe P p (fun i => slopeZ (f i) (x i) (v i) (t i)) := by
  have e : (fun i => slopeZ (f i) (x i) (v i) (t i)) =
      fun i => shiftZ (fun s => f i (x i + s • v i)) (t i) := by
    funext i; rw [slopeZ_eq_shiftZ]
  rw [e]
  refine Fringe.eval_shift (fun s hs => h.comp (.pair .id (hx.line c hv hs)))
    (fun i hi => ?_) ht
  exact ((h.fixLeft hi).hol_disc c (hx.maps hi)).line (hv.price hi)

end

/-! ## The zoom disc -/

theorem lensCozy : lensMesh.Cozy :=
  Mesh.cozy_disc fun _ hx => (disc_eq hx).subset

theorem lens_zero : (0 : KV 4) ∈ lensMesh.s :=
  mem_disc.mpr (by rw [sub_zero]; exact .zero)

theorem lens_high {ξ : KV 4} (hξ : ξ ∈ lensMesh.s) : High (1/100) ξ := by
  simpa only [sub_zero] using mem_disc.mp hξ

theorem lens_fringe : Fringe lensMesh.pad (1/100) (fun ξ => ξ) where
  lift := .id
  price hξ := (lens_high hξ).price
  arc h := h.plot.1

variable {M : Mesh (KV 4)}

/-- A mesh compatible with magnification. -/
structure Wide (M : Mesh (KV 4)) : Prop where
  cozy : M.Cozy
  width : M.cost ≤ 1/100

abbrev film (P : Pad (KV 4)) := P.prod lensMesh.pad

variable {x ξ : KV 4} {j : K}

theorem zoom_zero (S : Samples) (x j) : zoom S x j 0 = x := by
  rw [zoom, smul_zero, add_zero]

private theorem sq_mem {t} (ht : t ∈ delta) : dilate t ^ 2 ∈ delta :=
  mem_delta.mpr (((high_dilate ht).price.pow 2).high (by norm_num))

theorem Wide.zoom_hood (c : Wide M) (hx : x ∈ M.s) (hj : j ∈ S.set)
    (hξ : ξ ∈ lensMesh.s) : zoom S x j ξ ∈ M.hood x := by
  rw [zoom, ← S.dilate_t]
  exact c.cozy.disc hx (mapsTo_line_disc _ ((lens_high hξ).price.mono c.width)
    (sq_mem (S.mem hj)))

theorem Wide.zoom_mem (c : Wide M) (hx : x ∈ M.s) (hj : j ∈ S.set)
    (hξ : ξ ∈ lensMesh.s) : zoom S x j ξ ∈ M.s :=
  c.cozy.sub hx (c.zoom_hood hx hj hξ)

theorem Wide.map_zoom (c : Wide M) (hx : x ∈ M.s) (hj : j ∈ S.set) :
    lensMesh.pad.Map M.pad (zoom S x j) := by
  unfold zoom
  rw [← S.dilate_t]
  exact (Pad.Map.const hx).line c.cozy (lens_fringe.mono c.width) (sq_mem (S.mem hj))

theorem Wide.map_film (c : Wide M) :
    (disk.prod (film M.pad)).Map M.pad (fun a => a.2.1 + dilate a.1 ^ 2 • a.2.2) :=
  Pad.Map.right.fst.move_add c.cozy
    ((fringe_dilate.pow 2).left.smul lens_fringe.right.right)
    fun _ ha => c.cozy.disc ha.2.1
      (mapsTo_line_disc _ ((lens_high ha.2.2).price.mono c.width) (sq_mem ha.1))

variable {f : K → KV 4 → A} {g : KV 4 → A}

omit [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀] in
theorem Shows.on_film (h : Shows S M.pad m f g) (c : Wide M) :
    Shows S (film M.pad) m (fun j b => f j (zoom S b.1 j b.2)) (fun b => g b.1) := by
  simpa only [zoom, dilate_zero, S.dilate_t, zero_pow (by decide : 2 ≠ 0), zero_smul, add_zero]
    using h.move c.map_film

section
omit [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem Order.on_film (h : Order S M.pad m f) (c : Wide M) :
    Order S (film M.pad) m (fun j b => f j (zoom S b.1 j b.2)) :=
  let ⟨_,u⟩ := h
  (u.on_film c).order

theorem Shows.on_lens (h : Shows S M.pad m f g) (c : Wide M) (hx : x ∈ M.s) :
    Shows S lensMesh.pad m (fun j ξ => f j (zoom S x j ξ)) (fun _ => g x) :=
  (h.on_film c).comp (.pair (.const hx) .id)

theorem Order.on_lens (h : Order S M.pad m f) (c : Wide M) (hx : x ∈ M.s) :
    Order S lensMesh.pad m (fun j ξ => f j (zoom S x j ξ)) :=
  let ⟨_, h⟩ := h
  (h.on_lens c hx).order

end

/-! ## Differencing on zoom -/

variable [ArcTheory] {F : K → KV 4 → A} {r : ℝ}

theorem Extends.film_sub (h : Extends S M.pad m f r F) (c : Wide M) :
    Extends S (film M.pad) (m+2) (fun j b => f j (zoom S b.1 j b.2) - f j b.1)
      r (fun t b => slopeZ (F t) b.1 b.2 (dilate t ^ 2)) where
  fringe :=
    slope_fringe (f := fun a => F a.1)
      (h.fringe.comp (.pair (.fst .left) .right))
      c.cozy (.fst .right) (lens_fringe.right.right.mono c.width)
      (((fringe_dilate.pow 2).map (fun _ => sq_mem)).comp .left)
  sample hj b hb := by
    rw [h.sample hj (c.zoom_mem hb.1 hj hb.2), h.sample hj hb.1, ← smul_sub,
      zoom, zpow_add₀ (S.ne hj), zpow_ofNat, mul_smul, S.dilate_t, smul_slopeZ]

theorem Shows.film_sub (h : Shows S M.pad m f g) (c : Wide M) :
    Shows S (film M.pad) (m+2) (fun j b => f j (zoom S b.1 j b.2) - f j b.1)
      (fun b => difZ g b.1 b.2) := by
  obtain ⟨_,_,u,v⟩ := h
  refine (u.film_sub c).shows.congr_right fun b hb => ?_
  rw [dilate_zero, zero_pow (by decide : 2 ≠ 0), slopeZ_zero]
  exact difZ_congr (Filter.eventually_of_mem (c.cozy.nhds hb.1)
    fun _ hy => (v (c.cozy.sub hb.1 hy)).symm) _

theorem Order.film_sub (h : Order S M.pad m f) (c : Wide M) :
    Order S (film M.pad) (m+2) (fun j b => f j (zoom S b.1 j b.2) - f j b.1) :=
  let ⟨_, h⟩ := h
  (h.film_sub c).order

theorem Shows.lens_sub (h : Shows S M.pad m f g) (c : Wide M) (hx : x ∈ M.s) :
    Shows S lensMesh.pad (m+2) (fun j ξ => f j (zoom S x j ξ) - f j x)
      (fun ξ => difZ g x ξ) :=
  (h.film_sub c).comp (.pair (.const hx) .id)

theorem Order.lens_sub (h : Order S M.pad m f) (c : Wide M) (hx : x ∈ M.s) :
    Order S lensMesh.pad (m+2) (fun j ξ => f j (zoom S x j ξ) - f j x) :=
  let ⟨_, h⟩ := h
  (h.lens_sub c hx).order

/-! ## Phase tempo and zoomed oscillations -/

/-- A phase φ of order ≥ -2, showing θ as principal part.
The extension of a²φ is required to have price zero or better. -/
def Tempo (S : Samples) (P : Pad (KV 4)) (φ : K → KV 4 → K) (θ : KV 4 → K) : Prop :=
  ∃ Φ, Extends S P (-2) φ 0 Φ ∧ EqOn θ (Φ 0) P.s

variable {φ ψ : K → KV 4 → K} {θ δ : KV 4 → K} {P : Pad (KV 4)}

namespace Tempo

section
omit [ArcTheory]

theorem shows (h : Tempo S P φ θ) : Shows S P (-2) φ θ :=
  ⟨_,h⟩

theorem order (h : Tempo S P φ θ) : Order S P (-2) φ := h.shows.order

theorem add (h : Tempo S P φ θ) (k : Tempo S P ψ δ) :
    Tempo S P (fun j x => φ j x + ψ j x) (fun x => θ x + δ x) := by
  obtain ⟨Φ,u,v⟩ := h
  obtain ⟨Ψ,a,b⟩ := k
  refine ⟨(fun t x => Φ t x + Ψ t x), ⟨u.fringe.add a.fringe, fun hj _ hx => ?_⟩,
    fun _ hx => congrArg₂ _ (v hx) (b hx)⟩
  rw [u.sample hj hx, a.sample hj hx, smul_add]

theorem neg (h : Tempo S P φ θ) :
    Tempo S P (fun j x => -φ j x) (fun x => -θ x) := by
  obtain ⟨Φ,u,v⟩ := h
  refine ⟨(fun t x => -Φ t x), ⟨u.fringe.neg, fun hj _ hx => ?_⟩,
    fun _ hx => congrArg Neg.neg (v hx)⟩
  rw [u.sample hj hx, smul_neg]

theorem sub (h : Tempo S P φ θ) (k : Tempo S P ψ δ) :
    Tempo S P (fun j x => φ j x - ψ j x) (fun x => θ x - δ x) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem zero : Tempo S P (fun _ _ => 0) (fun _ => 0) :=
  ⟨(fun _ _ => 0), ⟨.zero, fun _ _ _ => (smul_zero _).symm⟩, fun _ _ => rfl⟩

theorem comp (h : Tempo S P φ θ) {Q k} (v : Q.Map P k) :
    Tempo S Q (fun j x => φ j (k x)) (fun x => θ (k x)) := by
  obtain ⟨_,u,e⟩ := h
  exact ⟨_,u.move (v.comp .right), fun _ hx => e (v.maps hx)⟩

theorem restrict (h : Tempo S P φ θ) {Q} (v : Q ≤ P) :
    Tempo S Q φ θ :=
  h.comp (.of_le v)

end

variable [ElemTheory]

theorem wave_film (h : Tempo S M.pad φ θ) (c : Wide M) :
    Shows S (film M.pad) 0
      (fun j b => KC.wave (φ j (zoom S b.1 j b.2) - φ j b.1))
      (fun b => KC.wave (difZ θ b.1 b.2)) := by
  obtain ⟨Φ,u,e⟩ := h
  have z := u.film_sub c
  let G t (b : KV 4 × KV 4) := KC.wave (slopeZ (Φ t) b.1 b.2 (dilate t ^ 2))
  refine (Shows.of_fringe (F := G) z.fringe.wave).congr (fun _ hj _ hb => ?_) fun _ hb => ?_
  · simp only [z.sample hj hb, neg_add_cancel, zpow_zero, one_smul]
    rfl
  · unfold G
    rw [dilate_zero, zero_pow (by decide : 2 ≠ 0), slopeZ_zero]
    exact congrArg _ (difZ_congr (Filter.eventually_of_mem (c.cozy.nhds hb.1)
      fun _ hy => (e (c.cozy.sub hb.1 hy)).symm) _)

theorem wave_lens (h : Tempo S M.pad φ θ) (c : Wide M) (hx : x ∈ M.s) :
    Shows S lensMesh.pad 0 (fun j ξ => KC.wave (φ j (zoom S x j ξ) - φ j x))
      (fun ξ => KC.wave (difZ θ x ξ)) :=
  (h.wave_film c).comp (.pair (.const hx) .id)

end Tempo

/-! ## Differentiation and polynomial leading parts -/

omit [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀] in
theorem difZ_zoom {u : KV 4 → A} (hj : j ∈ S.set)
    (h : HolAt (fun v => u (zoom S x j v)) ξ) (v) :
    difZ (fun w => u (zoom S x j w)) ξ v = S.a j ^ 2 • difZ u (zoom S x j ξ) v := by
  have e : difZ u (zoom S x j ξ) v =
      difZ (fun w => u (zoom S x j w)) ξ ((S.a j ^ 2)⁻¹ • v) := by
    refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
    rw [zoom, zoom, smul_add, ← add_assoc, smul_comm (S.a j ^ 2),
      smul_inv_smul₀ (pow_ne_zero 2 (S.ne hj))]
  rw [e, h.difZ_dir_smul, smul_inv_smul₀ (pow_ne_zero 2 (S.ne hj))]

theorem Shows.zoom_diff (h : Shows S lensMesh.pad n (fun j ξ => f j (zoom S x j ξ)) g)
    (v) :
    Shows S lensMesh.pad n (fun j ξ => S.a j ^ 2 • difZ (f j) (zoom S x j ξ) v)
      (fun ξ => difZ g ξ v) :=
  (h.diff lensCozy v).congr_left fun _ hj _ hξ =>
    difZ_zoom hj (h.order.holAt lensCozy hj hξ) _

/-- High derivatives of the leading zoomed field vanish, since a derivative
in the magnified coordinates gains two orders relative to undilated ones. -/
theorem Shows.zoom_nil [Catalyst.Theory]
    (h : Shows S lensMesh.pad n (fun j ξ => f j (zoom S x j ξ)) g)
    (hf : Order S M.pad m f) (c : Wide M) (hx : x ∈ M.s)
    (k : ℕ) (hk : n < m + 2*k) (hξ : ξ ∈ lensMesh.s) (v : Fin k → KV 4) :
    iterZ k g ξ v = 0 := by
  have lift (l : ℕ) (w : Fin l → KV 4) :
      ∃ u : K → KV 4 → A, Order S M.pad (m + 2*l) u ∧
        Shows S lensMesh.pad n (fun j η => u j (zoom S x j η))
          (fun η => iterZ l g η w) := by
    induction l with
    | zero =>
      simp only [iterZ_zero, Nat.cast_zero, mul_zero, add_zero]
      exact ⟨_,hf,h⟩
    | succ l ih =>
      obtain ⟨u,hu,t⟩ := ih (fun i => w i.succ)
      simp only [iterZ_succ]
      refine ⟨fun j y => S.a j ^ 2 • difZ (u j) y (w 0), ?_, t.zoom_diff (w 0)⟩
      simpa only [zpow_ofNat] using
        (((hu.diff c.cozy (w 0)).scale 2).mono (n := m + 2*(l+1 : ℕ)) (by omega))
  obtain ⟨u,hu,t⟩ := lift k v
  exact t.unique ((hu.on_lens c hx).lower hk) hξ

/-! ## Rebasing at a center -/

variable [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]

omit [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀] in
theorem difZ_rebase (hj : j ∈ S.set) (h : HolAt (rebase S x φ f j) ξ) (v) :
    difZ (rebase S x φ f j) ξ v =
      KC.wave (-φ j x) • S.a j ^ 2 • difZ (f j) (zoom S x j ξ) v := by
  have hz : HolAt (fun η => f j (zoom S x j η)) ξ := by
    have z := (HolAt.const (KC.wave (φ j x))).smul' h
    simpa only [rebase, smul_smul, ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_smul] using z
  unfold rebase
  rw [(HolAt.const _).difZ_smul' hz, difZ_zoom hj hz, difZ_const, zero_smul, zero_add]

theorem Shows.rebase_diff (h : Shows S lensMesh.pad m (rebase S x φ f) g) (v) :
    Shows S lensMesh.pad m
      (rebase S x φ (fun j y => S.a j ^ 2 • difZ (f j) y v)) (fun ξ => difZ g ξ v) :=
  (h.diff lensCozy v).congr_left fun _ hj _ hξ =>
    difZ_rebase hj (h.order.holAt lensCozy hj hξ) _

theorem Shows.rebase_diff_lower (h : Shows S lensMesh.pad m (rebase S x φ f) g) (v) :
    Shows S lensMesh.pad (m-2)
      (rebase S x φ (fun j y => difZ (f j) y v)) (fun ξ => difZ g ξ v) := by
  rw [show m-2 = -2 + m by omega]
  refine ((h.rebase_diff v).scale (-2)).congr_left fun j hj _ _ => ?_
  rw [rebase, rebase, smul_comm, zpow_neg, zpow_ofNat, inv_smul_smul₀ (pow_ne_zero _ (S.ne hj))]

theorem Grade.diff (h : Grade S x m φ f) (v) :
    Grade S x (m-2) φ (fun j y => difZ (f j) y v) :=
  let ⟨_,h⟩ := h
  (h.rebase_diff_lower v).order

variable [PriceSMul KC A] [ElemTheory]

theorem Shows.rebased
    (h : Shows S lensMesh.pad m (fun j ξ => amp φ f j (zoom S x j ξ)) g)
    (c : Wide M) (hx : x ∈ M.s) (t : Tempo S M.pad φ θ) :
    Shows S lensMesh.pad m (rebase S x φ f)
      (fun ξ => KC.wave (difZ θ x ξ) • g ξ) := by
  rw [← zero_add m]
  refine ((t.wave_lens c hx).smul h).congr_left fun j _ ξ _ => ?_
  rw [amp, smul_smul, ← KC.wave_add, sub_add_eq_add_sub, add_neg_cancel, zero_sub, rebase]

theorem Shows.unbase (h : Shows S lensMesh.pad m (rebase S x φ f) g)
    (c : Wide M) (hx : x ∈ M.s) (t : Tempo S M.pad φ θ) :
    Shows S lensMesh.pad m (fun j ξ => amp φ f j (zoom S x j ξ))
      (fun ξ => KC.wave (-difZ θ x ξ) • g ξ) := by
  rw [← zero_add m]
  refine ((t.neg.wave_lens c hx).smul h).congr (fun j _ ξ _ => ?_) fun ξ _ => ?_
  · rw [rebase, smul_smul, ← KC.wave_add, sub_add_cancel, amp]
  · rw [(t.shows.holAt c.cozy hx).difZ_neg]

theorem grade_iff (c : Wide M) (hx : x ∈ M.s) (t : Tempo S M.pad φ θ) :
    Grade S x m φ f ↔
      Order S lensMesh.pad m (fun j ξ => amp φ f j (zoom S x j ξ)) :=
  ⟨fun ⟨_,h⟩ => (h.unbase c hx t).order, fun ⟨_,h⟩ => (h.rebased c hx t).order⟩

theorem Sings.grade (h : Sings S M.pad m φ f) (c : Wide M) (hx : x ∈ M.s)
    (t : Tempo S M.pad φ θ) :
    Grade S x m φ f :=
  (grade_iff c hx t).mpr (h.order.on_lens c hx)

theorem Shows.lens_rebase (h : Shows S M.pad m (amp φ f) g) (c : Wide M)
    (hx : x ∈ M.s) (t : Tempo S M.pad φ θ) :
    Shows S lensMesh.pad m (rebase S x φ f)
      (fun ξ => KC.wave (difZ θ x ξ) • g x) :=
  (h.on_lens c hx).rebased c hx t

end

/-!
# Phase regularity for dilation packets

We collect the phase estimates needed to rebase the order bounds
at a wall point and to transport actual-sample estimates to tilted
and unfolded phases.
-/

open ZoomCalc
open Set
open scoped Matrix

namespace Packet

variable [Zoom] {d : Day} (p : Packet d)

/-- A few inputs from the phase geometry of a day, and regularity of
the phase coefficients. -/
structure Pitch : Prop where
  reelCozy : p.reel.Cozy
  map_seat : p.reel.pad.Map p.ice.pad d.booth.seat
  U (s) : Fringe p.ice.pad 0 (p.U s)
  B (i s) : Fringe p.ice.pad (-3/10) (p.B i s)
  C (i s) : Fringe p.ice.pad (-6/10) (p.C i s)
  dU (s) {x} (hx : x ∈ p.ice.s) :
    d.booth.Opal p.m.chord (3/4) (p.pen.q s x) →
    ∀ v, difZ (p.U s) x v = p.pen.dq s x ⬝ᵥ v
  wall_U {x} (hx : z x = 0) (s t) : p.U s x = p.U t x
  wall_leg {j x} (hj : j ∈ p.S.set) (hx : z x = 0) (i s t) :
    p.legPhase i s j x = p.legPhase i t j x
  silk (i) : Fringe p.yard.pad 0 (fun x => d.booth.silk p.m i (atWall x))
  wall_pot {j x} (hj : j ∈ p.S.set) (hx : x ∈ Yard) (i s) :
    p.pot i j x =
      (0, (KC.I * (p.S.a j : KC)^2 * KC.wave (p.legPhase i s j (atWall x))) •
        Tint.wash (d.booth.silk p.m i (atWall x)))
  total (s) : Fringe p.ice.pad 0 (fun x => KC.wave (p.total s x))
  tilt {j} (hj : j ∈ p.S.set) (i s) :
    Fringe p.ice.pad 0 (fun x => KC.wave (p.legPhase i s j x - d.currentPhase (p.lab i j) s x))

end Packet

class Clef : Prop where
  pitch [Zoom] {d : Day} (p : Packet d) : p.Pitch

namespace Packet

export Clef (pitch)

variable [Zoom] {d : Day} (p : Packet d)

section
open scoped RealArith
variable [Catalyst.Theory] [SpoolTheory]

theorem wideYard : Wide p.yard :=
  ⟨p.beltYard.cozy, show wallFee ≤ 1/100 by unfold wallFee; rarith⟩

theorem wideIce : Wide p.ice :=
  ⟨p.beltIce.cozy, show wallFee ≤ 1/100 by unfold wallFee; rarith⟩

end

/-! ## Phase tempo -/

variable [Clef]

theorem reelCozy : p.reel.Cozy := p.pitch.reelCozy

theorem map_seat : p.reel.pad.Map p.ice.pad d.booth.seat := p.pitch.map_seat

section
variable [Catalyst.Theory]

theorem fringe_A (i s) : Fringe p.ice.pad 0 (p.A i s) := by
  exact ((Fringe.const (Catalyst.Theory.triad.lambda_price i).price).mul
    (p.pitch.U s)).mono (le_of_eq (zero_add _).symm)

theorem leg_tempo (i s) : Tempo p.S p.ice.pad (p.legPhase i s) (p.A i s) := by
  let F t x := p.A i s x + dilate t * p.B i s x + (dilate t)^2 * p.C i s x
  refine ⟨F, ⟨?_, fun hj _ _ => ?_⟩, fun _ _ => ?_⟩
  · exact ((p.fringe_A i s).right.add
      ((fringe_dilate.left.mul (p.pitch.B i s).right).mono (by norm_num))).add
      (((fringe_dilate.pow 2).left.mul (p.pitch.C i s).right).mono (by norm_num))
  · rw [legPhase, note, smul_eq_mul, zpow_neg, zpow_ofNat]
    unfold F
    rw [p.S.dilate_t]
    field_simp [p.S.ne hj]
  · simp [F,dilate_zero]

theorem phase_tempo (w) : Tempo p.S p.ice.pad (p.phase w) (p.principal w) := by
  cases w with
  | leg => exact p.leg_tempo _ _
  | pair => exact (p.leg_tempo _ _).add (p.leg_tempo _ _)
  | mixed => exact (p.leg_tempo _ _).add ((p.leg_tempo _ _).add (p.leg_tempo _ _))
  | soft => exact .zero

omit [Clef] in
theorem principal_fold (w) :
    p.principal w = fun x => w.fold (fun i s => p.A i s x) := by
  funext x
  unfold principal
  rcases w.phase_fold (A := K) with e|⟨_,e⟩
  · exact e _
  · rw [e, p.sum_A, add_zero]

theorem fold_tempo (w) : Tempo p.S p.ice.pad (p.fold w) (p.principal w) := by
  rw [principal_fold]
  unfold fold
  cases w with
  | leg => exact p.leg_tempo _ _
  | pair i s t =>
    by_cases e : s=t
    · simp only [Word.fold, ite_eq_left e]; exact (p.leg_tempo _ _).neg
    · simp only [Word.fold, ite_eq_right e]; exact (p.leg_tempo _ _).add (p.leg_tempo _ _)
  | mixed => exact (p.leg_tempo _ _).sub (p.leg_tempo _ _)
  | soft => exact .zero

theorem phase_order (w) : Order p.S p.ice.pad (-2) (p.phase w) :=
  (p.phase_tempo w).order

theorem fold_order (w) : Order p.S p.ice.pad (-2) (p.fold w) :=
  (p.fold_tempo w).order

theorem phase_tempo_yard (w) : Tempo p.S p.yard.pad (p.phase w) (p.principal w) :=
  (p.phase_tempo w).restrict (Mesh.pad_mono p.yard_le)

theorem dA [SpoolTheory] [ArcTheory] (i s) {x} (hx : x ∈ p.ice.s)
    (hw : d.booth.Opal p.m.chord (3/4) (p.pen.q s x)) (v) :
    difZ (p.A i s) x v = lambda i * (p.pen.dq s x ⬝ᵥ v) := by
  rw [← p.pitch.dU s hx hw v]
  exact ((p.pitch.U s).holAt p.wideIce.cozy hx).difZ_const_smul ..

/-! ## Collapse of phases at the wall -/

variable {j : K} {x : KV 4}

theorem wall_total {j} (hj : j ∈ p.S.set) (hx : z x = 0) (s t) :
    p.total s x = p.total t x := by
  rw [← p.sum_legPhase s j x, ← p.sum_legPhase t j x]
  exact Finset.sum_congr rfl fun i _ => p.pitch.wall_leg hj hx i s t

omit [Catalyst.Theory] in
theorem wall_pair (hj : j ∈ p.S.set) (hx : z x = 0) (i s t s' t') :
    p.phase (.pair i s t) j x = p.phase (.pair i s' t') j x :=
  congrArg₂ (· + ·) (p.pitch.wall_leg hj hx ..) (p.pitch.wall_leg hj hx ..)

theorem wall_mixed (hj : j ∈ p.S.set) (hx : z x = 0) (i s t) :
    p.phase (.mixed i s) j x = p.total t x := by
  rw [phase, Word.phase, ← p.sum_legPhase t j x, Word.cyc _ i]
  rw [p.pitch.wall_leg hj hx i s t, p.pitch.wall_leg hj hx (i+1) (!s) t,
    p.pitch.wall_leg hj hx (i+2) (!s) t]

end

/-! ## Differences of phases -/

section
open scoped ComplexConjugate

/-- Equivalence modulo slow phase. -/
private def MatchPhase (φ ψ : KV 4 → K) :=
  Fringe p.ice.pad 0 (fun x => KC.wave (φ x - ψ x))

variable {p} {φ ψ φ' ψ' : KV 4 → K}

section
omit [Clef]

private theorem MatchPhase.rfl : p.MatchPhase φ φ :=
  (Fringe.const (Price.one (A := KC))).congr fun _ _ => by rw [sub_self,KC.wave_zero]

private theorem MatchPhase.symm (h : p.MatchPhase φ ψ) : p.MatchPhase ψ φ :=
  h.conj.congr fun _ _ => by dsimp only; rw [KC.conj_wave,neg_sub]

private theorem MatchPhase.trans (h : p.MatchPhase φ ψ) (k : p.MatchPhase ψ φ') :
    p.MatchPhase φ φ' :=
  ((h.mul k).mono (by norm_num)).congr fun _ _ => by
    dsimp only; rw [← KC.wave_add, sub_add_sub_cancel]

private theorem MatchPhase.add (h : p.MatchPhase φ ψ) (k : p.MatchPhase φ' ψ') :
    p.MatchPhase (φ + φ') (ψ + ψ') :=
  ((h.mul k).mono (by norm_num)).congr fun _ _ => by
    dsimp only
    rw [← KC.wave_add, Pi.add_apply, Pi.add_apply]
    congr 1; abel

private theorem MatchPhase.neg (h : p.MatchPhase φ ψ) : p.MatchPhase (-φ) (-ψ) :=
  Fringe.congr h.symm fun _ _ => by
    rw [Pi.neg_apply, Pi.neg_apply]
    congr 1; abel

private theorem MatchPhase.sub (h : p.MatchPhase φ ψ) (k : p.MatchPhase φ' ψ') :
    p.MatchPhase (φ - φ') (ψ - ψ') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

end

variable (p) {j : K}

private theorem match_fold (hj : j ∈ p.S.set) (w) :
    p.MatchPhase (p.fold w j) (p.original w j) := by
  have h (i s) : p.MatchPhase (p.legPhase i s j) (d.currentPhase (p.lab i j) s) :=
    p.pitch.tilt hj i s
  cases w with
  | leg => exact h _ _
  | pair i s t =>
    unfold fold original
    by_cases e : s=t
    · simp only [Word.fold, ite_eq_left e]; exact (h _ _).neg
    · simp only [Word.fold, ite_eq_right e]; exact (h _ _).add (h _ _)
  | mixed => exact (h _ _).sub (h _ _)
  | soft => exact .rfl

variable [Catalyst.Theory]

private theorem match_phase (hj : j ∈ p.S.set) (w) :
    p.MatchPhase (p.phase w j) (p.original w j) := by
  refine MatchPhase.trans ?_ (p.match_fold hj w)
  rcases p.phase_fold w with e|⟨s,e⟩
  · rw [e]; exact .rfl
  · rw [e]
    exact (p.pitch.total s).congr fun _ _ => by rw [add_sub_cancel_left]

end

variable [Catalyst.Theory]

/-- Equivalence at the level of orders too: the *difference* of phases
here is independent of dilation. -/
theorem phase_vs_fold (w) :
    Order p.S p.ice.pad 0 (fun j x => KC.wave (p.phase w j x - p.fold w j x)) := by
  rcases p.phase_fold w with e|⟨s,e⟩
  · exact (Order.const (KC.wave 0)).congr fun _ _ _ _ => by rw [e, sub_self]
  · exact (Order.fixed (p.pitch.total s)).congr fun _ _ _ _ => by rw [e, add_sub_cancel_left]

theorem fold_vs_phase (w) :
    Order p.S p.ice.pad 0 (fun j x => KC.wave (p.fold w j x - p.phase w j x)) := by
  rcases p.phase_fold w with e|⟨s,e⟩
  · exact (Order.const (KC.wave 0)).congr fun _ _ _ _ => by rw [e, sub_self]
  · exact (Order.fixed (p.pitch.total s).conj).congr fun _ _ _ _ => by
      rw [KC.conj_wave, e, sub_add_eq_sub_sub, sub_self, zero_sub]

/-! ## Applying the phase changes to packet replies -/

section
variable {j : K}

private theorem strip_change (hj : j ∈ p.S.set) (w) {φ}
    (k : p.MatchPhase φ (p.original w j)) :
    Probe.Rolls d .solo (p.price w) (Probe.strip d φ (p.reply w j)) := by
  have v := p.strip_original hj w
  have h := k.symm
  refine ⟨?_, ?_, ?_⟩
  · have h' := h.restrict (Mesh.pad_mono (p.solo_yard_le.trans p.yard_le))
    refine ((h'.smul v.wall).mono (zero_add _).ge).congr fun x _ => ?_
    simp only [Probe.strip, smul_smul, ← KC.wave_add]
    rw [add_comm, ← add_sub_assoc, neg_add_cancel, zero_sub]
  · have h' := h.restrict (Mesh.pad_mono p.solo_ice_le)
    refine ((h'.smul v.ice).mono (zero_add _).ge).congr fun x _ => ?_
    simp only [Probe.strip, smul_smul, ← KC.wave_add]
    rw [add_comm, ← add_sub_assoc, neg_add_cancel, zero_sub]
  · have h' := (h.comp p.map_seat).restrict (Mesh.pad_mono p.solo_reel_le)
    refine ((h'.smul v.reel).mono (zero_add _).ge).congr fun x _ => ?_
    simp only [Probe.strip, smul_smul, ← KC.wave_add]
    rw [add_comm, ← add_sub_assoc, neg_add_cancel, zero_sub]

theorem strip_fold (hj : j ∈ p.S.set) (w) :
    Probe.Rolls d .solo (p.price w) (Probe.strip d (p.fold w j) (p.reply w j)) :=
  p.strip_change hj w (p.match_fold hj w)

theorem stripped (hj : j ∈ p.S.set) (w) :
    Probe.Rolls d .solo (p.price w) (Probe.strip d (p.phase w j) (p.reply w j)) :=
  p.strip_change hj w (p.match_phase hj w)

end
end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
