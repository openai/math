module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Sail.Fare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sail.Boarding
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Slice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.ZoomLens

/-!
# Packing selectors on the film

TP Paper 9. From critical packets to bounded packings,
in the pulse budget via a rectangular film embedding.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Sail

open Pad Light Y ED Peel Shore
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (s : Shore K) (χ : Rates K)
variable (A : Chart (Pole K)) (w : Widths)
variable {R : Type} [CommRing R] (B : Budget R (Cost (Pole K)))
variable [Module s.D.E.R R] [B.toSpectrum.Resonates s.D.E] [B.FiniteLength s.D.E]
variable (S : Profile K → Shape B ℝ)
variable (q : Film K s.D.E (Pulse B (TP.J s.m)) (Cost (Pole K)))
variable (g : s.A →ₗ[s.D.E.R] Pulse B (TP.J s.m))
variable [Algebra K0 R] [Quartic] [Package]

public structure Cruise : Prop where
  ex : Excellent A w B s.D.E
  lit : s.film.Lit χ
  film : Encore χ A w B s.D.E s.m s.x s.y S q
  base : s.D.b = w.b
  zoom : ZoomLens s.film q g bench
  low {v d r} : v ∈ s.low d r ↔ B.Gauge (bench d) r (g v)

namespace Cruise

variable {χ A w B S q g}

private def lot (p : Port K) : Lot (Pole K) where
  d := bench p.t
  x := s.x
  y := s.y
  p := coin K sky p.ℓ
  a := coin K p.q p.ℓ
  b := coin K p.q p.F.moment

private def routes (p : Port K) :=
  rivers s.x s.y (Y.nib K sky) (bench p.t)

variable {s} {p : Port K} {d t : ℕ →₀ Pole K}

omit [Quartic] [Package] [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma sails (h : s.Later p.t d) : bench d ∈ routes s p := by
  obtain ⟨_, ha, rfl⟩ := h
  simp only [Film.cut, film_x, film_y, map_add, bench_single, ← add_assoc]
  exact ⟨_, _, ha.off false, ha.off true, le_rfl⟩

variable (c : Cruise s χ A w B S q g)
include c

private lemma width (d i) : A.wide w (.inl i) (bench d) = s.width d i := by
  rw [Chart.wide_bench w c.film.pulse.width, ← c.base]

private lemma vol (d) : A.vol w (bench d) = s.vol d := by
  rw [Chart.vol_bench w c.film.pulse.width, ← c.base]

private lemma wire (d) : (s.X d).map g = B.slot s.D.E (TP.J s.m) (bench d) := by
  rw [← c.film.pulse.plain]; exact c.zoom.span d

private lemma seam {F} (hf : Gentle F) (d) :
    (s.film.z F d).map g = q.z F (bench d) :=
  c.zoom.seam (fun h => c.lit.read h) (fun h => c.film.pulse.lit.read h) hf d

variable (i : s.Fit p)
include i

private lemma tack : Tack A w (lot s p) sky p.F := by
  have off {r} (hr : 0 ≤ r) : Off sky (coin K p.q r) :=
    Off.of (Y.coin_nonneg hr) (Peel.Stamp.foreign i.spare r)
  have hx := off i.length.le
  have hy := off i.moment.le
  refine ⟨⟨c.film.ne, hx.coin_inf i.length.le, hy.nonneg, ?_, ?_, ?_⟩,
    hx, hy, ⟨_, i.length.le, rfl⟩, ?_⟩ <;>
      simp only [lot, c.width, i.x, i.y, c.film.pulse.width, Y.coin_width]

private lemma moor (mk : MarkAPI χ) :
    Moor A w s.D.E (lot s p) (routes s p) (S p.F) :=
  (c.tack i).moor mk c.ex S (fun _ => c.film.positive) i.gentle (c.film.sound i.gentle)

open scoped unitInterval

variable {u v : s.A}

/-- The packet corner supplies the left triangle. -/
private lemma left (hv : s.Packet p u v) :
    g v ∈ (lot s p).left (B.slot s.D.E (TP.J s.m)) (bench p.t) 1 := by
  rw [Lot.left, Y.Mark.triM, Y.Mark.mem_tri]
  simp only [lot, nick_zero, ← c.wire]
  refine ⟨⟨_, hv.output, rfl⟩, ⟨_, hv.output, rfl⟩, ?_⟩
  intro a b ha hb hab
  have mono := (c.film.pulse.valid i.gentle).wmono
  have x := nick_valid mono s.x (Y.coin_nonneg (v := p.q) i.length.le)
  refine (sup_le_sup (x.anti _ (show a ≤ 1-b by linarith)) le_rfl) ?_
  let t : I := ⟨b, hb, by linarith⟩
  suffices g v ∈ ((s.X (s.slip p t 1)).map g ⊔ (s.X (s.slip p 1 (σ t))).map g :
      Submodule s.D.E.R (Pulse B (TP.J s.m))) by
    rw [c.wire, c.wire] at this
    rw [nick_eq _ _ _ _ (by linarith), nick_eq _ _ _ _ hb,
      Y.smul_coin, Y.smul_coin]
    simpa [slip, t, coin, bench_single] using this
  rw [← Submodule.map_sup]
  exact ⟨_, hv.corner t, rfl⟩

/-- Packet tracking gives strict right reads in the pulse budget. -/
private lemma slot (j : s.Interpolates p) (hv : s.Packet p u v)
    (a b : I) (hab : (a : ℝ) + b < 1) :
    g v - g u ∈ (lot s p).slot (routes s p) (B.slot s.D.E (TP.J s.m))
      (slotRead B s.D.E _ (S p.F)) a b := by
  have ha : (0 : ℝ) ≤ a := a.2.1
  have n : Shore.nib a + Shore.nib b < 1 := hab
  have h := (mem_J c.lit (i.gentle.smul _)).mp (j.track hv _ _ n)
  obtain ⟨d, hd, hm⟩ := (i.place.eventually_later.and h).exists
  rw [add_sub_cancel, Film.marked] at hm
  rw [← neg_sub, ← map_sub, Lot.slot, Y.Mark.far, Y.Mark.far]
  apply Submodule.neg_mem
  refine SetLike.le_def.mp
    (sup_le_sup (widen.reach _ (sails hd)) (widen.reach _ (sails hd))) ?_
  rw [nick_eq _ _ _ _ ha, ← show ↑(Shore.nib b) = (b : ℝ) from rfl,
    c.film.pulse.z i.gentle, ← c.seam (i.gentle.smul _), sup_comm]
  simp only [lot, Y.smul_coin, ← bench_single, ← map_sub, ← c.wire]
  rw [← Submodule.map_sup]
  exact ⟨_, hm, rfl⟩

variable [χ.Valid] [IsReduced R] [RadAPI] [B.Scalar]
variable {F G : Profile K} {f r : ℝ} (mk : MarkAPI χ)
include mk

/-- On one large widening obtain the selector and its right cap simultaneously. -/
private lemma select (hr : 0 < r) (he : p.F = F + G) (ticket : Coupon F G (p.f - f))
    (ht : s.Placed f 0 t) (hv : v ∈ s.X t) (hl : v ∈ s.low t r) :
    ∃ u : s.A, u ∈ s.Z p.f 0 F ∧ u - v ∈ s.Z p.f 0 G ∧
      ∃ e ∈ routes s p, Rafted (rear (lot s p) (S p.F)) e ((10 * r / s.m)^2) (g u) := by
  obtain ⟨z, m, fare, fee⟩ := Fare.buy ticket χ
  have h := ht.add_x fee
  rw [add_sub_cancel] at h
  obtain ⟨d, hd, wide, later⟩ := (i.place.eventually_later.and
    ((eventually_wide c.lit m).and h.eventually_later)).exists
  have more : s.Later t (d - s.film.x z) := by
    obtain ⟨_, hw, rfl⟩ := later
    exact ⟨_, hw, by rw [film_x, add_sub_right_comm, add_sub_cancel_right]⟩
  have vin : v ∈ s.film.w (d - s.film.x z) := by
    obtain ⟨_, hw, hw'⟩ := more
    rw [hw']
    exact c.lit.grow hw.nonneg _ hv
  obtain ⟨u, hu, y, hy, hy'⟩ := Submodule.mem_sup.mp (fare.collect c.lit wide vin)
  have hdiff : u - v ∈ s.film.z (duo G) d := by
    rw [← hy', sub_add_cancel_left]
    exact Submodule.neg_mem _ hy
  have lowers {F} (hf : Gentle F) : s.film.z (duo F) d ≤ s.Z p.f 0 F :=
    (c.lit.z_anti hf (Fare.soft hf) (Fare.single F) _).trans
      ((i.place.later hd).leZ c.lit hf)
  refine ⟨u, lowers fare.left hu, lowers fare.right hdiff, _, sails hd, ?_⟩
  have mo := c.moor i mk
  rw [he] at mo ⊢
  refine Fare.raft c.film mo fare hr (c.low.mp hl) ?_ ?_ ?_ ?_
  · rw [← bench_single, ← map_sub]
    exact ⟨more.le, le_rfl⟩
  · rw [Film.Wide, c.film.pulse.u, c.film.pulse.v, c.width, c.width]
    exact wide
  · rw [← c.seam (Fare.soft fare.left)]
    exact ⟨_, hu, rfl⟩
  · rw [← c.seam (Fare.soft fare.right)]
    exact ⟨_, hdiff, map_sub ..⟩

public theorem paid [SMulCommClass K0 s.D.E.R R]
    (pk : Pack.Statement) (j : s.Interpolates p) : Paid s p := by
  intro F G f r H t x hr hH he ticket ht hx hl
  have hr' := lt_of_lt_of_le one_pos hr
  obtain ⟨u, hu, hy, e, route, cap⟩ := c.select i mk hr' he ticket ht hx hl
  obtain ⟨v, hv⟩ := j.fill (c.lit.zAway_le ticket.left _ _ hu)
  refine ⟨u, v, hu, hy, hv, ?_⟩
  rw [← c.vol]
  have hH' : 1 < H := by linarith
  refine ((c.moor i mk).force pk hH' hr' route cap (c.left i hv) (c.slot i j hv)).imp ?_
  intro z hz
  rw [c.low, s.D.E.equivar_linearMap]
  exact hz.mono c.ex.radial.closed (stipend hH hr)

end Cruise
end OAI.NumberTheory.Langlands.BlochKato.TP.Sail
