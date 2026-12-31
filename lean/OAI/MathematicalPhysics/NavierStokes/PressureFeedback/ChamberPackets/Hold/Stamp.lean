module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Staff.Primed.DeterminantPricingAndQuietInverse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Hold.Film
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Lens
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Panel
import OAI.Analysis.VectorCalculus.Adjugate
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Definition

/-!
# Packet for a loaded visit

With `catch_trial` (Booking.lean), we have one of the two ways to
make bookings. Here is the other, `book_load`: from loaded calls
(see [Berth.lean](../Berth.lean)). Also Film.lean gave a proxy packet on each
slice, and we want an extra launch estimate on these packets
for loaded calls carrying echo data (`gleam_proxy`).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Hold

open Set Filter
open Cargo
open scoped FastNormed FastVector FastPacket Topology ContDiff

variable {p : CostBounds} {c : Camera p} {f : Staff}
variable [p.Ready]

/-! ## Recovering a parcel for loaded wall data -/

section

variable {s : Slot} {m : WallField} {x : R3}

/-- Packet approximation on core by definition of Ball. -/
lemma extract (o : c.Ok) (hs : s.Ok) {B} (h : Ball c 2 s m B) :
    ∃ u : Cargo.Field, Packet c 2 (c.w s.tier) p.M u B (p.x 20 * B) ∧
      (∀ t, Zoned (u t) (s.wide c)) ∧
      ∀ t, ∀ x ∈ s.core c, ‖u t (x, 0) - m t (c.e x)‖ ≤ s.eps p * B := by
  have w := o.weights.law s.tier
  induction h using Ball.casesSmall (E := R3) o hs (show 2 ≤ 400 by decide) with
  | bad t =>
    refine ⟨0, Packet.zero.weaken w t.cash (by spend [t.cash]), fun _ _ _ _ _ => rfl,
      fun i x _ => ?_⟩
    rw [Pi.zero_apply, Pi.zero_apply, norm_sub_rev, sub_zero]
    exact (t.sharp i).norm_le trivial
  | ext t hv =>
    refine ⟨0, Packet.zero.weaken w t.nonneg (by spend [t.nonneg]), fun _ _ _ _ _ => rfl,
      fun i x hx => ?_⟩
    rw [(hv x hx).self_of_nhds, Pi.zero_apply, Pi.zero_apply, sub_zero]
    spend [t.nonneg]
  | @core u B a ap small t _ zone =>
    refine ⟨u, t.weaken w (by spend [t.cash, s.discount_le_one ap])
      (by spend [t.cash, p.infl_upper small]), zone, fun i x hx => ?_⟩
    beta_reduce
    rw [o.push_e _ (o.C.mono hs.core_level.2 hx), ChamberPackets.slice, sub_self]
    spend [t.cash]
  | add _ _ ih ih' =>
    obtain ⟨u, t, z, g⟩ := ih
    obtain ⟨v, t', z', g'⟩ := ih'
    rw [mul_add]
    refine ⟨u + v, t.add t', fun i => (z i).add (z' i), fun i x hx => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, mul_add]
    exact (norm_add_le ..).trans (add_le_add (g i x hx) (g' i x hx))

/-- Respect tighter support and zoning by multiplying with a cutoff. -/
lemma stamp (o : c.Ok) (hs : s.Ok)
    (h : Ball c 2 s m (p.a 918))
    (l : ∀ t, Function.support (m t) ⊆ c.e '' cabins c 10) :
    ∃ u : Cargo.Field, Packet c 2 (c.w s.tier) p.M u (p.a 918.1) (p.x 21) ∧
      (∀ t, Zoned (u t) (c.A 100)) ∧
      (∀ t, Lives (u t) (cabins c 100)) ∧
      ∀ t, ∀ x ∈ c.C 800, ‖u t (x, 0) - m t (c.e x)‖ ≤ (p.x 1)⁻¹ := by
  obtain ⟨u, up, uz, e⟩ := extract o hs h
  have w := o.weights.law s.tier
  have ten : (10 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩
  have ten' : (10 : ℝ) ∈ Icc (0 : ℝ) 999 := ⟨by norm_num, by norm_num⟩
  have sides := o.cabinCut_supp ten' (j := 100) (p.tick_room (by norm_num))
  refine ⟨fun t z => c.cabinCut 10 z.1 • u t z, ?_, ?_, ?_, ?_⟩
  · have a := (o.A.packet (N := 0) ten w (show 2 ≤ 400 by decide)).add
      (o.B.packet ten w (by decide))
    have b := a.smul up w (by omega) (by omega)
    rw [zero_add] at b
    exact b.weaken w (by spend []) (by spend [])
  · intro t x n b d
    dsimp only
    by_cases k : c.cabinCut 10 x = 0
    · simp [k]
    have a := (sides k).resolve_left n
    rw [uz t x (fun j => Set.disjoint_left.mp o.BW
      (o.B.mono (by norm_num) a) (o.W.mono hs.wide_level.2 j)) b d]
  · intro _ x n _
    simp [show c.cabinCut 10 x = 0 from by_contra fun k => n (sides k)]
  · intro t x hx
    have a : c.cabinCut 10 x • m t (c.e x) = m t (c.e x) := by
      by_cases z : m t (c.e x) = 0
      · rw [z, smul_zero]
      obtain ⟨y, hy, i⟩ := l t z
      have yx := o.toChartOk.left.injOn (o.cabins_inside (by norm_num) (by norm_num) hy)
        (big o hx) i
      rw [o.cabinCut_one ten' (yx ▸ hy), one_smul]
    dsimp only
    rw [← a, ← smul_sub]
    by_cases k : c.cabinCut 10 x = 0
    · rw [k, zero_smul]; spend []
    have hx' := hs.subset_core o.toFlatOk
      (o.cabins_inside (by norm_num) le_rfl (sides k))
    spend [o.cabinCut_norm ten' x, e t _ hx', hs.eps_le p]

abbrev de (c : Camera p) (x) := fderiv ℝ c.e x

omit [p.Ready] in
lemma startF (g : f.Primed c) (hx : x ∈ c.C 1000) :
    f.F f.a (x, 0) = de c x :=
  g.woven.first_e hx

/-- Pull a covector to flat labels. -/
def flat (c : Camera p) (w : Fiber) (x : R3) :=
  transp (de c x) (w (c.e x))

/-- Entrance frame at the sharp weight. -/
lemma packetF (g : f.Primed c) :
    Packet c 2 (Entry.caratW p) p.M (fun _ => f.F f.a) (p.a 878.3) (p.a 878.3) := by
  have r := g.slate.F.rich
  have m := ((g.rich r).initial g).pack.raise (Staff.Primed.degree (by decide))
  exact Packet.order { m with priced := fun _ => r.priced f.a } (by decide)

/-- Pay the frame change for a loaded wall call: get parcel
approximating the pulled-back momentum. Crucially we don't just
have the frame at offset zero: we have a packet frame (`packetF`). -/
lemma loading (g : f.Primed c)
    {W π w} (L : Loaded c f W π w m) :
    ∃ i k, Parcel c ⟨i, 0⟩ 100 k (p.a 919) (p.x 26) ∧
      ∀ t, ∀ x ∈ c.C 800, ‖k t (x, 0) - flat c (m t) x‖ ≤ (p.x 0.9)⁻¹ := by
  obtain ⟨s, hs, j⟩ := L.price
  obtain ⟨u, up, z, l, e⟩ := stamp g.ok hs j L.support
  have a := g.ok.weights.law s.tier
  have vF := (packetF g).lower_rate a fun t z n =>
    (g.ok.weights.weaken (Fin.zero_le _) t z n).trans (g.carat t z n)
  have b := Packet.bilin_one (transpCLM ℝ) vF up a
    (by omega) (by omega) norm_transpCLM_le
  refine ⟨s.tier, fun t v => transp (f.F f.a v) (u t v),
    ⟨?_, ?_, ?_, fun n => (n rfl).elim⟩, ?_⟩
  · rw [Ticket.weight, ite_eq_left rfl]
    exact (b.raise (by omega)).weaken a (by spend []) (by spend [])
  · exact fun t => (l t).bilin' (transpCLM ℝ) _
  · exact fun t => Zoned.bilin (transpCLM ℝ)
      ((g.slate.F.rich.zoned _).mono (g.ok.A.mono (by norm_num))) (z t)
  · intro t x hx
    beta_reduce
    rw [startF g (big g.ok hx), flat, ← map_sub]
    have r : ‖de c x‖ ≤ p.a 880 := g.ok.de.norm_le trivial
    exact (norm_transp_apply ..).trans (by spend [r, e t x hx])

/-! ## Exact wall transformation -/

variable {i : Fin 6} {k : Cargo.Field} {W : ℝ} {π : Fiber} {w : WallField}

/-- Ship loaded call with its actual density and incident field. -/
def load (c : Camera p) (f : Staff) (W : ℝ) (π : Fiber) (w m : WallField)
    (i : Fin 6) (k : Cargo.Field) : Draft where
  q := ⟨i, 0⟩
  k := k
  m := place f m
  w := w
  launch := flat c π
  fare := (W ^ 8)⁻¹

section
omit [p.Ready]

lemma changeF (g : f.Primed c) (hx : x ∈ c.C 1000) (t) :
    de c x * (f.F t (x, 0)).inverse = (f.F₀ t (c.e x)).inverse :=
  g.woven.panel.frame_change g.woven.chart t hx

lemma row_load (g : f.Primed c) (hx : x ∈ c.C 1000) (t s) :
    (load c f W π w m i k).row c f t x s =
      transp (de c x) (drive f w m s (c.e x)) := by
  change (1 : ℝ) • cross ((f.F s (x, 0)).inverse
      (pn (place f m s) (f.y s (x, 0)) + w s (f.y s (x, 0)))) (f.η (x, 0)) = _
  have a : pullTwo c.e f.launch x = f.η (x, 0) := (g.woven.pull hx).self_of_nhds
  rw [pullTwo, jacobian_eq_fderiv, ofRealMat_real] at a
  rw [one_smul, drive, ← changeF g hx, mul_apply_eq_comp, transp_cross_left, a,
    ← fwd g.woven.panel hx, add_comm]
  rfl

lemma placed_flat (g : f.Primed c) (hx : x ∈ c.C 1000) (t) :
    place f m t (f.y t (x, 0)) = transp (f.F t (x, 0)).inverse (flat c (m t) x) := by
  change sent f.toStaffView t 0 _ _ = _
  rw [sent_at g.woven.panel hx, flat, ← mul_apply_eq_comp, ← transp_mul, changeF g hx]
  rfl

end

lemma flat_touch (g : f.Primed c) (L : Loaded c f W π w m) (t x) :
    JetBoundAt 1 1 1 (flat c (m t)) x (p.V ^ 10) := by
  obtain ⟨s, hs, j⟩ := L.price
  have z := (j.strong g.ok hs (by decide)).sharp t
  have d := one_jet (g.ok.de.order (by decide)) (by spend []) x
  have a := one_jet (z.order (by decide)) (by spend []) (c.e x)
  refine (d.mat_transp.clm_apply
    (a.comp_scale (g.ok.e.contDiffAt.of_le (by simp)) (d := p.V ^ 2) (by spend []) ?_)).weaken
    (by spend [])
  rw [jetSeminorm, jetNorm_one, max_eq_right zero_le_one, one_mul, add_sub_cancel_left, mul_one]
  exact d.norm_le

/-- Loaded call to booking, with momentum-rate primitive correctly billed. -/
lemma book_load (g : f.Primed c) (L : Loaded c f W π w m) (cap : W ≤ p.x 0.05) :
    ∃ i k, Booking c f (load c f W π w m i k) := by
  obtain ⟨i, k, j, e⟩ := loading g L
  refine ⟨i, k, g, .inl rfl, j, ?_, ?_, fun n => (n rfl).elim,
    ?_, L.breeze, ?_⟩
  · change _ ≤ (W ^ 8)⁻¹; spend [L.cash, cap]
  · change (W ^ 8)⁻¹ ≤ _; spend [L.cash]
  · intro t _
    change Bead c f.toStaffView k t 0 (place f m t) ((W ^ 8)⁻¹)
    refine Bead.board g.ok g.woven.panel ?_ (fun x _ => flat_touch g L t x)
      (fun x hx => placed_flat g (big g.ok hx) t) ?_
    · refine sent_support g.ok g.woven.panel
        (w := placed (f.Y₀ t) (m t)) (Subset.trans ?_ ((L.support t).trans
          (image_mono (g.ok.cabins_mono (by norm_num)))))
      intro x hx n
      apply hx
      rw [placed, n, map_zero]
    · intro x hx
      rw [norm_sub_rev]
      spend [L.cash, cap, e t x hx]
  · intro t ht x hx
    obtain ⟨r, ir, a, b⟩ := L.equation t ht _ ⟨x, hx, rfl⟩
    let T := transp (de c x)
    have n : ‖de c x‖ ≤ p.a 880 := g.ok.de.norm_le trivial
    refine ⟨fun s => T (r s), ⟨T.integrable_comp ir.1, T.integrable_comp ir.2⟩, ?_, ?_⟩
    · intro s hs
      rw [row_load g (big g.ok hx)]
      change ‖transp _ _ - _‖ ≤ (W ^ 8)⁻¹
      rw [← map_sub]
      exact (norm_transp_apply ..).trans (by spend [L.cash, n, a s hs])
    · rw [T.intervalIntegral_comp_comm ir]
      let v := ∫ s in f.a..t, r s
      change ‖k t (x, 0) - transp (de c x) _ - transp (de c x) v‖ ≤ (W ^ 8)⁻¹
      rw [← sub_add_cancel (k t (x, 0)) (flat c (m t) x), add_sub_assoc, add_sub_assoc, flat,
        ← map_sub, ← map_sub]
      exact (norm_add_le ..).trans ((add_le_add (e t x hx) (norm_transp_apply ..)).trans
        (by spend [L.cash, cap, n, b]))

end

/-! ## The echo launch -/

open scoped Real

/-- Cheap and cheap probe oscillation (extra gain of a half power). -/
structure Gleam (p : CostBounds) (f : World → R3) (B : ℝ) : Prop where
  cost z : ‖f z‖ ≤ B
  osc s z : ‖f (probeShift s z) - f z‖ ≤ B / √p.G

/-- If close to a packet at the carat weight, only its probe mean can
be expensive (and this does not affect oscillations at all). -/
lemma gleam {u v : World → R3} {A}
    (h : Packet c 2 (Entry.caratW p) (p.M + p.M) (fun _ => v) (p.a 880.16) A)
    (d : ∀ z, ‖u z - v z‖ ≤ 2 * (p.a 996)⁻¹) : Gleam p u (p.a 880.19) := by
  have w := Entry.carat_subrate p
  constructor
  · intro z
    have i : ‖v z‖ ≤ p.a 880.17 :=
      (((h.strong p.V_pos w z.2).sharp 0).norm_le trivial).trans (by push_cast; spend [])
    rw [← sub_add_cancel (u z) (v z)]
    spend [d z, i]
  · intro s z
    have hi t b m (hm : 0 < m) : p.G ^ (0.5 : ℝ) / p.a 878.4 ≤ Entry.caratW p t b m := by
      rw [Entry.caratW, Entry.carat, ite_eq_right hm.ne']
      exact le_max_right ..
    have tail := h.tail p.V_pos w (Nat.zero_le _) (by spend []) hi
    have close y : ‖u y - mode 0 v y‖ ≤ p.a 880.18 / √p.G := by
      rw [← lowPass_zero]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (v y) _).trans ?_
      exact (add_le_add (d y) (((tail y.2).sharp 0).norm_le trivial)).trans (by push_cast; spend [])
    have i := close (probeShift s z)
    rw [mode_shift 0 (h.cyclic 0)] at i
    change ‖u (probeShift s z) - mode 0 v z‖ ≤ _ at i
    rw [← sub_sub_sub_cancel_right _ _ (mode 0 v z)]
    spend [i, close z]

variable {h : World → R3}

/-- Echo launch in flat labels. -/
abbrev flash (f : Staff) (h : World → R3) (v : World) :=
  transp (f.F f.a v) (h v)

lemma flash_packet (g : Entry.Shows c h) (b : f.Primed c) :
    Packet c 2 (Entry.caratW p) (p.M + p.M) (fun _ => flash f h) (p.a 880.16) (p.a 880.16) := by
  have w := Entry.carat_subrate p
  exact (Packet.bilin_one (transpCLM ℝ) (packetF b) (g.packet.order (by decide)) w
    (by omega) (by omega) norm_transpCLM_le).weaken w (by spend []) (by spend [])

/-- At launch, a proxy approximating at offset zero also catches the
cheap probe oscillation. Use sampling on the difference proxy-minus-flash:
its QC price lets us go from offset zero (use launch part of booking)
to arbitrary offsets with error far smaller than our required gain. -/
lemma gleam_proxy {d k}
    (b : Booking c f d) (fee : d.fare ≤ (p.a 997)⁻¹)
    {π₀} (w : Entry.Marked c π₀) (e : d.launch = flat c π₀)
    (r : Proxy c d k)
    (j : ∀ x, ‖k f.a (x, 0) - d.k f.a (x, 0)‖ ≤ p.a 700 * d.fare) :
    Gleam p (k f.a) (p.a 880.19) := by
  obtain ⟨h, g, eq⟩ := w.presents
  have m := flash_packet g b.toPrimed
  refine gleam m (Ultra.sample_value b.ok.toFlatOk
    (fun z => (r.ultra _ z).sub (m.ultra 0 z)) ((r.cyclic _).sub (m.cyclic 0)) (by spend []) 0 ?_)
  intro x
  change ‖k f.a (x, 0) - transp (f.F f.a (x, 0)) (h (x, 0))‖ ≤ _
  by_cases hx : x ∈ c.C 800
  · have xx := big b.ok hx
    have a := b.at_launch hx
    rw [e, flat, eq, b.ok.push_e _ xx, ChamberPackets.slice] at a
    rw [startF b.toPrimed xx]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (d.k f.a (x, 0)) _).trans
      (by spend [a, j x, fee, b.funds])
  · rw [r.lives _ x (fun t => hx (b.ok.cabins_inside (by norm_num) (by norm_num) t)),
      g.lives x (fun t => hx (b.ok.cabins_inside (by norm_num) (by norm_num) t)),
      map_zero, sub_zero]
    spend []

end PressureFeedback.ChamberPackets.Hold

end

end OAI.MathematicalPhysics.NavierStokes
