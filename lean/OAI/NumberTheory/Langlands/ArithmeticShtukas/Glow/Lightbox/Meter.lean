module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Waiver
public import OAI.NumberTheory.Langlands.Shutter

/-!
# A backdrop for shooting in three colours

The width probe with its auxiliary gold direction, and the paid mesh direction.
At the working point all are contributing. At the testing window the mesh
contribution is flattened. For the margin estimate
send the auxiliary gold contribution down to zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse Probe Lab
open _root_.Filter Topology

abbrev Bands (σ : Type) := Unit ⊕ σ

variable {σ : Type} [Fintype σ]

structure Backdrop (d : Direction (orthant σ)) where
  n : ℕ
  k : ℕ
  e : d.desk.E
  H : σ → ℝ
  w : σ → ℚ
  g : d.desk.ι → ℝ
  powder : Direction.DyePowder σ

namespace Backdrop

variable {d : Direction (orthant σ)} (b : Backdrop d)

abbrev rate := (b.n+1)*b.k
abbrev fee := b.rate • b.e

/-- Flattened velocity. -/
def stripe := d.old.vec (qr b.w)

/-- Paid velocity. -/
def pitch := b.stripe - b.k • d.desk.v b.e

/-- Beam velocities are live. -/
structure Fresh : Prop where
  dir : d.Valid
  bright : (orthant σ).Pos b.H
  gold : d.cone.Pos b.g
  paid : d.cone.NN b.pitch
  pos : 0 < b.k
  bill : d.desk.v b.fee = b.rate • d.desk.v b.e

def hue (u ε : ℝ) := d.old.vec (u • b.H) + ε • b.g

def glow (c u ε : ℝ) := ic (c • b.pitch + b.hue u ε)

def shade (i u ε : ℝ) := -(rc (i • b.stripe)) + ic (b.hue u ε)

def offset (i : ℝ) := -(i • qr b.w)

/-- Width-probe point. -/
def colors (u ε : ℝ) := ic (Sum.elim (fun _ : Unit => ε) (u • b.H))

abbrev outer : Unit → ℕ := fun _ => b.n
abbrev inner : Bands σ → ℕ := fun _ => b.n

namespace Fresh

variable {b} (h : b.Fresh) {c u ε : ℝ}
include h

lemma hue (p : 0 < u) (q : 0 < ε) :
    d.cone.Pos (b.hue u ε) :=
  (h.dir.safe.nn (h.bright.smul p).nn).add_pos (h.gold.smul q)

lemma colors (p : 0 < u) (q : 0 < ε) : b.colors u ε ∈ upper := by
  intro i
  change 0 < im (ic _) i
  rw [im_ic]
  cases i
  · exact q
  · exact h.bright.smul p _

lemma glow (p : 0 < u) (q : 0 < ε) (cp : 0 < c) :
    b.glow c u ε ∈ d.cone.tube := by
  rw [Backdrop.glow,mem_tube,im_ic]
  exact (h.paid.smul cp.le).add_pos (h.hue p q)

lemma shade (p : 0 < u) (q : 0 < ε) (i) :
    b.shade i u ε ∈ d.cone.tube := by
  simpa [Backdrop.shade,mem_tube] using h.hue p q

lemma tendsto (p : 1 ≤ u) (i) : Tendsto (b.shade i u) (𝓝[>] 0)
    (𝓝[d.cone.tube] (d.old (peak b.H u + rc (b.offset i)))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ q =>
    h.shade (by linarith) q _⟩
  have e : peak b.H u = ic (u • b.H) := by
    rw [peak,noon_coe,max_eq_right p]
    funext j
    simp [ic,rc]
    ring
  rw [e,d.old.move,d.old.ic_of_zero h.dir.zero,d.old.real]
  have t : Continuous (b.shade i u) := by
    unfold Backdrop.shade Backdrop.hue
    fun_prop
  convert (t.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto using 2
  simp [Backdrop.shade,Backdrop.hue,offset,stripe,add_comm]

lemma fit {r : ℝ} (p : 0 < r) (l : b.n+1 ≤ r*c) :
    ∀ᶠ u in atTop, ∀ ε, 0 < ε →
      d.cone.Fits (d.desk.v b.fee) (r • im (b.glow c u ε)) := by
  filter_upwards [roomy h.bright p ((b.n+1:ℝ) • qr b.w), im_peak (H := b.H)]
    with u f t ε q
  rw [t] at f
  have a := h.dir.safe.fits f
  rw [map_smul,map_smul] at a
  have j := (h.paid.fits.smul (show 0 ≤ (b.n:ℝ)+1 by positivity)).mono (h.paid.le_smul l)
  have z := ((h.gold.smul q).nn.smul p.le).fits_zero
  have g : d.desk.v b.fee = -((b.n+1:ℝ) • b.pitch) + (b.n+1:ℝ) • b.stripe := by
    rw [h.bill,rate,mul_smul,pitch,smul_sub]
    simp only [← Nat.cast_add_one, Nat.cast_smul_eq_nsmul]
    abel
  rw [Backdrop.glow,Backdrop.hue,im_ic,g,smul_add,smul_smul,smul_add]
  exact j.neg.add (by simpa only [add_zero,stripe] using a.add z)

end Fresh
open MvPolynomial

abbrev Dots := Direction.Pan σ b.n

def row (i : b.Dots) : Row := fun _ => (i (.inl ())).val

lemma box (i : b.Dots) : b.row i ∈ Probe.box b.outer 0 := by
  intro _
  simp [row,outer]
  omega

def swatch (i : b.Dots) : Bands σ → ℚ :=
  Sum.elim 0 (Direction.level b.w i)

/-- Inner label displacement. Applies to both price readings. -/
def band (x : Bands σ → ℚ) :=
  (x (.inl ()) : ℝ) • b.g + d.old.vec (qr (x ∘ Sum.inr))

/-- Evaluation point for the horizontal polynomial. -/
def point (p : d.desk.ι → ℝ) (x : Row) (y : Bands σ → ℚ) :=
  rc ((x () : ℝ) • p + b.band y)

def blend := b.powder.weights b.n (b.k:ℚ)

abbrev blank := d.dye 0 b.powder
abbrev rich := d.dye (d.desk.v b.e) b.powder

lemma charges (h : b.Fresh) (v : d.desk.ι → ℝ) {p}
    (e : p = b.stripe - b.k • v)
    (χ : d.desk.Poly) (l : χ.totalDegree ≤ b.n) :
    b.blend (fun i => eval (b.point p (b.row i) (b.swatch i)) χ)
      = eval 0 (Euler.diff (d.dye v b.powder) χ) := by
  have m : (b.k:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  rw [← Direction.DyePowder.weights_eval _ _ _ m b.w _ _ l, blend]
  congr 1
  funext i
  have g : b.band (b.swatch i) =
      d.old.vec (qr (Direction.level b.w i)) := by
    rw [band, show (b.swatch i) ∘ Sum.inr = Direction.level b.w i from rfl]
    simp [swatch]
  rw [Route.real,Route.real,point,row,Int.cast_natCast,Nat.cast_smul_eq_nsmul,map_add,map_nsmul,
    g,e,stripe,map_sub,map_nsmul,Rat.cast_natCast,Nat.cast_smul_eq_nsmul]
abbrev Base (C : DGCat.{0}) [Stable C] := {p : Price C.triCat // p.Complete}

abbrev screen (C : DGCat.{0}) := cat ℚ b.inner C
abbrev film (C : DGCat.{0}) := cat ℤ b.outer (b.screen C)

variable {C : DGCat.{0}} [Stable C] (p : Base C)

abbrev spot (A : (b.screen C).Obj) (y : Bands σ → ℚ) :=
  A.ob (corner _ y)

abbrev shot (M : (b.film C).Obj) (x : Row) :=
  M.ob (corner _ x)

def sample (M : (b.film C).Obj) (i : b.Dots) :=
  p.val.Z (b.spot (b.shot M (b.row i)) (b.swatch i))

def quote (M : (b.film C).Obj) := b.blend (b.sample p M)

lemma quote_add : IsCharge (C := (b.film C).triCat) (b.quote p) := by
  intro _ _ _ t
  unfold quote
  rw [← map_add]
  congr 1
  funext i
  exact p.1.add ((t.map (vert (b.screen C) (corner b.outer (b.row i))).exact).map
    (vert C (corner b.inner (b.swatch i))).exact)

private lemma radius (h : b.Fresh) :
    ∀ᶠ u in atTop, ∀ (i : b.Dots) j ε, 0 < ε →
      |(b.colors u ε j).re + b.swatch i j| ≤ 1 * (b.colors u ε j).im := by
  apply eventually_all.mpr; intro i
  apply eventually_all.mpr
  rintro (_|j)
  · exact .of_forall fun _ _ p => by simpa [swatch, colors,ic,rc] using p.le
  · filter_upwards [eventually_ge_atTop (|(b.swatch i (.inr j) : ℝ)| / b.H j)] with u g ε _
    simpa [colors,ic,rc] using (div_le_iff₀ (h.bright j)).mp g

private lemma near (c) (i : b.Dots) :
    Near (noon c) (b.row i) (max b.n (c:ℝ)) := by
  intro j
  obtain ⟨l,r⟩ := b.box i j
  simp [outer] at l r
  unfold noon
  rw [abs_of_nonneg (by simpa)]
  exact ⟨le_max_of_le_left (by simp; exact_mod_cast r), le_max_of_le_right (by simp)⟩

variable [PricingAPI]

/-- Inner screen pricing. -/
abbrev play (u ε : ℝ) : Base (b.screen C) :=
  ⟨price b.inner p (b.colors u ε), complete ..⟩

variable [MeshAPI]

abbrev costs := (table b.outer).cost 0.001

abbrev Mesh (c u ε) (P : Price (b.film C).triCat) :=
  MeshAccuracy b.outer (tests ℤ b.outer (b.screen C))
    (b.play p u ε).val P (noon c) 0.001 b.costs

/-- Uniform bound for the currency. -/
theorem currency [FundingAPI] (h : b.Fresh) (c) :
    ∃ K : ℝ, ∀ᶠ u in atTop, ∀ ε, 0 < ε →
      ∀ P, b.Mesh p c u ε P → Currency P (b.quote p) K := by
  classical
  let L := b.blend.toContinuousLinearMap
  let k := (gauge b.inner).eval 1
  let r := b.costs (max b.n (c:ℝ))
  have g : 0 < k := (gauge b.inner).eval_pos _
  have j : 0 < r := (table b.outer).cost_pos ..
  refine ⟨‖L‖*(k*r),?_⟩
  filter_upwards [b.radius h,eventually_gt_atTop 0] with u a hu ε e P m

  refine ⟨b.quote_add _, by positivity, fun X => ?_⟩
  rw [mul_assoc]
  refine (L.le_opNorm (b.sample p X)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have x := P.mass_nonneg X
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ k*r*P.mass X)).mpr
  intro i
  rw [mul_assoc]
  have f := funded b.inner p (h.colors hu e)
  exact (p.1.norm_Z_le_mass _).trans ((f.eval (fun j => a i j ε e)
    (b.shot X _)).trans (mul_le_mul_of_nonneg_left (m.eval_mass (b.near c i) X) g.le))

end Backdrop
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

end

/-!
# Resolve wages by taking the shot

Backdrop meter specifications for a paid venue. A mesh probe,
and a related flattened platform carrying a fee audit. Two
reading rules for the same charge samples:
the full dye on the mesh, the blank dye in the flattened reading.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse Probe Lab
open _root_.Filter Topology

namespace Backdrop

variable {σ : Type} [Fintype σ] {d : Direction (orthant σ)}
    (b : Backdrop d) {C : DGCat.{0}} [Stable C]
    [PricingAPI] [MeshAPI]
    {V W : Venue d.cone}

abbrev Head (W : Venue d.cone) (C : DGCat.{0}) := W.C.Obj ⥤ (b.film C).Obj

abbrev Ground (W : Venue d.cone) (C : DGCat.{0}) :=
  W.C.Obj ⥤ Enh (Rod b.outer) (b.screen C)

abbrev print (χ : d.desk.Poly) (p : d.desk.ι → ℝ) (x y) :=
  MvPolynomial.eval (b.point p x y) χ

structure Literate (W : Venue d.cone) (p : Base C) (step : d.desk.ι → ℝ)
    (t : W.C.Obj → Row → (b.screen C).Obj) : Prop where
  read X x y : p.val.Z (b.spot (t X x) y) = b.print (W.P.χ X) step x y

abbrev tile (J : b.Ground W C) (X) (x : Row) := (J.obj X).ob (node b.outer x)

abbrev height := (table b.outer).height 0.001

structure Meter (W : Venue d.cone) (m : Mark W.C) (p : Base C)
    (H : b.Head W C) (J : b.Ground W C) : Prop where
  audit : Auditor m H J
  exact : @TriCat.Exact W.C.triCat (b.film C).triCat H
  raw : @TriCat.Exact W.C.triCat (Rod b.outer ⇉ b.screen C).triCat J
  rich : b.Literate W p b.pitch (fun X => b.shot (H.obj X))
  blank : b.Literate W p b.stripe (b.tile J)
  window {u ε : ℝ} : 0 < u → 0 < ε → ∀ X x,
    (b.play p u ε).val.fare (b.tile J X x) = W.P.fare (b.shade (x ()) u ε) X
  color {c u ε} : b.height ≤ c → 0 < u → 0 < ε →
    ∃ P, b.Mesh p c u ε P ∧ (W.P.price (b.glow c u ε)).Sends P H 0.005

/-- The fare-preserving sponsor. -/
structure Sponsor (V W : Venue d.cone) (f : V.C.Obj ⥤ W.C.Obj) : Prop where
  exact : @TriCat.Exact V.C.triCat W.C.triCat f
  fare {z} : z ∈ d.cone.tube → ∀ X, W.P.fare z (f.obj X) = V.P.fare z X
  staffed : W.Staffed

omit [PricingAPI] [MeshAPI] in
theorem Sponsor.euler {f} (h : Sponsor V W f) (s : V.Staffed) (X) :
    W.P.χ (f.obj X) = V.P.χ X := by
  refine d.cone.ext_on_tube fun z t => ?_
  have l := tube_subset_ctube _ t
  rw [← s.bench.fare_Z l,← h.staffed.bench.fare_Z l,h.fare t]

omit [PricingAPI] [MeshAPI] in
theorem Sponsor.display {f} (h : Sponsor V W f) (s : V.Staffed)
    {z} (t : z ∈ d.cone.tube) :
    (V.P.price z).Display (W.P.price z) f :=
  (show V.P.Quotes W.P f.obj z z 1 from ⟨one_pos,fun X => by
    rw [one_smul,h.fare t]⟩).display s.bench h.staffed.bench t t h.exact

variable {b} {p : Base C}
    {T : Till d} {s : d.desk.Script}

/-- Pair of fee readings. -/
abbrev Pairing (b : Backdrop d) (T : Till d) (s : d.desk.Script) :=
  Joint T b.n b.fee s b.blank b.rich

omit [PricingAPI] [MeshAPI] in
private lemma staffed (j : b.Pairing T s) : T.home.Staffed :=
  Venue.staffed j.valid.bench

namespace Meter

variable {H : b.Head W C} {J : b.Ground W C} {m : Mark W.C} (r : b.Meter W m p H J)
    (h : b.Fresh) (j : b.Pairing T s)
    {f} (a : Sponsor T.home W f)
include h j a

omit [PricingAPI] [MeshAPI] in
private lemma reading {v step t}
    (g : step = b.stripe - b.k • v) (c : b.Literate W p step t)
    {X} (M : (b.film C).Obj)
    (l : ∀ x ∈ Probe.box b.outer 0, Nonempty (b.shot M x ≅ t (f.obj X) x)) :
    b.quote p M = cash T (d.dye v b.powder) X := by
  rw [quote,cash,← b.charges h v g _ (j.valid.bench.degree X)]
  congr 1
  funext i
  exact (p.val.Z_iso (isoV (l _ (b.box i)).some _)).trans
    ((c.read (f.obj X) _ _).trans (by rw [a.euler (staffed j)]))

include r

omit j in
private theorem ease
    {c u ε} (pu : 0 < u) (e : 0 < ε)
    (w : Shutter b.outer (noon c) b.costs)
    {X : T.home.C.Obj} {Y : W.C.Obj} {φ δ}
    (q : ∀ x ∈ w.arc,
      (T.home.P.fare (b.shade (x ()) u ε) X).taper φ < δ ∧
      (W.P.fare (b.shade (x ()) u ε) Y).m < δ) :
    w.Hush (b.play p u ε).val (J.obj (f.obj X)) (J.obj Y) φ δ := by
  intro x t
  change (((b.play p u ε).val.fare (b.tile J (f.obj X) x)).taper φ ≤ δ ∧
    ((b.play p u ε).val.fare (b.tile J Y x)).m ≤ δ)
  rw [r.window pu e,r.window pu e,a.fare (h.shade pu e _)]
  exact ⟨(q x t).1.le,(q x t).2.le⟩

omit h j a r [PricingAPI] [MeshAPI] in
private lemma relief [Price.InitialAPI] (h : b.Fresh) (v : V.Staffed)
    {u : ℝ} (p : 1 ≤ u) (X) (φ i) :
    Tendsto (fun ε => (V.P.fare (b.shade i u ε) X).taper φ) (𝓝[>] 0)
      (𝓝 ((V.P.fare (d.old (peak b.H u + rc (b.offset i))) X).taper φ)) ∧
    Tendsto (fun ε => (V.P.fare (b.shade i u ε) X).m) (𝓝[>] 0)
      (𝓝 (V.P.fare (d.old (peak b.H u + rc (b.offset i))) X).m) := by
  have y := peaks h.bright u (b.offset i)
  have k := h.dir.safe.maps_closed (tube_subset_ctube _ y)
  constructor
  · refine ((v.bench.tendsto_taper k X φ).comp (h.tendsto p i)).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun ε e => by
      simp only [Function.comp_apply,v.bench.fare_eq (h.shade (by linarith : 0 < u) e i)]
  · refine Fare.continuous_m.continuousAt.tendsto.comp ?_
    refine ((v.bench.tendsto_fare k X).comp (h.tendsto p i)).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun ε e =>
      (v.bench.fare_eq (h.shade (by linarith) e i) X).symm

variable [Price.InitialAPI] [FundingAPI] [DefectMeshTheorem] [DefectTheorem]

theorem shoot (back : (T.mark b.fee).Backs m f)
    (g : T.home.C.Obj → W.C.Obj) (l : ∀ X, m.Loan (g X) (f.obj X)) :
    Waiver d.old b.H T.home W (T.register.pay s) g := by
  -- Mesh altitude and affordable arc.
  let i := 0.005/(4*b.n+1:ℝ)
  have pos : 0 < i := by unfold i; positivity
  have tiny : 4*b.n*i ≤ 0.005 := by unfold i; field_simp; linarith
  let c := max b.height ((b.n+1)/i)
  have hi : b.height ≤ c := le_max_left ..
  have cp : 0 < c := ((table _).height_pos _).trans_le hi
  obtain ⟨w⟩ := shutter cp b.outer b.costs
  let := w.finite
  obtain ⟨K,cur⟩ := b.currency p h c
  refine ⟨w.arc,inferInstance, fun x => b.offset (x.val ()), w.maxBill K,?_⟩
  filter_upwards [eventually_ge_atTop 1,cur,
      h.fit pos (c := c) ((div_le_iff₀' pos).mp (le_max_right ..))]
    with u pu bill fit X φ δ pδ hush
  -- There is room to move into gold.
  have v := staffed j
  have quiet : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x : w.arc,
      (T.home.P.fare (b.shade (x.val ()) u ε) X).taper φ < δ ∧
      (W.P.fare (b.shade (x.val ()) u ε) (g X)).m < δ :=
    eventually_all.mpr fun x =>

      ((relief h v pu X φ _).1.eventually (gt_mem_nhds (hush x).1)).and
        ((relief h a.staffed pu (g X) φ _).2.eventually (gt_mem_nhds (hush x).2))
  obtain ⟨ε,e,q⟩ := (eventually_mem_nhdsWithin.and quiet).exists
  replace pu : 0 < u := zero_lt_one.trans_le pu
  have hush := r.ease h a pu e w (X := X) (fun x t => q ⟨x,t⟩)
  -- The hinge at the working price.
  have hz := h.glow pu e cp
  obtain ⟨P,mesh,y⟩ := r.color hi pu e
  refine w.audit r.audit r.raw mesh back (j.hinge hz pos tiny (fit ε e))
    (a.exact.comp r.exact) ?_ (bill ε e _ mesh) ?_ ?_ (l X) pδ hush
  · simpa only [zero_add] using (a.display v hz).sends.trans y
  · exact fun X => reading h j a rfl r.rich _ (fun _ _ => ⟨Iso.refl _⟩)
  · exact fun M => reading h j a (by simp) r.blank M

end Meter
end Backdrop
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

end
