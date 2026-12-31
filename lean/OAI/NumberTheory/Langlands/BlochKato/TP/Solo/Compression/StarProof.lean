module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Config.Burn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Compression.Probe.StarLine

/-!
# The star argument in compression

We now adapt `../../Studio/Stellar/Config/Burn` for `SheerStarAPI`. In essence we run
the same geometric construction, this time with a *compressed*
relation. This file is deliberately parallel to `Burn`, so
that the reuse of the constructions (pins, parameters for width
adjustments and charges, etc.) should be transparent even at the
level of terms. The new arguments specific to compression are
in `Probe.StarLine` (`Probe`).

## Extra input and output

We will assume familiarity
with the previous proof. In a given slot (cuts on a star, twist, cohomological
degree), assume throughout that we can restrict to dots (singleton
components): we use `Track` slots, where Γ is supported on dots,
and maps between slots respect the dot projectors.

* As before we have Γ on τ-indexed families of classes in P and X.
  It is an isograph (the graph of an isomorphism) at certain slots.
* Now we have a map u from L-indexed families on X to τ-indexed
  ones, and π from τ-indexed families on P to L-indexed ones.
  We look at the relation on L-indexed families
      (p,x) ∈ C iff ∃ w, (w,u x) ∈ Γ and π w = p.
  See `Probe.chord`. The two maps respect the dot projectors;
  u is injective. So on slots where Γ is supported on dots, C
  is too. And when Γ is an isograph, C is the graph of a function
  x ↦ p, namely the composite π Γ u (reading Γ from X to P).
* We wish to show this composite injective (`Sheer`: (0,x) ∈ C
  implies x=0). As in the original star argument the input is
  for degree one on rectangles in the given width range, and
  the output for degree two on stars in range. Also at the
  rectangular input we ask for a tie (equal finite length and
  Stone condition) so that by `Tie.force` the composite is in fact
  bijective there. See `Probe.rect`.
* The maps u and π in each slot are induced by fixed cords (matrices of
  operations). So, like Γ, C respects suitable restriction, up,
  connecting and ratio maps. See `Probe.edge`. Here respecting maps
  just means that applying them componentwise takes elements of
  the relation at the first slot to elements of the relation at
  the second. Note that for C we aren't given analogous generators
  to those of Γ.

## Why the same propagation works

* The previous star argument relied on isomorphisms or surjections
  on source slots for proving surjectivity on relations. For C,
  instead we have an easy shortcut:
  to prove a map between C's onto when Γ at both slots is
  an isograph, we just need to lift **on X**. For C then
  gives functions from X to P. See `Probe.lift`.
* Consequently if both Γ's are isographs, along a compatible pair of
  isomorphisms on P and X we can transfer "C is isograph"
  in either direction. We use this for adjusting widths and
  for inserting a critical leaf. In each case the isograph
  property for Γ propagates both ways too, by the previous star
  argument. So equivalently we can just transfer the property
  "if Γ is isograph, then so is C"; this is convenient for
  the zigzags in the proof (`Probe.Preserves`, `Probe.transfer`,
  `adjustOther`, `critical`).
* For attaching a marker when the starting vertex is high, as before use the fact
  that degree-one cohomology at the marked vertex is given by a cokernel. Hence
  so is the composite represented by C; in particular this makes
  it an isomorphism, by the rectangular input. In detail, in the
  sequence A → B → D (A the vertex at high width, B the vertex
  after increasing twist by the button, D restricting to the
  marker) we have C an isograph on A and B, so
  the induced map on cokernels is an isomorphism. Moreover
  C on D is exactly the graph of that induced map: the C-relation
  on B maps **onto** the C-relation on D by our shortcut. This
  also works in the conditional formulation, where we get C
  isograph assuming Γ isograph on D. See `origin`, `Probe.attach`.
* Thus we get C isograph in degree one on hub-marked stars
  in range, just as for Γ. See `marked` (conditional formulation;
  Γ itself is an isograph there by `Stellar.Config.marked`).
* Finally in passing to degree two, we need C to cover
  (i.e. project onto both sides) in degree one at high width.
  This is immediate by restriction from rectangles (`lofty`).
  We can still raise to high with a button charge. Thus for
  the compressed relation too we have (cf. `Stellar.Pin.Opens`
  vs `Probe.Open`):
    * in degree one, after up by the button both sides lie
      in the projections of C, since up factors through high;
    * in degree two, up by the button is zero, hence the
      connecting map from the marked slot is onto. Thus
      it is onto on C relations too, by our shortcut.
  See `Probe.via`, `unlock`, `findPin` (packaged with only the
  X surjectivity that the shortcut needs, not yet taking the shortcut).
  Therefore we can use the same descent argument (raise twice),
  now for C. See `Probe.solve`, `burn`.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Compression

open Studio Scale CX Studio.Stellar Function
open scoped Studio.Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {E : Point} {I : Batch} {U P X : Hull E I K} {m : Dock U P X}
  {ι τ L : Type} [Fintype ι] [Fintype τ] [Fintype L]
  {k : Rack ι τ m} {p : Panel K} {x y : ℕ} {W : HB I} {r : HP I K}
  {s : Finset ℕ} {J : Set (HD I K)} {d : HD I K}
  {a : HB I} {v w : Place ℚ}
  (q : Probe k L)
  (c : Stellar.Config k p x y W r)
include c

lemma unlock (f : Fanout p x y s J) (ld : Laid I.all d)
    {δ : HD I K} (high : (X.F.slot J (d + δ)).Van 2)
    (cover : (q.chord J (d + δ) 1).Cover)
    (pay : Charge p x J W w δ a) :
    q.Open (c.pin f ld w pay.bill) := by
  have ratio {H : Hull E I K} (use : p.Use H.F) : H.F.Ratio J δ (button x w a) := by
    have t := pay.advance use f.tree (Set.Subset.refl _)
    exact ⟨t.monic, t.guard⟩
  have plus {H : Hull E I K} (use : p.Use H.F) (A) (h : k.allowed A) :
      H.F.Ratio (insert (k.cut A) J) δ (button x w a) := by
    have t := pay.advance use (c.paint f h) (Set.subset_insert ..)
    exact ⟨t.monic, t.guard⟩
  exact q.via (c.pin f ld w pay.bill) _ high cover (c.track f (ld.add pay.laid))
    pay.laid rfl (ratio c.pUse) (ratio c.xUse) (plus c.u)
    (fun A h => (plus c.pUse A h).monic)
    (fun A h => (plus c.xUse A h).monic)

lemma critical (ha : Length W a) {z : ℕ} {B : HS I K}
    (ed : EdgeCase p x y s J z B W d) :
    q.Preserves (insert (button x w a) J) d 1 ↔
    q.Preserves (insert (button x w a) (insert (seam x z B) J)) d 1 := by
  have ht : 0 ≤ (HP.tag (fun _ _ => w) a : HP I K) :=
    HP.tag_nonneg _ ha.nonneg
  have tr := c.plaque (w := w) ed.extended ha ed.angle.laid
  exact q.transfer (q.res (c.plaque ed.fan ha ed.angle.laid) tr
    (Set.insert_subset_insert (Set.subset_insert _ _)) 1) tr
    (c.critical ha ed)
    (vec_bij (ed.target c.ok c.ne ht c.pUse _))
    (vec_bij (ed.target c.ok c.ne ht c.xUse _))

lemma adjustOther (ne : w ≠ v) (ha : Length W a)
    (f : Fanout p x y s J) (ld : Laid I.all d)
    {δ b} (pay : Charge p x J W v δ b) :
    q.Preserves (insert (button x w a) J) d 1 ↔
    q.Preserves (insert (button x w a) J) (d + δ) 1 := by
  have tr := c.plaque (w := w) f ha (ld.add pay.laid)
  have le : d ≤ d + δ := le_add_of_nonneg_right pay.nonneg
  have ok {H : Hull E I K} (use : p.Use H.F) :
      Bijective ((H.F.up (insert (button x w a) J) le).H 1) :=
    (H.F.up _ le).quasi_of_bijective
      ((pay.waive ha ne use f.tree).bij_of le le_rfl) _
  exact q.transfer (q.up (c.plaque f ha ld) tr le 1) tr (c.adjustOther ne ha f ld pay)
    (vec_bij (ok c.pUse)) (vec_bij (ok c.xUse))

variable (rect : ∀ {e}, Angle p x y W ∅ e → 1 ≤ (p.bed I).w e x →
    Sheer k q.u q.π ∅ e 1 ∧ Tie E (P.dot ∅ e 1) (X.dot ∅ e 1))
include rect

lemma start (ad : Angle p x y W ∅ d) (hx : 1 ≤ (p.bed I).w d x) :
    (line k ∅ d 1).Iso ∧ (q.chord ∅ d 1).Iso := by
  have old := iso.mpr (c.rect ad hx)
  obtain ⟨h, t⟩ := rect ad hx
  exact ⟨old, q.rect (c.track .nil ad.laid) old h t⟩

variable [Fabric.ForestTheorem] [PaletteAPI K]

lemma lofty (f : Fanout p x y s J) :
    ∃ t, 1 ≤ t ∧ t ≪ₙ W ∧
    ∀ {e}, Angle p x y W s e → High p x s t e →
      (P.F.slot J e).Van 2 ∧ (X.F.slot J e).Van 2 ∧ (q.chord J e 1).Cover := by
  obtain ⟨t, h1, tb, h⟩ := peak f c.ne c.cost
  refine ⟨t, h1, tb.trans (.of_le c.one c.gauge.nonneg), ?_⟩
  intro e ae hi
  have pp := h ae hi c.pUse
  have xp := h ae hi c.xUse
  have vr := start q c rect (hi.vertex (zero_le_one.trans h1) ae) (h1.trans hi.root)
  exact ⟨pp.target, xp.target,
    (q.res (c.track .nil ae.laid) (c.track f ae.laid) (Set.empty_subset J) 1).cover
      ⟨vec_surj pp.epic, vec_surj xp.epic⟩ vr.2.2⟩

lemma findPin (era : Pixel.EraAPI K) (w : Place ℚ)
    (f : Fanout p x y s J) (ad : Angle p x y W s d) :
    ∃ a, ∃ ha : Length W a, q.Open (c.pin f ad.laid w ha) := by
  obtain ⟨t, _, tb, loft⟩ := lofty q c rect f
  obtain ⟨_, a, pay, ang, hi⟩ := raise era f c.gauge c.ne w ad tb
  obtain ⟨_, van, cover⟩ := loft ang hi
  exact ⟨a, pay.bill, unlock q c f ad.laid van cover pay⟩

variable (era : Pixel.EraAPI K)
include era

lemma origin (ne : w ≠ v) (ha : Length W a) (ad : Angle p x y W ∅ d) :
    q.Preserves (insert (button x w a) ∅) d 1 := by
  obtain ⟨t, h1, tb, loft⟩ := lofty q c rect .nil
  -- Start at d minus button
  have an : Angle p x y W ∅ (d + button x w (-a)) :=
    adjust ad (Finset.mem_insert_self ..) c.ne.symm ha.laid.neg
      (by rw [abs_neg]; exact ha.abs)
  obtain ⟨δ, b, pay, high, hi⟩ := raise era .nil c.gauge c.ne v an tb
  apply (adjustOther q c ne ha .nil ad.laid pay).mpr
  have eqn : d + button x w (-a) + δ + button x w a = d + δ := by
    rw [add_right_comm _ δ, add_assoc d, ← button_add,
      neg_add_cancel, button_zero, add_zero]
  rw [← eqn]
  obtain ⟨vp, vx, cover⟩ := loft high hi
  obtain ⟨old, new⟩ := start q c rect (ha.center (v := w) c.ne high) (by
    rw [width_button]
    exact (h1.trans hi.root).trans (le_add_of_nonneg_right ha.nonneg))
  exact q.attach (c.pin .nil high.laid w ha) vp vx cover old new

lemma marked (ne : w ≠ v) (ha : Length W a)
    (f : Fanout p x y s J) (ad : Angle p x y W s d) :
    q.Preserves (insert (button x w a) J) d 1 := by
  induction f generalizing d with
  | nil => exact origin q c rect era ne ha ad
  | @leaf s J z B f hx hy hz hl hf ih =>
    have mass := mass_length c.gauge hl hf
    have mem : z ∈ insert x (insert z s) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    obtain ⟨e, b, g, ae, we, hb, hg, eqn⟩ := setWidth v c.gauge ad mem hy mass
    have ed : EdgeCase p x y s J z B W e :=
      ⟨f, hx, hy, hz, hl, hf, ae.drop (by rw [we]; exact mass.nonneg), we⟩
    obtain ⟨_, pb⟩ := charge era ed.extended c.gauge v mem hb
    obtain ⟨_, pg⟩ := charge era ed.extended c.gauge v mem hg
    apply (adjustOther q c ne ha ed.extended ad.laid pb).mpr
    rw [eqn]
    exact (adjustOther q c ne ha ed.extended ae.laid pg).mp
      ((critical q c ha ed).mp (ih ed.angle))

theorem burn (ne : w ≠ v) (f : Fanout p x y s J) (ad : Angle p x y W s d) :
    Sheer k q.u q.π J d 2 := by
  obtain ⟨a, ha, oa⟩ := findPin q c rect era w f ad
  have ae : Angle p x y W s (d + button x w a) := ha.center c.ne ad
  obtain ⟨b, hb, ob⟩ := findPin q c rect era w f ae
  refine q.sheer (q.solve (c.pin f ad.laid w ha) (c.pin f ae.laid w hb)
    ?_ oa ob (iso.mpr (c.burn era ne f ad)) (c.marked era ne ha f ae) ?_)
  · rw [add_assoc, ← button_add]
    exact c.pin f ad.laid w (ha.add hb)
  · rw [add_assoc, ← button_add]
    have add : Angle p x y W s (d + button x w (a + b)) := (ha.add hb).center c.ne ad
    exact marked q c rect era ne (ha.add hb) f add (c.marked era ne (ha.add hb) f add)

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Compression
