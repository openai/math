module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Book
public import OAI.NumberTheory.Langlands.BlochKato.Square.Fresh
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorBasic
import OAI.NumberTheory.Langlands.CutCylinderMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
import OAI.NumberTheory.Langlands.CutGauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open Analysis.Langlands

open ArithmeticIntersections.Packet TimeGroup Set _root_.Filter _root_.MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] {S : Space}

/-!
## Amortizing a loss of rank

Key step outside. A triangle costs width α, β along the two
sides. A cylinder of a prescribed constraint X on the first side
has rank (size X)(width Q) in the box P, Q. We show cutting by the
triangle leaves it with at least (size X)(width Q − β).
-/

section

/-- Geometry needed for outside estimates, at one triangle shape. -/
structure Drop (A : Slots G ℝ S) (u : Set Wire) (h : S.Gauge) (α β : ℝ) where
  nonnegL : 0 ≤ α
  nonnegR : 0 ≤ β
  shade : Chart G ℝ → Chart G ℝ → Cut S
  cut {P Q} (d : Deck A u P Q) (f g) :
    shade (P.cut f) (Q.cut g) = shade P Q ⊔ (A.box (P.cut f) (Q.cut g)).lo
  shorten {P Q P' Q'} : Deck A u P Q → Deck A u P' Q' →
    P'.width = P.width - α → Q'.width = Q.width - β → 0 < P'.width → 0 < Q'.width →
      ∃ F, Canal A u P Q P' Q' F ∧ F.ran = (A.box P' Q').hi ∧
        F.ker = shade P Q ∧ h.Flat F
  ferry {P Q P' Q'} : Deck A u P Q → Deck A u P' Q' →
    P'.width = P.width → Q'.width = Q.width → 0 < P.width → 0 < Q.width →
      ∃ F, Ferry A u P Q P' Q' F ∧ h.Flat F ∧ F.image (shade P Q) ≤ shade P' Q'

namespace Drop

open Langlands

variable {A : Slots G ℝ S} {u : Set Wire} {P Q P' Q' : Chart G ℝ}
  {F x y : Cut S}
  {M : Mix G S} {h : S.Gauge}
variable {α β : ℝ} (D : Drop A u h α β)

def swap : Drop A u h β α where
  nonnegL := D.nonnegR
  nonnegR := D.nonnegL
  shade P Q := D.shade Q P
  cut d f g := by rw [A.box_comm]; exact D.cut d.symm g f
  shorten d d' w v p q := by
    obtain ⟨F, c, r, k, h⟩ := D.shorten d.symm d'.symm v w q p
    rw [A.box_comm] at r
    exact ⟨F, c.swap, r, k, h⟩
  ferry d d' w v p q := by
    obtain ⟨F, f, h, g⟩ := D.ferry d.symm d'.symm v w q p
    exact ⟨F, f.swap, h, g⟩

/-- Rank visible above the shade. -/
def visible (P Q : Chart G ℝ) (x : Cut S) : ℝ :=
  (cyl A P Q x).gap (D.shade P Q)

private theorem resize (d : Deck A u P Q) (p : α < P.width) (q : β < Q.width) :
    ∃ P' Q' F, Canal A u P Q P' Q' F ∧ P'.width = P.width - α ∧ Q'.width = Q.width - β ∧
      F.ker = D.shade P Q := by
  obtain ⟨P', Q', d', w, v⟩ := d.resize (P.width - α) (Q.width - β)
  obtain ⟨F, c, _, k, _⟩ := D.shorten d d' w v (w.symm ▸ sub_pos.mpr p) (v.symm ▸ sub_pos.mpr q)
  exact ⟨P', Q', F, c, w, v, k⟩

private theorem compare (gen : Generated A u P P x x) (d : Deck A u P Q)
    (p : α < P.width) (q : β < Q.width) (d' : Deck A u P Q') (v : Q'.width = Q.width) :
    D.visible P Q' x ≤ D.visible P Q x := by
  obtain ⟨F, f, _, le⟩ := D.ferry d d' rfl v (D.nonnegL.trans_lt p) (D.nonnegR.trans_lt q)
  unfold visible
  rw [← f.image_cyl gen rfl]
  exact (Cut.gap_mono le_rfl le).trans (Cut.gap_image_right ..)

private theorem split (d : Deck A u P Q) (p : α < P.width) (q : β < Q.width)
    {f g : MP G ℝ} (hw : (f ⊔ g).mass ≤ Q.width - β)
    (he : (f ⊔ g).mass = f.mass + g.mass) (x : Cut S) :
    D.visible P Q x ≤ D.visible P (Q.cut f) x + D.visible P (Q.cut g) x := by
  obtain ⟨P', Q', F, c, _, v, k⟩ := D.resize d p q
  have meet :
      F.image (cyl A Q P (A.slot Q f)) ⊓ F.image (cyl A Q P (A.slot Q g)) =
        (A.box P' Q').lo := by
    rw [c.r.slot, c.r.slot, c.r.dst.halves (hw.trans v.ge) he, A.box_comm]
  have cutRight (g) : D.shade P (Q.cut g) = D.shade P Q ⊔ cyl A Q P (A.slot Q g) := by
    simpa only [Chart.cut_zero, d.lo_right] using D.cut d 0 g
  unfold visible
  rw [d.cyl_right, d.cyl_right, cutRight, cutRight, ← k]
  exact Repayment.detect (Repayment.detect_of_disjoint c.l.hom (d.has_right _) (d.has_right _) meet) _

/-- Doubling the available width (net of β). -/
private theorem double (gen : Generated A u P P x x)
    (d : Deck A u P Q) (p : α < P.width) (q : β < Q.width) :
    ∃ R, Deck A u P R ∧ R.width = 2 * Q.width - β ∧
      D.visible P R x ≤ D.visible P Q x + D.visible P Q x := by
  obtain ⟨R, e, w⟩ := d.widen (2 * Q.width - β)
  refine ⟨R, e, w, ?_⟩
  obtain ⟨f, wf, hf, _⟩ := MP.exists_fresh_mass_sup (G := G) (0 : ℝ) 0 (sub_nonneg.mpr q.le)
  obtain ⟨g, wg, hg, he⟩ := MP.exists_fresh_mass_sup 0 f (sub_nonneg.mpr q.le)
  have hw : (f ⊔ g).mass ≤ R.width - β := by rw [he, wf, wg, w]; linarith
  refine (D.split e p (by linarith) hw he x).trans (add_le_add ?_ ?_)
  · exact D.compare gen d p q (e.cut hf) (by rw [Chart.width_cut, wf, w]; ring)
  · exact D.compare gen d p q (e.cut hg) (by rw [Chart.width_cut, wg, w]; ring)

/-- Exact repayment on a divisor covering x gives a coarser loss
bound independent of Q. -/
private theorem loss (d : Deck A u P Q) (p : α < P.width) (q : β < Q.width)
    (hx : Member A u P x)
    (E : A.Divisor) (cover : x ≤ E P) (cap : E.deg ≤ P.width - α) :
    (A.obj P).size x * Q.width - D.visible P Q x ≤ E.deg * β := by
  obtain ⟨P', Q', F, c, w, v, k⟩ := D.resize d p q
  have size (R : Chart G ℝ) (hr : E.deg ≤ R.width) : (A.obj R).size (E R) = E.deg :=
    (E.size d.a.mds _).trans (min_eq_left (hr.trans (le_max_left ..)))
  have rk (R : Chart G ℝ) (hr : 0 ≤ R.width) : (A.obj R).rk = R.width :=
    (d.a.mds.rk_obj _).trans (max_eq_left hr)
  have he : Member A u P (E P) := .div _
  have j := Repayment.shrink (A.box P Q) (cyl_mono A P Q cover) F.ker
  rw [d.cyl_size hx, d.cyl_size he, ← c.l.hom.size_image_eq_gap (he.cyl _),
    c.l.div, c.l.dst.cyl_size (.div E), rk Q (D.nonnegR.trans q.le),
    rk Q' (by rw [v]; linarith), size P (cap.trans (sub_le_self _ D.nonnegL)),
    size P' (cap.trans w.ge), k, v] at j
  exact j.trans_eq (by ring)

theorem visible_bound (gen : Generated A u P P x x)
    (E : A.Divisor) (cover : x ≤ E P) (cap : E.deg ≤ P.width - α)
    (d : Deck A u P Q) (p : α < P.width) (q : β < Q.width) :
    (A.obj P).size x * (Q.width - β) ≤ D.visible P Q x := by
  apply sub_nonpos.mp
  apply Repayment.doubling (fun R => Deck A u P R ∧ β < R.width)
    (fun R => (A.obj P).size x * (R.width - β) - D.visible P R x)
    ((E.deg - (A.obj P).size x) * β) _ _ Q ⟨d, q⟩
  · rintro R ⟨e, r⟩
    linear_combination D.loss e p r (gen.fst d.a) E cover cap
  · rintro R ⟨e, r⟩
    obtain ⟨R', e', w, j⟩ := D.double gen e p r
    refine ⟨R', ⟨e', by linarith⟩, ?_⟩
    rw [w]
    linear_combination j

theorem repay {L : Track G S} {i} (e : Entry A L i u P) (e' : Entry A L i u P')
    (d : Deck A u P Q)
    (f : Flow A u P Q P' Q' F)
    (wp : P.width = L.d) (w : P'.width = P.width - α)
    (v : Q'.width = Q.width - β) (q' : 0 < Q'.width) (k : F.ker = D.shade P Q) :
    F.image (cyl A P Q (L.X P)) = cyl A P' Q' (L.X P') := by
  obtain ⟨E, hE, cover⟩ := e.v.cap e.good wp
  have p : α < P.width := sub_pos.mp (w ▸ e'.pos)
  have q : β < Q.width := sub_pos.mp (v ▸ q')
  have cap := hE.trans (e'.width.1.le.trans w.le)
  apply (A.box P' Q').eq_of_le_of_size_ge (f.maps (e.gen e'))
  rw [f.hom.size_image_eq_gap (e.member.cyl _), k, f.dst.cyl_size e'.member, e'.size, ← e.size,
    d.a.mds.rk_obj, max_eq_left q'.le, v]
  exact D.visible_bound (e.gen e) E cover cap d p q

end Drop

def CanDrop (A : Slots G ℝ S) (u : Set Wire) (h : S.Gauge) (U : Age G) : Prop :=
  ∃ D : Drop A u h (Age.V U) (Age.H U), ∀ P Q, Deck A u P Q →
    ∀ f : Profile G, (∀ z, f z ≤ U z) → A.tri P Q f ≤ D.shade P Q

namespace Peak

variable {A : Slots G ℝ S} {u : Set Wire} {P Q P' Q' : Chart G ℝ}
  {F x y : Cut S}
  {M : Mix G S} {h : S.Gauge}
variable (b : Peak A M h P Q) {U : Age G}
include b

theorem loss (s : CanDrop A M.banned h U)
    (p : M.L.d₀ < M.L.d - Age.V U) (q : M.R.d₀ < M.R.d - Age.H U) :
    (book A M P Q).Loss M U (M.L.d - Age.V U) (M.R.d - Age.H U) := by
  obtain ⟨D, cover⟩ := s
  obtain ⟨P', Q', e, w, v⟩ := b.exists_book ⟨p, sub_le_self _ D.nonnegL⟩ ⟨q, sub_le_self _ D.nonnegR⟩
  rw [← w, ← v]
  rw [← b.widthL] at w
  rw [← b.widthR] at v
  obtain ⟨F, c, r, k, flat⟩ := D.shorten b.deck e.deck w v e.l.pos e.r.pos
  have l := D.repay b.l e.l b.deck c.l b.widthL w v e.r.pos k
  have r' := D.swap.repay b.r e.r b.deck.symm c.r b.widthR v w e.l.pos k
  apply b.bill.loss e.bill b.price.toCore c.l.hom r (b.neutral c.l.apart flat).zero
    (b.image c.l.hom l r') _ (b.neutral c.l.apart.kerK flat.ker).zero
  rw [k]
  exact cover P Q b.deck

theorem outside (s : ∀ t : ℝ≥0, CanDrop A M.banned h ((t : ℝ) • U)) :
    (book A M P Q).Outside M U := by
  have approx {x y : ℝ} (lt : x < y) (f : Age G →ₗ[ℝ] ℝ) :
      ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, x < y - f ((t : ℝ) • U) := by
    simp only [map_smul, smul_eq_mul]
    have c : Continuous (fun t : ℝ≥0 => y - t * f U) := by fun_prop
    exact (c.continuousWithinAt).eventually (lt_mem_nhds (by simpa))
  filter_upwards [approx b.left.wide Age.V, approx b.right.wide Age.H] with t p q
  simpa only [map_smul, smul_eq_mul] using b.loss (s t) p q

theorem move (b' : Peak A M h P' Q') (s : CanDrop A M.banned h U)
    {k a} (hi : (book A M P' Q').Inside M k a) : (book A M P Q).Inside M k a := by
  obtain ⟨D, _⟩ := s
  obtain ⟨_, f, flat, _⟩ := D.ferry b.deck b'.deck (b'.widthL.trans b.widthL.symm)
    (b'.widthR.trans b.widthR.symm) b.l.pos b.r.pos
  exact b.transfer b' f flat hi

end Peak

end

/-!
## Outside drops from the geometry of square packets

Using null effective shapes. We put the left packet on the vertical
side of a post (matching the seam convention in `Ledger`).
-/

section

open Square

variable {A : Slots G ℝ S} {u : Set Wire} {P Q P' Q' : Chart G ℝ}
  {F x y : Cut S}
variable {N : Age.Score G} {U : Age G}

/-- Fresh cutter also away from markers, by moving it while fixing the two posts. -/
private theorem fresh_cutter {T : Stage G ℝ S}
    (mobile : T.slots.Mobile) (geo : Geometry T.slots N) (fresh : FreshGeometry T N)
    (hu : 0 ≤ U) (hn : N.Null U) {X Y : Post G ℝ}
    (w : Y.w = X.w - Surface.moment U) (pos : Y.Pos) (hx : X.Fresh 0) (hy : Y.Fresh 0)
    (dx : Apart u X) (dy : Apart u Y) :
    ∃ F, Cutter T.slots U X Y F ∧ (T.gauge 0).Flat F ∧ Apart u F := by
  obtain ⟨F, c, t⟩ := fresh.exists_cutter hu hn w pos hx hy
  obtain ⟨g, a, h⟩ := F.supported.relocate_fix (dx.prod dy)
  obtain ⟨px, py⟩ := Prod.mk.inj h
  refine ⟨g • F, ?_, ((T.gauge 0).flat_smul ..).mpr t, a.symm⟩
  have box {X : Post G ℝ} (e : g • X = X) : g • X.box T.slots = X.box T.slots := by
    calc
      _ = (g • X).box T.slots := mobile.smul_box ..
      _ = _ := by rw [e]
  have slot {X : Post G ℝ} (e : g • X = X) i f :
      g • X.slot T.slots i f = X.slot T.slots i f := by
    calc
      _ = (g • X).slot T.slots i f := by
        unfold Post.slot Post.cyl
        rw [Cut.smul_cyl, mobile.smul_slot, mobile.smul_obj, mobile.smul_obj]
        rfl
      _ = _ := by rw [e]
  exact {
    hom := by simpa only [box px, box py] using c.hom.smul g
    slot := fun i f => by
      rw [← slot px, ← slot py, ← Cut.smul_image]
      exact (Cut.smul_le_smul g).mpr (c.slot i f)
    ran := by rw [← Cut.smul_ran, c.ran, ← Ivl.smul_hi, box py]
    ker := by rw [← Cut.smul_ker, c.ker, geo.triAge_smul, px]
    width := w
    pos := pos
  }

private def Deck.post (d : Deck A u P Q) : Post G ℝ := Post.pair Q P d.ne.symm

private theorem Deck.fresh (d : Deck A u P Q) : d.post.Fresh 0
  | false => d.qf
  | true => d.pf

private theorem Deck.away_post (d : Deck A u P Q) : Apart u d.post :=
  (d.away.prod d.symm.away).imp fun g e => by
    obtain ⟨p, q⟩ := Prod.mk.inj e
    apply Post.ext
    funext i; cases i
    · exact q
    · exact p

private def shade (A : Slots G ℝ S) (U : Age G) (P Q : Chart G ℝ) : Cut S :=
  Cut.span fun n : ℕ => A.tri P Q (U.trunc n).toProfile

private theorem shade_cut (geo : Geometry A N) (U) (d : Deck A u P Q) (f g) :
    shade A U (P.cut f) (Q.cut g) =
      shade A U P Q ⊔ (A.box (P.cut f) (Q.cut g)).lo := by
  rw [A.box_comm]
  exact geo.triAge_cut d.post (fun i => if i then f else g) U

private theorem shade_zero (geo : Geometry A N) (d : Deck A u P Q) :
    shade A 0 P Q = (A.box P Q).lo := by
  rw [A.box_comm]
  exact geo.triAge_zero d.post

section

variable {T : Stage G ℝ S}
  (geo : Geometry T.slots N) (fresh : FreshGeometry T N)
include geo fresh

private theorem shorten (hu : 0 ≤ U) (hn : N.Null U)
    (d : Deck T.slots u P Q) (e : Deck T.slots u P' Q')
    (w : P'.width = P.width - Age.V U)
    (v : Q'.width = Q.width - Age.H U) (p : 0 < P'.width) (q : 0 < Q'.width) :
    ∃ F, Canal T.slots u P Q P' Q' F ∧ F.ran = (T.slots.box P' Q').hi ∧
      F.ker = shade T.slots U P Q ∧ (T.gauge 0).Flat F ∧
      ∀ V, F.image (shade T.slots V P Q) ≤ shade T.slots V P' Q' := by
  have pos : e.post.Pos
    | false => q
    | true => p
  have width : e.post.w = d.post.w - Surface.moment U := by
    funext i; cases i
    · exact v
    · exact w
  obtain ⟨F, c, t, a⟩ := fresh_cutter d.a.mobile geo fresh hu hn width pos d.fresh e.fresh
    d.away_post e.away_post
  have hom : F.Hom (T.slots.box P Q) (T.slots.box P' Q') := by
    rw [T.slots.box_comm P, T.slots.box_comm P']
    exact c.hom
  refine ⟨F, ⟨?_, ?_⟩, ?_, c.ker, t, fun V => geo.arrow_triAge c.toArrow V⟩
  · exact ⟨d.toSpread, e.toSpread, hom, a,
      fun f => geo.cutter_slot hu hn c true f,
      fun D => geo.cutter_divisor hu hn c true D⟩
  · exact ⟨d.symm.toSpread, e.symm.toSpread, c.hom, a,
      fun f => geo.cutter_slot hu hn c false f,
      fun D => geo.cutter_divisor hu hn c false D⟩
  · rw [T.slots.box_comm]; exact c.ran

theorem make_drop (u : Set Wire) (hu : 0 ≤ U) (hn : N.Null U) :
    CanDrop T.slots u (T.gauge 0) U := by
  refine ⟨⟨Age.V_nonneg hu, Age.H_nonneg hu, shade T.slots U, shade_cut geo U, ?_, ?_⟩,
    fun _ _ d _ h => geo.tri_le_triAge d.post h⟩
  · intro P Q P' Q' d e w v p q
    obtain ⟨F, c, r, k, t, _⟩ := shorten geo fresh hu hn d e w v p q
    exact ⟨F, c, r, k, t⟩
  · intro P Q P' Q' d e w v p q
    obtain ⟨F, c, r, k, t, m⟩ := shorten geo fresh le_rfl N.null_zero d e
      (by rw [w, map_zero, sub_zero]) (by rw [v, map_zero, sub_zero])
      (w.symm ▸ p) (v.symm ▸ q)
    rw [shade_zero geo d] at k
    exact ⟨F, ⟨c, c.l.hom.iso k r, w, v⟩, t, m U⟩

end

end

end OAI.NumberTheory.Langlands.BlochKato.Convolution
