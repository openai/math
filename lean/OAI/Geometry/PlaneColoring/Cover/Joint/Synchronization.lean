module

public import OAI.Geometry.PlaneColoring.Cover.ExceptionalJoints
public import OAI.Geometry.PlaneColoring.Cover.Token.ConflictRule
import OAI.Geometry.PlaneColoring.Cover.BeamSigns
import OAI.Geometry.PlaneColoring.Cover.BeamHull
import OAI.GeometricTopology.Continuum.BoundaryBumping

/-!
# Synchronize locally outside the exceptional locus

Consider two locations of a fixed live color pair. Unless they form an exceptional
joint, we show the token comparison bit is common to both colors; moreover this holds
with the same bit for all nearby such locations.

* For multiplicity-three joints, component straddling forces both bits far.
* With one end a crown, use firmness and strict positivity of a directional derivative
  (or its negative) for every common tangent.
-/

open OAI.GeometricTopology.Continuum

public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token
open scoped RealInnerProductSpace

namespace Joint

variable {H : Cover} {x y z : ℂ} {p q : Palette} {a b c : Color}
variable {s u : H.Token} {t : ℝ} {β : Bool}

/-- A stronger conclusion than needed: comparison is already determined at nearby
occurrences, requiring only pair membership, not liveness. -/
private def LocalBit (H : Cover) (p : Palette) (x y : ℂ) : Prop :=
  ∃ β : Bool, ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), p ⊆ H.M z.1 → p ⊆ H.M z.2 →
    ∀ a ∈ p, ∀ s u : H.Token, s.At z.1 a → u.At z.2 a → s.nu u = β

private theorem LocalBit.symm : LocalBit H p x y → LocalBit H p y x := by
  rintro ⟨β,h⟩
  exact ⟨β,(continuous_swap.continuousAt.eventually h).mono fun _ h hy hx a ha u s hu hs =>
    (u.nu_symm s).trans (h hx hy a ha s u hs hu)⟩

private theorem off_unit (hd : dist x y ≠ 1) : LocalBit H p x y := by
  have c := (continuous_fst.dist continuous_snd).tendsto (x,y)
  rcases hd.lt_or_gt with lt|gt
  · refine ⟨true, (c.eventually_lt_const lt).mono
      fun _ d _ _ _ _ _ _ hs hu => hs.near hu d⟩
  · refine ⟨false, (c.eventually_const_lt gt).mono
      fun _ d _ _ _ _ _ _ hs hu => hs.far hu d⟩

variable [H.Good]

/-! ### Away from crowns -/

private theorem singleton (hy : (H.M y).card ≤ 3)
    (hs : s.At x a) (hu : u.At y a)
    (hf : ∀ᶠ z in 𝓝 x, z ∈ H a → 1 ≤ dist z y)
    (hn : s.nu u = true) :
    s.locus.Subsingleton := by
  by_contra nt
  obtain ⟨K,sub,-,hc,nt⟩ := not_dust.mp
    (not_dust_nhds s.conn s.compact (not_subsingleton_iff.mp nt) hs.loc hf)
  have atK {z} (hz : z ∈ K) : s.At z a := ⟨(sub hz).1,hs.col⟩
  obtain ⟨z,hz,h⟩ := letter_arc H hc nt (y := y) fun _ hw =>
    Metric.mem_sphere.mpr ((near_le hn (atK hw).loc hu.loc).antisymm ((sub hw).2 (atK hw).region))
  rcases h.singleton_or_blocker with ⟨b,hb,e⟩|b
  · have eq : a = b := Finset.mem_singleton.mp (e ▸ (atK hz).mem)
    exact hb (eq ▸ hu.mem)
  · exact b.not_live ((H.live_card_le_three hy).mono b.subset)

private theorem far_bit (hx : (H.M x).card ≤ 3) (hy : (H.M y).card ≤ 3)
    (h : (x,y) ∉ closure (H.closeIn p)) (ha : a ∈ p)
    (hs : s.At x a) (hu : u.At y a) :
    s.nu u = false := by
  apply Bool.eq_false_iff.mpr
  intro hn
  have hf := isClosed_closure.isOpen_compl.eventually_mem h
  have ss := singleton hy hs hu
    (((continuous_id.prodMk continuous_const).continuousAt.eventually hf).mono fun _ h' hz =>
      le_of_not_gt fun lt => h' (subset_closure ⟨_,ha,hz,hu.region,lt⟩)) hn
  have su := singleton hx hu hs
    (((continuous_const.prodMk continuous_id).continuousAt.eventually hf).mono fun _ h' hz =>
      le_of_not_gt fun lt => h' (subset_closure ⟨_,ha,hs.region,hz,(dist_comm ..).trans_lt lt⟩))
    (nu_near_symm hn)
  obtain ⟨-,_,hw,_,hv,d⟩ := nu_near.mp hn
  rw [ss hw hs.loc, su hv hu.loc] at d
  exact h (subset_closure ⟨_,ha,hs.region,hu.region,d⟩)

private theorem away (j : H.Joint p x y) (hx : ¬ H.Crown x) (hy : ¬ H.Crown y)
    (he : ¬ H.Exceptional p x y) : LocalBit H p x y := by
  have lx : (H.M x).card ≤ 3 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun h => he ⟨j,hx,hy,.inl h⟩)
  have ly : (H.M y).card ≤ 3 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun h => he ⟨j,hx,hy,.inr (.inl h)⟩)
  have hf : (x,y) ∉ closure (H.closeIn p) :=
    fun h => he ⟨j,hx,hy,.inr (.inr h)⟩
  refine ⟨false,?_⟩
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hf,
      continuous_fst.continuousAt.eventually (H.eventually_M_subset x),
      continuous_snd.continuousAt.eventually (H.eventually_M_subset y)]
    with z h hw hv _ _ a ha s u
  exact far_bit ((Finset.card_le_card hw).trans lx) ((Finset.card_le_card hv).trans ly) h ha

/-! ### Joint with a crown -/

private theorem dot_pos {w : ℂ} (hw : ‖w‖ = 1)
    (h : ∀ᶠ r in 𝓝 t, 0 ≤ ⟪ray r, w⟫) : 0 < ⟪ray t, w⟫ := by
  obtain ⟨l,⟨ll,lt⟩,hl⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (show t - 1 < t by linarith))).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨r,⟨tr,rr⟩,hr⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show t < t + 1 by linarith))).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact (dot_short hw lt.le tr.le (by linarith) hl hr).2 lt tr

variable [H.HasParity] [H.Knots]

/-- A common tangent of the live pair is interior to the union of its through hulls. -/
private theorem covered (j : H.Joint p x y) (hx : H.Crown x)
    (ht : ∀ a ∈ p, H.Tangent x a t) :
    ∀ᶠ r in 𝓝 t, ∃ a ∈ p, H.ThroughHull x a r := by
  have must {a} (ha : a ∈ H.M x) (hh : H.Hull x a t) : a ∈ p := by
    have : ∃ q, H.Blocker x q ∧ a ∈ q :=
      (hx.mem_iff_pairs.mp ha).elim (fun h => ⟨_,hx.narrow_blocker,h⟩)
        (fun h => ⟨_,hx.wide_blocker,h⟩)
    obtain ⟨q,hq,hqa⟩ := this
    have s := hq.split hx.card_four
    have : ¬Disjoint p q := by
      intro h
      have eq := Finset.eq_of_subset_of_card_le (Finset.subset_sdiff.mpr ⟨j.left.subset,h⟩)
        (s.cardK.le.trans j.pair.ge)
      exact (s.crown_iff.mp hx).not_live (eq ▸ j.left)
    obtain ⟨b,hb,hqb⟩ := Finset.not_disjoint_iff.mp this
    by_contra n
    obtain rfl := Palette.eq_pair hq.card hqa hqb (fun e => n (e.symm ▸ hb))
    exact hq.hull_disjoint (hx.solid ha).through (hx.solid (j.left.subset hb)).through
      hh (ht b hb).hull
  have ev : ∀ᶠ r in 𝓝 t, ∀ a ∈ H.M x, H.Hull x a r → a ∈ p := by
    refine (H.M x).finite_toSet.eventually_all.mpr fun a ha => ?_
    by_cases h : a ∈ p
    · exact Eventually.of_forall fun _ _ => h
    obtain ⟨l,u,-,-,-,-,eq⟩ := (hx.pointed ha).hull_bounds
    have hn : ray t ∉ ray '' Icc l u := fun e => h (must ha ((eq t).mpr e))
    filter_upwards [continuous_ray.continuousAt.eventually
      ((isCompact_Icc.image continuous_ray).isClosed.isOpen_compl.eventually_mem hn)]
      with r hr hh
    exact (hr ((eq r).mp hh)).elim
  filter_upwards [ev] with r hr
  obtain ⟨S⟩ := hx.exists_sectors
  obtain ⟨i,hi⟩ := S.cover r
  exact ⟨_,hr _ (S.mem i) (S.inHull i r hi).hull,S.inHull i r hi⟩

private theorem common (j : H.Joint p x y) (hx : H.Crown x) :
    ∃ β, ∀ a ∈ p, (H.tok x a).nu (H.tok y a) = β := by
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp j.pair
  refine ⟨(H.tok x b).nu (H.tok y b),fun c hc => ?_⟩
  have hb : b ∈ ({a,b} : Palette) := by simp
  rcases Finset.mem_insert.mp hc with rfl|h
  · exact live_compare hx ne
      (H.at_tok (j.left.subset hc)) (H.at_tok (j.left.subset hb))
      (H.at_tok (j.right.subset hc)) (H.at_tok (j.right.subset hb)) j.left j.right
  · rw [Finset.mem_singleton.mp h]

private theorem dot (j : H.Joint p x y) (hx : H.Crown x)
    (ht : ∀ a ∈ p, H.Tangent x a t)
    (b : ∀ a ∈ p, (H.tok x a).nu (H.tok y a) = β) :
    β = true ∧ 0 < ⟪ray t,y-x⟫ ∨ β = false ∧ ⟪ray t,y-x⟫ < 0 := by
  have weak : ∀ᶠ r in 𝓝 t, (β = true → 0 ≤ ⟪ray r,y-x⟫) ∧
      (β = false → 0 ≤ ⟪ray r,-(y-x)⟫) := by
    apply (j.covered hx ht).mono
    rintro r ⟨a,ha,hh⟩
    have l := H.at_tok (j.left.subset ha)
    have u := H.at_tok (j.right.subset ha)
    rw [← b a ha, inner_neg_right, neg_nonneg]
    rcases hx.signed ⟨j.unit,l.mem,u.mem⟩ with h|h
    · rw [l.sign_near u h]; exact ⟨fun _ => h.dot hh, by simp⟩
    · rw [l.sign_far u h]; exact ⟨by simp, fun _ => h.dot hh⟩
  have n : ‖y-x‖ = 1 := by rw [← dist_eq_norm, j.symm.unit]
  cases β
  · have pos := dot_pos (by rwa [norm_neg]) (weak.mono fun _ h => h.2 rfl)
    rw [inner_neg_right, Left.neg_pos_iff] at pos
    exact .inr ⟨rfl,pos⟩
  · exact .inl ⟨rfl,dot_pos n (weak.mono fun _ h => h.1 rfl)⟩

/-- Moving the first end off its crown gives a strict correction in the
desired direction for all nearby pairs. -/
private theorem correction (j : H.Joint p x y) (hx : H.Crown x)
    (b : ∀ a ∈ p, (H.tok x a).nu (H.tok y a) = β) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), z.1 ≠ x → p ⊆ H.M z.1 →
      (β = true ∧ dist z.1 z.2 < dist x z.2) ∨ (β = false ∧ dist x z.2 < dist z.1 z.2) := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨z,hz,h⟩ := frequently_iff_seq_forall.mp h
  simp only [Classical.not_imp] at h
  have n (i) : NormedSpace.normalize ((z i).1 - x) ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact NormedSpace.norm_normalize (sub_ne_zero.mpr (h i).1)
  obtain ⟨w,hw,φ,hφ,hw'⟩ := (isCompact_sphere ..).tendsto_subseq n
  rw [Metric.mem_sphere, dist_zero_right] at hw
  obtain ⟨t,rfl⟩ := exists_ray_eq hw
  have tend := hz.comp hφ.tendsto_atTop
  rw [nhds_prod_eq] at tend
  have hf : Tendsto (fun i => (z (φ i)).1) atTop (beam x t) :=
    tendsto_beam_iff.mpr ⟨tend.fst,hw'⟩
  have ht : ∀ a ∈ p, H.Tangent x a t := fun a ha => hf.frequently
    ((Eventually.of_forall fun i => H.mem_M.mp ((h (φ i)).2.1 ha)).frequently)
  obtain ⟨i,d,d'⟩ := (dist_compare hf tend.snd).exists
  exact (h (φ i)).2.2 ((j.dot hx ht b).imp
    (fun q => ⟨q.1,d q.2⟩) (fun q => ⟨q.1,d' q.2⟩))

private theorem crown (j : H.Joint p x y) (hx : H.Crown x) : LocalBit H p x y := by
  obtain ⟨β,b⟩ := j.common hx
  have ev : ∀ᶠ w in 𝓝 y, ∀ a ∈ p, ∀ u : H.Token, u.At w a → (H.tok x a).nu u = β := by
    refine p.finite_toSet.eventually_all.mpr fun a ha => ?_
    rw [← b _ ha]
    exact ((H.at_tok (j.left.subset ha)).firm hx).persist (H.at_tok (j.right.subset ha))
  refine ⟨β,?_⟩
  filter_upwards [continuous_snd.continuousAt.eventually ev,j.correction hx b]
    with z fix move hl _ a ha s u hs hu
  have m := H.at_tok (j.left.subset ha)
  have e := fix a ha u hu
  by_cases h : z.1 = x
  · rw [h] at hs
    exact hs.tok_eq ▸ e
  rcases move h hl with ⟨rfl,d⟩|⟨rfl,d⟩
  · exact hs.near hu (d.trans_le (near_le e m.loc hu.loc))
  · exact hs.far hu ((far_ge e (m.col.trans hu.col.symm) m.loc hu.loc).trans_lt d)

/-- Live realizations: comparisons agree in the two colors and are locally constant,
away from exceptional joints. -/
theorem common_bit (hp : p.card = 2) (hx : H.Live x p) (hy : H.Live y p)
    (he : ¬ H.Exceptional p x y) :
    ∃ β, ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), p ⊆ H.M z.1 → p ⊆ H.M z.2 →
      ∀ a ∈ p, ∀ s u : H.Token, s.At z.1 a → u.At z.2 a → s.nu u = β := by
  by_cases d : dist x y = 1
  · have j : H.Joint p x y := ⟨hp,d,hx,hy⟩
    by_cases cx : H.Crown x
    · exact j.crown cx
    by_cases cy : H.Crown y
    · exact (j.symm.crown cy).symm
    exact j.away cx cy he
  · exact off_unit d

end Joint
end OAI.Geometry.PlaneColoring.Cover
