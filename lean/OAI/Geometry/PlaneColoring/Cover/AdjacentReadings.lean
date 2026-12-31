module

public import OAI.Geometry.PlaneColoring.Cover.LocallyFiniteCrowns
public import OAI.Geometry.PlaneColoring.Cover.SectorFreedom

/-!
# Eliminating an adjacent reading
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

namespace Eliminate

open Freedom

/-- A flank for the repainting: b will be erased in favor of a near y;
near x we'll use a's other neighbor v. -/
structure Flank (H : Cover) (x : ℂ) (a b v : Color) : Prop where
  edge : H.Edge x a b
  other : H.Edge x a v
  ne : b ≠ v
  blocked : ∀ c ∈ H.M x, c ≠ a → c ≠ b → c ≠ v → H.Blocker x {a,c}

private def safe (H : Cover) (v : Color) : Set ℂ :=
  {p | ∀ z, dist p z = 1 → v ∉ H.M z}

private lemma safe_open (H : Cover) (v : Color) : IsOpen (safe H v) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  exact (H.eventually_no_contact (fun ⟨_,hd,hm⟩ => hp _ hd hm)).mono
    fun _ h z hd hm => h z (H.mem_M.mp hm) hd

variable {v : Color} [H.Good] [H.HasParity]

-- If there's a threatening direction t, it can only be inside v's sector.
private lemma threat (h : H.Crown x) (hf : Flank H x a b v)
    (hta : H.Tangent x a t) (ha : ¬ H.ThroughHull x a t) (hb : ¬ H.ThroughHull x b t) :
    safe H v ∈ beam x t := by
  have aux {c} (hc : c ∈ H.M x) (ht : H.ThroughHull x c t) : c = v := by
    by_contra hv
    have hbl := hf.blocked c hc (by rintro rfl; exact ha ht) (by rintro rfl; exact hb ht) hv
    exact hbl.hull_disjoint (h.solid hta.mem).through (h.solid hc).through hta.hull ht.hull
  obtain ⟨S⟩ := h.exists_sectors
  obtain ⟨i,hi⟩ := S.cover t
  obtain rfl := aux (S.mem i) (S.inHull i _ hi)
  apply S.free
  constructor
  · apply lt_of_le_of_ne hi.1
    rintro rfl
    have hlt := (S.edge (i-1)).ne
    rw [sub_add_cancel] at hlt
    apply hlt
    apply aux (S.mem _)
    apply S.inHull
    rw [sub_add_cancel]
    exact right_mem_Icc.mpr (S.ang_mono (by omega)).le
  · apply lt_of_le_of_ne hi.2
    rintro rfl
    apply (S.edge i).ne.symm
    apply aux (S.mem _)
    exact S.inHull _ _ (left_mem_Icc.mpr (S.ang_mono (lt_add_one _)).le)

private lemma patch_safe (h : H.Crown x) (hf : Flank H x a b v)
    (ha : H.Contact x y a) (hb : H.Contact x y b)
    (uniq : ∀ z, dist y z = 1 → a ∈ H.M z → z = x)
    (dot : ∀ t, H.Tangent x a t → ⟪ray t,y-x⟫_ℝ ≠ 0)
    {A : Set ℂ} (hA : A ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 y, ∀ p, q ∈ interior (H b) → dist q p = 1 → p ∈ H a → p ∈ A ∩ safe H v := by
  by_contra! hn
  obtain ⟨u,f,hg,hbad⟩ := lift_pair hn
  have hd := hbad.mono fun _ h => h.2.1
  have hm := hbad.mono fun _ h => h.2.2.1
  have hx : Tendsto f u (𝓝 x) := by
    obtain ⟨z,hz,ht⟩ := neighbor hg hd
    rwa [uniq z hz (H.mem_M.mpr ((H.closed a).mem_of_tendsto ht hm))] at ht
  have hne : ∀ᶠ q in u, f q ≠ x := by
    filter_upwards [hbad] with q hq he
    exact H.interior_dist_ne hq.1 (H.mem_M.mp hb.2.1) (by rw [← he]; exact hq.2.1)
  obtain ⟨t,ht⟩ := direction hx hne
  have hta : H.Tangent x a t := ht.frequently hm.frequently
  obtain ⟨hn,hf'⟩ := clash ht hg (hd.mono fun _ hd => (dist_comm ..).trans hd)
    (hbad.mono fun _ h => H.mem_M.mpr (interior_subset h.1))
  suffices safe H v ∈ beam x t by
    obtain ⟨_,hb,hmem⟩ := (hbad.and (show ∀ᶠ z in u, f z ∈ A ∩ safe H v from
      inter_mem (hx hA) (ht this))).exists
    exact hb.2.2.2 hmem
  obtain ⟨_,hs⟩ := h.seam hf.edge
  obtain ⟨s,hsa,hsb⟩ := hs.tangent
  have hne := dot t hta
  rcases lt_or_gt_of_ne (dot s hsa.tangent) with hneg|hpos
  · have ha := ha.far hsa hneg
    have hb := hb.far hsb hneg
    exact threat h hf hta (fun ht => hne (le_antisymm (ha.dot ht) (hf' hb)))
      (fun ht => hne (le_antisymm (hb.dot ht) (hf' hb)))
  · have ha := ha.near hsa hpos
    have hb := hb.near hsb hpos
    exact threat h hf hta (fun ht => hne (le_antisymm (hn hb) (ha.dot ht)))
      (fun ht => hne (le_antisymm (hn hb) (hb.dot ht)))

private lemma impossible (h5 : (H.M x).card = 5) (hf : Flank H x a b v)
    (ha : H.Contact x y a) (hb : H.Contact x y b)
    (uniq : ∀ z, dist y z = 1 → a ∈ H.M z → z = x)
    (dot : ∀ t, H.Tangent x a t → ⟪ray t,y-x⟫_ℝ ≠ 0)
    (q : ℚ) (e : y = x + ray q) : False := by
  have h : H.Crown x := .inr h5
  let disk (z : ℂ) := Metric.ball z (1/2)
  let U := {z ∈ disk x | z ≠ x → (H.M z).card ≤ 3}
  have hd z : disk z ∈ 𝓝 z := Metric.ball_mem_nhds z (half_pos zero_lt_one)
  have hu : U ∈ 𝓝 x := inter_mem (hd _) (eventually_nhdsWithin_iff.mp h.punctured)
  have hbd : Bornology.IsBounded (disk x ∪ disk y) :=
    Metric.isBounded_ball.union Metric.isBounded_ball
  obtain ⟨V,oV,mV,init,persist⟩ := H.paint_tube (Good.persistence_ray H q hu hbd.closure)

  -- We want to repaint b to a near y. Prepare by painting v near x, where safe.
  let N := disk x ∩ V v
  have hN : N ∈ 𝓝 x := inter_mem (hd x) ((oV v).mem_nhds (mV v (H.mem_M.mp hf.other.right)))
  let P := N ∩ safe H v
  obtain ⟨K,r,k⟩ := init.repaint v P
    ((Metric.isOpen_ball.inter (oV v)).inter (safe_open H v))
    (fun _ hp => ⟨.inl hp.1.1, hp.1.2⟩)
    (fun _ hp _ hp' => (half_disk hp.1.1 hp'.1.1).ne)
    (fun _ hp z hz he => hp.2 z he (H.mem_M.mpr (interior_subset hz)))

  -- After that patch, the second is safe by patch_safe.
  obtain ⟨L,hL,oL,yL⟩ := mem_nhds_iff.mp (inter_mem
    (inter_mem (hd y) ((oV a).mem_nhds (mV a (H.mem_M.mp ha.2.2))))
    (patch_safe h hf ha hb uniq dot hN))
  let Q := L ∩ interior (K b)
  have sub : Q ⊆ disk y := fun _ hw => (hL hw.1).1.1
  have hs : ∀ w ∈ Q, ∀ p ∈ interior (K a), dist w p ≠ 1 := by
    intro w hw p hp he
    have ne := hf.other.ne
    have hP : p ∈ P := (hL hw.1).2 p (interior_mono (r.shrink hf.ne) hw.2)
      he (r.shrink ne (interior_subset hp))
    exact ne (K.unique hp (r.filled hP))
  obtain ⟨G,r',g⟩ := k.repaint a Q (oL.inter isOpen_interior)
    (fun _ hw => ⟨.inr (sub hw), (hL hw.1).1.2⟩)
    (fun _ hw _ hw' => (half_disk (sub hw) (sub hw')).ne) hs

  -- Persistence would have to keep x (else at most 3 colors plus v)
  -- and so also y, but b is gone there.
  obtain ⟨z,hzu,hzx,hzy⟩ := persist G g
  have he : z = x := by
    have dis : Disjoint (disk x) (disk y) :=
      Metric.ball_disjoint_ball (by rw [add_halves,ha.1])
    have off : z ∉ closure Q :=
      disjoint_left.mp ((dis.mono_right sub).closure_right Metric.isOpen_ball) hzu.1
    have inc : H.M x ⊆ insert v (H.M z) := by
      intro c hc
      have hK := (r'.agree z off c).mp (hzx c (H.mem_M.mp hc))
      by_cases he : c = v
      · exact Finset.mem_insert.mpr (.inl he)
      · exact Finset.mem_insert_of_mem (H.mem_M.mpr (r.shrink he hK))
    by_contra hn
    have := (Finset.card_le_card inc).trans (Finset.card_insert_le ..)
    have := hzu.2 hn
    omega
  rw [he,← e] at hzy
  exact r'.erase hf.edge.ne.symm oL subset_rfl (hzy b (H.mem_M.mp hb.2.2)) yL

private lemma forbidden (h5 : (H.M x).card = 5) (hf : Flank H x a b v)
    (h : H.Letter x p) (ha : a ∈ p) (hb : b ∈ p) : False := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hn,hs⟩ := ((mem_closure_iff_frequently.mp (H.no_burst x t)).and_eventually
    ht.eventually).exists
  obtain ⟨_,⟨q,rfl⟩,hq,hd⟩ := ((mem_closure_iff_frequently.mp (Rat.denseRange_cast s)).and_eventually
    (hs.eventually.and ((H.isOpen_no_burst x).eventually_mem hn))).exists
  have hca : H.Contact x (x + ray q) a :=
    ⟨dist_add_ray ..,hf.edge.left,by rwa [hq.eq]⟩
  refine impossible h5 hf hca ⟨hca.1,hf.edge.right,by rwa [hq.eq]⟩ ?_ ?_ q rfl
  · intro z he hm
    have hev : ∀ᶠ t in 𝓝 (q:ℝ), a ∈ H.M (x + ray t) :=
      hq.eventually.mono fun _ hr => by rwa [hr.eq]
    rcases H.arc_radial hev hm he with h|rfl
    · exact h
    exact (Finset.disjoint_left.mp hd hca.2.2 hm).elim
  · intro t ht
    rw [add_sub_cancel_left]
    exact hq.dot_ne ha ht

omit [H.Good] [H.HasParity] in
private lemma Flank.flip (h : Flank H x a b v) : Flank H x a v b :=
  ⟨h.other,h.edge,h.ne.symm,fun _ hc hca hcv hcb => h.blocked _ hc hca hcb hcv⟩

private lemma independent (h5 : (H.M x).card = 5) (C : Circuit H x)
    (h : H.Letter x p) (i) (ha : C.color i ∈ p) (hb : C.color (i+1) ∈ p) : False := by
  have hc := C.n_eq.trans h5
  let good j := C.color j ≠ C.color 0 ∧ C.color (j-2) ≠ C.color 0
  have flank {j} (hj : good j) : Flank H x (C.color j) (C.color (j+1)) (C.color (j-1)) := by
    refine ⟨C.edge _,C.edge_left _,(C.distinct (by omega) (by omega)).symm,?_⟩
    intro c hc' hn hn' hn''
    have hs := (((C.positions j hc').resolve_left hn).resolve_left hn').resolve_left hn''
    by_contra hh
    rcases hs with rfl|rfl
    · exact hj.1 (C.missing _ hh).2.1
    refine hj.2 (C.missing _ ?_).2.1
    rw [sub_add_cancel]
    exact fun hb => hh (Blocker.pair_reverse hb)
  have hg : good i ∨ good (i+1) := by
    simp only [good,Ne,C.eq_iff,hc,Int.modEq_iff_dvd]
    omega
  rcases hg with hg|hg
  · exact forbidden h5 (flank hg) h ha hb
  · exact forbidden h5 (flank hg).flip h hb (by rwa [add_sub_cancel_right])

end Eliminate

theorem Blocker.card [H.Good] [H.HasParity] (h : H.Blocker x p) : p.card = 2 := by
  by_contra hn
  have := h.two_more
  have := h.card_ge
  have := HasParity.card_le H x
  have h5 : (H.M x).card = 5 := by omega
  obtain ⟨C⟩ := (show H.Crown x from .inr h5).circuit
  choose! i hi using (fun a ha => C.mem_iff.mp (h.subset (show a ∈ p from ha)))
  have hc : p.card ≤ (H.M x \ p).card := by
    refine Finset.card_le_card_of_injOn (fun a => C.color (i a + 1)) ?_ ?_
    · intro a ha
      exact Finset.mem_sdiff.mpr ⟨C.mem _,Eliminate.independent h5 C h.letter _ (by rwa [hi a ha])⟩
    · intro a ha b hb he
      have he' : C.color (i a) = C.color (i b) :=
        C.eq_iff.mpr (by simpa using (C.eq_iff.mp he).sub (Int.ModEq.refl 1))
      rwa [hi a ha, hi b hb] at he'
  rw [Finset.card_sdiff_of_subset h.subset] at hc
  omega

end OAI.Geometry.PlaneColoring.Cover
