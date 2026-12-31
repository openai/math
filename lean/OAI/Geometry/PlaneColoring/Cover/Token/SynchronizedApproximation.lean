module

public import OAI.Geometry.PlaneColoring.Cover.Token.PrescriptionExtension

/-!
# Construct the synchronized approximation on original tokens
-/

public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

namespace Token

variable (H : Cover) (F : Color → Color → Set (ℂ × ℂ)) (δ : ℝ)

structure Approx where
  b : H.Token → H.Token → Bool
  lc : IsLocallyConstant (uncurry b)
  symm : ∀ s t, b s t = b t s
  color : ∀ ⦃s t⦄, b s t = true → s.color = t.color
  firm : ∀ ⦃s t : H.Token⦄, s.Firm → b s t = s.nu t
  tolerance : ∀ ⦃s t : H.Token⦄ ⦃x y⦄, x ∈ s.locus → y ∈ t.locus →
    s.color = t.color → min δ 1 ≤ |dist x y - 1| → b s t = s.nu t
  agree : ∀ ⦃a b' : Color⦄ ⦃x y⦄, a ≠ b' → H.Live x {a,b'} → H.Live y {a,b'} →
    (x,y) ∈ F a b' → ∃ β, ∀ c ∈ ({a,b'} : Palette), ∀ s u : H.Token,
      s.At x c → u.At y c → b s u = β

variable {H F δ} {s t : H.Token} {x y : ℂ}

theorem Approx.diag (g : Approx H F δ) (s) : g.b s s = true := by
  obtain ⟨x,hx⟩ := s.nonempty
  exact (g.tolerance hx hx rfl (by simp)).trans (nu_diag s)

theorem Approx.far (g : Approx H F δ) (d : 0 < δ) (hc : s.color = t.color)
    (h : g.b s t = false) (hx : x ∈ s.locus) (hy : y ∈ t.locus) :
    1 - δ ≤ dist x y := by
  by_contra! lt
  rw [g.tolerance hx hy hc ((min_le_left ..).trans ((neg_le_abs _).trans' (by linarith)))] at h
  linarith [far_ge h hc hx hy]

theorem Approx.near (g : Approx H F δ) (d : 0 < δ) (h : g.b s t = true)
    (hx : x ∈ s.locus) (hy : y ∈ t.locus) :
    dist x y ≤ 1 + δ := by
  by_contra! lt
  rw [g.tolerance hx hy (g.color h) ((min_le_left ..).trans ((le_abs_self _).trans' (by linarith)))] at h
  linarith [near_le h hx hy]

theorem Approx.row (g : Approx H F δ) (d : 0 < δ) : IsLocallyConstant g.b := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
  obtain ⟨J,hJ,ev⟩ := bounds s
  obtain ⟨r,hr⟩ := hJ.isBounded.subset_closedBall 0
  let K := {t : H.Token | ∃ y ∈ Metric.closedBall 0 (1+δ+r), y ∈ t.locus}
  have v : ∀ᶠ u in 𝓝 s, ∀ t ∉ K, g.b u t = false := by
    filter_upwards [ev] with u hu t h
    obtain ⟨x,hx⟩ := u.nonempty
    obtain ⟨y,hy⟩ := t.nonempty
    exact Bool.eq_false_iff.mpr fun e => h ⟨y,(dist_triangle y x 0).trans
      (add_le_add ((dist_comm ..).trans_le (g.near d e hx hy)) (hr (hu _ hx))),hy⟩
  have ho : IsOpen {p : H.Token × H.Token | g.b p.1 p.2 = g.b s p.2} :=
    g.lc.prodMk (g.lc.comp_continuous (continuous_const.prodMk continuous_snd)) {p | p.1 = p.2}
  have hK : IsCompact K := compact_over (isCompact_closedBall ..)
  obtain ⟨_,_,o,-,m,k,h⟩ := generalized_tube_lemma (isCompact_singleton (x := s)) hK ho
    (by rintro ⟨u,t⟩ ⟨(rfl : u = s),-⟩; rfl)
  filter_upwards [v,o.mem_nhds (m rfl)] with u vu hu
  funext t
  by_cases b : t ∈ K
  · exact h (mk_mem_prod hu (k b))
  · exact (vu t b).trans (v.self_of_nhds t b).symm

variable (H F δ) [H.Good] [H.HasParity] [H.Knots]

theorem exists_approx (d : 0 < δ) (hc : ∀ a b, IsClosed (F a b))
    (h : ∀ ⦃a b x y⦄, H.Exceptional {a,b} x y → (x,y) ∉ F a b) :
    Nonempty (Approx H F δ) := by
  -- Distance prescriptions.
  let D := {z : ℂ × ℂ | min δ 1 ≤ |dist z.1 z.2 - 1|}
  have f : Continuous (fun z : ℂ × ℂ => dist z.1 z.2) := continuous_fst.dist continuous_snd
  have distOK : Valid (⋃ a, capture H a D) := by
    refine Valid.iUnion fun a =>
      valid_capture (isClosed_le continuous_const (f.sub continuous_const).abs) fun z m => ?_
    have lt := (lt_min d one_pos).trans_le m
    rcases (sub_ne_zero.mp (abs_pos.mp lt)).lt_or_gt with lt|lt
    · exact ⟨true,(f.continuousAt.eventually_lt_const lt).mono fun _ l _ _ _ x y => x.near y l⟩
    · exact ⟨false,(f.continuousAt.eventually_const_lt lt).mono fun _ l _ _ _ x y => x.far y l⟩
  -- Common bit prescriptions.
  let L a b := F a b ∩ {z | H.Live z.1 {a,b} ∧ H.Live z.2 {a,b}}
  have bitsOK : Valid (⋃ a, ⋃ b, ⋃ (_ : a ≠ b), ⋃ c ∈ ({a,b} : Palette), capture H c (L a b)) := by
    refine Valid.iUnion fun a => Valid.iUnion fun b => Valid.iUnion fun ne =>
      Valid.iUnion fun c => Valid.iUnion fun m => valid_capture
        ((hc a b).inter ((H.isClosed_live _).prod (H.isClosed_live _))) ?_
    rintro ⟨x,y⟩ ⟨pin,hx,hy⟩
    obtain ⟨β,ev⟩ := Joint.common_bit (Finset.card_pair ne) hx hy (fun e => h e pin)
    exact ⟨β,ev.mono fun _ e hz => e hz.2.1.subset hz.2.2.subset _ m⟩
  obtain ⟨g,lc,symm,ext⟩ := ((valid_cross.union valid_firm).union (distOK.union bitsOK)).extend
  exact ⟨{
    b := g, lc := lc, symm := symm
    color := fun _ _ m => by
      by_contra n
      exact n (nu_color ((ext (.inl (.inl n))).symm.trans m))
    firm := fun _ _ m => ext (.inl (.inr m))
    tolerance := fun {s t x y} l r hc m =>
      ext (.inr (.inl (mem_iUnion.mpr ⟨_,(x,y),m,at_loc l,⟨r,hc.symm⟩⟩)))
    agree := fun {a b x y} ne hx hy pin => by
      obtain ⟨β,ev⟩ := Joint.common_bit (Finset.card_pair ne) hx hy (fun e => h e pin)
      refine ⟨β, fun c m s u l r => (ext (.inr (.inr ?_))).trans
        (ev.self_of_nhds hx.subset hy.subset _ m _ _ l r)⟩
      exact mem_iUnion₂.mpr ⟨a,b, mem_iUnion.mpr ⟨ne,
        mem_iUnion₂.mpr ⟨c,m,(x,y),⟨pin,hx,hy⟩,l,r⟩⟩⟩
  }⟩

end Token
end OAI.Geometry.PlaneColoring.Cover
