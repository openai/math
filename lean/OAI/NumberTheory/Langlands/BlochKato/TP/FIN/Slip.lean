module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Rig
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Traces.Trace
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt

/-!
# Coupons for half cuts

No bound by a fixed blanket support is needed for this loss:
after choosing one sparse receipt (and dominating it by a hole
profile), cap fog records the loss only at its own tuning place.
Hence we may simply pay one sparse receipt for each pair of halves.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Type} [Ring R] {J : Finset ℕ}

private lemma sparse (rc : Pixel.ReceiptAPI K)
    {i j : ℕ} (ne : i ≠ j) {p q : Seam K}
    (ap : 0 ≤ p) (bp : 0 ≤ q) (ac : HasCompactSupport p) (bc : HasCompactSupport q)
    (disj : ∀ z, p z = 0 ∨ q z = 0) :
    ∃ f, 0 ≤ f ∧ ∀ (F G : Fabric R (Paint K)), F.Elite → F.Traces G →
      G.Monic {seam i j p} (seam i j q) ∧
      G.Guard {seam i j p, seam i j q} (drip K j f) := by
  obtain ⟨t,_,g⟩ := rc.sparse ne ap (Seam.exists_box ac) bp (Seam.exists_box bc) disj
  obtain ⟨u,tu⟩ := jet_cofinal t
  refine ⟨u ⊔ 0,le_sup_right,fun F G el tr => ?_⟩
  have m := el.disjoint ne bp ap bc ac (fun z => (disj z).symm)
  have n := el.disjoint ne ap bp ac bc disj
  have bg := tr.split_mark ne ap ac m (el.guard (seam_nonneg ap) (seam_nonneg bp) n g)

  refine ⟨tr.monic (seam_nonneg ap) m, drip_nonneg K j le_sup_right,fun d => ?_⟩
  exact (bg.le d).trans (G.den_mono _ <| add_le_add le_rfl <|
    (tack K j).monotone' (tu.trans <| jet_mono le_sup_left))

private lemma pay (rc : Pixel.ReceiptAPI K) (e : Edge J)
    {w l r m : Win} (s : w.Split l r m) :
    ∃ f, 0 ≤ f ∧ ∀ (F G : Fabric R (Paint K)), F.BasicWeft → F.Elite → F.Traces G →
      ∀ (u : Tuner) (a : ℝ), 0 ≤ a →
        let h := u.trig K e.x a
        ∃ B, Coupon G {h, e.cut K w} {h,e.cut K l} {h,e.cut K r} B (drip K e.x f) := by
  let p := l.diff m s.le_l
  let q := r.diff m s.le_r
  have disj (t : ℝ) : p t = 0 ∨ q t = 0 := by
    change l t - m t = 0 ∨ r t - m t = 0
    rcases le_total (l t) (r t) with h|h <;> simp [s.meet,h]
  have ne := e.val_ne.symm
  obtain ⟨f,n,b⟩ := sparse (R := R) rc ne (p.run_nonneg K) (q.run_nonneg K)
    (p.run_compact K) (q.run_compact K) (fun z => disj _)
  refine ⟨f,n,fun F G we el tr u a an => ?_⟩
  intro h
  rw [Set.pair_comm h _,Set.pair_comm h _,Set.pair_comm h _]
  simp only [Edge.cut,side_root]

  have hn : 0 ≤ h := map_nonneg _ an
  have mono : G.Monic {h} (seam e.y e.x (m.run K)) :=
    tr.monic hn (we.monic (.seam_mark ne (m.run_nonneg K)
      (mark_nonneg.mp hn) (m.run_compact K)))
  obtain ⟨b₁,b₂⟩ := b F G el tr
  refine ⟨_,Coupon.blend mono
    (seam_mono _ _ (Win.run_mono _ s.le_l))
    (seam_mono _ _ (Win.run_mono _ s.le_r))
    ?_ (by rw [←map_sub, ←map_sub]; exact b₁)
    (by rw [←map_sub, ←map_sub]; exact b₂)⟩
  rw [eq_sub_iff_add_eq, ←map_add, ←map_add]
  congr 1
  apply Seam.ext
  intro z
  change w _ + m _ = l _ + r _
  rw [s.top,s.meet,max_add_min]

variable {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

lemma Bench.slip (rc : Pixel.ReceiptAPI K) (Q : Bench A p I)
    (patch : ∀ x B C m, ∃ F : Fabric A.E.R (Paint K),
      F.BasicWeft ∧ F.Elite ∧ F.Traces ((Q.tier.patch x B C).F m)) :
    ∃ l, Q.Slip l := by
  have h (e : Edge Q.J) := pay (R := A.E.R) rc e (Q.b.pane_split e).choose_spec
  choose f n cp using h
  choose l hl using fun e => (f e).finite_range.bddAbove
  obtain ⟨j,hj⟩ := (Set.finite_range l).bddAbove
  refine ⟨j,fun e => ⟨f e,n e,fun v => (hl e ⟨v,rfl⟩).trans (hj ⟨e,rfl⟩),?_⟩⟩
  intro u r hr m
  obtain ⟨F,hF,el,tr⟩ := patch e.x Q.b.B Q.b.C m
  exact cp e F _ hF el tr u r hr


omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
/-- The other triangle condition transferred from scalar comparisons. -/
lemma crop_per_layer {F G : Fabric R (Paint K)} (t : F.Traces G) {X Y : Fan}
    (h : ∀ d, F.To (Y.cut K) d (X.cut K) d) :
    G.Covers (Y.cut K) (X.cut K) := by
  have f : F.Covers (Y.cut K) (X.cut K) := fun d => (h d).2
  exact .ofGuards fun c i n => t.forest (fan_loom K X).forest
    (f.guard (F.guard_mem i n))

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
