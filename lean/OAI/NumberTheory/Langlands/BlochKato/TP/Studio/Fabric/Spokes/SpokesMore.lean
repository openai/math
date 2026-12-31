module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes

/-!
# Regularity transport and gauge between models of power coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric.Spokes

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H B : Fabric R D} {K L : Set D} {d e : D} {ι : Type} [Fintype ι]
  (s : F.Spokes G ι)

theorem slot_ext {x y : G.slot K d}
    (h : ∀ i, ((s.pr K i).diag d).f x = ((s.pr K i).diag d).f y) :
    x = y :=
  (s.slot_bij K d).injective (funext h)

theorem pr_up (K) (h : d ≤ e) (i x) :
    ((s.pr K i).diag e).f ((G.up K h).f x) =
      (F.up K h).f (((s.pr K i).diag d).f x) :=
  ((s.pr K i).pre_apply h _ _).trans ((s.pr K i).post_apply _ h _).symm

include s in
theorem blockDen (h : d ≤ e) (b : F.w d ≤ F.den K e) : G.w d ≤ G.den K e := by
  intro x hx
  let z := (G.rf K d).f ⟨x,hx⟩
  refine (G.rf_zero K e ⟨x, G.mono h hx⟩).mp ?_
  rw [← G.up_rf K h ⟨x,hx⟩]
  change (G.up K h).f z = 0
  apply s.slot_ext
  intro i
  rw [s.pr_up, map_zero]
  obtain ⟨u, hu⟩ := F.rf_surj K d (((s.pr K i).diag d).f z)
  rw [← hu, F.up_rf, F.rf_zero]
  exact b u.property

section
include s

theorem go (h : d ≤ e) (a : F.To K d L e) : G.To K d L e :=
  ⟨G.mono h, G.den_le fun _ hc hn =>
   s.blockDen ((sub_le_self d hn).trans h) ((F.le_den hc hn d).trans a.den)⟩

theorem covers (h : F.Covers K L) : G.Covers K L :=
  fun d => (s.go le_rfl (h.to d)).den

theorem «guard» (a : F.Guard K d) : G.Guard K d :=
  ⟨a.nonneg, fun _ => s.blockDen (le_add_of_nonneg_right a.nonneg) (a.le _)⟩

theorem monic (a : F.Monic K d) : G.Monic K d := by
  refine ⟨a.nonneg, fun u x y h => s.slot_ext fun i => a.inj u ?_⟩
  rw [← s.pr_up, ← s.pr_up, h]

theorem reg (a : F.Reg K) : G.Reg K :=
  fun _ hx _ h h' => s.monic (a hx h h')

end

variable (t : F.Spokes H ι) (u : F.Spokes B ι)

/-- Gauge between models, from the second to the first. -/
def gauge (K) : H.Op G K 0 :=
  s.col (t.pr K)

theorem pr_gauge (K i) : (s.pr K i).putL (s.gauge t K) = t.pr K i := s.pr_col _ _

theorem gauge_inl (K i) : (s.gauge t K).putL (t.inl K i) = s.inl K i := by
  apply s.ext_pr
  intro j
  rw [← Op.putL_assoc, s.pr_gauge]
  rcases eq_or_ne j i with rfl|h
  · rw [s.pr_inl, t.pr_inl]
  · rw [s.pr_inl_of_ne _ h, t.pr_inl_of_ne _ h]

theorem gauge_self (K) : s.gauge s K = Op.id G K := s.sum_inl_pr K

theorem gauge_gauge (K) : (s.gauge t K).putL (t.gauge u K) = s.gauge u K := by
  apply s.ext_pr
  intro i
  rw [← Op.putL_assoc, s.pr_gauge, t.pr_gauge, s.pr_gauge]

theorem gauge_back (K) : (s.gauge t K).putL (t.gauge s K) = Op.id G K := by
  rw [gauge_gauge, gauge_self]

theorem gauge_cut (h : K ⊆ L) : (s.gauge t K).cut h = s.gauge t L := by
  rw [Op.cut, gauge, restrict_col _ _ _ (F.covers_subset h)]
  simp only [restrict_pr, gauge]

theorem gauge_restrict (h : G.Covers K L) :
    (s.gauge t K).restrict h = s.gauge t L := by
  rw [← gauge_cut s t (Set.empty_subset K), Op.cut, Op.restrict_restrict]
  exact s.gauge_cut t (Set.empty_subset L)

section
variable {U V : Fabric R D} {κ : Type} [Fintype κ] (w : U.Spokes V κ)

theorem entry_gauge_putL (f : V.Op H K d) :
    s.entry w ((s.gauge t K).putL f) = t.entry w f := by
  apply Matrix.ext
  intro i j
  rw [entry_apply, ← Op.putL_assoc, pr_gauge, entry_apply]

theorem entry_putR_gauge (f : G.Op V K d) :
    w.entry t (f.putR (s.gauge t K)) = w.entry s f := by
  apply Matrix.ext
  intro i j
  rw [entry_apply, ← Op.put_assoc, Op.putR_assoc, Op.putR_zeroFee (s.gauge t K),
    gauge_inl, entry_apply]

theorem gauge_block (M : Matrix ι κ (U.Op F K d)) :
    (s.gauge t K).putL (t.block w M) = s.block w M := by
  apply s.ext_entry w
  rw [entry_gauge_putL, entry_block, entry_block]
  intros; rfl

theorem block_gauge (M : Matrix κ ι (F.Op U K d)) :
    (w.block s M).putR (s.gauge t K) = w.block t M := by
  apply w.ext_entry t
  rw [entry_putR_gauge, entry_block, entry_block]
  intros; rfl

end

end Studio.Fabric.Spokes
end OAI.NumberTheory.Langlands.BlochKato.TP
