module

public import OAI.NumberTheory.Langlands.BlochKato.Square.ForkPieces
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Bottom profile criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G ι S} {P : Post G ι} {x : Cut S} {f : Age G}

open Set _root_.Filter TimeGroup Topology

/-- Horizontal age tests at shallow vertical strips. -/
def Bottom (A : Slots G ι S) (P : Post G ι) (x : Cut S) (f : Age G) : Prop :=
  Probes f (fun s t => ∀ j, P.tile A j s t ≤ x)

namespace Bottom

theorem mono (k : Bottom A P x f) {y} (h : x ≤ y) : Bottom A P y f :=
  Probes.imp k (fun _ _ p j => (p j).trans h)

theorem triangle (A : Slots G ι S) (P : Post G ι) (f) :
    Bottom A P (P.triAge A f) f :=
  (probes_active f).imp fun _ _ p j => P.tile_le_triAge _ j p

theorem inf (k : Bottom A P x f) {y} (hy : Bottom A P y f) :
    Bottom A P (x ⊓ y) f :=
  (Probes.and k hy).imp fun _ _ p j => le_inf (p.1 j) (p.2 j)

theorem sup (k : Bottom A P x f) {g} (kg : Bottom A P x g) :
    Bottom A P x (f ⊔ g) := Probes.sup k kg

theorem pos (k : Bottom A P x f) : Bottom A P x (f ⊔ 0) :=
  Probes.pos k

private theorem split_len {b m : ℝ} (hm : 0 ≤ m) :
    max b 0 = min (max b 0) m + max (b - m) 0 := by
  rcases le_total b m with h|h
  · rw [min_eq_left (max_le h hm),max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [max_eq_left (hm.trans h),min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring

private theorem count (h : A.Seams) {r s : Profile G}
    {E : Set ι} (he : E.Infinite)
    (hx : (P.box A).Has x)
    (pack : ∀ j ∈ E, P.panel A true (.single j s) (.single j r) ≤ x)
    (n : ℕ) (hn : P.w true ≤ n*s.mass) :
    max (P.w true) 0 * min (max (P.w false) 0) r.mass ≤ (P.box A).size x := by
  induction n generalizing P x E with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    rw [max_eq_right hn,zero_mul]
    exact hx.size_nonneg
  | succ n ih =>
    obtain ⟨j,hj⟩ := he.nonempty
    let U : MP G ι := .single j s
    let F : Packets G ι := Pi.single true U
    let a := P.proj A F
    have ha := P.epic_proj h F
    have wt : (P.cut F).w true = P.w true - s.mass := by
      simp [Post.w_cut,weight,F,U]
    have wf : (P.cut F).w false = P.w false := by
      simp [Post.w_cut,weight,F,U]
    have k : ∀ k ∈ E \ {j}, (P.cut F).panel A true (.single k s) (.single k r) ≤ a.image x := by
      rintro k ⟨ke,kn⟩
      rw [← P.panel_proj h true (epoch_add_sup U (j := k)
        (Finsupp.single_eq_of_ne kn) s)]
      exact Cut.image_mono_right (pack k ke)
    have recu := ih (he.sdiff (finite_singleton j)) (ha.rel.has_image x) k
      (by rw [wt]; rw [Nat.cast_succ] at hn; linarith)
    rw [wt,wf,ha.hom.size_image hx,P.ker_proj,P.kernel_single h] at recu
    rw [split_len s.mass_nonneg,add_mul]
    apply add_le_of_le_sub_right
    have mh : P.panel A true (.single j s) (.single j r) ≤ x ⊓ P.slot A true U :=
      le_inf (pack j hj) (by rw [P.panel_eq h]; exact inf_le_left)
    apply le_trans _ (le_sub_comm.mp recu)
    apply le_trans _ ((P.box A).size_mono mh)
    rw [P.size_panel h, MP.mass_single, MP.mass_single]
    exact le_rfl

variable [Infinite ι]

private theorem pack (h : A.Seams) (B : StripPack G) (t : Strip G)
    (hx : (P.box A).Has x)
    (tiles : ∀ i j, P.tile A j (B.strip i) t ≤ x) :
    max (P.w true) 0 * min (max (P.w false) 0) B.profile.mass ≤ (P.box A).size x := by
  have p := t.mass_pos
  obtain ⟨n,hn⟩ := exists_nat_gt (P.w true / t.profile.mass)
  refine count h infinite_univ hx (s := t.profile) (fun j _ => ?_) n
    ((div_lt_iff₀ p).mp hn).le
  rw [P.panel_comm, B.profile_eq_sup]
  refine Finset.sup_induction (p := fun r => P.panel A false
    (.single j r) (.single j t.profile) ≤ x) ?_ ?_ ?_
  · rw [show (⊥ : Profile G) = 0 from rfl, Finsupp.single_zero,P.panel_zero h]
    exact hx.1
  · intro a ha b hb
    rw [MP.single_sup,P.panel_sup h]
    exact sup_le ha hb
  · intro i _
    rw [P.panel_comm]
    exact tiles i j

variable [T2Space G] [SecondCountableTopology G]

private theorem lower_profile (h : A.Seams)
    (k : Bottom A P x f) (hx : (P.box A).Has x)
    (r : Profile G) (hr : ∀ z, r z ≤ max (f z) 0) :
    max (P.w true) 0 * min (max (P.w false) 0) r.mass ≤ (P.box A).size x := by
  let T (c : Cell G) (d : ℝ) := ∀ hd : 0 < d, ∀ᶠ t in thin 1,
    ∀ j, P.tile A j ⟨c,d,hd⟩ t ≤ x
  have m : ∀ᵐ z ∂kappa G, ∀ d, 0 < d → d < r z → ∃ U ∈ 𝓝 z,
      ∀ c : Cell G, closure c.set ⊆ U → T c d := by
    unfold Bottom Probes at k
    filter_upwards [k] with z hz
    intro d hd ed
    rw [← Cell.eventually_near]
    exact (hz d hd ((lt_max_iff.mp (ed.trans_le (hr z))).resolve_right hd.asymm)).mono
      fun _ H _ => H
  have M : Tendsto (fun ε : ℝ => r.mass - ε) (𝓝[>] 0) (𝓝 r.mass) := by
    simpa using (tendsto_const_nhds (x := r.mass)).sub
      (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  apply le_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.min M))
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨B,ht,mass⟩ := StripPack.exists_lower_sum r T m he
  have ev : ∀ᶠ t in thin 1, ∀ i j, P.tile A j (B.strip i) t ≤ x :=
    eventually_all.mpr fun i => ht i (B.strip i).pos
  obtain ⟨t,kt⟩ := ev.exists
  exact (mul_le_mul_of_nonneg_left (min_le_min le_rfl mass.le)
    (le_max_right ..)).trans (pack h B t hx kt)

variable {M : Age.Score G}

theorem lower (h : Payload A M)
    (k : Bottom A P x f) (hx : (P.box A).Has x) (hf : 0 ≤ f) :
    max (P.w true) 0 * min (max (P.w false) 0) (Age.H f) ≤ (P.box A).size x := by
  apply le_of_tendsto' (tendsto_const_nhds.mul (tendsto_const_nhds.min
    (h.sound.converges_trunc f).tendsto_H))
  intro n
  rw [← Age.mass_toProfile (f.compact_trunc n) (Payload.trunc_nonneg hf _)]
  refine lower_profile h.toSeams k hx _ fun z => ?_
  rw [trunc_profile_apply]
  split
  · exact le_rfl
  · exact le_max_right ..

/-- Bottom probes bound the defect independently of vertical width. -/
theorem gap (h : Payload A M) (hp : P.Pos)
    (k : Bottom A P x f) (hx : (P.box A).Has x) (hf : 0 ≤ f) :
    (P.triAge A f).gap x ≤ P.w false * Age.V f + M.Q f := by
  have t := lower h ((triangle A P f).inf k) ((P.has_triAge ..).inf hx) hf
  rw [max_eq_left (hp true).le,max_eq_left (hp false).le,mul_comm] at t
  rw [(P.box A).gap_eq_size_sub_size]
  linarith [h.triAge_asym P hf hp]

end Bottom

variable [Uncountable ι] [T2Space G]

/-- Test via larger widths with bounded defect. -/
theorem triAge_le_of_fork (h : A.Seams) (hx : (P.box A).lo ≤ x) (C : ℝ)
    (enlarge : ∀ b : ℝ, ∃ (Q : Post G ι) (y : Cut S),
      Q.w false = P.w false ∧ b ≤ Q.w true ∧ Fork A P x Q y ∧
      (Q.triAge A f).gap y ≤ C) :
    P.triAge A f ≤ x := by
  by_contra bad
  obtain ⟨c,hc,b,m⟩ := Growing.triAge h hx bad
  obtain ⟨Q,y,e,k,j,t⟩ := enlarge (max b (C/c+1))
  rw [max_le_iff] at k
  have g := (m Q y k.1 e j).trans t
  rw [mul_comm, ← le_div_iff₀ hc] at g
  linarith

/-- Test via bottom probes at larger widths. -/
theorem triAge_le_of_bottom [SecondCountableTopology G] {M : Age.Score G}
    (h : Payload A M) (hx : (P.box A).lo ≤ x)
    (enlarge : ∀ b : ℝ, ∃ (Q : Post G ι) (y : Cut S),
      Q.w false = P.w false ∧ b ≤ Q.w true ∧ Fork A P x Q y ∧
      Q.Pos ∧ (Q.box A).Has y ∧ Bottom A Q y f) :
    P.triAge A f ≤ x := by
  refine triAge_le_of_fork h.toSeams hx (P.w false * Age.V (f ⊔ 0) + M.Q (f ⊔ 0)) ?_
  intro b
  obtain ⟨Q,y,e,k,j,pos,hy,t⟩ := enlarge b
  have g := Bottom.gap h pos t.pos hy le_sup_right
  rw [e,Q.triAge_pos] at g
  exact ⟨Q,y,e,k,j,g⟩

end OAI.NumberTheory.Langlands.BlochKato.Square
