module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Supply
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Weight

/-!
Moving one local offer affinely within an apartment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

open Tensor (Format)
variable {ι : Type} [Finite ι]

section

variable (R : Tag N)

private theorem format_pair {I : Type} (y : Option (Book N) → Book N)
    (h : ∀ x, y (some x) = x) :
    (Format.single (y none) (α := I)).prod R.fmt =
      ((Format.single none).prod (R.fmt.map some)).map y := by
  ext z i j
  simp only [Format.prod_eqAt, Format.single_eqAt, Format.map_eqAt]
  refine ⟨?_,?_⟩
  · rintro ⟨h₁,h₂⟩ t ht
    refine ⟨by rintro rfl; exact h₁ ht.symm, ?_⟩
    rintro x rfl
    rw [h] at ht
    exact ht.symm ▸ h₂
  · exact fun e =>
      ⟨fun hz => (e none hz.symm).1 rfl, (e (some z) (h z)).2 z rfl⟩

variable (w : Weight ι) (a : Apt N) (x : ι → Plane)

private theorem centered_token {I : Type} [Finite I]
    (d : I → ℝ) (ds : ι → I → ℝ) (hd : ∀ t, d t = w.bary (fun i => ds i t)) :
    TagPose.Centered (T := .pair (.single (a.site (w.bary x)) d) R)
      w (fun i =>
        let T := Tags.pair (.single (a.site (x i)) (ds i)) R
        ⟨T.fmt,T.score,T.ok⟩) := by
  constructor
  · rintro ⟨t,u⟩
    change d t + R.score u = w.bary (fun i => ds i t + R.score u)
    rw [hd,w.bary_add,w.bary_const]
  · let : Nontrivial N := ⟨a.neg,a.pos,a.ne⟩
    have aux (y : Book N) : ∃ b : Apt N, ∃ z : Plane, b.site z = y := by
      obtain ⟨b,h,_⟩ := Book.exists_apt y y
      exact ⟨b,h⟩
    choose b z he using aux
    let apt (o : Option (Book N)) := o.elim a b
    let pos (i : ι) (o : Option (Book N)) := o.elim (x i) z
    refine ⟨_, (Format.single none).prod (R.fmt.map some), apt, pos, ?_, ?_, ?_⟩
    · exact fun i => (Format.LocalSum.single _ (ds i)).prod (R.ok.map _)
    · exact fun i => format_pair R (fun o => (apt o).site (pos i o)) he
    · refine format_pair R (fun o => (apt o).site (w.bary (fun i => pos i o))) ?_
      intro y
      change (b y).site (w.bary (fun _ => z y)) = y
      rw [w.bary_const, he]

end

variable [Process] [Finite L]
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {T : Stamp c.s p N L}

private theorem quote_pose_le_sup (w : Weight ι)
    (hK : K.Good) (ht : T.Legal K.osc)
    (z : ι → TagPose T.tag) (hz : TagPose.Centered w z) :
    c.frame.quote c.reader K.osc T ≤
      ⨆ i, c.frame.quote c.reader K.osc (T.pose (z i)) := by
  refine Probe.le_iff.mpr fun bg => ?_
  let X i := c.frame.quote c.reader K.osc (T.pose (z i))
  have h : (c.frame.quote c.reader K.osc T).eval bg ≤ w.ebary (fun i => (X i).eval bg) :=
    Frame.damp_convex c.readerLaw _ hK.toValid ht w z w.nonneg w.sum hz bg
  refine h.trans ((w.ebary_mono ?_).trans (w.ebary_const _).le)
  intro i
  exact Probe.eval_mono (le_iSup X i) bg

variable [Helpers]

theorem total_single_bary_le
    (w : Weight ι) (a : Apt N) (x : ι → Plane)
    {I : Type} [Finite I] (v : L → I → c.s.ι → Poly p Var)
    (d : I → ℝ) (ds : ι → I → ℝ) (hd : ∀ t, d t = w.bary (fun i => ds i t))
    (hK : K.Good) (ht : T.Legal K.osc)
    (hv : ∀ l t, K.osc.Legal c.s l (v l t)) :
    total c P K ((Stamp.single (a.site (w.bary x)) d v).pair T) ≤
      ⨆ i, total c P K ((Stamp.single (a.site (x i)) (ds i) v).pair T) := by
  have legal (y b) : (Stamp.single (a.site y) b v).Legal K.osc :=
    ⟨Rack.legal_nil _, hv⟩
  unfold total
  rw [← Probe.mul_iSup]
  gcongr P * ?_
  simp_rw [bill_packet₂ hK (legal _ _) ht]
  refine iSup₂_le fun u hu => ?_
  refine (quote_pose_le_sup w hK ((legal _ _).pair (ht.pair
    (hu.roll_legal hK.legal Stamp.legal_one))) _ (centered_token _ w a x d ds hd)).trans ?_
  exact iSup_mono fun _ => le_iSup₂_of_le u hu le_rfl

theorem total_token_bary_le
    (w : Weight ι) (a : Apt N) (x : ι → Plane) (d : ι → ℝ)
    {v : Waves c.s p L}
    (hK : K.Good) (ht : T.Legal K.osc) (hv : Proper K.osc v) :
    total c P K ((Offer.mk (a.site (w.bary x)) (w.bary d) v).token.pair T) ≤
      ⨆ i, total c P K ((Offer.mk (a.site (x i)) (d i) v).token.pair T) := by
  unfold Offer.token
  dsimp only
  refine total_single_bary_le w a x _ _ _ ?_ hK ht ?_
  · rintro (_|_)
    · exact (w.bary_const 0).symm
    · rfl
  · rintro l (_|_)
    · exact Osc.legal_one
    · exact hv l

theorem Available.bary (w : Weight ι) (a : Apt N) (x : ι → Plane) (d : ι → ℝ)
    {v : Waves c.s p L}
    (h : ∀ i, Available c P K ⟨a.site (x i), d i, v⟩) :
    Available c P K ⟨a.site (w.bary x), w.bary d, v⟩ := by
  have hex : Nonempty ι := by
    by_contra! hempty
    let := Fintype.ofFinite ι
    simpa [finsum_eq_sum_of_fintype] using w.sum
  obtain ⟨i⟩ := hex
  refine .of_token (h i).good (h i).proper fun g H hg hs T ht => ?_
  refine (total_token_bary_le w a x d hg ht (v := v ∘ g) ((h i).context g hg hs).proper).trans ?_
  exact iSup_le fun j => ((h j).context g hg hs).token_le ht

theorem Supply.bary (w : Weight ι) (a : Apt N) (x : ι → Plane) (d : ι → ℝ)
    {Z : Signal p L} (h : ∀ i, Supply c P K (a.site (x i)) Z (d i)) :
    Supply c P K (a.site (w.bary x)) Z (w.bary d) := by
  refine .of_step fun q => ?_
  have eq : (q : ℝ) * w.bary d = w.bary (fun i => (q : ℝ) * d i) :=
    w.bary_map d (LinearMap.lsmul ℝ ℝ (q : ℝ))
  rw [Offer.step,eq]
  exact .bary w a x _ fun i => (h i).step q

variable {x y : Plane} {d e r : ℝ}

theorem Available.interpolate (a : Apt N) {v : Waves c.s p L}
    (h : Available c P K ⟨a.site x, d, v⟩)
    (h' : Available c P K ⟨a.site y, e, v⟩)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Available c P K ⟨a.site ((1-r) • x + r • y), (1-r)*d + r*e, v⟩ := by
  simpa [Weight.pair_bary] using bary (Weight.pair r hr) a
    (fun i => if i then y else x) (fun i => if i then e else d)
    (v := v) (c := c) (P := P) (K := K)
    (by rintro (_|_); exact h; exact h')

theorem Supply.interpolate (a : Apt N) {Z : Signal p L}
    (h : Supply c P K (a.site x) Z d)
    (h' : Supply c P K (a.site y) Z e)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Supply c P K (a.site ((1-r) • x + r • y)) Z ((1-r)*d + r*e) := by
  simpa [Weight.pair_bary] using bary (Weight.pair r hr) a
    (fun i => if i then y else x) (fun i => if i then e else d)
    (Z := Z) (c := c) (P := P) (K := K)
    (by rintro (_|_); exact h; exact h')

variable [Nontrivial N] {s t : ℝ}

theorem Available.vertical_interp {v : Waves c.s p L}
    (h : Available c P K ⟨(0,s), d, v⟩)
    (h' : Available c P K ⟨(0,t), e, v⟩)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Available c P K ⟨(0,(1-r)*s+r*t), (1-r)*d + r*e, v⟩ := by
  obtain ⟨a⟩ : Nonempty (Apt N) := inferInstance
  simpa [Apt.site] using interpolate (x := ⟨0,s⟩) (y := ⟨0,t⟩) a
    (c := c) (P := P) (K := K) (v := v) (d := d) (e := e)
    (by simpa [Apt.site]) (by simpa [Apt.site]) hr

theorem Supply.vertical_interp {Z : Signal p L}
    (h : Supply c P K (0,s) Z d)
    (h' : Supply c P K (0,t) Z e)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Supply c P K (0,(1-r)*s+r*t) Z ((1-r)*d + r*e) := by
  obtain ⟨a⟩ : Nonempty (Apt N) := inferInstance
  simpa [Apt.site] using interpolate (x := ⟨0,s⟩) (y := ⟨0,t⟩) a
    (c := c) (P := P) (K := K) (Z := Z) (d := d) (e := e)
    (by simpa [Apt.site]) (by simpa [Apt.site]) hr

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
