module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Opening

/-!
# Relative phase gates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P4

variable {s : Setting} {q : Motif} {X : Scene s} {i : ℝ}
variable {U : Set ℝ}

private lemma intervalSector {I : Finset ℝ} {i j : ℝ} (a : i ∈ I) (b : j ∈ I)
    (h : U.OrdConnected) :
    IsSector I {t | t i - t j ∈ U} := by
  have m := h.isPreconnected.mem_intervals
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
  rcases m with e|e|e|e|e|e|e|e|e|e <;> rw [e]
  · exact .Icc a b _ _
  · exact .Ico a b _ _
  · exact .Ioc a b _ _
  · exact .Ioo a b _ _
  · exact .ge a b _
  · exact .gt a b _
  · exact .le a b _
  · exact .lt a b _
  · exact .univ
  · exact .empty

/-- Affordable after clipping to any gate bin. -/
structure Query (s : Setting) (W : ℕ → Set ℝ) : Prop where
  meas (n) : MeasurableSet (W n)
  sector (g : Gate s) (n) : IsSector g.d.face (g.target (W n))
  offer {g : Gate s} {q} (o : Opening g q) :
    o.Offer (fun n => g.interval ∩ W n)

namespace Query

lemma interval (s : Setting) (h : U.OrdConnected) : Query s (fun _ => U) where
  meas _ := h.measurableSet
  sector g _ := intervalSector g.ends_mem.1 g.ends_mem.2 h
  offer _ := (Venue.sharp_over _ _ _).token

private lemma bin (g : Gate s) : IsSector g.d.face (g.target g.interval) :=
  .Ico g.ends_mem.1 g.ends_mem.2 _ _

variable {W : ℕ → Set ℝ} (w : Query s W)
include w

lemma box (B : Chest s) (whole : B.Whole) (C : Blank B.scene q)
    (hi : i ∈ B.face) (ho : s.k.o ∈ B.face) (ne : i ≠ s.k.o) :
    s.Token B.face (fun n => C.mask.cut (s.k.theta i ⁻¹' W n)) := by
  have t (x) : s.Token B.face
      (fun n => C.mask.cut (s.k.theta i ⁻¹' (s.k.range x ∩ W n))) := by
    obtain ⟨g,p,rfl,rfl,rfl,h⟩ := B.gate whole ne hi ho x C.fits
    exact Opening.token ⟨p,h.rim.some⟩
      (fun _ => Set.inter_subset_left)
      (fun n => s.k.measurable_theta g.i (measurableSet_Ico.inter (w.meas n)))
      (fun n => (bin g).inter (w.sector g n))
      (w.offer _) C
  refine (Setting.Token.sum (fun x (_ : x ∈ Finset.univ) => t x)).congr ?_
  intro n
  have m (x) : MeasurableSet (s.k.theta i ⁻¹' s.k.range x) :=
    s.k.measurable_theta i measurableSet_Ico
  have total : ∑ x, C.mask.cut (s.k.theta i ⁻¹' s.k.range x) = 𝟙 _ := by
    have e x : {r | s.k.cell B.face r ⟨i,hi⟩ = x} = s.k.theta i ⁻¹' s.k.range x :=
      Set.ext (fun r => s.k.cell_eq_iff r ⟨i,hi⟩ x)
    simp only [← e]
    exact C.mask.sum_fiber (fun x => by rw [e]; exact m x)
  conv_rhs =>
    rw [← Category.id_comp (C.mask.cut _),← total,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun x _ => C.mask.inter (m x) (s.k.measurable_theta _ (w.meas n))

lemma token (A : Blank X q) (hi : i ∈ X.face) (ho : s.k.o ∈ X.face) :
    s.Token X.face (fun n => A.mask.cut (s.k.theta i ⁻¹' W n)) := by
  by_cases ne : i = s.k.o
  · subst i
    refine Setting.Token.binary (Setting.Earns.id A.id_over) (fun n => ?_)
    by_cases h : 0 ∈ W n
    · left; rw [show s.k.theta s.k.o ⁻¹' W n = Set.univ by ext; simp [h],A.mask.univ]
    · right; rw [show s.k.theta s.k.o ⁻¹' W n = ∅ by ext; simp [h],A.mask.empty]
  obtain ⟨B,e,h,t⟩ := X.deeper
  let C := B.scene.pick q (A.fits.mono e.ge)
  exact (t.hasLift e C A).ofToken
    ((((w.box B h C (e.ge hi) (e.ge ho) ne).mono e.le).comp
      (t.over C A).token).congr
      (fun n => (t.mask_twine C A e).comm (s.k.measurable_theta _ (w.meas n))))

end Query

section Digits

open Depth

private lemma mirror_frame (s : Setting) : Edge.mirror (frame s.k) = frame s.k := by
  simp only [Edge.mirror,frame,ClockFace.hi,ClockFace.width,pow_succ]
  congr 1
  ring

private lemma mirror_digit {t} (h : t ∈ Set.Ico 0 s.k.l) (n) :
    -t ∈ stripe .east (frame s.k) n ↔ t ∉ stripe .west (frame s.k) n := by
  have b : |t| ≤ 2*s.k.l := by rw [abs_of_nonneg h.1]; linarith [h.1,h.2]
  have c : |-t| ≤ 2*s.k.l := (abs_neg _).trans_le b
  simp [stripe, frame_mem .west b, frame_mem .east c, Edge.digit,mirror_frame]

theorem digits (s : Setting) : Query s (stripe .west (frame s.k)) where
  meas := stripe_meas _ _
  sector g := stripe_sector g.ends_mem.1 g.ends_mem.2 _ _
  offer {g _} o := by
    let S := g.d.pair g.a
    let Q := S.sharp o.p g.calm
    let a := S.badge o.p
    have hi : S.Leaf g.d.leaf := (g.d.leaf_iff _).mpr rfl
    have spike (c : Edge) := Venue.asks_token o.p g.calm hi c (frame s.k)
      (fun t h => frame_mem .west (g.fits (by rwa [g.d.leaf_wind] at h)))
    have sect (c n) : IsSector g.d.face (S.asks g.d.leaf c (frame s.k) n) :=
      stripe_sector hi.1 S.root_mem _ _ _
    have bin := (Venue.sharp_over o.p g.calm (g.target g.interval)).token
    rcases g.ends with ⟨l,r⟩|⟨l,r⟩
    · refine (bin.comp (spike .west)).congr (fun n => ?_)
      have e : g.target (g.interval ∩ stripe .west (frame s.k) n) =
          g.target g.interval ∩ S.asks g.d.leaf .west (frame s.k) n := by
        ext
        simp [Gate.target,S,Venue.asks,Duo.pair,l,r]
      rw [e,Q.inter (Query.bin g) (sect .west n),s.peek_comp]
    · refine (bin.comp (a.id_over.token.sub (spike .east))).congr (fun n => ?_)
      have e : g.target (g.interval ∩ stripe .west (frame s.k) n) =
          g.target g.interval ∩ (S.asks g.d.leaf .east (frame s.k) n)ᶜ := by
        ext t
        simp only [Gate.target,Set.mem_inter_iff,Set.mem_ofPred_eq,S,Venue.asks,
          Set.mem_compl_iff,Duo.pair,l,r]
        apply and_congr_right
        intro h
        rw [← neg_sub (t g.i), mirror_digit (s.k.range_subset g.bin h),not_not]
      rw [e,Q.inter (Query.bin g) (sect .east n).compl,Q.compl (sect .east n),
        Q.univ,s.peek_comp,s.peek_sub]

/-- Digit gates with logarithmic cost parameter. -/
theorem Blank.digit_token (A : Blank X q) (hi : i ∈ X.face) (ho : s.k.o ∈ X.face) :
    s.Token X.face (fun n =>
      A.mask.cut (s.k.theta i ⁻¹' stripe .west (frame s.k) n)) :=
  (digits s).token A hi ho

/-- Rebate (negative of relative time), using right-closed cells. -/
theorem Blank.rebate_token (A : Blank X q) (hi : i ∈ X.face) (ho : s.k.o ∈ X.face) :
    s.Token X.face (fun n =>
      A.mask.cut (s.k.rebate i ⁻¹' stripe .east (frame s.k) n)) := by
  refine (A.id_over.token.sub (A.digit_token hi ho)).congr (fun n => ?_)
  rw [s.peek_id, ← A.mask.compl (s.k.measurable_theta _ (stripe_meas ..))]
  congr 1
  exact Set.ext (fun r => (mirror_digit (s.k.theta_mem i r) n).symm)

end Digits
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
