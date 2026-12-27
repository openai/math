module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Pressure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Redepth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankSigma


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth

variable {C : Type*} [Category* C] [Preadditive C]
    {I : Type} {T : TameSys C} {u : I → ℝ} {X Y Z : I → DSeq C}

lemma Depth.RTame.redepth [T.Law] (h : RTame T u X)
    (r : I → Redepth) (hr : Moderate u (fun i => (r i).k)) :
    RTame T u (fun i => (r i).seq (X i)) := by
  let w (p : Σ i, (X i).ι) := |u p.1| + ell ((r p.1).d ((X p.1).d p.2))
  have hu : Poly w (fun p => u p.1) :=
    (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  have hd : Moderate w (fun p => (X p.1).d p.2) := by
    apply Redepth.restore ((hr.comp Sigma.fst).mono hu)
    exact (Poly.refl _).of_le' fun _ => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _)
  exact ⟨Redepth.format hr h.format, h.obj.mono (hu.abs.add hd.ell)⟩

namespace P4.Rays

abbrev bias (k : ℤ) : Redepth where
  d x := x + k
  k := k
  near _ := by simp

abbrev tiltMat {C : Type*} [Category* C] {X Y : DSeq C}
    (s t : ℤ) (F : Mat X Y) :
    Mat ((bias s).seq X) ((bias t).seq Y) :=
  .of F.ent

variable [RankCat C]

/-- Propagation with offsets; exp-linear rate budget. -/
structure Slips (T : TameSys C) (u v : I → ℝ) (s t : I → ℤ) (F : ∀ i, Mat (X i) (Y i)) : Prop where
  source : RTame T u X
  target : RTame T u Y
  slips : ∃ c, 0 ≤ c ∧ RWt T .L u (fun i => beam (v i) c)
    (fun i => tiltMat (s i) (t i) (F i))

variable {v : I → ℝ} {s t w : I → ℤ} {c : ℝ} {F : ∀ i, Mat (X i) (Y i)}

lemma beam_mul (x c d : ℝ) :
    beam x c * beam x d ≤ beam x (max c d) := by
  refine ⟨?_,?_,?_⟩
  · simp
  · simp
  simp [Label.mul_K]
  exact ⟨rate_mono _ (le_max_left ..),rate_mono _ (le_max_right ..)⟩

variable [T.Law]

lemma Slips.comp [T.RankComplete] {G : ∀ i, Mat (Y i) (Z i)}
    (h : Slips T u v s t F) (g : Slips T u v t w G) (hv : Poly u v) :
    Slips T u v s w (fun i => (F i).comp (G i)) :=
  let ⟨c,hc,H⟩ := h.slips
  let ⟨d,_,K⟩ := g.slips
  ⟨h.source, g.target, max c d,hc.trans (le_max_left ..),
    (H.comp_L K (beam_regular hv c) (beam_regular hv d)).weaken (fun i => beam_mul (v i) c d)⟩

lemma Slips.blocks {M : I → Type} [∀ i, Finite (M i)]
    {X Y : ∀ i, M i → DSeq C} {f : ∀ i j, Mat (X i j) (Y i j)}
    (hc : Moderate u (fun i => Nat.card (M i)))
    (h : Slips T (fun p : Sigma M => u p.1) (fun p => v p.1)
      (fun p => s p.1) (fun p => t p.1) (fun p => f p.1 p.2)) :
    Slips T u v s t (fun i => Mat.blocks (f i)) :=
  let ⟨_,hk,H⟩ := h.slips
  ⟨.sigma hc h.source, .sigma hc h.target,_,hk,
    RWt.blocks hc (f := fun i j => tiltMat _ _ (f i j)) H⟩

private lemma bias_price {x y s t m v c p : ℝ}
    (hp : 0 ≤ p) (hm : m ≤ (t-s) / rate v c)
    (h : -(m + (beam v c).phi x y) ≤ p) :
    -(beam v c).phi (x+s) (y+t) ≤ p := by
  rw [beam_phi, neg_neg]
  rcases le_total (x+s - (y+t)) 0 with e|e
  · rwa [max_eq_right e, zero_div]
  rw [max_eq_left e, show x+s - (y+t) = (x-y) - (t-s) by ring, sub_div]
  rw [beam_phi] at h
  linarith [div_le_div_of_nonneg_right (le_max_left (x-y) 0) (rate_pos v c).le]

lemma Shift.slips {m : I → ℝ}
    (h : Shift T u (fun i => beam (v i) c) m F) (hc : 0 ≤ c)
    (hs : Moderate u (fun i => s i)) (ht : Moderate u (fun i => t i))
    (hm : ∀ i, m i ≤ t i - (s i : ℝ)) :
    Slips T u v s t F := by
  let a i := bias (s i)
  let b i := bias (t i)
  have push : Poly (Entry.param u) (fun e : Redepth.Spots a b
      (fun i => (X i).toShape) (fun i => (Y i).toShape) =>
    Entry.param u (Redepth.erase a b e)) := Redepth.push hs ht
  refine ⟨h.source,h.target,c,hc,h.source.redepth a hs,h.target.redepth b ht,
    (h.entries.reindex (Redepth.erase a b)).mono push,?_⟩
  obtain ⟨p,hp⟩ := (h.charge.reindex (Redepth.erase a b)).mono push
  refine ⟨p,fun e k hk hr => ?_⟩
  let d := Redepth.erase a b e
  change -(beam (v d.i) c).phi (d.dx + s d.i : ℤ) (d.dy + t d.i : ℤ) ≤ _
  rw [Int.cast_add,Int.cast_add]
  exact bias_price (p.nonneg _)
    (div_le_div_of_nonneg_right (hm d.i) (rate_pos ..).le) (hp e k hk hr)

lemma Slips.of_drop {f : ∀ i, X i ⟶ Y i}
    (h : DSeq.Tame T u f) {d : I → ℝ} (hd : ExpLin v d)
    (drop : ∀ i, (f i).Drop (d i)) (hs : Moderate u (fun i => s i)) :
    Slips T u v s s (fun i => (f i).mat) := by
  obtain ⟨c,hc,dc⟩ := le_rate hd
  refine Shift.slips (m := 0) (Shift.zero_iff.mpr ?_) hc hs hs (by simp)
  exact h.rwt_drop_K (.const u 1) (fun i => rate_pos _ _) fun i =>
    (drop i).mono ((dc i).trans (mul_one _).ge)

end P4.Rays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
