module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Probe

/-!
# Thick areas reached under a score collar
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Real

variable {D : Deck} {A B : Pack D} {I : Finset ℕ}
variable {E : Point} {X : Sys E.R Area} {c : Run X D}

def Pack.terrain (A : Pack D) (I : Finset ℕ) (m : ℝ) :=
  zone I fun t => A.Score I t m

lemma Pack.terrain_full {m} : A.terrain I m ≤ Area.full I := fun _ h => h.1

lemma Pack.terrain_cover (i : Tab D) {m} (l : m < D.ρ) :
    Area.full i.face ≤ ⨆ A : Pack D, A.terrain i.face m := by
  refine (ward_cover _ (fun _ => D.ρ-m) (fun _ => sub_pos.mpr l)).trans
    (iSup_le fun t => ?_)
  obtain ⟨A,a⟩ := Pack.exists_score i.sub i.ok.1 t
  exact le_iSup_of_le A (fun _ h => ⟨h.1, fun _ hb => (h.2 _ hb).score a le_rfl⟩)

private lemma window_cap (w : Win) :
    ∃ M : ℝ, ∀ x, 0 < w x → |x| ≤ M ∧ w x ≤ M ∧ exp x * w x ≤ M := by
  obtain ⟨M,h⟩ := IsCompact.bddAbove (w.compact.image (continuous_abs.max
    (w.smooth.continuous.max (continuous_exp.mul w.smooth.continuous))))
  refine ⟨M,fun x hx => ?_⟩
  rw [← max_le_iff,← max_le_iff]
  exact h ⟨x,subset_tsupport _ hx.ne',rfl⟩

private lemma box_cap (F : Fan) : ∃ M ≥ (0:ℝ), ∀ b ∈ F.mask,
    (∀ i ∈ F.face, ∀ j ∈ F.face, b.lag i j ≤ M) ∧
    ∀ i ∈ F.face, ∀ j ∈ F.face, i ≠ j → b.a i ≤ M := by
  classical
  choose k hk using fun i => window_cap (F.win i)
  obtain ⟨m,h⟩ := (insert 0 (F.leaves.image k)).exists_le
  have nn := h 0 (Finset.mem_insert_self ..)
  have l (i) (a : i ∈ F.leaves) : k i ≤ m :=
    h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem k a))
  refine ⟨2*m,by positivity,fun b hb => ?_⟩
  have leaf i (a : i ∈ F.leaves) :
      |b.t i - b.t F.root| ≤ m ∧ b.a i ≤ m ∧ b.a F.root ≤ m := by
    obtain ⟨d,u,v⟩ := hk i _ (Fan.pos hb a)
    have g := hb i a
    have d₁ : 0 ≤ exp (-b.lag i F.root) * b.a F.root :=
      mul_nonneg (exp_pos _).le (b.pos _).le
    refine ⟨d.trans (l i a), by linarith [l i a],?_⟩
    have z := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (b.pos i).le).trans g.le)
      (exp_pos (b.lag i F.root)).le
    rw [← mul_assoc, ← exp_add, add_neg_cancel,exp_zero,one_mul] at z
    exact (z.trans v).trans (l i a)
  constructor
  · have d i (a : i ∈ F.face) : |b.t i - b.t F.root| ≤ m := by
      obtain rfl|ne := eq_or_ne i F.root
      · simpa
      exact (leaf i (Finset.mem_erase.mpr ⟨ne,a⟩)).1
    intro i hi j hj
    unfold CMP.Box.lag
    linarith [abs_le.mp (d i hi),abs_le.mp (d j hj)]
  · intro i hi j hj ne
    refine le_trans ?_ (show m ≤ 2*m from by linarith)
    obtain rfl|e := eq_or_ne i F.root
    · exact (leaf j (Finset.mem_erase.mpr ⟨ne.symm,hj⟩)).2.2
    · exact (leaf i (Finset.mem_erase.mpr ⟨e,hi⟩)).2.1

private lemma pinning (A : Pack D) (F : Fan) (fi : I ⊆ F.face) :
    ∃ k : ℕ, ∃ e > (0:ℝ), ∀ Y : Fan, Y ≤ F → Y.Short e → ∀ b ∈ Y.mask,
      ∀ hr : A.r ∈ I, Y ≤ fan hr (A.pin I b.t (fun _ => k)).wind := by
  obtain ⟨M,nn,h⟩ := box_cap F
  obtain ⟨k,l⟩ := exists_nat_gt ((2 * (exp (M+A.offset)*M))/D.σ)
  rw [div_lt_iff₀' D.σ_pos] at l
  have p := D.mesh_pos (k+1)
  refine ⟨k,D.mesh (k+1)/16,by positivity,fun Y y s b hb hr =>
    ⟨fi.trans y.1,fun z hz i hi => ?_⟩⟩
  change i ∈ I.erase A.r at hi
  obtain ⟨ne,hi'⟩ := Finset.mem_erase.mp hi
  have near : |(z.lag i A.r + A.offset) - A.lag b.t i| ≤ D.mesh (k+1)/8 := by
    have d := s.lag (by positivity) hz hb (y.1 (fi hi')) (y.1 (fi hr))
    rw [Real.dist_eq] at d
    rw [Pack.lag_eq,add_sub_add_right_eq_sub]
    exact d.le.trans (by linarith)
  change z.a i + exp (-z.lag i A.r) * z.a A.r < A.oil.spot i ((A.pin I b.t _) i) (z.lag i A.r)
  apply lt_of_mul_lt_mul_left _ (exp_pos (z.lag i A.r + A.offset)).le
  rw [A.oil_spot,A.pin_apply _ _ hi, Node.pin_thick near,mul_add,← mul_assoc _ (exp _),
    ← exp_add, add_right_comm _ A.offset, add_neg_cancel,zero_add]
  obtain ⟨u,v⟩ := h z (y.2 hz)
  have vi := v i (fi hi') _ (fi hr) ne
  have vr := v _ (fi hr) i (fi hi') ne.symm
  have d := u i (fi hi') _ (fi hr)
  calc
    _ ≤ exp (M+A.offset)*M + exp (M+A.offset)*M := by
      have := z.pos i
      have := z.pos A.r
      gcongr
      exact le_add_of_nonneg_left nn
    _ < _ := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith [D.σ_pos,Free.thick_nonneg (z.lag i A.r + A.offset)]

namespace Run

variable (c)

open Stage

private lemma admit (f : Collar) {t : Times} (a : A.Score I t (low D f + D.η))
    (k : ℕ → ℕ) :
    ∃ n, let d := ((grow D c.toll f n).seat A).d
         d.Safe A I t ∧ d.X (A.pin I t k) := by
  obtain ⟨i,_,h⟩ := I.exists_max_image (A.lag t) ⟨_,a.root⟩
  obtain ⟨n,hn⟩ := boost_cofinal D.η_pos 0
    (max (A.lag t i + D.η) (A.bill I k))
  rw [max_le_iff,boost_eq,zero_add] at hn
  have g : ((grow D c.toll f n).seat A).d.Safe A I t := by
    refine ⟨a,fun j hj => ?_⟩
    change _ ≤ boost (Free.T+1) D.η n
    rw [boost_eq]
    linarith [h j hj,Free.T_ge]
  refine ⟨n,g,g.pin ?_⟩
  change _ ≤ boost D.quota D.η n
  rw [boost_eq,Deck.quota]
  exact hn.2.trans (le_add_of_nonneg_left (by positivity))

private lemma terrain_many {U : Area} {tag : Tag D} {f : Collar}
    (full : U ≤ Area.full I)
    (hit : ∀ F ∈ U, ∀ b ∈ F.mask, ∀ k : ℕ → ℕ,
      ∃ n, A.pin I b.t k ∈ ((grow D c.toll f n).seat A).grid A I tag) :
    U ≤ ⨆ n, (grow D c.toll f n).spot I A tag := by
  intro F hF
  obtain ⟨k,e,p,g⟩ := pinning A F (full hF)
  refine (Area.mem_iSup _).mpr ⟨e,p,fun Y y s => ?_⟩
  have h := U.downward y hF
  obtain no|⟨b,hb⟩ := Set.eq_empty_or_nonempty Y.mask
  · exact ⟨0,A.oil.null_canvas ⟨full h,no⟩⟩
  obtain ⟨n,hn⟩ := hit Y h b hb (fun _ => k)
  exact ⟨n,Pack.sheet_dot hn (g Y y s b hb ((Seat.grid_x hn).pack A.root))⟩

lemma tall_many :
    A.terrain I (D.ρ/2) ≤ ⨆ n, (c.tall n).spot I A .all := by
  refine c.terrain_many Pack.terrain_full (fun F h b hb k => ?_)
  have a : A.Score I b.t _ := h.2 b hb
  obtain ⟨n,_,x⟩ := c.admit .thin
    (a.weaken (by simp only [low]; linarith [D.scales])) k
  exact ⟨n,x⟩

lemma wide_many (l : B < A) :
    A.terrain I 0 ⊓ B.terrain I 0 ≤ ⨆ n, (c.wide n).spot I A (.cut B) := by
  refine c.terrain_many (inf_le_left.trans Pack.terrain_full) (fun F h b hb k => ?_)
  have a : A.Score I b.t _ := h.1.2 b hb
  obtain ⟨n,g,x⟩ := c.admit .wide
    (a.weaken (by simp only [low]; linarith [D.scales])) k
  have b' : B.Score I b.t _ := h.2.2 b hb
  refine ⟨n,x,g.pin_trigger l (b'.weaken ?_) k⟩
  have := trig_bounds .wide A
  simp only [tie] at this
  change trig .wide A + D.η ≤ 0
  linarith [D.scales]

lemma tall_terrain (n) :
    (c.tall n).spot I A .all ≤ A.terrain I 0 := by
  refine A.oil.canvas_le (fun F h => ⟨h.1,fun _ hb =>
    ((Set.eq_empty_iff_forall_notMem.mp h.2) _ hb).elim⟩) ?_
  intro hr q h
  replace h := Seat.grid_x h
  refine Fan.area_le.mpr ⟨le_rfl,fun b hb => ?_⟩
  have hit := Query.hit_mask hb
  exact ⟨h.pack,fun hi => (h.allows hit hi).1⟩

lemma total_sep (i : Tab D) (x : ambient X i.face)
    (h : ∀ n, (c.tune (c.tall n)).app i x = 0) :
    x = 0 := by
  have v : x ∈ zeroOn X i.face (Area.full i.face) := by
    refine zeroOn_down (Pack.terrain_cover i (half_lt_self D.ρ_pos))
      (c.vanish_iSup.mpr (fun A => zeroOn_down (c.tall_many (A:=A))
        (c.vanish_iSup.mpr (fun n => ?_))))
    have s := ((c.part _ i).cls_eq_zero (Talk.constant x)).mp (h n)
    exact (Silent.full (grow_full D _ _ n)).mp s A
  simpa only [X.res_self] using (zeroOn_iff le_rfl).mp v

lemma wider (n) : c.tall n ≤ c.wide n :=
  (widen D _ n).le.trans (tighten D _ n).le

lemma total_lift (i : Tab D) (z : Verse X D i.face)
    (h : ∀ n, Talk (c.wide n) z) :
    ∃ x, ∀ n, (c.tune (c.tall n)).app i x = (c.part (c.tall n) i).cls z := by
  have a (A B : Pack D) (lt : B < A) :
      z A - z B ∈ zeroOn X i.face (A.terrain i.face 0 ⊓ B.terrain i.face 0) :=
    zeroOn_down (c.wide_many lt) (c.vanish_iSup.mpr (fun n => h n A B lt))
  obtain ⟨x,hx⟩ := c.sew Loose.full (fun _ => Pack.terrain_full)
    (Pack.terrain_cover i D.ρ_pos) z (by
      intro A B
      rcases lt_trichotomy B A with l|rfl|l
      · exact a A B l
      · simp
      · rw [inf_comm]; exact sub_flip (a B A l))
  refine ⟨x,fun n => ((c.part _ i).cls_eq (Talk.constant x)
    ((h n).earlier (c.wider n))).mpr ?_⟩
  exact (Silent.full (grow_full D _ _ n)).mpr (fun A =>
    zeroOn_down (c.tall_terrain n) (hx A))

lemma same_tune (g : c.Calm) : Board.Same (c.tune (c.probe 0)) := by
  have widen0 : Board.Same (c.fade (c.wider 0)) := by
    change Board.Same (c.fade ((widen D _ 0).le.trans (tighten D _ 0).le))
    rw [c.fade_comp (tighten D _ 0).le (widen D _ 0).le]
    exact (g.flood (widen ..)).comp (g.tie (tighten ..))
  rw [← c.fade_tune (c.ascend 0), ← c.fade_tune (c.wider 0)]
  apply (c.same_probe g).comp
  apply widen0.comp
  have f := grow_route D c.toll .wide
  refine Board.recover (fun n => c.tune (c.wide n)) (fun n => c.fade (f n).le)
    (fun n => c.fade (c.wider n)) (fun n => c.fade_tune (f n).le) ?_ ?_
    (fun n => (f n).cover) (fun n => g.flood (f n)) widen0
  · intro i x h
    refine c.total_sep i x (fun n => ?_)
    rw [← c.fade_tune (c.wider n)]
    exact h n
  · intro i y hy
    obtain ⟨z,hz⟩ := c.simultaneous c.wide (fun n => (f n).le) i y hy
    obtain ⟨x,hx⟩ := c.total_lift i z (fun n => (hz n).1)
    refine ⟨x,fun n => ?_⟩
    rw [← LinearMap.comp_apply,← Sys.Hom.comp_app,c.fade_tune,hx,
      ← (hz n).2,c.fade_cls _ (hz n).1]

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
