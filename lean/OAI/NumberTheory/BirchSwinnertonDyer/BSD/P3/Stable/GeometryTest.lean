module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Draft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Pulse


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Real MeasureTheory

variable {ι G : Type} [LinearOrder ι] {J : Finset ι}

/-- Bandwidths for the error test. -/
structure Pulse.Width (P : Pulse) (J : Finset ι) (r : ι) (bw : ι → ℝ) (ε : ℝ) : Prop where
  root : bw r = ε ^ 2
  leaf : ∀ i ∈ J, i ≠ r → bw i = P.width ε

variable [Group G]

def first (s : FaceIx J) : ι := s.val.min' s.property.2

lemma first_mem (s : FaceIx J) : first s ∈ s.val := Finset.min'_mem ..

lemma first_in (s : FaceIx J) : first s ∈ J := s.property.1 (first_mem s)

lemma first_anti : Antitone (first (J := J)) :=
  fun _ _ h => Finset.min'_le _ _ (h (first_mem _))

/-- The test mesh on `J` with pivot `r`. We need it fixed as ε varies;
the `Cloth` for joining may depend on ε. -/
structure Tester (P : Pulse) (G : Type) [Group G] (J : Finset ι) (r : ι) where
  src : Mesh J G
  wind : FaceIx J → Window
  root : ∀ s, (src.star s).root = first s
  uniform : ∀ s i g, (src.star s).wind i g = wind s
  pivot : ∀ s, r ∈ s.val → wind s = P.w
  U : ℝ
  B : ℝ
  radius : 0 < U
  fits : ∀ s, Fits 0 U B (wind s)
  tile : ∀ {bw ε}, 0 < ε → ε ≤ min 1 P.U → P.Width J r bw ε →
    ∃ C : Cloth J, C.radius = P.U ∧ C.height = B ∧ C.HasPitch ∧ C.Large bw ∧ C.Under src

lemma Tester.valid {P : Pulse} {r} (F : Tester P G J r) {b : Base ι G}
    (axes : ↑J ⊆ b.axes) : F.src.Within b.Valid := by
  intro s
  refine ⟨?_, ?_⟩
  · rw [F.src.face]
    exact (Finset.coe_subset.mpr s.property.1).trans axes
  · intro i
    rw [show (F.src.star s).wind i = fun _ => F.wind s from funext <| F.uniform s i]
    exact b.palette.const _

/-- Zero-based rank. -/
def rankBelow (J : Finset ι) (i : ι) := (J.filter (· < i)).card

lemma rankBelow_le (J : Finset ι) (i : ι) : rankBelow J i ≤ J.card :=
  Finset.card_le_card (Finset.filter_subset ..)

lemma rankBelow_lt {i j} (hi : i ∈ J) (h : i < j) : rankBelow J i < rankBelow J j := by
  apply Finset.card_lt_card
  refine ⟨?_, fun k => ?_⟩
  · intro a ha
    obtain ⟨ha,lt⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha,lt.trans h⟩
  · exact (lt_irrefl i) (Finset.mem_filter.mp (k (Finset.mem_filter.mpr ⟨hi,h⟩))).2

private lemma bar {u b d : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hd : 0 < d) :
    ∃ w : Window, Fits 0 (u+d) b w ∧ Pitch w ∧
      (∀ t, |t| ≤ u → w t = b) ∧ 2*u*b ≤ ∫ t, w t := by
  let f := Window.plateau (-u) u d
  let w : Window := {
    toFun t := b * f t
    smooth' := contDiff_const.mul f.smooth
    nonneg' t := mul_nonneg hb (f.nonneg t)
    compact' := f.compact.mul_left
  }
  have plateau (t) (ht : |t| ≤ u) : w t = b := by
    change b * Window.plateau _ _ _ _ = b
    rw [Window.plateau_one hd (abs_le.mp ht), mul_one]
  refine ⟨w, ⟨?_, ?_⟩, ?_, plateau, ?_⟩
  · intro t p
    have p' : 0 < f t := pos_of_mul_pos_right p hb
    obtain ⟨l,r⟩ := (Window.plateau_pos hd).mp p'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro t
    exact mul_le_of_le_one_right hb (Window.plateau_le_one ..)
  · intro x y z h k
    change min (b * f x) (b * f z) ≤ b * f y
    rw [← mul_min_of_nonneg _ _ hb]
    exact mul_le_mul_of_nonneg_left (pitch_plateau (by linarith) hd h k) hb
  · calc
      _ = ∫ _t in Set.Icc (-u) u, b := by
        rw [setIntegral_const, smul_eq_mul, volume_real_Icc, max_eq_left (by linarith)]
        ring
      _ = ∫ t in Set.Icc (-u) u, w t := by
        exact setIntegral_congr_fun measurableSet_Icc fun t ht => (plateau t (abs_le.mpr ht)).symm
      _ ≤ _ := setIntegral_le_integral (integrable_window _) (Filter.Eventually.of_forall w.nonneg)

private structure Shell where
  w : Window
  U : ℝ
  B : ℝ
  up : 0 < U
  bp : 1 ≤ B
  fits : Fits 0 U B w

private def Shell.Next (a b : Shell) : Prop :=
  a.U ≤ b.U ∧ a.B ≤ b.B ∧
  ∀ t s α β : ℝ, |t| ≤ a.U → |s| ≤ a.U → α ≤ a.B → β ≤ a.B →
    α + exp (s-t) * β < b.w (t-s)

private lemma Shell.extend (a : Shell) : ∃ b, a.Next b := by
  have up := a.up
  have bp := a.bp
  have p : 0 ≤ exp (2*a.U) * a.B :=
    mul_nonneg (exp_pos _).le (by linarith)
  obtain ⟨w,fits,_,g,_⟩ := bar (u := 2*a.U) (b := a.B + exp (2*a.U)*a.B + 1)
    (by linarith) (by linarith) zero_lt_one
  refine ⟨⟨w, _, _, by linarith, by linarith, fits⟩, ?_, ?_, ?_⟩
  · dsimp; linarith
  · dsimp; linarith
  intro t s α β t' s' α' β'
  obtain ⟨t₀,t₁⟩ := abs_le.mp t'
  obtain ⟨s₀,s₁⟩ := abs_le.mp s'
  dsimp
  rw [g _ (abs_le.mpr ⟨by linarith, by linarith⟩)]
  have : exp (s-t) * β ≤ exp (2*a.U) * a.B := by
    calc
      _ ≤ exp (s-t) * a.B := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by linarith)
  linarith

private lemma shells (P : Pulse) :
    ∃ S : ℕ → Shell, (S 0).w = P.w ∧ (S 0).U = P.U ∧
      (∀ n m, n < m → (S n).Next (S m)) ∧
      Monotone (fun n => (S n).U) ∧ Monotone (fun n => (S n).B) := by
  obtain ⟨b,hb⟩ := P.w.compact.exists_bound_of_continuous P.w.smooth.continuous
  let a : Shell := {
    w := P.w
    U := P.U
    B := max b 1
    up := P.radius
    bp := le_max_right ..
    fits := ⟨fun t p => by simpa using P.time _ p, fun t =>
      (le_abs_self _).trans ((hb t).trans (le_max_left ..))⟩
  }
  let S : ℕ → Shell := Nat.rec a (fun _ e => e.extend.choose)
  have succ (n) : (S n).Next (S (n+1)) := (S n).extend.choose_spec
  have u : Monotone (fun n => (S n).U) := monotone_nat_of_le_succ fun n => (succ n).1
  have v : Monotone (fun n => (S n).B) := monotone_nat_of_le_succ fun n => (succ n).2.1
  refine ⟨S,rfl,rfl,?_,u,v⟩
  rintro n (_|m) h
  · omega
  refine ⟨u h.le,v h.le,?_⟩
  intro t s α β ht hs ha hb
  have h' : n ≤ m := by omega
  exact (succ m).2.2 _ _ _ _ (ht.trans (u h')) (hs.trans (u h')) (ha.trans (v h')) (hb.trans (v h'))

private lemma Shell.Next.use {a b : Shell} (h : a.Next b) (t s α β z : ℝ)
    (ht : |t-z| ≤ a.U) (hs : |s-z| ≤ a.U) (ha : α ≤ a.B) (hb : β ≤ a.B) :
    α + exp (s-t) * β < b.w (t-s) := by
  simpa using h.2.2 _ _ _ _ ht hs ha hb

private def faceStar (G : Type) (S : ℕ → Shell) (s : FaceIx J) : Aster ι G :=
  ⟨s.val, first s, first_mem _, fun _ _ => (S (rankBelow J (first s))).w⟩

private lemma face_mono {S : ℕ → Shell} (grow : ∀ n m, n < m → (S n).Next (S m)) :
    Monotone (faceStar (J := J) G S) := by
  intro s t h
  rcases (first_anti h).eq_or_lt with e|e
  · refine Aster.le_root h e.symm ?_
    intro i _
    simp [faceStar,e]
  refine ⟨h, ?_⟩
  rintro x ⟨pos, bounds⟩
  refine ⟨fun i hi => pos i (h hi), ?_⟩
  intro i hi
  let a := S (rankBelow J (first t))
  have lim (j : ι) (hj : j ∈ s.val) : |x.t j - x.t (first t)| ≤ a.U ∧ x.a j ≤ a.B := by
    have ne : first t < j := e.trans_le (Finset.min'_le _ _ hj)
    have g := bounds j ⟨h hj,ne.ne'⟩
    have q : x.a j < a.w (x.t j - x.t (first t)) :=
      lt_trans (lt_add_of_pos_right _ (mul_pos (exp_pos _) (pos _ (first_mem t)))) g
    exact ⟨by simpa using a.fits.time _ ((pos j (h hj)).trans q),
      q.le.trans (a.fits.height _)⟩
  obtain ⟨ti,bi⟩ := lim i hi.1
  obtain ⟨tr,br⟩ := lim _ (first_mem s)
  exact (grow _ _ (rankBelow_lt (first_in t) e)).use _ _ _ _ _ ti tr bi br

/-- The two tile windows, with pairwise-box property directed toward the root. -/
private lemma tile_pair {P : Pulse} {B} (bp : 1 ≤ B)
    (pf : Fits 0 P.U B P.w) {ε : ℝ} (ep : 0 < ε) (small : ε ≤ min 1 P.U) :
    ∃ r v : Window, Pitch r ∧ Pitch v ∧
      Fits 0 P.U B r ∧ Fits 0 P.U B v ∧
      ε^2 < (∫ t, r t) ∧ P.width ε < (∫ t, v t) ∧
      (∀ t s α β z : ℝ, 0 < α → α < v (t-z) → 0 < β → β < r (s-z) →
        α + exp (s-t) * β < P.w (t-s)) := by
  have up := P.radius
  obtain ⟨eh, near⟩ := le_min_iff.mp small
  obtain ⟨r,rf,pk,_,rm⟩ := bar (u := 3/4*ε) (d := ε/4) (by positivity) ep.le (by positivity)
  rw [show 3/4*ε + ε/4 = ε by ring] at rf
  obtain ⟨v,hv⟩ := exists_trim P.w (mul_nonneg P.c_pos.le ep.le) ep
  have vf := pf.mono hv.le le_rfl le_rfl
  refine ⟨r,v, pk, hv.pitch P.pitch, rf.mono le_rfl near (eh.trans bp), vf, ?_, ?_, ?_⟩
  · nlinarith
  · unfold Pulse.width Pulse.h
    have u : 0 < P.U := by linarith
    have loss := hv.mass u P.time
    rw [P.mass] at loss
    linarith only [loss, mul_pos u ep]
  · intro t s α β z ap av bp br
    have ht : _ := (abs_le.mp (vf.time _ (ap.trans av))).1
    have hs : |s-z| ≤ ε := by simpa using rf.time _ (bp.trans br)
    have cost : exp (s-t) * β ≤ exp (P.U+1) * ε := by
      have b := br.le.trans (rf.height _)
      have x : s-t ≤ P.U+1 := by linarith [(abs_le.mp hs).2]
      gcongr
    have loss := hv.margin _ (ap.trans av)
    have slope := (abs_le.mp (P.lip (t-z) (t-s))).2
    rw [show t-z-(t-s) = s-z by ring] at slope
    unfold Pulse.c at loss
    have lp : 0 ≤ P.L := by linarith [P.slope]
    linarith only [slope, mul_le_mul_of_nonneg_left hs lp, cost, av, loss]

lemma exists_tester (P : Pulse) {r} (hr : r ∈ J) (least : ∀ i ∈ J, r ≤ i) :
    Nonempty (Tester P G J r) := by
  obtain ⟨S, sw, su, grow, u, b⟩ := shells P
  have rz : rankBelow J r = 0 := by
    rw [rankBelow, Finset.card_eq_zero]
    ext i
    simpa using least i
  refine ⟨⟨⟨faceStar G S, fun _ => rfl, face_mono grow⟩, fun s => (S (rankBelow J (first s))).w,
    fun _ => rfl, fun _ _ _ => rfl, ?_, (S J.card).U, (S J.card).B, ?_, ?_, ?_⟩⟩
  · intro s hs
    have e : r = first s := le_antisymm (least _ (first_in _)) (Finset.min'_le _ _ hs)
    rw [← e, rz, sw]
  · exact (S _).up
  · intro s
    have le := rankBelow_le J (first s)
    exact (S _).fits.mono le_rfl (u le) (b le)
  intro bw ε ep eh width
  obtain ⟨p,v,xp,xv,pf,vf,pm,vm,pair⟩ := tile_pair (P := P) (S 0).bp
    (by rw [← sw, ← su]; exact (S 0).fits) ep eh
  let win := fun i => if i = r then p else v
  have wf (i) : Fits 0 (S 0).U (S 0).B (win i) := by
    rw [su]
    unfold win
    split <;> assumption
  let C : Cloth J := {
    w := win
    radius := (S 0).U
    height := (S J.card).B
    pos := (S _).up
    fits := fun i _ => (wf i).mono le_rfl le_rfl (b (Nat.zero_le _))
  }
  refine ⟨C,su,rfl,?_,?_,?_⟩
  · intro i _
    change Pitch (win i)
    unfold win
    split <;> assumption
  · intro i hi
    change bw i < (∫ t, win i t)
    rcases eq_or_ne i r with rfl|ne
    · simpa [win, width.root] using pm
    · simpa [win, ne, width.leaf i hi ne] using vm
  intro s x z box
  refine ⟨fun i hi => (box i hi).1, ?_⟩
  rintro i ⟨hi,ne⟩
  change i ≠ first s at ne
  dsimp [faceStar]
  obtain ⟨pi,ui⟩ := box i hi
  obtain ⟨pj,uj⟩ := box _ (first_mem s)
  rcases (least _ (first_in s)).eq_or_lt with eq|lt
  · subst r
    rw [rz,sw]
    exact pair _ _ _ _ z pi (by simpa [C,win,ne] using ui) pj (by simpa [C,win] using uj)
  · have h := rankBelow_lt hr lt
    rw [rz] at h
    exact (grow _ _ h).use _ _ _ _ z
      (by simpa using (wf i).time _ (pi.trans ui))
      (by simpa using (wf (first s)).time _ (pj.trans uj))
      (ui.le.trans ((wf i).height _))
      (uj.le.trans ((wf (first s)).height _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
