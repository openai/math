module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Bridge


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat BSD.Bound Log Filter

variable {α β I : Type} {b : Budget α}

namespace Trip

/-- The ambient log-scales cover both actors and agree with that
of the destination. -/
structure Quick (t : Trip b I) (s : I → α → ℝ) : Prop where
  stunt : t.Stunt s
  cheap : t.On s t.fee.width
  dest : t.c = s t.x
  start : t.d ≤ s t.y

namespace Quick

variable {t : Trip b I} {s : I → α → ℝ} (h : t.Quick s)

include h in
lemma pull [Finite I] (r : β → α) :
    (t.pull r).Quick (fun v => s v ∘ r) where
  stunt := h.stunt.pull r
  cheap := by
    intro v hv
    rw [pull_fee]
    change Slate _ ((t.fee.reindex ..).width v)
    rw [Twist.width_reindex]
    exact (h.cheap v hv).reindex r _
  dest := congrArg (· ∘ r) h.dest
  start := fun _ => h.start _

private def Below (V : Set I) (f : I → ℝ) (w : Wrd I) :=
  ∀ v ∈ V, w.Ceiling v (f v)

private def Wins (V : Set I) (f : I → ℝ) (w : Wrd I) (v : I) :=
  ∃ q : ℝ, 0 < q ∧ Below V (fun u => f u + q) w ∧ ∃ a, w.Pivot v (f v + q) a


private lemma gamble (V : Set I) (f : I → ℝ) (w : Wrd I) :
    Below V f w ∨ ∃ v ∈ V, Wins V f w v := by
  classical
  by_cases h : Below V f w
  · exact .inl h
  simp only [Below,WW.Ceiling] at h
  push Not at h
  obtain ⟨v,hv,a,d,m,l⟩ := h
  let S := w.atoms.toFinset.filter (fun x => x.2.1 ∈ V)
  have mem : (a,v,d) ∈ S := by simp [S,m,hv]
  obtain ⟨⟨k,u,c⟩,j,b⟩ := Finset.exists_max_image S (fun x => x.2.2 - f x.2.1) ⟨_,mem⟩
  simp [S] at j
  have y : Below V (fun r => f r + (c - f u)) w := by
    intro r hr e d m
    rw [← sub_le_iff_le_add']
    exact b (e,r,d) (by simp [S,m,hr])
  exact .inr ⟨u,j.2,_, (sub_pos.mpr l).trans_le (b _ mem), y,k,by simpa using j.1,y _ j.2⟩

include h

private lemma src (i : α) (v) : (t.src i).Ceiling v (s v i) := by
  simp [WW.ceiling_iff, Trip.src]
  rintro rfl
  exact h.start i

private lemma tgt (i : α) (v) : (t.tgt i).Ceiling v (s v i) := by
  simp [WW.ceiling_iff, Trip.tgt,h.dest]
  rintro rfl; exact le_rfl

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}
variable {w : α → Wrd I}

omit [Finite I] [LinearOrder I] in
private lemma small (l : Load M b B w) {s' : I → α → ℝ} (le : s ≤ s')
    (g : ∀ i, Below t.ends (fun v => s' v i) (w i)) :
    t.On s' (l.limit t) := by
  apply Track.On.sup
  · exact fun v hv => (l.srcW t).ctrl.tab_scale _ (fun i => WW.ceiling_mul.mpr
      ⟨(h.src i v).mono (le v i),g i v hv⟩)
  · exact fun v hv => (l.tgtW t).ctrl.tab_scale _ (fun i => WW.ceiling_mul.mpr
      ⟨(h.tgt i v).mono (le v i),g i v hv⟩)

private lemma calm (c : t.Hue) (l : Load M b B w)
    (g : ∀ i, Below t.ends (fun v => s v i) (w i)) :
    t.Carries M B w := by
  refine Hot.carries ⟨l,h.stunt,h.cheap,h.small l le_rfl g,_,t.x_mem,?_⟩
  intro β r d hd
  exact (t.pull r).tagged_betti (l.pull r) (c.pull r) d (by rw [(h.pull r).dest]; exact hd)

private def Goal (I : Type) [Finite I] [LinearOrder I] (M : Model R) [M.Full] (n : ℕ) :=
  ∀ {α} {b : Budget α} {B : α → AxBlock ℝ I} {t : Trip b I} {s} {w},
    t.Quick s → t.Hue → Load M b B w → (∀ i, (w i).length < n) → t.Carries M B w

private lemma won {n} (ih : Goal I M n)
    (c : t.Hue) (l : Load M b B w) (k : ∀ i, (w i).length < n+1)
    {v} (hv : v ∈ t.ends)
    (g : ∀ i, Wins t.ends (fun u => s u i) (w i) v) :
    t.Carries M B w := by
  choose q pq bg top using g
  have nq : 0 ≤ q := fun i => (pq i).le
  have line : Lin b.u (s v + q) := l.valid.ctrl.lin_pivot top
  have lq : Lin b.u q := by simpa using line.sub (h.stunt.lin v)
  have le : s ≤ fun u => s u + q := fun u => le_add_of_nonneg_right nq
  refine Hot.carries
    ⟨l,h.stunt.enlarge lq nq,h.cheap.mono le,h.small l le bg,v,hv,?_⟩
  intro β r d hd
  apply (t.pull r).tagged_bleach (l.pull r) hv (line.comp r) _ _ _ d hd
  · intro i hit
    exact (lt_add_of_pos_right _ (pq (r i))).not_ge (hit.le (h.src (r i) v))
  · intro i hit
    exact (lt_add_of_pos_right _ (pq (r i))).not_ge (hit.le (h.tgt (r i) v))
  · exact ih (h.pull r) (c.pull r) ((l.pull r).bleach _ _) (fun i =>
      (top (r i)).choose_spec.hit.length_lt.trans_le (Nat.lt_succ_iff.mp (k _)))


omit h in
private lemma goal (n : ℕ) : Goal I M n := by
  induction n with
  | zero =>
    intro α b B t s w h c l k
    exact h.calm c l (fun i => (Nat.not_lt_zero _ (k i)).elim)
  | succ n ih =>
    intro α b B t s w h c l k
    let V := t.ends
    let f i v := s v i
    let A : Option V → Set α
      | none => {i | Below V (f i) (w i)}
      | some v => {i | Wins V (f i) (w i) v.val}
    refine t.carries_cover l A (fun i => ?_) ?_
    · rcases gamble V (f i) (w i) with g|⟨v,hv,g⟩
      · exact ⟨none,g⟩
      · exact ⟨some ⟨v,hv⟩,g⟩
    · rintro (_|v)
      · exact (h.pull _).calm (c.pull _) (l.pull _) (fun i => i.property)
      · exact (h.pull _).won ih (c.pull _) (l.pull _) (fun _ => k _)
          v.property (fun i => i.property)

lemma carries_hue (c : t.Hue) (l : Load M b B w) : t.Carries M B w :=
  let ⟨n,k⟩ := l.valid.ctrl.length_le
  goal (n+1) h c l (fun i => Nat.lt_succ_iff.mpr (k i))

end Quick
end Trip
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
