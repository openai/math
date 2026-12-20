module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenDefs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth

/-! Tower renaming API. -/

@[expose] public noncomputable section

open Filter

namespace OAI.NumberTheory.BSD.RADCOM.Tower

lemma color_fixColor (f : ℕ → ℕ) (i) :
    color (fixColor f i) = color i := by
  unfold fixColor
  split
  · assumption
  · rfl

variable {T : Tower} [T.BasicLaws]
variable {W V : HMat ℕ} {I J : Finset ℕ} {s t : T.A} {f g : ℕ → ℕ}

private lemma ren_pull_fix {P : QMat ℕ ℕ} (hp : P.Allowed)
    (f : ℕ → ℕ) (s : T.A) :
    T.ren f (T.pull P s) = T.pull (P.renR (fixColor f)) s := by
  obtain ⟨I,hI⟩ := P.exists_cols
  apply ren_eq_of_eventually
  filter_upwards [eventually_ge_atTop I] with J hJ
  rw [T.pull_pull (.selectOn (fun i _ => color_fixColor f i)) hp,
    ← (hI.mono hJ).renR_eq]

lemma ren_pull_on {P : QMat ℕ ℕ} (hp : P.Allowed) (hI : P.Cols I)
    (hf : ∀ i ∈ I, color (f i) = color i) (s : T.A) :
    T.ren f (T.pull P s) = T.pull (P.renR f) s := by
  have he : P.renR (fixColor f) = P.renR f :=
    hI.renR_congr (fun i hi => by simp [fixColor, hf i hi])
  rw [T.ren_pull_fix hp, he]

lemma ren_pull {P : QMat ℕ ℕ} (hp : P.Allowed)
    (hf : ∀ i, color (f i) = color i) (s : T.A) :
    T.ren f (T.pull P s) = T.pull (P.renR f) s :=
  let ⟨_,hI⟩ := P.exists_cols; T.ren_pull_on hp hI (fun i _ => hf i) s

lemma ren_eq_fix (hs : s ∈ T.H W) (hI : W.On I) (f : ℕ → ℕ) :
    T.ren f s = T.pull (.selectOn I (fixColor f)) s := by
  have hren := T.ren_pull_fix (.diagId I) f s
  rw [T.pull_diagId hI hs, (QMat.cols_diagId I).renR_eq,
    (QMat.rows_selectOn I _).diagId_mul] at hren
  exact hren

lemma ren_eq (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) :
    T.ren f s = T.pull (.selectOn I f) s := by
  have he : Set.EqOn (fixColor f) f I :=
    fun i hi => by simp [fixColor, hf i hi]
  rw [T.ren_eq_fix hs hI, QMat.selectOn_congr he]

lemma ren_congr (hs : s ∈ T.H W) (hI : W.On I) (he : Set.EqOn f g I) :
    T.ren f s = T.ren g s := by
  have he' : Set.EqOn (fixColor f) (fixColor g) I := by
    intro i hi
    simp only [fixColor, he hi]
  rw [T.ren_eq_fix hs hI, T.ren_eq_fix hs hI, QMat.selectOn_congr he']

lemma ren_mem_on (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) : T.ren f s ∈ T.H (W.ren f) := by
  rw [T.ren_eq hs hI hf, hI.ren_eq]
  exact T.pull_mem (.selectOn hf) hs

lemma ren_mem (hs : s ∈ T.H W)
    (hf : ∀ i, color (f i) = color i) : T.ren f s ∈ T.H (W.ren f) :=
  let ⟨_,hI⟩ := W.exists_on; T.ren_mem_on hs hI (fun i _ => hf i)

lemma ren_id (hs : s ∈ T.H W) : T.ren id s = s := by
  obtain ⟨I,hI⟩ := W.exists_on
  rw [T.ren_eq (f := id) hs hI (fun _ _ => rfl), QMat.selectOn_id, T.pull_diagId hI hs]

lemma ren_ren_on (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i)
    (hg : ∀ i ∈ I, color (g (f i)) = color (f i)) :
    T.ren g (T.ren f s) = T.ren (g ∘ f) s := by
  have hg' : ∀ j ∈ I.image f, color (g j) = color j := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hg i hi
  have hgf : ∀ i ∈ I, color ((g ∘ f) i) = color i :=
    fun i hi => (hg i hi).trans (hf i hi)
  have hm : Set.MapsTo f I (I.image f) :=
    fun _ hi => Finset.mem_image_of_mem _ hi
  rw [T.ren_eq hs hI hf, T.ren_eq (f := g ∘ f) hs hI hgf,
    T.ren_pull_on (.selectOn hf) (QMat.cols_selectOn hm) hg',
    (QMat.cols_selectOn hm).renR_eq, QMat.selectOn_mul hm]

lemma ren_ren (hs : s ∈ T.H W)
    (hf : ∀ i, color (f i) = color i) (hg : ∀ j, color (g j) = color j) :
    T.ren g (T.ren f s) = T.ren (g ∘ f) s :=
  let ⟨_,hI⟩ := W.exists_on
  T.ren_ren_on hs hI (fun i _ => hf i) (fun _ _ => hg _)

lemma ren_mul (hs : s ∈ T.H W) (ht : t ∈ T.H V) (f : ℕ → ℕ) :
    T.ren f (s*t) = T.ren f s * T.ren f t := by
  obtain ⟨I,hW,hV⟩ := (W.eventually_on.and V.eventually_on).exists
  rw [T.ren_eq_fix (T.mul_mem hs ht) (hW.add hV),
    T.ren_eq_fix hs hW, T.ren_eq_fix ht hV, map_mul]

@[simp] lemma ren_one (f : ℕ → ℕ) : T.ren f 1 = 1 := by
  rw [T.ren_eq_fix T.one_mem (HMat.on_zero ∅), map_one]

lemma ren_pow (hs : s ∈ T.H W) (f : ℕ → ℕ) (n : ℕ) :
    T.ren f (s^n) = T.ren f s ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, T.ren_mul (T.pow_mem hs n) hs, ih]

lemma Pencil.ren_on (h : T.Pencil W s t) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) :
    T.Pencil (W.ren f) (T.ren f s) (T.ren f t) := by
  rw [hI.ren_eq, T.ren_eq h.left hI hf, T.ren_eq h.right hI hf]
  exact h.pull (.selectOn hf)

lemma Pencil.ren (h : T.Pencil W s t) (hf : ∀ i, color (f i) = color i) :
    T.Pencil (W.ren f) (T.ren f s) (T.ren f t) :=
  let ⟨_,hI⟩ := W.exists_on; h.ren_on hI (fun i _ => hf i)

lemma ren_coords {i} (hi : color (f i) = color i) :
    T.ren f (T.sx i) = T.sx (f i) ∧ T.ren f (T.sy i) = T.sy (f i) ∧
    T.ren f (T.sz i) = T.sz (f i) := by
  have hf : ∀ j ∈ ({i} : Finset ℕ), color (f j) = color j := by simpa
  let hw := HMat.Width.diagId {i}
  rw [T.ren_eq (T.sx_mem i) (hw.nsmul 2).on hf,
      T.ren_eq (T.sy_mem i) (hw.nsmul 3).on hf,
      T.ren_eq (T.sz_mem i) hw.on hf]
  exact T.pull_coords (.selectOn hf)
    (QMat.unitRow_mul_selectOn (Finset.mem_singleton_self i) f)

lemma ren_sx {i} (hi : color (f i) = color i) :
    T.ren f (T.sx i) = T.sx (f i) := (T.ren_coords hi).1

lemma ren_sy {i} (hi : color (f i) = color i) :
    T.ren f (T.sy i) = T.sy (f i) := (T.ren_coords hi).2.1

lemma ren_sz {i} (hi : color (f i) = color i) :
    T.ren f (T.sz i) = T.sz (f i) := (T.ren_coords hi).2.2

lemma ren_inv (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) (hg : Set.LeftInvOn g f I) :
    T.ren g (T.ren f s) = s := by
  have hg' : ∀ i ∈ I, color (g (f i)) = color (f i) := by
    intro i hi
    rw [hg hi, hf i hi]
  rw [T.ren_ren_on hs hI hf hg',
    T.ren_congr (f := g ∘ f) (g := id) hs hI hg, T.ren_id hs]

lemma ren_bijOn (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) (hinj : Set.InjOn f I) :
    Set.BijOn (T.ren f) (T.H W) (T.H (W.ren f)) := by
  let g := Function.invFunOn f (I : Set ℕ)
  have hg : Set.LeftInvOn g f I := hinj.leftInvOn_invFunOn
  refine ⟨fun _ hs => T.ren_mem_on hs hI hf, ?_, ?_⟩
  · intro s hs t ht e
    rw [← T.ren_inv hs hI hf hg, ← T.ren_inv ht hI hf hg, e]
  · intro t ht
    have hfg : Set.LeftInvOn f g (I.image f) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      rw [hg hi]
    have hg' : ∀ j ∈ I.image f, color (g j) = color j := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      rw [hg hi, hf i hi]
    refine ⟨T.ren g t, ?_, T.ren_inv ht (hI.ren f) hg' hfg⟩
    have hs := T.ren_mem_on ht (hI.ren f) hg'
    rw [HMat.ren_ren, hI.ren_congr (f := g ∘ f) (g := id) hg, HMat.ren_id] at hs
    exact hs

end OAI.NumberTheory.BSD.RADCOM.Tower
