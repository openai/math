module
public import OAI.NumberTheory.Langlands.BlochKato.TP.LocalLit

/-!
# Completion along a list of windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}

namespace Local
omit [IsOrderedAddMonoid D]

def panes : List (ℝ →+o D) → Set D → ℝ → Set D
| [], K, _ => K
| e :: S, K, t => insert (e t) (panes S K t)

theorem panes_nil (K : Set D) (t : ℝ) : panes [] K t = K := rfl

theorem panes_cons (S : List (ℝ →+o D)) (K : Set D) (t : ℝ) :
    panes (e :: S) K t = insert (e t) (panes S K t) := rfl

theorem mem_panes {z : D} :
    z ∈ panes S K t ↔ z ∈ K ∨ ∃ e ∈ S, z = e t := by
  induction S with
  | nil => simp [panes_nil]
  | cons e S ih => simp [panes_cons,ih]; exact or_left_comm

theorem panes_mono (S : List (ℝ →+o D)) (h : K ⊆ L) (t : ℝ) :
    panes S K t ⊆ panes S L t := by
  simp only [Set.subset_def, mem_panes]
  exact fun _ hx => hx.imp (fun q => h q) (fun q => q)

theorem subset_panes (S : List (ℝ →+o D)) (K : Set D) (t : ℝ) :
    K ⊆ panes S K t :=
  fun _ h => mem_panes.mpr (.inl h)

theorem panes_insert (S : List (ℝ →+o D)) (K : Set D) (z : D) (t : ℝ) :
    panes S (insert z K) t = insert z (panes S K t) := by
  ext; simp only [mem_panes,Set.mem_insert_iff,or_assoc]

end Local

namespace Studio.Fabric

variable (S K d)

theorem panesTo (hs : 0 ≤ s) (hle : s ≤ t) :
    F.To (panes S K t) d (panes S K s) d := by
  refine ⟨le_rfl,F.den_le ?_⟩
  intro z hz hn
  rcases mem_panes.mp hz with h|⟨e,he,rfl⟩
  · exact F.le_den (subset_panes _ _ _ h) hn d
  · exact (F.mono (sub_le_sub_left (e.monotone' hle) d)).trans
      (F.le_den (mem_panes.mpr (.inr ⟨e,he,rfl⟩)) (map_nonneg e hs) d)

/-- Product diagram. -/
abbrev paneFamily (t : {t : ℝ // 0 ≤ t}) : DC R :=
  F.slot (panes S K t) d

def capSub : (DC.pi (F.paneFamily S K d)).Sub where
  space :=
    { carrier := {x | ∀ {s t} (hs : 0 ≤ s) (hle : s ≤ t),
        (F.panesTo S K d hs hle).map.f (x ⟨t,hs.trans hle⟩) = x ⟨s,hs⟩}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun hx hy _ _ hs i => (map_add _ _ _).trans (congrArg₂ _ (hx hs i) (hy hs i))
      smul_mem' := fun r _ hx _ _ hs i => (map_smul _ r _).trans (congrArg _ (hx hs i)) }
  d_mem := fun hx _ _ hs i =>
    (Hom.d_f _ _).symm.trans (congrArg _ (hx hs i))
  p_mem := fun j _ hx _ _ hs i =>
    (Hom.p_f _ j _).symm.trans (congrArg _ (hx hs i))

/-- Completion along the list of radial directions `S` at the top twist `d`,
extending the slot at `K`. -/
def cap : DC R := (F.capSub S K d).cx

def capEval (t : ℝ) (ht : 0 ≤ t) : F.cap S K d ⟶d F.slot (panes S K t) d :=
  (DC.eval (F.paneFamily S K d) ⟨t,ht⟩).comp (F.capSub S K d).incl

@[ext] theorem cap_ext {x y : F.cap S K d}
    (h : ∀ t (ht : 0 ≤ t), (F.capEval S K d t ht).f x = (F.capEval S K d t ht).f y) :
    x = y :=
  Subtype.ext (funext fun t => h t t.2)

theorem capEval_short (hs : 0 ≤ s) (hle : s ≤ t) (x : F.cap S K d) :
    (F.panesTo S K d hs hle).map.f ((F.capEval S K d t (hs.trans hle)).f x) =
    (F.capEval S K d s hs).f x :=
  x.2 hs hle

def capMk (x : ∀ t, 0 ≤ t → F.slot (panes S K t) d)
    (h : ∀ {s t} (hs : 0 ≤ s) (hle : s ≤ t),
      (F.panesTo S K d hs hle).map.f (x t (hs.trans hle)) = x s hs) : F.cap S K d :=
  ⟨fun t => x t t.2, h⟩

@[simp] theorem capEval_mk (x h) (t) (ht : 0 ≤ t) :
    (F.capEval S K d t ht).f (F.capMk S K d x h) = x t ht := rfl

def capLift {X : DC R} (f : ∀ t, 0 ≤ t → (X ⟶d F.slot (panes S K t) d))
    (hf : ∀ {s t} (hs : 0 ≤ s) (hle : s ≤ t) (x),
      (F.panesTo S K d hs hle).map.f ((f t (hs.trans hle)).f x) = (f s hs).f x) :
    X ⟶d F.cap S K d :=
  (DC.piLift (X:=F.paneFamily S K d) (fun t => f t t.2)).codRestrict
    (F.capSub S K d) (fun x => fun hs hle => hf hs hle x)

@[simp] theorem capEval_lift {X : DC R} (f hf) (t) (ht : 0 ≤ t) (x : X) :
    (F.capEval S K d t ht).f ((F.capLift S K d f hf).f x) = (f t ht).f x := rfl

def slotCap : F.slot K d ⟶d F.cap S K d :=
  F.capLift S K d (fun t _ => F.res (subset_panes S K t) d)
    (fun hs i x => (F.to_res (subset_panes ..) d).map_trans (F.panesTo S K d hs i) x)

set_option backward.isDefEq.respectTransparency.types false in
theorem capEval_slot (t) (ht : 0 ≤ t) (x) :
    (F.capEval S K d t ht).f ((F.slotCap S K d).f x) =
      (F.res (subset_panes S K t) d).f x := by rw [slotCap, capEval_lift]

theorem capEval_surj (t) (ht : 0 ≤ t) : Surjective (F.capEval S K d t ht).f := by
  intro x
  obtain ⟨x,rfl⟩ := F.res_surj (subset_panes S K t) d x
  exact ⟨_,F.capEval_slot S K d t ht x⟩

/-- Incidence between caps. The source can always look deep enough to land at
the requested depth in the target. -/
structure CapTo (T : List (ℝ →+o D)) (L : Set D) (c : D) : Prop where
  le : d ≤ c
  step : ∀ t, 0 ≤ t → ∃ s, 0 ≤ s ∧ F.To (panes S K s) d (panes T L t) c

variable {S K d}

theorem cap_via (hs : 0 ≤ s) (ht : 0 ≤ t)
    (i : F.To (panes S K s) d L c) (j : F.To (panes S K t) d L c)
    (x : F.cap S K d) :
    i.map.f ((F.capEval S K d s hs).f x) =
    j.map.f ((F.capEval S K d t ht).f x) := by
  rw [← F.capEval_short S K d hs (le_max_left _ t),
    ← F.capEval_short S K d ht (le_max_right s _),To.map_trans,To.map_trans]

namespace CapTo

omit [IsOrderedAddMonoid D] in
theorem refl (S K d) : F.CapTo S K d S K d :=
  ⟨le_rfl,fun _ ht => ⟨_,ht,.refl ..⟩⟩

variable {F}

omit [IsOrderedAddMonoid D] in
theorem trans {U M} (h : F.CapTo S K a T L b) (g : F.CapTo T L b U M c) :
    F.CapTo S K a U M c := by
  refine ⟨h.le.trans g.le,fun t ht => ?_⟩
  obtain ⟨s,hs,i⟩ := g.step t ht
  obtain ⟨r,hr,j⟩ := h.step s hs
  exact ⟨r,hr,j.trans i⟩

theorem map_exists (h : F.CapTo S K d T L c) :
    ∃ f : F.cap S K d ⟶d F.cap T L c,
      ∀ {s t} (hs : 0 ≤ s) (ht : 0 ≤ t)
      (i : F.To (panes S K s) d (panes T L t) c) (x),
      (F.capEval T L c t ht).f (f.f x) = i.map.f ((F.capEval S K d s hs).f x) := by
  choose r hr j using h.step
  refine ⟨F.capLift T L c (fun t ht =>
    (j t ht).map.comp (F.capEval S K d _ (hr t ht))) ?_, ?_⟩
  · intro s t hs k x
    simp only [Hom.comp_f, LinearMap.comp_apply, To.map_trans]
    apply cap_via
  · intro s t hs ht i x
    rw [capEval_lift,Hom.comp_f,LinearMap.comp_apply]
    apply cap_via

def map (h : F.CapTo S K d T L c) : F.cap S K d ⟶d F.cap T L c :=
  h.map_exists.choose

theorem eval_map (h : F.CapTo S K d T L c) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (i : F.To (panes S K s) d (panes T L t) c) (x) :
    (F.capEval T L c t ht).f (h.map.f x) = i.map.f ((F.capEval S K d s hs).f x) :=
  h.map_exists.choose_spec hs ht i x

theorem map_self (h : F.CapTo S K d S K d) (x) : h.map.f x = x := by
  ext t ht
  rw [h.eval_map ht ht (.refl ..), To.map_self]

theorem map_trans {U M} (h : F.CapTo S K a T L b) (g : F.CapTo T L b U M c) (x) :
    g.map.f (h.map.f x) = (h.trans g).map.f x := by
  ext t ht
  obtain ⟨s,hs,i⟩ := g.step t ht
  obtain ⟨r,hr,j⟩ := h.step s hs
  rw [g.eval_map hs ht i, h.eval_map hr hs j, To.map_trans,
    (h.trans g).eval_map hr ht (j.trans i)]

theorem diamond {U V M N} (h : F.CapTo S K a T L b) (i : F.CapTo T L b U M c)
    (j : F.CapTo S K a V N d) (k : F.CapTo V N d U M c) (x) :
    i.map.f (h.map.f x) = k.map.f (j.map.f x) := by rw [map_trans,map_trans]

theorem map_slot (h : F.CapTo S K d T L c) (i : F.To K d L c) (x) :
    h.map.f ((F.slotCap S K d).f x) = (F.slotCap T L c).f (i.map.f x) := by
  ext t ht
  obtain ⟨s,hs,j⟩ := h.step t ht
  rw [h.eval_map hs ht j,capEval_slot,capEval_slot]
  exact (F.to_res (subset_panes ..) _).diamond j i (F.to_res (subset_panes ..) _) x

end CapTo

variable (S)

omit [IsOrderedAddMonoid D] in
theorem capResTo (h : K ⊆ L) (d) : F.CapTo S K d S L d :=
  ⟨le_rfl,fun t ht => ⟨t,ht,F.to_res (panes_mono S h t) _⟩⟩

theorem capUpTo (K) (h : d ≤ c) : F.CapTo S K d S K c :=
  ⟨h,fun t ht => ⟨t,ht,F.to_up _ h⟩⟩

def capRes (h : K ⊆ L) (d) : F.cap S K d ⟶d F.cap S L d := (F.capResTo S h d).map

def capUp (K) (h : d ≤ c) : F.cap S K d ⟶d F.cap S K c := (F.capUpTo S K h).map

theorem capEval_res (h : K ⊆ L) (d t) (ht : 0 ≤ t) (x) :
    (F.capEval S L d t ht).f ((F.capRes S h d).f x) =
      (F.res (panes_mono S h t) d).f ((F.capEval S K d t ht).f x) :=
  (F.capResTo S h d).eval_map ht ht (F.to_res (panes_mono S h t) d) x

theorem capEval_up (K) (h : d ≤ c) (t) (ht : 0 ≤ t) (x) :
    (F.capEval S K c t ht).f ((F.capUp S K h).f x) =
      (F.up _ h).f ((F.capEval S K d t ht).f x) :=
  (F.capUpTo S K h).eval_map ht ht (F.to_up _ h) x

theorem capUp_self (K d) (x) : (F.capUp S K (le_refl d)).f x = x :=
  (F.capUpTo S K le_rfl).map_self x

theorem capUp_up (K) (h : a ≤ b) (i : b ≤ c) (x) :
    (F.capUp S K i).f ((F.capUp S K h).f x) = (F.capUp S K (h.trans i)).f x :=
  (F.capUpTo S K h).map_trans (F.capUpTo S K i) x

theorem capRes_up (h : K ⊆ L) (i : d ≤ c) (x) :
    (F.capRes S h c).f ((F.capUp S K i).f x) =
      (F.capUp S L i).f ((F.capRes S h d).f x) :=
  (F.capUpTo S K i).diamond (F.capResTo S h c) (F.capResTo S h d) (F.capUpTo S L i) x

variable (K d)

theorem cap_part (i : ℤ) (x : F.cap S K d) :
    x ∈ (F.cap S K d).part i ↔
      ∀ t (ht : 0 ≤ t), (F.capEval S K d t ht).f x ∈ (F.slot _ d).part i := by
  simp only [mem_part, Hom.p_f]
  exact ⟨fun h _ _ => congrArg _ h, F.cap_ext S K d⟩

theorem cap_cycles (i : ℤ) (x : F.cap S K d) :
    x ∈ (F.cap S K d).cycles i ↔
      ∀ t (ht : 0 ≤ t), (F.capEval S K d t ht).f x ∈ (F.slot _ d).cycles i := by
  constructor
  · exact fun h t ht => ⟨(F.capEval S K d t ht).homog h.1,(F.capEval S K d t ht).cycle h.2⟩
  · intro h
    refine ⟨(F.cap_part S K d i x).mpr (fun t ht => (h t ht).1), ?_⟩
    ext t ht
    rw [map_zero,← Hom.d_f]
    exact (h t ht).2

theorem cap_ext_cofinal {x y : F.cap S K d}
    (h : ∀ t, 0 ≤ t → ∃ s, ∃ hs : 0 ≤ s, t ≤ s ∧
      (F.capEval S K d s hs).f x = (F.capEval S K d s hs).f y) :
    x = y := by
  ext t ht
  obtain ⟨s,hs,i,h⟩ := h t ht
  rw [← F.capEval_short S K d ht i x,← F.capEval_short S K d ht i y,h]

theorem Pos.cap {F : Fabric R D} (hf : F.Pos)
    (S : List (ℝ →+o D)) (K : Set D) (d : D) : (F.cap S K d).Nonneg := by
  intro i hi x
  ext t ht
  rw [map_zero,← Hom.p_f]
  exact hf.slot _ _ i hi _

theorem Guard.cap_zero {F : Fabric R D} {K : Set D} (hg : F.Guard K a)
    (S : List (ℝ →+o D)) (i : b ≤ c) (hle : b+a ≤ c) (x) :
    (F.capUp S K i).f x = 0 := by
  ext t ht
  rw [capEval_up,map_zero]
  have h' : F.Guard (panes S K t) a :=
    ⟨hg.nonneg,fun d => (hg.le d).trans (F.den_subset (subset_panes ..) _)⟩
  exact h'.zero i hle _
