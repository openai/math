module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.License

/-!
# Constructing a taut operator from a line of sections of caps

Starting with sections at cochain level on uncut slots, increasing
compatibly, gives a taut operator on windows, hence also after cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC Local

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D} {a b : ℝ}
  {r s d t : D}

variable (F e)

/-- Window evaluator on the empty - slot cap. -/
def iris (d : D) (ha : 0 ≤ a) : F.cap [e] ∅ d ⟶d F.slot {e a} d :=
  (F.res (by simp [panes]) d).comp (F.capEval [e] ∅ d a ha)

theorem res_iris (d : D) (ha : 0 ≤ a) (x : F.cap [e] ∅ d) :
    (F.res (by simp [panes]) d).f ((F.iris e d ha).f x) =
      (F.capEval [e] ∅ d a ha).f x := by
  simp [iris, res, To.map_trans, To.map_self]

theorem iris_ext {x y : F.cap [e] ∅ d}
    (h : ∀ a (ha : 0 ≤ a), (F.iris e d ha).f x = (F.iris e d ha).f y) :
    x = y := by
  apply F.cap_ext
  intro a ha
  rw [← F.res_iris, ← F.res_iris, h]

theorem iris_surj (d : D) (ha : 0 ≤ a) : Surjective (F.iris e d ha).f :=
  (F.res_surj (by simp [panes]) d).comp (F.capEval_surj _ _ _ _ _)

theorem iris_up (h : d ≤ t) (ha : 0 ≤ a) (x) :
    (F.iris e t ha).f ((F.capUp [e] ∅ h).f x) =
      (F.up _ h).f ((F.iris e d ha).f x) := by
  simp [iris, capEval_up, res_up]

theorem iris_short (ha : 0 ≤ a) (h : a ≤ b) (x) :
    ((F.short_cover e ha h).map d).f ((F.iris e d (ha.trans h)).f x) =
      (F.iris e d ha).f x := by
  simp only [iris, Hom.comp_f, LinearMap.comp_apply]
  rw [← F.capEval_short _ _ _ ha h]
  unfold Covers.map res
  rw [To.map_trans, To.map_trans]

theorem iris_exact (d : D) (ha : 0 ≤ a) :
    Exact (F.capUp [e] ∅ (sub_le_self d (map_nonneg e ha))).f (F.iris e d ha).f := by
  intro x
  rw [← (F.capShort e (F.radReg_empty e) _ ha).ex]
  constructor
  · intro h
    rw [← F.res_iris, h, map_zero]
  · intro h
    simp [iris, h]

theorem iris_slotCap (d : D) (ha : 0 ≤ a) (x : F.slot ∅ d) :
    (F.iris e d ha).f ((F.slotCap [e] ∅ d).f x) =
      (F.res (Set.empty_subset _) d).f x := by
  simp [iris, capEval_slot, res, To.map_trans]

variable {F e}

theorem Taut.iris_cap (f : Taut F G e) (d : D) (ha : 0 ≤ a) (x : F.cap [e] ∅ d) :
    (G.iris e d ha).f ((f.cap ∅ d).f x) =
      ((f.op a ha).diag d).f ((F.iris e d ha).f x) := by
  have sub : {e a} ⊆ panes [e] ∅ a := by simp [panes]
  have ec : (f.op a ha).restrict (G.covers_subset sub) = (f.op a ha).cut sub := rfl
  conv_lhs =>
    unfold iris Taut.cap
    rw [Hom.comp_f, LinearMap.comp_apply, f.eval_extend _ _ _ ha (G.covers_subset sub),
      ← F.res_iris, ec, Op.diag, Op.cut_res_apply, res,res, To.map_trans, To.map_self]
  rfl

structure IrisLine (F G : Fabric R D) (e : ℝ →+o D) where
  f (d : D) : (F.w d).cx ⟶d G.cap [e] ∅ d
  up {d t : D} (h : d ≤ t) (x : (F.w d).space) :
    (G.capUp [e] ∅ h).f ((f d).f x) = (f t).f ⟨x, F.mono h x.2⟩

namespace IrisLine

variable (p : IrisLine F G e)

def draft (ha : 0 ≤ a) : Draft F G {e a} 0 where
  map := fun h => (G.iris e _ ha).comp
    ((G.capUp _ _ ((add_zero _).ge.trans h)).comp (p.f _))
  pre h k x := by
    simp only [Hom.comp_f, LinearMap.comp_apply]
    rw [← p.up h x, capUp_up]
  post h k x := by
    simp only [Hom.comp_f, LinearMap.comp_apply]
    rw [← iris_up, capUp_up]

def taut : Taut F G e where
  op _ ha := (p.draft ha).op
  short ha h := by
    apply Op.ext_rf
    intro d t k x
    rw [Op.restrict_rf_apply, Draft.op_rf, Draft.op_rf]
    exact iris_short G e ha h _

theorem taut_rf (ha : 0 ≤ a) (d : D) (x : (F.w d).space) :
    ((p.taut.op a ha).diag d).f ((F.rf _ d).f x)
      = (G.iris e d ha).f ((p.f d).f x) := by
  simp [taut, Op.diag, Draft.op_rf, draft, capUp_self]

theorem taut_cap (d : D) (x : (F.w d).space) :
    (p.taut.cap ∅ d).f ((F.slotCap [e] ∅ d).f ((F.rf ∅ d).f x)) =
      (p.f d).f x := by
  apply G.iris_ext
  intro a ha
  rw [Taut.iris_cap, iris_slotCap, res_rf, p.taut_rf]

theorem bijective (ha : 0 ≤ a) (d : D)
    (pull : ∀ x : (F.w d).space,
      (p.f d).f x ∈ Set.range (G.capUp [e] ∅ (sub_le_self d (map_nonneg e ha))).f →
      x.1 ∈ (F.w (d - e a)).space)
    (fill : ∀ y, ∃ x, (p.f d).f x - y ∈
      Set.range (G.capUp [e] ∅ (sub_le_self d (map_nonneg e ha))).f) :
    Bijective ((p.taut.op a ha).diag d).f := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := F.rf_surj _ _ z
    rw [taut_rf, G.iris_exact] at hz
    rw [F.rf_zero, F.den_singleton (map_nonneg e ha)]
    exact pull x hz
  · intro z
    obtain ⟨y, rfl⟩ := G.iris_surj e d ha z
    obtain ⟨x, hx⟩ := fill y
    exact ⟨_, (p.taut_rf ha d x).trans (by rw [← sub_eq_zero, ← map_sub, G.iris_exact]; exact hx)⟩

end IrisLine

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
