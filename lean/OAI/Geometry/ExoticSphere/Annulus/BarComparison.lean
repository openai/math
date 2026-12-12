import OAI.Geometry.ExoticSphere.Annulus.MinimalWords

/-!
Detect the faces of minimal words and use matching rigidity to prove the comparison of the two bars.
-/

/-! ## Detecting faces -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Function OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {ι : Type} {A B : ι → Cochain}

open scoped Classical TensorProduct

lemma stackIso_inj (i : ι) : Injective (DirectSumComplex.put A i) :=
  DirectSum.of_injective (β := fun i => (A i).V) i

lemma wrap_ne_iff (i : ι) (x y) :
    (TensorSum.wrap A B i).e x y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · exact fun h => ⟨by rintro rfl; simp at h, by rintro rfl; simp at h⟩
  · rintro ⟨a, b⟩ h
    have z : x ⊗ₜ[ℂ] y = 0 :=
      stackIso_inj (A := fun i => tensor (A i) (B i)) i (h.trans (map_zero _).symm)
    let β := Module.Free.chooseBasis ℂ (A i)
    apply a
    apply β.repr.injective
    rw [map_zero]
    refine Finsupp.ext (fun j => ?_)
    have h' := congrArg (TensorProduct.lid ℂ (B i))
      (congrArg (TensorProduct.map (β.coord j) LinearMap.id) z)
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul,
      LinearMap.id_apply, map_zero, map_zero, smul_eq_zero] at h'
    exact h'.resolve_right b

/-! ## Projection of head and slot -/

def skip : Option ℕ → Option ℕ
  | some (n+1) => some n
  | some 0 => none
  | none => none

def spike (u : Option ℕ) (p : ℤ) :=
  if u = some 0 then p+1 else p

def filter (a : ∀ i, DiscreteChain (A i)) (j : ι) (p : ℤ) (tail : ∀ i, Hom (B i) (B i)) :
    Hom (tensorSum A B) (tensorSum A B) :=
  TensorSum.map id _ _ _ _ (fun i => if i = j then DiscreteChain.proj (a i) p else blank _ _) tail

variable {a : ∀ i, DiscreteChain (A i)} {j : ι} {p : ℤ} {tail : ∀ i, Hom (B i) (B i)}

lemma filter_imp {i x y}
    (h : filter a j p tail ((TensorSum.wrap A B i).e x y) ≠ 0) :
    i = j ∧ tail i y ≠ 0 := by
  rw [filter, TensorSum.map_wrap] at h
  change (TensorSum.wrap A B i).e _ _ ≠ 0 at h
  rw [wrap_ne_iff] at h
  split at h
  · exact ⟨‹_›, h.2⟩
  exact (h.1 rfl).elim

lemma filter_ne {i x y q} (g : NonzeroInDegree _ q x) :
    filter a j p tail ((TensorSum.wrap A B i).e x y) ≠ 0 ↔
    i = j ∧ p = q ∧ tail i y ≠ 0 := by
  rw [filter, TensorSum.map_wrap]
  change (TensorSum.wrap A B i).e _ _ ≠ 0 ↔ _
  rw [wrap_ne_iff]
  split
  case isFalse e =>
    constructor
    · exact fun h => (h.1 rfl).elim
    · exact fun h => (e h.1).elim
  case isTrue e =>
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨e, ?_, h'⟩
      by_contra neq
      exact h ((A i).cx.proj_eq_zero_of_ne (fun d => neq (congrArg Prod.snd d)) g.1)
    · rintro ⟨-, rfl, h⟩
      exact ⟨fun z => g.2 (((A i).cx.mem_component.mp g.1).symm.trans z), h⟩

variable {M : BarData} {S : M.Obj → Prop} {n : ℕ}

namespace BarBounds
variable (m : BarBounds M S)

def tailScan : ∀ {n}, (Fin n → M.Obj) → Option ℕ →
    ∀ b, Hom (M.L.T n b) (M.L.T n b)
  | 0, _, _, b => (M.L.C b).id
  | _+1, w, i, b => filter (fun a => m.cyl a b) (w 0)
      (spike i 1) (tailScan (w ∘ Fin.succ) (skip i))

def scan (w : Fin (n+1) → M.Obj) (i : Fin (n+2)) :
    Hom (M.layer n) (M.layer n) :=
  filter m.rhs (w 0) (spike (some i.val) m.r)
    (m.tailScan (w ∘ Fin.succ) (skip (some i.val)))

lemma recover (b) (w v : Fin n → M.Obj) (nz : m.tip b v ≠ 0) :
    m.tailScan w none b (m.tip b v) ≠ 0 ↔ v = w := by
  induction n generalizing b with
  | zero =>
    exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => nz⟩
  | succ _ ih =>
    obtain ⟨g, t⟩ := m.tip_ne _ _ nz
    rw [tip, tailScan]
    refine (filter_ne (A := fun a => M.D.homComplex a b) (i := v 0) g).trans ?_
    rw [skip, ih _ _ _ t]
    constructor
    · rintro ⟨a, -, c⟩
      exact funext (Fin.cases a (fun i => congrFun c i))
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩

omit m in
private lemma skip_eq {C : Type} (f g : Fin (n+1) → C) :
    f = g ↔ f 0 = g 0 ∧ f ∘ Fin.succ = g ∘ Fin.succ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨a, b⟩; exact funext (Fin.cases a (fun i => congrFun b i))

private lemma shift {F : M.Obj → Cochain} (s : ∀ a, DiscreteChain (F a))
    (p : ℤ)
    (w : Fin (n+1) → M.Obj) (v : Fin (n+2) → M.Obj)
    (i : Fin (n+2))
    (r : F (v 0)) (d : M.L.T n (v 0)) (z : F (v (Fin.succ 0)))
    (gr : NonzeroInDegree _ p r) (gz : NonzeroInDegree _ (p+1) z)
    (t : m.tip (v (Fin.succ 0)) ((v ∘ Fin.succ) ∘ Fin.succ) ≠ 0)
    (ih : ∀ j : Fin (n+1),
      m.tailScan (w ∘ Fin.succ) (some j.val) _ d ≠ 0 ↔
        (v ∘ Fin.succ) ∘ j.succAbove = w ∘ Fin.succ) :
    filter s (w 0) (spike (some i.val) p) (m.tailScan (w ∘ Fin.succ) (skip (some i.val)))
      ((TensorSum.wrap _ _ _).e z (m.tip _ ((v ∘ Fin.succ) ∘ Fin.succ)) -
        (TensorSum.wrap _ _ _).e r d) ≠ 0 ↔
      v ∘ i.succAbove = w := by
  rw [CochainMap.map_sub]
  induction i using Fin.cases with
  | zero =>
    rw [Fin.val_zero, show spike (some 0) p = p+1 from rfl, skip]
    rw [show filter s (w 0) (p+1) (m.tailScan (w ∘ Fin.succ) none) ((TensorSum.wrap _ _ _).e r d)
      = 0 from of_not_not (fun h => by
        have := ((filter_ne (A := F) (i := v 0) gr).1 h).2.1
        omega)]
    rw [sub_zero, filter_ne (A := F) (i := v (Fin.succ 0)) gz, m.recover _ _ _ t,
      show v ∘ (0 : Fin (n+2)).succAbove = v ∘ Fin.succ by ext; simp,
      skip_eq (v ∘ Fin.succ) w]
    simp only [true_and, comp_apply]
  | succ j =>
    rw [Fin.val_succ, show spike (some (j.val+1)) p = p by simp [spike], skip]
    rw [show filter s (w 0) p (m.tailScan (w ∘ Fin.succ) (some j.val))
      ((TensorSum.wrap _ _ _).e z (m.tip _ ((v ∘ Fin.succ) ∘ Fin.succ)))
      = 0 from of_not_not (fun h => by
        have := ((filter_ne (A := F) (i := v (Fin.succ 0)) gz).1 h).2.1
        omega)]
    rw [zero_sub, neg_ne_zero, filter_ne (A := F) (i := v 0) gr, ih,
        skip_eq (v ∘ j.succ.succAbove) w]
    have e : (v ∘ j.succ.succAbove) ∘ Fin.succ =
        (v ∘ Fin.succ) ∘ j.succAbove := by ext; simp
    rw [e]
    simp

lemma tail_read (w : Fin n → M.Obj) (i : Fin (n+1)) (b v)
    (nz : m.tip b v ≠ 0) :
    m.tailScan w (some i.val) b (M.L.τ n b (m.tip b v)) ≠ 0 ↔
      v ∘ i.succAbove = w := by
  induction n generalizing b with
  | zero =>
    obtain ⟨g, t⟩ := m.tip_ne _ _ nz
    rw [tip, LeftModule.τ_zero]
    exact ⟨fun _ => funext fun j => Fin.elim0 j,
      fun _ => m.holdL _ _ g ⟨chosenGenerator_mem .., t⟩⟩
  | succ n ih =>
    obtain ⟨g, t⟩ := m.tip_ne _ _ nz
    obtain ⟨g', t'⟩ := m.tip_ne _ _ t
    rw [tip, LeftModule.τ_cons, tip, LeftModule.act_cons]
    refine m.shift (fun a => m.cyl a b) 1 w v i _
      (M.L.τ n (v 0) (m.tip (v 0) (v ∘ Fin.succ)))
      ((M.D.comp _ _ _).e (chosenGenerator _ 1) (chosenGenerator _ 1)) g
      ⟨?_, m.holdC _ _ _ g g'⟩ t' (fun j => ih _ j _ _ t)
    exact degree_add _ _ ▸ (M.D.comp _ _ _).deg g.1 g'.1

lemma scan_face (w : Fin (n+1) → M.Obj) (i) (v)
    (nz : m.word v ≠ 0) :
    m.scan w i (M.faceSum n (m.word v)) ≠ 0 ↔ v ∘ i.succAbove = w := by
  obtain ⟨g, t⟩ := m.word_ne _ nz
  obtain ⟨g', t'⟩ := m.tip_ne _ _ t
  rw [word, M.face_pairLayer, tip, M.first_cons]
  refine m.shift m.rhs m.r w v i _
    (M.L.τ n (v 0) (m.tip (v 0) (v ∘ Fin.succ)))
    ((M.R.act _ _).e (chosenGenerator _ m.r) (chosenGenerator _ 1)) g
    ⟨?_, m.holdR _ _ g g'⟩ t' (fun j => m.tail_read _ j _ _ t)
  exact degree_add _ _ ▸ (M.R.act _ _).deg g.1 g'.1

private lemma tail_support (w : Fin n → M.Obj) (u : Option ℕ)
    (b : (sub M S).Obj) (x) (k : Fin n) (bad : ¬ S (w k)) :
    m.tailScan w u b.val ((incl M S).T n b x) = 0 := by
  induction n generalizing b u with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    induction x using (sub M S).L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons a =>
      rw [BarMap.T_cons, tailScan]
      by_contra h
      obtain ⟨lab, nz⟩ := filter_imp (A := fun a => M.D.homComplex a b.val) (i := a.val) h
      induction k using Fin.cases with
      | zero => exact bad (lab ▸ a.property)
      | succ j => exact nz (ih _ _ _ _ j bad)

lemma scan_zero (w : Fin (n+1) → M.Obj) (i k) (bad : ¬ S (w k))
    {x} (hx : x ∈ minimalWord M S n) :
    m.scan w i x = 0 := by
  obtain ⟨x, rfl⟩ := hx
  change m.scan w i ((incl M S).layer n x) = 0
  induction x using (sub M S).layer_induction with
  | _zero => simp
  | _add => simp [*]
  | _box a =>
    rw [BarMap.layer_box, scan]
    by_contra h
    obtain ⟨lab, nz⟩ := filter_imp (A := M.R.C) (i := a.val) h
    induction k using Fin.cases with
    | zero => exact bad (lab ▸ a.property)
    | succ j => exact nz (m.tail_support _ _ _ _ j bad)

/-! `Relative` means the chain is a cycle modulo shadow. -/

def Relative (M : BarData) (S : M.Obj → Prop) : ∀ n, M.layer n → Prop
  | 0, _ => True
  | n+1, x => M.faceSum n x ∈ minimalWord M S n

private lemma alt (c : (Fin (n+1) → M.Obj) →₀ ℂ)
    (rel : Relative M S n (∑ w ∈ c.support, c w • m.word w))
    (w : Fin (n+1) → M.Obj)
    (hw : w ∈ c.support ∧ m.word w ≠ 0) (i : Fin (n+1))
    (unsafeSlot : ∃ k, k ≠ i ∧ ¬ S (w k)) :
    ∃ v, (v ∈ c.support ∧ m.word v ≠ 0) ∧ w i ≠ v i ∧ ∀ j, j ≠ i → w j = v j := by
  obtain ⟨k, hk, bad⟩ := unsafeSlot
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    by_contra no
    have zero := m.scan_zero (w ∘ i.succAbove) i j bad rel
    let f := ((m.scan (w ∘ i.succAbove) i).comp (M.faceSum n)).map
    change f _ = 0 at zero
    rw [map_sum, Finset.sum_eq_single_of_mem w hw.1, map_smul] at zero
    · exact (m.scan_face _ i w hw.2).mpr rfl
        ((smul_eq_zero.mp zero).resolve_left (Finsupp.mem_support_iff.mp hw.1))
    · intro v hv ne
      rw [map_smul]
      have z : f (m.word v) = 0 := by
        by_contra nz
        have nw : m.word v ≠ 0 := fun z => nz (by rw [z, map_zero])
        have e := (m.scan_face (w ∘ i.succAbove) i v nw).mp nz
        have off (j) (h : j ≠ i) : w j = v j := by
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
          exact congrFun e.symm k
        apply no
        refine ⟨v, ⟨hv, nw⟩, fun h => ne (Eq.symm ?_), off⟩
        funext j
        by_cases a : j = i
        · subst j; exact h
        exact off j a
      rw [z, smul_zero]

lemma relative_span (eq : m.r + m.l = 0) {x} (rel : Relative M S n x)
    (span : x ∈ Submodule.span ℂ (Set.range m.word)) :
    x ∈ minimalWord M S n := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp span
  apply Submodule.sum_mem
  intro w hw
  refine Submodule.smul_mem _ _ ?_
  by_cases z : m.word w = 0
  · rw [z]; exact Submodule.zero_mem _
  let supp := fun w => w ∈ c.support ∧ m.word w ≠ 0
  have info (w) (h : supp w) := m.word_ne _ h.2
  have tail (w) (h : supp w) := m.tip_has w (info w h).2
  exact m.word_minimalWord _ (m.pairingRigidity eq n supp (fun v h => (tail v h).2)
    (fun v h => ⟨_, (info v h).1⟩)
    (fun v h => (tail v h).1)
    (m.alt c rel)
    w ⟨hw, z⟩)

lemma relative_project (q : ℤ) (low : q ≤ n) {x} (rel : Relative M S n x)
    (g : x ∈ (M.layer n).G (degree q)) :
    m.project n x ∈ minimalWord M S n := by
  by_cases z : m.project n x = 0
  · rw [z]; exact Submodule.zero_mem _
  obtain ⟨a, b⟩ := m.minLayer n q x g z
  have := m.sum_nonneg
  apply m.relative_span (by omega) _ (b (by omega))
  cases n with
  | zero => trivial
  | succ n =>
    have sq : ∀ y, M.faceSum n (M.faceSum (n+1) y) = 0 := M.lengthComplex.bd_bd n
    have e : m.project (n+1) x =
        x - (M.faceSum (n+1) (m.raise (n+1) x) + m.raise n (M.faceSum n x)) := by
      rw [m.contraction]; abel
    rw [Relative, e, CochainMap.map_sub, CochainMap.map_add, sq, zero_add]
    exact Submodule.sub_mem _ rel (minimalWord_down (m.minimalWord_raise rel))

include m in
theorem exists_minimal_representative (q : ℤ) (low : q ≤ n) {x} (rel : Relative M S n x)
    (g : x ∈ (M.layer n).G (degree q)) :
    ∃ y, x - M.faceSum n y ∈ minimalWord M S n := by
  have hp := m.relative_project q low rel g
  cases n with
  | zero =>
    rw [m.project_zero] at hp
    exact ⟨0, by simpa⟩
  | succ n =>
    refine ⟨m.raise _ x, ?_⟩
    have := eq_sub_iff_add_eq.mpr (m.contraction n x)
    rw [this]
    rw [sub_sub, sub_sub_cancel]
    exact Submodule.add_mem _ hp (m.minimalWord_raise rel)

def Closed (M : BarData) : ∀ n, M.layer n → Prop
  | 0, _ => True
  | n+1, x => M.faceSum n x = 0

include m in
theorem isBoundary_of_low_degree (q : ℤ) (low : q < n) {x} (c : Closed M n x)
    (g : x ∈ (M.layer n).G (degree q)) :
    ∃ y, M.faceSum n y = x := by
  have z : m.project n x = 0 := by
    by_contra h
    have := m.sum_nonneg
    have := (m.minLayer n q x g h).1
    omega
  cases n with
  | zero =>
    rw [m.project_zero] at z
    exact ⟨0, by simp [z]⟩
  | succ n =>
    have h := m.contraction n x
    rw [z, show M.faceSum n x = 0 from c, CochainMap.map_zero, add_zero, sub_zero] at h
    exact ⟨_, h⟩

end BarBounds
end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

/-!
## The bar passes

Completes the bar argument.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Function OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open scoped Classical

/-! ## Split restriction -/

private def emptyPair (X Y Z : Cochain) : CategoryTheory.BigradedDG.Pairing X Y Z where
  e := 0
  deg _ _ _ _ _ _ := Submodule.zero_mem _
  diff := by intros; simp

namespace BarProjection

variable (M : BarData) (S : M.Obj → Prop)

private def tail : ∀ n (b : (sub M S).Obj), Hom (M.L.T n b.val) ((sub M S).L.T n b)
  | 0, b => (M.L.C b.val).id
  | n+1, b => M.L.cases fun a => if h : S a then
      ((sub M S).L.cons n ⟨a, h⟩ b).arg₂ (tail n ⟨a, h⟩)
    else emptyPair _ _ _

private def layer (n) : Hom (M.layer n) ((sub M S).layer n) :=
  M.cases fun b => if h : S b then
    ((sub M S).pairLayer n ⟨b, h⟩).arg₂ (tail M S n ⟨b, h⟩)
  else emptyPair _ _ _

private lemma tail_T (n b k) : tail M S n b ((incl M S).T n b k) = k := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    induction k using (sub M S).L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons a x k =>
      rw [BarMap.T_cons, tail]
      erw [LeftModule.cases_cons, dite_eq_left a.property]
      exact congrArg (((sub M S).L.cons n a b).e x) (ih a k)

private lemma layer_layer (n x) : layer M S n ((incl M S).layer n x) = x := by
  induction x using (sub M S).layer_induction with
  | _zero => simp
  | _add => simp [*]
  | _box b z k =>
    rw [BarMap.layer_box, layer, M.cases_pairLayer]
    erw [dite_eq_left b.property]
    exact congrArg (((sub M S).pairLayer n b).e z) (tail_T M S n b k)

private def split : M.bar →ₗ[ℂ] (sub M S).bar :=
  M.lengthComplex.caseL fun n => ((sub M S).inc n).comp (layer M S n).map

private lemma split_inc (n x) :
    split M S (M.inc n x) = (sub M S).inc n (layer M S n x) :=
  M.lengthComplex.caseL_inc _ n x

private lemma split_run : LeftInverse (split M S) (incl M S).onBar := by
  intro x
  induction x using (sub M S).lengthComplex.induction with
  | _zero => simp
  | _add => simp [*]
  | _inc n x =>
    change split M S ((incl M S).onBar ((sub M S).inc n x)) = _
    rw [BarMap.onBar_inc, split_inc, layer_layer]
    rfl

lemma injective : Injective (incl M S).onBar := (split_run M S).injective

lemma inc_injective (n) : Injective (M.inc n) :=
  stackIso_inj (A := M.layer) _

lemma in_minimalWord (n x) :
    x ∈ minimalWord M S n ↔ M.inc n x ∈ Set.range (incl M S).onBar := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (incl M S).onBar_inc n y⟩
  · rintro ⟨y, h⟩
    have l := split_run M S y
    rw [h, split_inc] at l
    rw [← l, BarMap.onBar_inc] at h
    exact ⟨_, inc_injective M n h⟩

end BarProjection

/-! ## Quotient test -/

variable {X Y : Cochain}

lemma gap_quotient (f : Hom X Y) (inj : Injective f)
    (cost : ∀ d y, y ∈ Y.G d → totalDegree d ≤ 0 → Y.d y ∈ Set.range f →
      ∃ z, y - Y.d z ∈ Set.range f) :
    Morita.ConeBound 1 (Morita.CohomologyMap.ofMap f) where
  inj := by
    intro d hd x gx z
    obtain ⟨x, g, c, rfl⟩ := X.surj_G gx
    obtain ⟨b, h⟩ := (Y.cl_eq0 (map_closed f c)).mp z
    let y := Y.cx.proj (d-step) b
    have e : Y.d y = f x := by
      rw [← Y.cx.mem_component.mp (show f x ∈ Y.G d from f.preservesDegree g), ← h]
      exact (Y.d_proj d b).symm
    obtain ⟨k, r, p⟩ := cost (d-step) y (Y.cx.mem_component.mpr (Y.cx.proj_idempotent ..))
      (by
        change d.1 - 1 + (d.2 - 0) ≤ 0
        change d.1+d.2 ≤ 1 at hd
        omega) ⟨x, e.symm⟩
    refine (X.cl_eq0 c).mpr ⟨r, inj ((f.commute_d r).trans ?_)⟩
    change Y.d _ = _
    rw [p, map_sub, Y.dd, e, sub_zero]
  surj := by
    intro d hd y gy
    obtain ⟨y, g, c, rfl⟩ := Y.surj_G gy
    obtain ⟨k, r, p⟩ := cost d y g (by omega) ⟨0, by simp [c]⟩
    have t : X.d r = 0 := by
      apply inj
      rw [show f (X.d r) = Y.d (f r) from f.commute_d r, p, map_sub, Y.dd, c]
      simp
    have ee : Morita.CohomologyMap.ofMap f (X.cl r t) = Y.cl y c :=
      Eq.symm ((Y.cl_eq c (map_closed f t)).mpr ⟨k, by rw [p]; abel⟩)
    refine ⟨_, X.coh.cx.mem_component.mpr (X.coh.cx.proj_idempotent d (X.cl r t)), ?_⟩
    refine (hom_proj (mapH f) d (X.cl r t)).trans ?_
    change Y.coh.cx.proj d (Morita.CohomologyMap.ofMap f _) = _
    rw [ee]
    exact Y.coh.cx.mem_component.mp gy

/-! ## Return from layers to total bar -/

variable {M : BarData} {S : M.Obj → Prop}

lemma DiscreteBar.single (h : DiscreteBar M) {d} {x} (g : x ∈ M.bar.G d) :
    x = 0 ∨ ∃ (n : ℕ) (y : M.layer n), d.1 = -(n : ℤ) ∧ y ∈ (M.layer n).G (degree d.2) ∧ M.inc n y =
      x := by
  refine M.lengthComplex.part (fun x => x = 0 ∨ ∃ (n : ℕ) (y : M.layer n), d.1 = -(n : ℤ) ∧
    y ∈ (M.layer n).G (degree d.2) ∧ M.inc n y = x) (Or.inl rfl) ?_ ?_ g
  · intro n y gy
    by_cases z : y = 0
    · exact .inl (by rw [z, map_zero])
    have e := h.layers n gy z
    change d.1 - -(n : ℤ) = 0 at e
    exact .inr ⟨n, y, sub_eq_zero.mp e,
      (show d-DoubleComplex.degreeShift n = degree d.2 from Prod.ext e (sub_zero _)) ▸ gy, rfl⟩
  · rintro x y (rfl | ⟨n,x,e,gx,rfl⟩) b
    · rwa [zero_add]
    rcases b with rfl | ⟨k,y,f,gy,rfl⟩
    · exact .inr ⟨_, _, e, gx, by rw [add_zero]⟩
    obtain rfl : n = k := by omega
    exact .inr ⟨_, _, e, Submodule.add_mem _ gx gy, map_add ..⟩

lemma DiscreteBar.total (h : DiscreteBar M) (n y) :
    M.bar.d (M.inc (n+1) y) = M.inc n (M.faceSum n y) := by
  rw [M.d_inc_succ, DiscreteChain.diff (h.layers _) y, map_zero, smul_zero, add_zero]

theorem BarBounds.passes (m : BarBounds M S) : InclusionBound M S where
  bounded := by
    intro d x g nz
    obtain ⟨x, gx, c, rfl⟩ := M.bar.surj_G g
    rcases m.single gx with rfl | ⟨n,x,e,gn,rfl⟩
    · exact (nz (M.bar.cl_zero c)).elim
    refine ⟨by omega, ?_⟩
    change 0 ≤ d.1 + d.2
    by_contra low
    have cl : BarBounds.Closed M n x := by
      cases n with
      | zero => trivial
      | succ n =>
        rw [m.total] at c
        exact BarProjection.inc_injective M n (c.trans (map_zero _).symm)
    obtain ⟨y, h⟩ := m.isBoundary_of_low_degree d.2 (by omega) cl gn
    exact nz ((M.bar.cl_eq0 c).mpr ⟨M.inc (n+1) y, by rw [m.total, h]⟩)
  gap := by
    refine gap_quotient _ (BarProjection.injective M S) ?_
    intro d x g low r
    rcases m.single g with rfl | ⟨n,x,e,gn,rfl⟩
    · exact ⟨0, 0, by simp⟩
    have cl : BarBounds.Relative M S n x := by
      cases n with
      | zero => trivial
      | succ n =>
        rw [m.total] at r
        exact (BarProjection.in_minimalWord M S n _).mpr r
    change d.1 + d.2 ≤ 0 at low
    obtain ⟨y, h⟩ := m.exists_minimal_representative d.2 (by omega) cl gn
    refine ⟨M.inc (n+1) y, ?_⟩
    rw [m.total, ← map_sub]
    exact (BarProjection.in_minimalWord M S n _).mp h

theorem barBounds_barComparison {N : BarData} (F : BarMap N M) (q : FullRestriction F S)
    (m : BarBounds (homologyBar M) S) :
    BarComparison (Morita.CohomologyMap.ofMap F.onBar) :=
  (fullRestriction_iff q).mpr ((homologyBar_iff M S m.toDiscreteBar).mpr m.passes)

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
