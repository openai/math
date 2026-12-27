module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Marker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Offers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Operators

/-!
# One-coordinate laws on a wire

`Ruler P a W` gives the flags for just one pencil on a wire,
requiring its individual laws. This suffices for most of the
diagonal argument; we do *not* require the joint laws between
different coordinates, in particular between the two halves
of the joined wire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

structure Ruler (P : Pencil) (a : ℚ) (W : Wire C) where
  arith : P.IsArith
  land : P.IsGeom
  pos : 0 < a
  jet : ∀ p, P.Point → Score (Subobject (W.obj p))
  full p x : (jet p x).level 0 = ⊤
  pull {p q} (e : p ≤ q) x t : ((jet q x).level t).pull (W.incl e) = (jet p x).level t
  u : Factorial
  factor : ℝ
  factor_pos : 0 < factor
  len : W.HasLengths factor
  displays p : W.Displays (fun _ : Unit => P) p (fun _ => jet p)
    u (fun _ => a) factor

variable {P : Pencil} {a : ℚ} {W : Wire C}

section
variable {L : Type*} [CompleteLattice L] (j : P.Point → Score L)

/-- Vanishing through a depth pattern. -/
def band (D : Pattern P) := ⨅ x, (j x).level (D x)

lemma le_band {D : Pattern P} {l} :
    l ≤ band j D ↔ ∀ x, l ≤ (j x).level (D x) := le_iInf_iff

lemma band_le (D) (x) : band j D ≤ (j x).level (D x) := iInf_le _ x

lemma band_anti : Antitone (band j) := fun _ D h =>
  (le_band j).mpr fun x => (band_le j D x).trans ((j x).antitone (Rat.cast_le.mpr (h x)))

lemma band_sup (D E) : band j (D ⊔ E) = band j D ⊓ band j E := by
  refine le_antisymm (le_inf (band_anti j le_sup_left) (band_anti j le_sup_right))
    ((le_band j).mpr fun x => ?_)
  rw [Finsupp.sup_apply]
  rcases le_total (D x) (E x) with h|h
  · rw [sup_eq_right.mpr h]
    exact inf_le_right.trans (band_le j E x)
  · rw [sup_eq_left.mpr h]
    exact inf_le_left.trans (band_le j D x)

variable {j} (hf : ∀ x, (j x).level 0 = ⊤)
include hf

lemma band_zero : band j 0 = ⊤ := by simp [band,hf]

lemma band_single (x : P.Point) (t : ℚ) :
    band j (Finsupp.single x t) = (j x).level t := by
  apply le_antisymm
  · simpa using band_le j (Finsupp.single x t) x
  rw [le_band]
  intro y
  rcases eq_or_ne y x with rfl|ne
  · simp
  · simp [ne,hf]

lemma band_eq (D : Pattern P) :
    band j D = D.support.inf fun x => (j x).level (D x) := by
  refine le_antisymm (Finset.le_inf fun x _ => band_le _ _ x)
    ((le_band j).mpr fun x => ?_)
  by_cases hx : x ∈ D.support
  · exact Finset.inf_le hx
  · simp [Finsupp.notMem_support_iff.mp hx,hf]

end

namespace Ruler
variable (X : Ruler P a W)

/-- Jet submodule on the union. -/
def deep (x : P.Point) (t : ℝ) : Submodule (R C) W.Union :=
  ⨆ p, (W.put ((X.jet p x).level t)).sub

lemma mono_put_jet (x : P.Point) (t : ℝ) :
    Monotone (fun p => W.put ((X.jet p x).level t)) := by
  intro p q h; dsimp only
  rw [← W.put_push h]
  apply W.put_mono
  rw [Subobject.push_le_iff_le_pull,X.pull]

@[simp] lemma emb_mem_deep (p x t f) :
    W.emb p f ∈ X.deep x t ↔ f ∈ (X.jet p x).level t := by
  unfold deep
  rw [Submodule.mem_iSup_of_directed]
  · constructor
    · rintro ⟨q,hf⟩
      have h : p ≤ p ⊔ q := le_sup_left
      rw [← X.pull h, mem_pull, ← W.emb_mem_put, W.emb_incl]
      exact X.mono_put_jet x t le_sup_right hf
    · exact fun hf => ⟨p,(W.emb_mem_put ..).mpr hf⟩
  · exact (X.mono_put_jet x t).directed_le

lemma deep_anti (x) : Antitone (X.deep x) := fun _ _ h =>
  iSup_mono fun p => W.put_mono ((X.jet p x).antitone h)

@[simp] lemma deep_zero (x) : X.deep x 0 = ⊤ := by
  ext f
  obtain ⟨p,f,rfl⟩ := W.exists_emb f
  simp [X.full]

lemma deep_nonpos (x) {t} (ht : t ≤ 0) : X.deep x t = ⊤ :=
  top_unique ((X.deep_zero x).symm.le.trans (X.deep_anti x ht))

def van (D : Pattern P) : Submodule (R C) W.Union :=
  ⨅ x, X.deep x (D x)

lemma mem_van (D : Pattern P) (f) :
    f ∈ X.van D ↔ ∀ x, f ∈ X.deep x (D x) := Submodule.mem_iInf _

@[simp] lemma emb_mem_van (p D f) :
    W.emb p f ∈ X.van D ↔ f ∈ band (X.jet p) D := by
  rw [X.mem_van]
  simp only [X.emb_mem_deep]
  constructor
  · rw [band_eq (X.full p), mem_finset_inf]
    exact fun h x _ => h x
  · exact fun h x => FM.mem_of_le (band_le (X.jet p) D x) h

lemma pull_band {p q} (e : p ≤ q) (D) :
    (band (X.jet q) D).pull (W.incl e) = band (X.jet p) D := by
  simp only [band,Subobject.pull_iInf,X.pull]

lemma mem_put_band (p D f) :
    f ∈ W.put (band (X.jet p) D) ↔ f ∈ W.span p ∧ f ∈ X.van D := by
  rw [W.mem_put,W.mem_span]
  constructor
  · rintro ⟨f,h,rfl⟩
    exact ⟨⟨f,rfl⟩,(X.emb_mem_van ..).mpr h⟩
  · rintro ⟨⟨f,rfl⟩,h⟩
    exact ⟨_, (X.emb_mem_van ..).mp h,rfl⟩

lemma van_anti : Antitone X.van := fun _ _ h =>
  iInf_mono fun x => X.deep_anti x (Rat.cast_le.mpr (h x))

@[simp] lemma van_zero : X.van 0 = ⊤ := by simp [van]

@[simp] lemma van_sup (D E) : X.van (D ⊔ E) = X.van D ⊓ X.van E := by
  ext f
  obtain ⟨p,f,rfl⟩ := W.exists_emb f
  simp [band_sup]

@[simp] lemma van_single (x) (t : ℚ) :
    X.van (Finsupp.single x t) = X.deep x t := by
  ext f
  obtain ⟨p,f,rfl⟩ := W.exists_emb f
  simp [band_single (X.full p)]

variable (S : Submodule (R C) W.Union)

/-- Can execute a plan within S. -/
def Can (c : Pole) (D E G : Pattern P) : Prop :=
  ∀ {p f}, f ∈ W.span p → f ∈ S → f ∈ X.van G →
    ∃ g ∈ W.span (p+c), g ∈ S ∧ f-g ∈ X.van D ∧ g ∈ X.van E

def Splittable : Prop := ∀ {c D E G}, Plan a c D E G → X.Can S c D E G

lemma splittable (h : ∀ {T}, Offers id a T → ∀ (t u : ℚ), 0 ≤ t → 0 ≤ u → t+u ≤ 1 →
    X.Can S (T.net u) (t • T.left) (u • T.right ⊔ T.keep) T.need) :
    X.Splittable S := by
  intro c D E G m
  induction m with
  | zero => exact fun _ _ _ => ⟨0,zero_mem _,zero_mem _,by simp,zero_mem _⟩
  | id => exact fun hf hs _ => ⟨_,by simpa using hf,hs,by simp,by simp⟩
  | offer e ht hu htu => exact h e _ _ ht hu htu
  | flip p ih =>
    intro _ f hf hs hv
    obtain ⟨g,hg,gs,d,e⟩ := ih hf hs hv
    exact ⟨_, sub_mem (W.span_mono (le_add_of_nonneg_right p.fee.nonneg) hf) hg,
      sub_mem hs gs, by simpa, d⟩
  | mono _ d e g ih =>
    intro _ _ hf hs hv
    obtain ⟨_,hg,gs,x,y⟩ := ih hf hs (X.van_anti g hv)
    exact ⟨_,hg,gs,X.van_anti d x, X.van_anti e y⟩
  | thenDo _ _ h r s ih jh =>
    intro _ _ hf hs hv
    obtain ⟨_,hg,gs,d,e⟩ := ih hf hs hv
    obtain ⟨_,hk,ks,d',e'⟩ := jh hg gs e
    rw [van_sup, ← add_assoc]
    exact ⟨_,hk,ks,by simpa using add_mem d (X.van_anti h d'),
      by simpa using sub_mem (X.van_anti r e) (X.van_anti s d'),e'⟩

end Ruler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
