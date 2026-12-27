module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Relation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecLevel

/-!
# Auxiliary pencil with good fibers

Simultaneous simple fibers. Choose the sections over a fixed base field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil}

section
variable {s t : P.USec} {x : P.Point}

def ratio (P : Pencil) (s t : P.USec) (x : P.Point) : Qbar :=
  P.uVal x s / P.uVal x t

/-- Make s pass through x (assuming denominator t does not). -/
def aim (P : Pencil) (t : P.USec) (x : P.Point) : P.USec →ₗ[Qbar] P.USec where
  toFun s := s - P.ratio s t x • t
  map_add' := by intros; rw [ratio,map_add,add_div,add_smul]; unfold ratio; abel
  map_smul' := by intros; rw [ratio,map_smul,smul_eq_mul,mul_div_assoc,mul_smul,← smul_sub]; rfl

lemma val_aim (hne : P.uVal x t ≠ 0) (s : P.USec) : P.uVal x (P.aim t x s) = 0 := by
  simp [aim,ratio,div_mul_cancel₀ _ hne]

lemma aim_eq (h : P.uVal x s = 0) (t : P.USec) : P.aim t x s = s := by simp [aim,ratio,h]

lemma At.aim {k} (hs : P.At k s) (ht : P.At k t) (x) : P.At k (P.aim t x s) :=
  hs.sub (ht.smul _)

/-- No-common-zeros pair. -/
structure Clear (P : Pencil) (s t : P.USec) : Prop where
  left : P.At P.very s
  right : P.At P.very t
  sep (x : P.Point) : P.uVal x t = 0 → P.uVal x s ≠ 0

lemma At.zero_val (hs : P.At P.very s) : ∃ x, P.uVal x s = 0 := by
  by_cases ne : s = 0
  · exact ⟨Classical.ofNonempty,by simp [ne]⟩
  obtain ⟨x,hx⟩ := hs.zeros_support_nonempty ne P.very_pos
  exact ⟨x,(hs.mem_zeros_iff ne x).mp hx⟩

namespace Clear

lemma duo (h : P.Clear s t) : P.Duo P.very s t := by
  obtain ⟨x,hx⟩ := h.left.zero_val
  obtain ⟨y,hy⟩ := h.right.zero_val
  exact ⟨le_rfl,h.left,h.right,fun he ↦ h.sep y hy (by rw [he,map_zero]),
    x,hx,fun he ↦ h.sep x he hx⟩

lemma sub (h : P.Clear s t) (z : Qbar) : P.Clear (s - z • t) t :=
  ⟨h.duo.at_sub z,h.right,fun x hx ↦ by simpa [hx] using h.sep x hx⟩

lemma simple (h : P.Clear s t) (full : P.IsFull) :
    ∀ᶠ z : Qbar in cofinite, P.Simple P.very (s - z • t) :=
  h.duo.simple full (fun x hx ht ↦ (h.sep x ht hx).elim)

end Clear

open Finset

private lemma ground (F : Level) {p : Qbar → Prop} (h : ∀ᶠ z in cofinite, p z) :
    ∃ z ∈ F.toIntermediateField, p z := by
  have hinf : (↑F.toIntermediateField : Set Qbar).Infinite := Set.infinite_coe_iff.mp (by infer_instance)
  by_contra! hc
  exact hinf ((eventually_cofinite.mp h).subset hc)

/-- A palette of allowed numerators with room to move. -/
structure Palette (P : Pencil) (k : ℕ) (C : P.USec → Prop) : Prop where
  start : ∃ s, P.At k s ∧ C s
  move {s t : P.USec} : P.At k s → P.At k t → C s → C t ∨ (∃ m, P.uMon m = t) →
    ∃ᶠ z : Qbar in cofinite, C (s - z • t)

variable {k : ℕ} {C : P.USec → Prop}

private lemma general (pal : P.Palette k C) {ι : Type} [Finite ι] (f : ι → P.USec →ₗ[Qbar] Qbar)
    (h : ∀ i, ∃ s, P.At k s ∧ f i s ≠ 0) :
    ∃ s, P.At k s ∧ C s ∧ ∀ i, f i s ≠ 0 := by
  let := Fintype.ofFinite ι
  suffices ∀ I : Finset ι, ∃ s, P.At k s ∧ C s ∧ ∀ i ∈ I, f i s ≠ 0 by
    simpa using this univ
  intro I
  induction I using Finset.induction with
  | empty => obtain ⟨s,a⟩ := pal.start; exact ⟨s,a.1,a.2,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨s,hs,hsF,hsI⟩ := ih
    obtain ⟨m,hm⟩ : ∃ m : P.HMon k, f i (P.uMon m.1) ≠ 0 := by
      obtain ⟨s,hs,hne⟩ := h i
      by_contra! he
      exact hne (hs.zero _ he)
    have : ∀ᶠ z : Qbar in cofinite, ∀ j ∈ insert i I, f j (s - z • P.uMon m.1) ≠ 0 := by
      refine (finite_toSet _).eventually_all.mpr fun j hj ↦ ?_
      simp only [map_sub,map_smul,smul_eq_mul]
      apply Duo.vary_ne
      rcases mem_insert.mp hj with rfl | hj
      · exact .inr hm
      exact .inl (hsI j hj)
    obtain ⟨z,hz,hzI⟩ := ((pal.move hs (Grid.uMon_pure m) hsF (.inr ⟨_,rfl⟩)).and_eventually this).exists
    exact ⟨_,hs.sub ((Grid.uMon_pure m).smul z),hz,hzI⟩

private lemma vary_simple (full : P.IsFull) (le : P.very ≤ k)
    (hs : P.At k s) (ht : P.At k t)
    (hx : P.uVal x s = 0) (hjet : P.uJet x 1 s ≠ 0)
    (h : ∀ y ∈ s.zeros.support, y ≠ x → P.uVal y t ≠ 0) :
    ∀ᶠ z : Qbar in cofinite, P.Simple k (s - z • t) := by
  have ne : s ≠ 0 := fun he ↦ hjet (by rw [he,map_zero])
  have mult : s.zeros x = 1 := by
    exact_mod_cast (hs.zeros_eq ne x).trans ((P.order_one_iff ..).mpr ⟨hx,hjet⟩)
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ s.zeros.support, y ≠ x := by
    by_contra! bad
    have one : 1 < k * P.deg := by have := P.le_very.trans (Nat.mul_le_mul_right _ le); omega
    rw [← hs.zeros_sum ne,Finsupp.sum_eq_single x, mult] at one
    · exact (lt_irrefl _ one)
    · intro y hy hn; exact (hn (bad y (Finsupp.mem_support_iff.mpr hy))).elim
    · simp
  have d : P.Duo k s t := ⟨le,hs,ht,ne,y,(hs.mem_zeros_iff ne _).mp hy,h y hy hne⟩
  apply d.simple full
  intro y hy he
  by_cases hn : y = x
  · rwa [hn]
  exact (h y ((hs.mem_zeros_iff ne _).mpr hy) hn he).elim

/-- Bertini, choosing numerator with denominator given. -/
lemma IsFull.numerator (full : P.IsFull) (le : P.very ≤ k)
    (pal : P.Palette k C) (S : Finset P.Point)
    (ht : P.At k t) (ne : t ≠ 0) (htS : ∀ x ∈ S, P.uVal x t ≠ 0) :
    ∃ s, P.At k s ∧ (∀ x, P.uVal x t = 0 → P.uVal x s ≠ 0) ∧ C s ∧
      Set.InjOn (P.ratio s t) S ∧ ∀ x ∈ S, P.Simple k (P.aim t x s) := by
  -- Choose initial numerator s.
  let f : (S ⊕ t.zeros.support) → P.USec →ₗ[Qbar] Qbar :=
    Sum.elim (fun x ↦ P.uJet x 1 ∘ₗ P.aim t x) (fun x ↦ (P.uVal x).toLinearMap)
  have hf : ∀ i, ∃ s, P.At k s ∧ f i s ≠ 0 := by
    rintro (x|x)
    · obtain ⟨s,hs,h0,h1⟩ := full.jet_at le x 0 1
      refine ⟨s,hs,?_⟩
      change P.uJet x 1 (P.aim t x s) ≠ 0
      rw [aim_eq h0,h1]
      exact one_ne_zero
    · obtain ⟨s,hs,h0,_⟩ := full.jet_at le x 1 0
      exact ⟨s,hs,h0.symm ▸ one_ne_zero⟩
  obtain ⟨s,hs,hsF,hsf⟩ := general pal f hf
  -- Choose direction r.
  let T (x) := ((P.aim t x s).zeros.support ∪ S).erase x
  let g : ((x : S) × T x) → P.USec →ₗ[Qbar] Qbar :=
    fun i ↦ (P.uVal i.2).toLinearMap ∘ₗ P.aim t i.1

  have hg : ∀ i, ∃ r, P.At k r ∧ g i r ≠ 0 := by
    intro i
    obtain ⟨r,hr,h0,h1⟩ := full.separate_at le (mem_erase.mp i.2.property).1.symm 0 1
    refine ⟨r,hr,?_⟩
    change P.uVal i.2 (P.aim t i.1 r) ≠ 0
    rw [aim_eq h0,h1]; exact one_ne_zero
  obtain ⟨r,hr,hrF,hrg⟩ := general pal g hg
  have simp : ∀ᶠ z : Qbar in cofinite, ∀ x ∈ S, P.Simple k (P.aim t x (s - z • r)) := by
    refine S.finite_toSet.eventually_all.mpr fun x hx ↦ ?_
    simp only [map_sub,map_smul]
    exact vary_simple full le (hs.aim ht x) (hr.aim ht x) (val_aim (htS x hx) s)
      (hsf (.inl ⟨x,hx⟩)) fun y hy hn ↦ hrg ⟨⟨x,hx⟩,y,mem_erase.mpr ⟨hn,mem_union_left _ hy⟩⟩
  have sep : ∀ᶠ z : Qbar in cofinite, ∀ y ∈ t.zeros.support, P.uVal y (s - z • r) ≠ 0 := by
    refine (finite_toSet _).eventually_all.mpr fun y hy ↦ ?_
    simp only [map_sub,map_smul,smul_eq_mul]
    exact Duo.vary_ne (.inl (hsf (.inr ⟨y,hy⟩)))
  have avoid : ∀ᶠ z : Qbar in cofinite, ∀ i, g i (s - z • r) ≠ 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    simp only [map_sub,map_smul,smul_eq_mul]
    exact Duo.vary_ne (.inr (hrg i))
  obtain ⟨z,hz,A,H,I⟩ :=
    ((pal.move hs hr hsF (.inl hrF)).and_eventually (avoid.and (sep.and simp))).exists
  refine ⟨_,hs.sub (hr.smul z),fun x hx ↦ H x ((ht.mem_zeros_iff ne x).mpr hx),hz,?_,I⟩
  intro x hx y hy eq
  by_contra different
  apply A ⟨⟨x,hx⟩,y,mem_erase.mpr ⟨Ne.symm different,mem_union_right _ hy⟩⟩
  change P.uVal y (_ - P.ratio _ _ x • _) = _
  rw [eq]
  exact val_aim (htS y hy) _

end

open Finset
variable {x : P.Point}

def denominator (P : Pencil) (b : Qbar) := P.linearForm b ^ P.very

variable {F : Level} {S : Finset P.Point}

lemma denominator_ne (P : Pencil) (b) : P.denominator b ≠ 0 :=
  pow_ne_zero _ (P.linearForm_ne_zero b)

lemma denominator_level (hF : P.AtLevel F) {b : Qbar} (hb : b ∈ F.toIntermediateField) :
    (P.denominator b).AtLevel F :=
  Sec.AtLevel.pow (fun _ ↦ hF) (Sec.AtLevel.ofMon.sub (Sec.AtLevel.ofMon.smul hb)) _

/-- Auxiliary pencil. -/
structure Mirror (P : Pencil) (F : Level) (S : Finset P.Point) where
  b : Qbar
  s : P.USec
  clear : P.Clear s (P.denominator b)
  bF : b ∈ F.toIntermediateField
  sF : s.AtLevel F
  den : ∀ x ∈ S, P.uVal x (P.denominator b) ≠ 0
  clean : ∀ x ∈ S, P.Simple P.very (P.aim (P.denominator b) x s)

lemma IsFull.mirror (full : P.IsFull) (F : Level) (S : Finset P.Point) :
    Nonempty (P.Mirror F S) := by
  have den : ∀ᶠ b in cofinite, ∀ x ∈ S, P.uVal x (P.denominator b) ≠ 0 := by
    refine S.finite_toSet.eventually_all.mpr fun x _ ↦ ?_
    filter_upwards [eventually_cofinite_ne (P.x0 x)] with b hb
    rw [denominator,map_pow]
    apply pow_ne_zero
    intro h
    exact hb (((P.order_linearForm_ne_zero b x).mp ((P.order_ne_zero_iff ..).mpr h)).2.symm)
  obtain ⟨b,hb,H⟩ := ground F den

  have pal : P.Palette P.very (fun s ↦ s.AtLevel F) := by
    refine ⟨⟨0,Sec.pure_zero _ _,Sec.AtLevel.zero⟩,fun {s t} _ _ hs ht bad ↦ ?_⟩
    have tF : t.AtLevel F := ht.elim id fun ⟨_,e⟩ => e ▸ Sec.AtLevel.ofMon
    obtain ⟨z,hz,fail⟩ := ground F bad
    exact fail (hs.sub (tF.smul hz))
  have ht := At.power_one (P.pure_linearForm b) P.very
  obtain ⟨s,hs,sep,hsF,-,clean⟩ := full.numerator le_rfl pal S ht (P.denominator_ne b) H
  exact ⟨⟨b,s,⟨hs,ht,sep⟩,hb,hsF,H,clean⟩⟩

namespace Mirror

variable (m : P.Mirror F S)

abbrev t := P.denominator m.b

lemma tF (hF : P.AtLevel F) : m.t.AtLevel F := denominator_level hF m.bF

def z := P.ratio m.s m.t

def form (u : Qbar) := m.s - u • m.t

lemma at_form (u) : P.At P.very (m.form u) := m.clear.duo.at_sub u

lemma ne (u) : m.form u ≠ 0 := m.clear.duo.sub_ne u

lemma val_iff (u x) :
    P.uVal x (m.form u) = 0 ↔ P.uVal x m.t ≠ 0 ∧ m.z x = u := by
  by_cases h : P.uVal x m.t = 0
  · exact iff_of_false ((m.clear.sub u).sep x h) (fun he ↦ he.1 h)
  rw [form,map_sub,map_smul,smul_eq_mul,sub_eq_zero,and_iff_right h,z,ratio,div_eq_iff h]

lemma hits (hx : x ∈ S) : P.uVal x (m.form (m.z x)) = 0 :=
  (m.val_iff ..).mpr ⟨m.den x hx,rfl⟩

lemma simple_z (hx : x ∈ S) : P.Simple P.very (m.form (m.z x)) := m.clean x hx

lemma simple (full : P.IsFull) : ∀ᶠ u in cofinite, P.Simple P.very (m.form u) :=
  m.clear.simple full


end Mirror

lemma IsFull.through (full : P.IsFull) (x : P.Point) :
    ∃ s, P.Simple P.very s ∧ P.uVal x s = 0 := by
  obtain ⟨m⟩ := full.mirror (Classical.ofNonempty) {x}
  exact ⟨_,m.simple_z (mem_singleton_self x),m.hits (mem_singleton_self x)⟩

lemma IsFull.clear (full : P.IsFull) : ∃ s t, P.Clear s t :=
  let ⟨m⟩ := full.mirror (Classical.ofNonempty) ∅
  ⟨_,_,m.clear⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
