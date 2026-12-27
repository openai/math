module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BandAlg.Proj

/-!
# Germ depths and branch tags
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Filter Topology

/-- Cells around a frequency, ordered by refinement. -/
def cells (q : Plane) : Filter Cell where
  sets := {s | ∃ U : Cell, q ∈ U ∧ ∀ V : Cell, q ∈ V → V ≤ U → V ∈ s}
  univ_sets := ⟨⊤,Cell.mem_top _,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := fun ⟨U,h,h'⟩ le => ⟨U,h,fun V m r => le (h' V m r)⟩
  inter_sets := fun ⟨U,h,h'⟩ ⟨V,g,g'⟩ => ⟨U ⊓ V, Cell.mem_inf.mpr ⟨h,g⟩, fun W m r =>
    ⟨h' W m (r.trans inf_le_left), g' W m (r.trans inf_le_right)⟩⟩

variable {q : Plane} {U V : Cell}

lemma eventually_cells {p : Cell → Prop} :
    (∀ᶠ V in cells q, p V) ↔ ∃ U : Cell, q ∈ U ∧ ∀ V : Cell, q ∈ V → V ≤ U → p V :=
  Iff.rfl

instance : (cells q).NeBot :=
  ⟨fun h => by
    have hh : ∀ᶠ _ in cells q, False := by simp [h]
    obtain ⟨U,m,b⟩ := eventually_cells.mp hh
    exact b U m le_rfl⟩

lemma cells_mem (q : Plane) : ∀ᶠ V in cells q, q ∈ V :=
  ⟨⊤,Cell.mem_top _,fun _ m _ => m⟩

lemma cells_le (m : q ∈ U) : ∀ᶠ V in cells q, V ≤ U :=
  ⟨U,m,fun _ _ h => h⟩

lemma cells_exists {p : Cell → Prop} (h : ∀ᶠ V in cells q, p V) :
    ∃ V : Cell, q ∈ V ∧ p V := ((cells_mem q).and h).exists

variable {p : Nat.Primes} {A : BandAlg (CPlus p)} {P : Page}
variable {K : Type} [Field K] [NumberField K] {j : ℤ} {σ : K →+* CPlus p} {k k' : ℕ} {a b : ℝ}

namespace Twist

variable {x : Twist (Font p A) K}

lemma Tag.proj (hx : Tag j σ k x) (P : Page) (U : Cell) :
    Tag j σ k (A.twistProj P U x) := hx.map (A.fontProj P U)

lemma Tag.refine_cell (hx : Tag j σ k (A.twistProj P U x)) (le : V ≤ U) :
    Tag j σ k (A.twistProj P V x) := by
  rw [← A.twistProj_mono _ _ le]; exact hx.proj _ _

lemma Tint.proj (hx : Tint j σ k b x) (P : Page) (U : Cell) :
    Tint j σ k b (A.twistProj P U x) := hx.map (A.fontProj P U)

lemma Tint.refine_cell (hx : Tint j σ k b (A.twistProj P U x)) (le : V ≤ U) :
    Tint j σ k b (A.twistProj P V x) := by
  rw [← A.twistProj_mono _ _ le]; exact hx.proj _ _

end Twist

namespace Font

variable {x : Font p A}

lemma Depth.proj (hx : Depth k b x) (P : Page) (U : Cell) :
    Depth k b (A.fontProj P U x) := hx.map (A.fontProj P U)

lemma Depth.refine_cell (hx : Depth k b (A.fontProj P U x)) (le : V ≤ U) :
    Depth k b (A.fontProj P V x) := by
  rw [← A.fontProj_mono _ _ le]; exact hx.proj _ _

end Font

namespace BandAlg

section
variable (A P)

def GDepth (q : Plane) (k : ℕ) (b : ℝ) (x : Font p A) : Prop :=
  ∀ a < b, ∃ U : Cell, q ∈ U ∧ Font.Depth k a (A.fontProj P U x)

def GTint (q : Plane) (j : ℤ) (σ : K →+* CPlus p) (m : ℕ) (b : ℝ)
    (x : Twist (Font p A) K) : Prop :=
  ∀ a < b, ∃ U : Cell, q ∈ U ∧ Twist.Tint j σ m a (A.twistProj P U x)
end

namespace GDepth
open Font

variable {x y : Font p A}

lemma mono (hx : A.GDepth P q k b x) (hk : k' ≤ k) (hab : a ≤ b) : A.GDepth P q k' a x := by
  intro c lt
  obtain ⟨U,m,h⟩ := hx c (lt.trans_le hab)
  exact ⟨U,m,h.mono hk le_rfl⟩

lemma of (m : q ∈ U) (hx : Depth k b (A.fontProj P U x)) : A.GDepth P q k b x :=
  fun _ lt => ⟨U,m,hx.mono le_rfl lt.le⟩

lemma of_total (hx : Depth k b x) : A.GDepth P q k b x :=
  .of (Cell.mem_top q) (by simpa)

@[simp] lemma zero : A.GDepth P q k b 0 := of_total .zero

@[simp] lemma zero_count : A.GDepth P q 0 b x := of_total .zero_count

lemma nonpos (hb : b ≤ 0) : A.GDepth P q k b x := of_total (.nonpos hb)

@[simp] lemma zero_bound : A.GDepth P q k 0 x := nonpos le_rfl

lemma of_forall_lt (h : ∀ a < b, A.GDepth P q k a x) : A.GDepth P q k b x := by
  intro _ lt
  obtain ⟨_,u,v⟩ := exists_between lt
  exact h _ v _ u

lemma near (hx : A.GDepth P q k b x) (lt : a < b) :
    ∀ᶠ r in 𝓝 q, A.GDepth P r k a x := by
  obtain ⟨U,m,h⟩ := hx a lt
  exact (U.isOpen.eventually_mem m).mono fun _ m' => of m' h

lemma cells (hx : A.GDepth P q k b x) (lt : a < b) :
    ∀ᶠ U in cells q, Depth k a (A.fontProj P U x) := by
  obtain ⟨U,m,h⟩ := hx a lt
  exact ⟨U,m,fun _ _ le => h.refine_cell le⟩

lemma add (hx : A.GDepth P q k b x) (hy : A.GDepth P q k b y) : A.GDepth P q k b (x+y) := by
  intro _ lt
  apply cells_exists
  filter_upwards [hx.cells lt, hy.cells lt] with U h g
  rw [map_add]; exact h.add g

lemma neg (hx : A.GDepth P q k b x) : A.GDepth P q k b (-x) := by
  intro _ lt
  obtain ⟨U,m,h⟩ := hx _ lt
  exact ⟨U,m,by rw [map_neg]; exact h.neg⟩

lemma sub (hx : A.GDepth P q k b x) (hy : A.GDepth P q k b y) : A.GDepth P q k b (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma iff_of_sub (h : A.GDepth P q k b (x-y)) : A.GDepth P q k b x ↔ A.GDepth P q k b y :=
  ⟨fun hx => by simpa using hx.sub h, fun hy => by simpa using h.add hy⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Font p A}
    (h : ∀ i ∈ s, A.GDepth P q k b (f i)) : A.GDepth P q k b (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma smul (hx : A.GDepth P q k b x) (c : Ink p) : A.GDepth P q k b (c • x) := by
  intro _ lt
  obtain ⟨U,m,h⟩ := hx _ lt
  exact ⟨U,m,by rw [map_smul]; exact h.smul _⟩

lemma proj (hx : A.GDepth P q k b x) (U : Cell) : A.GDepth P q k b (A.fontProj P U x) := by
  intro _ lt
  obtain ⟨V,m,h⟩ := hx _ lt
  exact ⟨V,m,by rw [fontProj_proj]; exact h.refine_cell inf_le_left⟩

lemma proj_iff (m : q ∈ U) : A.GDepth P q k b (A.fontProj P U x) ↔ A.GDepth P q k b x := by
  refine ⟨fun hx a lt => ?_, fun h => h.proj U⟩
  obtain ⟨V,m',h⟩ := hx a lt
  rw [fontProj_proj] at h
  exact ⟨_,Cell.mem_inf.mpr ⟨m',m⟩,h⟩

lemma phi (i : ℤ) : A.GDepth P ((p:ℝ)^i • q) k ((p:ℝ)^i * b) (phi i x) ↔
    A.GDepth P q k b x := by
  have hp := Ink.pz_pos p i
  constructor
  · intro h a lt
    obtain ⟨V,m,g⟩ := h _ (mul_lt_mul_of_pos_left lt hp)
    refine ⟨V.dilate (((p:ℝ)^i)⁻¹), by simpa [Cell.mem_dilate], ?_⟩
    rwa [← Depth.phi i, phi_fontProj, ← Cell.dilate_mul, mul_inv_cancel₀ hp.ne', Cell.dilate_one]
  · intro h a lt
    obtain ⟨U,m,g⟩ := h _ ((div_lt_iff₀' hp).mpr lt)
    refine ⟨U.dilate ((p:ℝ)^i), (Cell.smul_mem_dilate hp.ne').mpr m, ?_⟩
    rwa [← Depth.phi i, phi_fontProj, mul_div_cancel₀ _ hp.ne'] at g

end GDepth

namespace GTint
open Twist

variable {x y : Twist (Font p A) K}

lemma mono (hx : A.GTint P q j σ k b x) (hk : k' ≤ k) (hab : a ≤ b) : A.GTint P q j σ k' a x := by
  intro c lt
  obtain ⟨U,m,h⟩ := hx c (lt.trans_le hab)
  exact ⟨U,m,h.mono hk le_rfl⟩

lemma of (m : q ∈ U) (hx : Tint j σ k b (A.twistProj P U x)) : A.GTint P q j σ k b x :=
  fun _ lt => ⟨U,m,hx.mono le_rfl lt.le⟩

lemma of_total (hx : Tint j σ k b x) : A.GTint P q j σ k b x :=
  .of (Cell.mem_top q) (by simpa)

@[simp] lemma zero : A.GTint P q j σ k b 0 := of_total .zero

@[simp] lemma zero_order : A.GTint P q j σ 0 b x := of_total .zero_order

lemma nonpos (hb : b ≤ 0) : A.GTint P q j σ k b x := of_total (.nonpos hb)

@[simp] lemma zero_bound : A.GTint P q j σ k 0 x := nonpos le_rfl

lemma of_forall_lt (h : ∀ a < b, A.GTint P q j σ k a x) : A.GTint P q j σ k b x := by
  intro _ lt
  obtain ⟨_,u,v⟩ := exists_between lt
  exact h _ v _ u

lemma near (hx : A.GTint P q j σ k b x) (lt : a < b) :
    ∀ᶠ r in 𝓝 q, A.GTint P r j σ k a x := by
  obtain ⟨U,m,h⟩ := hx a lt
  exact (U.isOpen.eventually_mem m).mono fun _ m' => of m' h

lemma cells (hx : A.GTint P q j σ k b x) (lt : a < b) :
    ∀ᶠ U in cells q, Tint j σ k a (A.twistProj P U x) := by
  obtain ⟨U,m,h⟩ := hx a lt
  exact ⟨U,m,fun _ _ le => h.refine_cell le⟩

lemma add (hx : A.GTint P q j σ k b x) (hy : A.GTint P q j σ k b y) : A.GTint P q j σ k b (x+y) := by
  intro _ lt
  apply cells_exists
  filter_upwards [hx.cells lt, hy.cells lt] with U h g
  rw [map_add]; exact h.add g

lemma neg (hx : A.GTint P q j σ k b x) : A.GTint P q j σ k b (-x) := by
  intro _ lt
  obtain ⟨U,m,h⟩ := hx _ lt
  exact ⟨U,m,by rw [map_neg]; exact h.neg⟩

lemma sub (hx : A.GTint P q j σ k b x) (hy : A.GTint P q j σ k b y) : A.GTint P q j σ k b (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma iff_of_sub (h : A.GTint P q j σ k b (x-y)) : A.GTint P q j σ k b x ↔ A.GTint P q j σ k b y :=
  ⟨fun hx => by simpa using hx.sub h, fun hy => by simpa using h.add hy⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Twist (Font p A) K}
    (h : ∀ i ∈ s, A.GTint P q j σ k b (f i)) : A.GTint P q j σ k b (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma smul (hx : A.GTint P q j σ k b x) (c : Ink p) : A.GTint P q j σ k b (c • x) := by
  intro _ lt
  obtain ⟨U,m,h⟩ := hx _ lt
  exact ⟨U,m,by rw [map_smul]; exact h.smul _⟩

lemma proj (hx : A.GTint P q j σ k b x) (U : Cell) : A.GTint P q j σ k b (A.twistProj P U x) := by
  intro _ lt
  obtain ⟨V,m,h⟩ := hx _ lt
  exact ⟨V,m,by rw [twistProj_proj]; exact h.refine_cell inf_le_left⟩

lemma proj_iff (m : q ∈ U) : A.GTint P q j σ k b (A.twistProj P U x) ↔ A.GTint P q j σ k b x := by
  refine ⟨fun hx a lt => ?_, fun h => h.proj U⟩
  obtain ⟨V,m',h⟩ := hx a lt
  rw [twistProj_proj] at h
  exact ⟨_,Cell.mem_inf.mpr ⟨m',m⟩,h⟩

lemma phi (i : ℤ) : A.GTint P ((p:ℝ)^i • q) (j-i) σ k ((p:ℝ)^i * b) (phi i x) ↔
    A.GTint P q j σ k b x := by
  have hp := Ink.pz_pos p i
  constructor
  · intro h a lt
    obtain ⟨V,m,g⟩ := h _ (mul_lt_mul_of_pos_left lt hp)
    refine ⟨V.dilate (((p:ℝ)^i)⁻¹), by simpa [Cell.mem_dilate], ?_⟩
    rwa [← Tint.phi i, phi_twistProj, ← Cell.dilate_mul, mul_inv_cancel₀ hp.ne', Cell.dilate_one]
  · intro h a lt
    obtain ⟨U,m,g⟩ := h _ ((div_lt_iff₀' hp).mpr lt)
    refine ⟨U.dilate ((p:ℝ)^i), (Cell.smul_mem_dilate hp.ne').mpr m, ?_⟩
    rwa [← Tint.phi i, phi_twistProj, mul_div_cancel₀ _ hp.ne'] at g

end GTint


open Font

lemma GDepth.shift (ha : 0 ≤ a) {x : Font p A} :
    A.GDepth P q k (a+b) (Ink.shade p a • x) ↔ A.GDepth P q k b x := by
  constructor
  · intro h c lt
    obtain ⟨U,m,h⟩ := h (a+c) (by linarith)
    rw [map_smul, Depth.shift ha] at h
    exact ⟨U,m,h⟩
  · intro h c lt
    obtain ⟨U,m,h⟩ := h (c-a) (by linarith)
    rw [← Depth.shift ha, add_sub_cancel, ← map_smul] at h
    exact ⟨U,m,h⟩

lemma GDepth.p_mul {x : Font p A} :
    A.GDepth P q (k+1) b ((p : Ink p) • x) ↔ A.GDepth P q k b x := by
  simp only [GDepth, map_smul]
  simp only [Algebra.smul_def, map_natCast, Depth.p_mul]

open Twist

lemma GTint.base_mul {x : Twist (Font p A) K} (hx : A.GTint P q j σ k b x)
    (c : Twist (Ink p) K) : A.GTint P q j σ k b (base _ c * x) := by
  intro _ lt
  obtain ⟨U,m,h⟩ := hx _ lt
  exact ⟨U,m,by rw [twistProj_base_mul]; exact h.mul_left _⟩

end BandAlg

namespace Listener

open Twist
variable {D : Type} (l : Listener D A) (x : D → Twist (Ink p) K)

lemma tag_twist (hx : ∀ d, Tag j σ k (x d)) : Tag j σ k (l.twist x) := by
  simp only [Tag.ink, Dvd.dvd] at hx
  choose y hy using hx
  rw [funext hy, l.twist_mul_const, map_pow]
  exact dvd_mul_right ..

lemma twist_smul_const (c : Ink p) :
    l.twist (fun d => c • x d) = c • l.twist x := by
  rw [l.twist_smul, l.font_const, algebraMap_smul]

lemma tint_twist (hx : ∀ d, Tint j σ k b (x d)) : Tint j σ k b (l.twist x) := by
  unfold Tint at hx
  choose y hy using hx
  refine ⟨l.twist y, ?_⟩
  rw [← twist_smul_const, ← map_sub]; exact l.tag_twist _ hy

end Listener
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
