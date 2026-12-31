module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Sub
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Range

/-!
# Fabrics: a DC with subcomplexes indexed by twists

Formal slots and incidence maps. Regularity, guards, CRT. Represents the level of
twisted Čech objects and *strict* slot quotients (where a regular cut gives a short
exact sequence before taking cohomology). For use in the rectangular-frame,
portal and local arguments; cf. SI pp. around "inertia" and cut cubes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function DC

section

variable {D : Type} [AddCommGroup D]

/-- All twist corners for a set of cuts `K`, ending at `d`. -/
def corners (K : Set D) (d : D) : Set D :=
  {e | ∃ s : Finset D, (s : Set D) ⊆ K ∧ e = d - ∑ c ∈ s, c}

theorem mem_corners_self (K : Set D) (d : D) : d ∈ corners K d :=
  ⟨∅, by simp, by simp⟩

theorem corners_mono {K L : Set D} (h : K ⊆ L) (d) :
    corners K d ⊆ corners L d := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, hs.trans h, rfl⟩

@[simp]
theorem corners_empty (d : D) : corners ∅ d = {d} := by
  ext
  simp [corners]

theorem corners_add {K : Set D} {d e : D} (h : e ∈ corners K d) (a : D) :
    e + a ∈ corners K (d + a) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, hs, sub_add_eq_add_sub ..⟩

theorem corners_insert {K : Set D} {c : D} (hc : c ∉ K) (d) :
    corners (insert c K) d = corners K d ∪ corners K (d - c) := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    by_cases h : c ∈ s
    · right
      refine ⟨s.erase c, ?_, ?_⟩
      · intro a ha
        obtain ⟨hna,hsa⟩ := Finset.mem_erase.mp ha
        exact Or.resolve_left (hs hsa) hna
      · rw [sub_sub, Finset.add_sum_erase _ (fun x => x) h]
    · left
      exact ⟨s, fun a ha => Or.resolve_left (hs ha) (by rintro rfl; contradiction), rfl⟩
  · refine Set.union_subset (corners_mono (Set.subset_insert ..) _) ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨insert c s, ?_, ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset_insert hs
    · rw [Finset.sum_insert (fun h => hc (hs h)), sub_sub]

theorem corners_finite {K : Set D} (h : K.Finite) (d) : (corners K d).Finite := by
  induction K, h using Set.Finite.induction_on generalizing d with
  | empty => simp
  | @insert c K hc h ih =>
    rw [corners_insert hc]
    exact (ih _).union (ih _)

end

/-- A DC with an increasing family of subcomplexes. -/
structure Fabric (R D : Type) [Ring R] [PartialOrder D] where
  A : DC R
  w : D → A.Sub
  mono : Monotone w

namespace Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] (F : Fabric R D)

section

/-- The denominator generated at `d` by cuts in `K`. Non-effective cuts ignored. -/
def den (K : Set D) (d : D) : F.A.Sub :=
  ⨆ c ∈ K, ⨆ (_ : 0 ≤ c), F.w (d - c)

/-- Slot quotient at `d`. -/
def slot (K : Set D) (d : D) : DC R :=
  (F.den K d).interval (F.w d)

def rf (K : Set D) (d : D) : (F.w d).cx ⟶d F.slot K d :=
  (F.den K d).cut _

theorem rf_surj (K d) : Surjective (F.rf K d).f := (F.den K d).cut_surj _

theorem rf_zero (K d) (x : (F.w d).space) :
    (F.rf K d).f x = 0 ↔ (x : F.A) ∈ (F.den K d).space :=
  (F.den K d).cut_zero _ x

theorem le_den {K : Set D} {c : D} (hc : c ∈ K) (hn : 0 ≤ c) (d) :
    F.w (d - c) ≤ F.den K d := by
  unfold den
  exact le_iSup_of_le c (le_iSup_of_le hc (le_iSup_of_le hn le_rfl))

theorem den_le {K : Set D} {d : D} {B : F.A.Sub}
    (h : ∀ c ∈ K, 0 ≤ c → F.w (d - c) ≤ B) : F.den K d ≤ B := by
  unfold den
  exact iSup₂_le fun c hc => iSup_le (h c hc)

theorem den_subset {K L : Set D} (h : K ⊆ L) (d) : F.den K d ≤ F.den L d :=
  F.den_le fun _ hc hn => F.le_den (h hc) hn d

@[simp] theorem den_empty (d) : F.den ∅ d = ⊥ :=
  le_bot_iff.mp (F.den_le <| by simp)

theorem den_insert {c : D} (hc : 0 ≤ c) (K : Set D) (d) :
    F.den (insert c K) d = F.w (d - c) ⊔ F.den K d := by
  refine le_antisymm (F.den_le ?_)
    (sup_le (F.le_den (Set.mem_insert ..) hc d) (F.den_subset (Set.subset_insert ..) d))
  rintro a (rfl|ha) hn
  · exact le_sup_left
  · exact le_sup_of_le_right (F.le_den ha hn d)

theorem den_singleton {c : D} (hc : 0 ≤ c) (d) :
    F.den {c} d = F.w (d - c) := by
  simpa using F.den_insert hc ∅ d

variable [IsOrderedAddMonoid D]

theorem den_mono (K : Set D) : Monotone (F.den K) :=
  fun _ _ h => F.den_le fun _ hc hn =>
    (F.mono (sub_le_sub_right h _)).trans (F.le_den hc hn _)

theorem den_le_w (K : Set D) (d) : F.den K d ≤ F.w d :=
  F.den_le fun _ _ hn => F.mono (sub_le_self _ hn)

end

/-- Incidence allowing both twist and denominator set to vary. -/
structure To (K : Set D) (d : D) (L : Set D) (e : D) : Prop where
  w : F.w d ≤ F.w e
  den : F.den K d ≤ F.den L e

variable {K L M : Set D} {a b c d e : D}

namespace To

theorem refl (K d) : F.To K d K d := ⟨le_rfl, le_rfl⟩

variable {F}

theorem trans (h : F.To K a L b) (k : F.To L b M c) : F.To K a M c :=
  ⟨h.w.trans k.w, h.den.trans k.den⟩

def map (h : F.To K d L e) : F.slot K d ⟶d F.slot L e :=
  DC.Sub.push h.den h.w

theorem map_rf (h : F.To K d L e) (x : (F.w d).space) :
    h.map.f ((F.rf K d).f x) = (F.rf L e).f ⟨x, h.w x.2⟩ := rfl

theorem map_trans (h : F.To K a L b) (k : F.To L b M c) (x : F.slot K a) :
    k.map.f (h.map.f x) = (h.trans k).map.f x := by
  obtain ⟨x, rfl⟩ := F.rf_surj K a x
  rfl

theorem map_self (h : F.To K d K d) (x : F.slot K d) : h.map.f x = x := by
  obtain ⟨x, rfl⟩ := F.rf_surj K d x
  rfl

end To

theorem to_res (h : K ⊆ L) (d) : F.To K d L d := ⟨le_rfl, F.den_subset h _⟩

def res (h : K ⊆ L) (d) : F.slot K d ⟶d F.slot L d := (F.to_res h d).map

theorem res_rf (h : K ⊆ L) (d) (x : (F.w d).space) :
    (F.res h d).f ((F.rf K d).f x) = (F.rf L d).f x := rfl

theorem res_surj (h : K ⊆ L) (d) : Surjective (F.res h d).f := by
  intro x
  obtain ⟨x, rfl⟩ := F.rf_surj L d x
  exact ⟨(F.rf K d).f x, rfl⟩

section

variable [IsOrderedAddMonoid D]

theorem to_up (K) (h : d ≤ e) : F.To K d K e := ⟨F.mono h, F.den_mono K h⟩

theorem to_of (h : K ⊆ L) (he : d ≤ e) : F.To K d L e :=
  (F.to_res h d).trans (F.to_up L he)

def up (K) (h : d ≤ e) : F.slot K d ⟶d F.slot K e := (F.to_up K h).map

theorem up_rf (K) (h : d ≤ e) (x : (F.w d).space) :
    (F.up K h).f ((F.rf K d).f x) = (F.rf K e).f ⟨x, F.mono h x.2⟩ := rfl

theorem up_up (K) (h : a ≤ b) (k : b ≤ c) (x : F.slot K a) :
    (F.up K k).f ((F.up K h).f x) = (F.up K (h.trans k)).f x :=
  (F.to_up K h).map_trans (F.to_up K k) x

theorem up_self (K d) (x : F.slot K d) :
    (F.up K (le_refl d)).f x = x :=
  (F.to_up K le_rfl).map_self x

theorem res_up (h : K ⊆ L) (he : d ≤ e) (x : F.slot K d) :
    (F.res h e).f ((F.up K he).f x) = (F.up L he).f ((F.res h d).f x) :=
  ((F.to_up K he).map_trans (F.to_res h e) x).trans
    ((F.to_res h d).map_trans (F.to_up L he) x).symm

/-- A cut is monic on the given slot at every twist. -/
structure Monic (K : Set D) (c : D) : Prop where
  nonneg : 0 ≤ c
  inj (d : D) : Injective (F.up K (sub_le_self d nonneg)).f

/-- Cuts are regular in all orders. -/
def Reg (K : Set D) : Prop :=
  ∀ ⦃c⦄, c ∈ K → ∀ ⦃L⦄, L ⊆ K → c ∉ L → F.Monic L c

end

/-- Increase by `c` kills the slot on `K`, strictly. -/
structure Guard (K : Set D) (c : D) : Prop where
  nonneg : 0 ≤ c
  le (d : D) : F.w d ≤ F.den K (d + c)

/--
Strict CRT on the underlying family for cuts `a,b`.
Implies strict CRT on any slot for a finite regular set of cuts.
-/
structure CRT (a b : D) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  inf (d : D) : F.w (d + a) ⊓ F.w (d + b) = F.w d
  sup (d : D) : F.w (d - a) ⊔ F.w (d - b) = F.w d

/-- A map of fabrics with a fee. -/
def Carries (G : Fabric R D) (f : F.A ⟶d G.A) (c : D) : Prop :=
  ∀ d, F.w d ≤ (G.w (d+c)).comap f

namespace Carries

variable {F} {G : Fabric R D} {f : F.A ⟶d G.A}

theorem w (h : F.Carries G f c) (he : d+c ≤ e) :
    F.w d ≤ (G.w e).comap f :=
  fun _ hx => G.mono he (h d hx)

variable [IsOrderedAddMonoid D]

theorem den (h : F.Carries G f c) (K : Set D) (he : d+c ≤ e) :
    F.den K d ≤ (G.den K e).comap f := by
  refine F.den_le fun i hi hn x hx => G.le_den hi hn e (h.w ?_ hx)
  rw [sub_add_eq_add_sub]
  exact sub_le_sub_right he i

def map (h : F.Carries G f c) (K : Set D) (he : d+c ≤ e) :
    F.slot K d ⟶d G.slot K e :=
  f.interval _ _ _ _ (h.den K he) (h.w he)

theorem map_rf (h : F.Carries G f c) (K : Set D) (he : d+c ≤ e) (x : (F.w d).space) :
    (h.map K he).f ((F.rf K d).f x) = (G.rf K e).f ⟨f.f x, h.w he x.2⟩ := rfl

end Carries

section

variable [IsOrderedAddMonoid D]

theorem monic_iff {c : D} (hc : 0 ≤ c) (K) :
    F.Monic K c ↔ ∀ d, F.w (d - c) ⊓ F.den K d ≤ F.den K (d - c) := by
  constructor
  · intro h d x hx
    rcases hx with ⟨hw, hd⟩
    apply (F.rf_zero K _ ⟨x, hw⟩).mp
    apply h.inj d
    rw [map_zero, up_rf, rf_zero]
    exact hd
  · intro h
    refine ⟨hc, fun d => ?_⟩
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x, rfl⟩ := F.rf_surj K _ x
    rw [up_rf, rf_zero, rf_zero]
    exact fun hx => h d ⟨x.2, hx⟩

theorem monic_empty {c : D} (hc : 0 ≤ c) : F.Monic ∅ c :=
  (F.monic_iff hc ∅).mpr <| by simp

variable {F}

theorem Reg.subset (h : F.Reg K) (hs : L ⊆ K) : F.Reg L :=
  fun _ hc _ hL => h (hs hc) (hL.trans hs)

theorem Reg.nonneg (h : F.Reg K) (hc : c ∈ K) : 0 ≤ c :=
  (h hc (Set.empty_subset K) (Set.notMem_empty c)).nonneg

theorem Reg.monic (h : F.Reg (insert c K)) (hc : c ∉ K) : F.Monic K c :=
  h (Set.mem_insert ..) (Set.subset_insert ..) hc

theorem Monic.inj_of (h : F.Monic K c) (he : d ≤ e) (hs : e ≤ d+c) :
    Injective (F.up K he).f := by
  have hh : ∀ b a (ha : a ≤ b), a = b-c → Injective (F.up K ha).f := by
    rintro b _ _ rfl
    exact h.inj b
  intro x y eq
  apply hh (d+c) d (he.trans hs) (by simp)
  rw [← F.up_up K he hs, ← F.up_up K he hs, eq]

theorem Monic.of_le (h : F.Monic K c) (ha : 0 ≤ a) (hle : a ≤ c) : F.Monic K a :=
  ⟨ha, fun d => h.inj_of _ (by simpa using add_le_add_right hle (d - a))⟩

theorem Monic.inj_add (h : F.Monic K c) (d) :
    Injective (F.up K (le_add_of_nonneg_right h.nonneg : d ≤ d+c)).f :=
  h.inj_of _ le_rfl

theorem Guard.zero (h : F.Guard K c) (he : d ≤ e) (hs : d+c ≤ e) (x : F.slot K d) :
    (F.up K he).f x = 0 := by
  obtain ⟨x, rfl⟩ := F.rf_surj K d x
  rw [up_rf, rf_zero]
  exact F.den_mono K hs (h.le d x.2)

variable (F)

omit [IsOrderedAddMonoid D] in
theorem guard_mem (hc : c ∈ K) (hn : 0 ≤ c) : F.Guard K c :=
  ⟨hn, fun d => by simpa using F.le_den hc hn (d+c)⟩

def cut (K) (c d : D) : F.slot K d ⟶d F.slot (insert c K) d :=
  F.res (Set.subset_insert ..) d

omit [IsOrderedAddMonoid D] in
theorem cut_rf (K) (c d : D) (x : (F.w d).space) :
    (F.cut K c d).f ((F.rf K d).f x) = (F.rf (insert c K) d).f x := rfl

omit [IsOrderedAddMonoid D] in
theorem cut_surj (K) (c d : D) : Surjective (F.cut K c d).f :=
  F.res_surj (Set.subset_insert ..) d

theorem exact_cut (K) (hc : 0 ≤ c) (d) :
    Function.Exact (F.up K (sub_le_self d hc)).f (F.cut K c d).f := by
  intro x
  constructor
  · obtain ⟨x, rfl⟩ := F.rf_surj K d x
    rw [cut_rf, rf_zero, den_insert F hc, DC.Sub.sup_space, Submodule.mem_sup]
    rintro ⟨y, hy, z, hz, e⟩
    refine ⟨(F.rf K (d-c)).f ⟨y,hy⟩, ?_⟩
    rw [up_rf, eq_comm, ← sub_eq_zero, ← map_sub, rf_zero]
    change (x : F.A) - y ∈ _
    simpa only [← e, add_sub_cancel_left] using hz
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := F.rf_surj K _ y
    rw [up_rf, cut_rf, rf_zero]
    exact F.le_den (Set.mem_insert ..) hc d y.2

variable {F}

theorem Monic.ses (h : F.Monic K c) (d) :
    SES (F.up K (sub_le_self d h.nonneg)).f (F.cut K c d).f :=
  ⟨h.inj d, F.exact_cut K h.nonneg d, F.cut_surj K c d⟩

theorem Monic.short (h : F.Monic K c) (d) :
    DC.Short (F.up K (sub_le_self d h.nonneg)) (F.cut K c d) :=
  .ofSES (h.ses d)

end

section

variable [IsOrderedAddMonoid D] {F}

/-- A pair with exact lower-left corner everywhere gives monicity. -/
theorem monic_singleton_left (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ d, F.w (d+a) ⊓ F.w (d+b) ≤ F.w d) :
    F.Monic {b} a := by
  rw [F.monic_iff ha]
  intro d
  rw [F.den_singleton hb, F.den_singleton hb, inf_comm]
  specialize h (d-a-b)
  rwa [sub_add_cancel, sub_right_comm d, sub_add_cancel, sub_right_comm d] at h

theorem reg_pair (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ d, F.w (d+a) ⊓ F.w (d+b) ≤ F.w d) : F.Reg {a,b} := by
  intro c hc K hs hn
  rcases hc with rfl | rfl
  · by_cases hbK : b ∈ K
    · have : K = {b} :=
        Set.Subset.antisymm (fun x hx => Or.resolve_left (hs hx) (by rintro rfl; contradiction))
          (Set.singleton_subset_iff.mpr hbK)
      exact this ▸ monic_singleton_left ha hb h
    · have : K = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
        rcases hs hx with rfl | rfl <;> contradiction
      exact this ▸ F.monic_empty ha
  · by_cases haK : a ∈ K
    · have : K = {a} :=
        Set.Subset.antisymm (fun x hx => Or.resolve_right (hs hx) (by rintro rfl; contradiction))
          (Set.singleton_subset_iff.mpr haK)
      exact this ▸ monic_singleton_left hb ha (by simpa only [inf_comm] using h)
    · have : K = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
        rcases hs hx with rfl | rfl <;> contradiction
      exact this ▸ F.monic_empty hb

omit [IsOrderedAddMonoid D] in
theorem CRT.symm (h : F.CRT a b) : F.CRT b a :=
  ⟨h.right, h.left, fun d => (inf_comm ..).trans (h.inf d),
    fun d => (sup_comm ..).trans (h.sup d)⟩

theorem CRT.monic (h : F.CRT a b) : F.Monic {b} a :=
  monic_singleton_left h.left h.right fun d => (h.inf d).le

omit [IsOrderedAddMonoid D] in
theorem CRT.guard (h : F.CRT a b) : F.Guard {a, b} 0 :=
  ⟨le_rfl, fun d => by rw [add_zero, F.den_insert h.left, F.den_singleton h.right, h.sup]⟩

theorem crt_zero_left (hb : 0 ≤ b) : F.CRT 0 b where
  left := le_rfl
  right := hb
  inf d := by simpa using F.mono (le_add_of_nonneg_right (a := d) hb)
  sup d := by simpa using F.mono (sub_le_self d hb)

end

section

omit [AddCommGroup D]

/-- Sections. -/
def W (d : D) : Submodule R F.A :=
  (F.w d).space ⊓ F.A.cycles 0

theorem mem_W (d : D) (x : F.A) :
    x ∈ F.W d ↔ x ∈ (F.w d).space ∧ x ∈ F.A.cycles 0 := Iff.rfl

theorem W_mono : Monotone F.W :=
  fun _ _ h _ hx => ⟨F.mono h hx.1,hx.2⟩

/-- Sections identify with zero-cycles in the subcomplex. -/
def Wcycles (d : D) : F.W d ≃ₗ[R] (F.w d).cx.cycles 0 where
  toFun x := ⟨⟨x.1,x.2.1⟩, Subtype.ext x.2.2.1, Subtype.ext x.2.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, (Subtype.mk.inj x.2.1), congrArg Subtype.val x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Wcycles_val (d : D) (x : F.W d) :
    (F.Wcycles d x).1.1 = x.1 := rfl

/-- No negative parts. -/
def Pos : Prop := F.A.Nonneg

theorem Pos.w {F : Fabric R D} (h : F.Pos) (d : D) : (F.w d).cx.Nonneg :=
  Nonneg.of_inj h _ (F.w d).ses.inj

end

theorem Pos.slot {F : Fabric R D} (h : F.Pos) (K : Set D) (d : D) : (F.slot K d).Nonneg :=
  (h.w d).of_surj _ (F.rf_surj K d)

theorem rf_empty_bij (d : D) : Bijective (F.rf ∅ d).f := by
  refine ⟨?_, F.rf_surj ∅ d⟩
  rw [injective_iff_map_eq_zero]
  intro x
  rw [rf_zero, den_empty]
  exact fun hx => Subtype.ext hx

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
