module
public import OAI.NumberTheory.HeckeWeil.G.Height

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Zero-height and trimmed parts -/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ}

namespace Stage

variable (S : Stage ν) {A : S.F} {x y : S.X A}

lemma h_inf_le (x y : S.X A) : S.h (x ⊓ y) ≤ S.h x + S.h y :=
  (le_add_of_nonneg_right (S.h_nonneg _)).trans (S.h_submod x y)

lemma h_sup_le (x y : S.X A) : S.h (x ⊔ y) ≤ S.h x + S.h y :=
  (le_add_of_nonneg_left (S.h_nonneg _)).trans (S.h_submod x y)

/-- Height-zero part. -/
def cleanSet (A : S.F) : Set (S.X A) := {x | S.h x = 0}

@[simp] lemma mem_cleanSet : x ∈ S.cleanSet A ↔ S.h x = 0 := Iff.rfl

instance : Region.Pointed (S.cleanSet A) := ⟨S.h_zero⟩

instance : Subweb S.cleanSet where
  act := by simp [h_act]
  ten := by simp only [mem_cleanSet, h_ten]; intros; simp [*]

instance : Subweb.ArrayClosed S.cleanSet where
  stack_mem := by simp only [mem_cleanSet, h_stack]; intros; simp [*]
  mix_mem := by simp [h_mix]

lemma clean_of_nonpos (hx : S.h x ≤ 0) : x ∈ S.cleanSet A :=
  hx.antisymm (S.h_nonneg _)

instance : Region.Geo (S.cleanSet A) where
  closed := S.arith.isClosed_clean
  convex := by
    intro x hx y hy t
    rw [mem_cleanSet] at hx hy
    exact S.clean_of_nonpos ((S.arith.convex x y t).trans (by simp [hx, hy]))

instance : Region.Lat (S.cleanSet A) where
  inf_mem := by
    simp only [mem_cleanSet]
    exact fun hx hy => S.clean_of_nonpos ((S.h_inf_le ..).trans (by simp [hx, hy]))
  sup_mem := by
    simp only [mem_cleanSet]
    exact fun hx hy => S.clean_of_nonpos ((S.h_sup_le ..).trans (by simp [hx, hy]))

instance : Region.ShiftClosed (S.cleanSet A) where
  shift_mem := by simp [h_shift]

instance : Region.DilClosed (S.cleanSet A) := ⟨S.arith.dil_clean⟩

abbrev cleanX := S.X.sub S.cleanSet
abbrev clean := S.sub S.cleanSet

lemma clean_dist (hx : S.h x = 0) (hy : S.h y = 0) (v : P) :
    dist (S.R v x) (S.R v y) = dist x y :=
  S.arith.dist_clean hx hy (S.pos v)

lemma clean_sort (hx : S.h x = 0) (hy : S.h y = 0) (v : P) :
    S.R v (x ⊓ y) = S.R v x ⊓ S.R v y ∧ S.R v (x ⊔ y) = S.R v x ⊔ S.R v y :=
  (S.ordered v).sort_of_dist (S.clean_dist hx hy v)

/-- On the zero-height web solar realization is a web embedding. -/
abbrev cleanEmb (v : P) : Emb S.cleanX (S.Y v) where
  map x := S.R v x.val
  zero _ := S.R_zero v
  dist x y := S.clean_dist x.mem y.mem v
  ten x y := S.R_ten v x.val y.val
  act g x := S.R_act v g x.val

lemma cleanEmbLaw (v : P) : (S.cleanEmb v).Law where
  inf x y := (S.clean_sort x.mem y.mem v).1
  sup x y := (S.clean_sort x.mem y.mem v).2
  shift x t := S.R_shift v x.val t

/-- Trimming: closure of finite-height part. -/
def trimSet (A : S.F) : Set (S.X A) := closure {x | S.h x ≠ ⊤}

lemma mem_trimSet (hx : S.h x ≠ ⊤) : x ∈ S.trimSet A := subset_closure hx

lemma clean_trim (hx : S.h x = 0) : x ∈ S.trimSet A := S.mem_trimSet (by simp [hx])

instance : Region.Pointed (S.trimSet A) := ⟨S.clean_trim S.h_zero⟩

instance : Subweb S.trimSet where
  act g _ h := Set.MapsTo.closure (by simp [Set.MapsTo, h_act]) (S.X.continuous_act g) h
  ten hx hy := map_mem_closure₂ Web.continuous_ten hx hy (by simp [h_ten]; grind)

instance : Subweb.ArrayClosed S.trimSet where
  mix_mem I _ g _ h := Set.MapsTo.closure (by simp [Set.MapsTo, h_mix]) (continuous_mix I g) h
  stack_mem I A x hx := by
    have h : x ∈ closure (Set.univ.pi fun _ => {x | S.h x ≠ ⊤}) := by
      rw [closure_pi_set]; exact fun i _ => hx i
    refine Set.MapsTo.closure ?_ (continuous_stack I) h
    intro y hy
    change S.h _ ≠ ⊤
    rw [h_stack]
    exact WithTop.mul_ne_top WithTop.coe_ne_top (WithTop.sum_ne_top.mpr fun i _ => hy i trivial)

instance : Region.Geo (S.trimSet A) where
  closed := isClosed_closure
  convex := by
    intro x hx y hy t
    refine map_mem_closure₂ (f := fun x y => chord x y t)
      (continuous_chord continuous_fst continuous_snd continuous_const) hx hy ?_
    intro x hx y hy
    exact ne_top_of_le_ne_top
      (WithTop.add_ne_top.mpr ⟨WithTop.mul_ne_top WithTop.coe_ne_top hx,
        WithTop.mul_ne_top WithTop.coe_ne_top hy⟩)
      (S.arith.convex ..)

instance : Region.Lat (S.trimSet A) where
  inf_mem hx hy := map_mem_closure₂ continuous_inf hx hy fun _ hx _ hy =>
    ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hx, hy⟩) (S.h_inf_le ..)
  sup_mem hx hy := map_mem_closure₂ continuous_sup hx hy fun _ hx _ hy =>
    ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hx, hy⟩) (S.h_sup_le ..)

instance : Region.ShiftClosed (S.trimSet A) where
  shift_mem hx t := Set.MapsTo.closure (f := fun x => shift x t)
    (by simp [Set.MapsTo, h_shift]) (by fun_prop) hx

instance : Region.DilClosed (S.trimSet A) where
  dil_mem := by
    intro x hx t
    rcases le_total t 0 with ht | ht
    · rw [dil_nonpos ht]
      exact S.clean_trim S.h_zero
    refine Set.MapsTo.closure (f := dil t) ?_ (by fun_prop) hx
    simp only [Set.MapsTo, Set.mem_ofPred_eq, h_dil S ht]
    exact fun _ h => WithTop.mul_ne_top WithTop.coe_ne_top h

abbrev trimX := S.X.sub S.trimSet
/-- Restricting the generic space to the closure of the finite-height locus. -/
@[implicit_reducible] def trim := S.sub S.trimSet

/-- Finite height is dense. -/
def Trimmed : Prop := ∀ A, Dense {x : S.X A | S.h x ≠ ⊤}

lemma trim_trimmed : S.trim.Trimmed := by
  intro A x
  rw [Metric.mem_closure_iff]
  intro ε h
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.mp x.mem _ h
  exact ⟨⟨y, S.mem_trimSet hy⟩, hy, d⟩

abbrev cleanTrim : Emb S.cleanX S.trimX where
  map x := ⟨x.val, S.clean_trim x.mem⟩
  zero _ := rfl
  dist _ _ := rfl
  ten _ _ := rfl
  act _ _ := rfl

lemma law_cleanTrim : S.cleanTrim.Law :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Stage

end OAI.NumberTheory.HeckeWeil.G
