module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Partition
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cosimp
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Torus
import Mathlib.Data.Fin.Tuple.Basic

/-! # Exactness of Laurent Čech rows, including modulo a sub-row -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Grid

open Forms

@[expose] public section

abbrev Idx (d : ℕ) := ULift.{1} (Fin d)
abbrev W (d n) := Fin n → Idx d

variable {d n : ℕ}

def support (w : W d n) : Set (Fin d) :=
  Set.range fun j => (w j).down

lemma support_nat {m} (w : W d n) (α : Fin m → Fin n) :
    support (w ∘ α) ⊆ support w := by
  rintro _ ⟨j,rfl⟩
  exact ⟨_,rfl⟩

abbrev Ω (K : Type) [Field K] (d : ℕ) := Forms (algebraMap K (Laurent K (Fin d)))

def grid (K : Type) [Field K] (d : ℕ) : CoAb where
  X n := .of (W d n → Ω K d)
  map α := .mk' (fun x w => x (w ∘ α)) (fun _ _ => rfl)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

abbrev Table (K : Type) [Field K] (d n : ℕ) := (grid K d).X n

variable {K : Type} [Field K]

def box (p : ℕ) (z : ℤ) : AddSubgroup (Table K d n) where
  carrier := {x | ∀ w, x w ∈ boxWeight K (support w) p z}
  zero_mem' := fun _ => zero_mem _
  add_mem' a b w := add_mem (a w) (b w)
  neg_mem' a w := neg_mem (a w)

abbrev L (p : ℕ) : AddSubgroup (Table K d n) := box p (-p)
abbrev R (p : ℕ) : AddSubgroup (Table K d n) := box p (1-p)

abbrev alt : Table K d n →+ Table K d (n+1) := (grid K d).alt n

lemma sub (p : ℕ) : (R p : AddSubgroup (Table K d n)) ≤ L p :=
  fun _ h w => box_mono (pouch_mono Set.Subset.rfl (by omega)) (h w)

lemma alt_mem {p z} {x : Table K d n} (hx : x ∈ box p z) : alt x ∈ box p z := by
  rw [alt,CoAb.alt_apply]
  refine sum_mem fun i _ => ?_
  apply zsmul_mem
  intro w
  exact box_mono (pouch_mono (support_nat w (Δ.δ n i)) le_rfl) (hx _)

end

variable {K : Type} [Field K] {d p n : ℕ} {z : ℤ}

section
variable (q : Partition fun J : Set (Fin d) => boxWeight K J p z)

def push (i : Fin d) (w : W d n) : W d (n+1) := Fin.cons ⟨i⟩ w

lemma push_nat {m} (α : Δ m n) (i) (w : W d n) :
    push i w ∘ α.take = push i (w ∘ α) := by
  funext j
  cases j using Fin.cases <;> simp [push]

lemma support_push (i) (w : W d n) : support (push i w) = insert i (support w) := by
  ext j
  constructor
  · rintro ⟨k,rfl⟩
    cases k using Fin.cases with
    | zero => exact Set.mem_insert ..
    | succ k => exact Set.mem_insert_of_mem _ ⟨k, by simp [push]⟩
  · rintro (rfl|⟨k,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨k.succ,by simp [push]⟩

def retract (q : Partition fun J : Set (Fin d) => boxWeight K J p z) :
    Table K d (n+1) →+ Table K d n :=
  .mk' (fun x w => ∑ i, q.cut i (x (push i w))) (by
    intro x y
    funext w
    exact (Finset.sum_congr rfl (fun i _ => map_add (q.cut i) _ _)).trans
      Finset.sum_add_distrib)

lemma lands {x : Table K d (n+1)} (hx : x ∈ box p z) : retract q x ∈ box p z := by
  intro w
  change (∑ i, q.cut i (x (push i w))) ∈ _
  apply sum_mem
  intro i _
  apply q.lower
  rw [← support_push]
  exact hx _

lemma left {x : Table K d n} (hx : x ∈ box p z) :
    retract q ((grid K d).map (Δ.id n).skip x) = x := by
  funext w
  apply Eq.trans _ (q.sum (hx w))
  exact Finset.sum_congr (Eq.refl Finset.univ) fun i _ => congrArg (q.cut i)
    (congrArg x (show push i w ∘ (Δ.id n).skip = w by
      funext j; simp [push]))

lemma natural {m} (α : Δ m n) (x : Table K d (m+1)) :
    retract q ((grid K d).map α.take x) = (grid K d).map α (retract q x) :=
  funext fun w => Finset.sum_congr (Eq.refl Finset.univ) fun i _ => congrArg (q.cut i)
    (congrArg x (push_nat α i w))

lemma contract {x : Table K d (n+1)} (hx : x ∈ box p z) :
    retract q (alt x) + alt (retract q x) = x := by
  unfold alt
  rw [CoAb.alt_apply, Finset.sum_range_succ', map_add, Δ.δ_skip, sgn_zero,
    one_smul,left q hx]
  simp [CoAb.alt_apply, map_zsmul, Δ.δ_take, natural]
end

lemma fill (q : Partition fun J : Set (Fin d) => boxWeight K J p z)
    {x : Table K d (n+1)} (hx : x ∈ box p z) (h : alt x = 0) :
    ∃ y ∈ box p z, alt y = x :=
  ⟨_,lands q hx, by simpa [h] using contract q hx⟩

lemma start (q : Partition fun J : Set (Fin d) => boxWeight K J p z)
    {x : Table K d 0} (hx : x ∈ box p z) (h : alt x = 0) : x = 0 := by
  rw [alt,CoAb.alt_zero,Subsingleton.elim (Δ.empty 1) (Δ.id 0).skip] at h
  rw [← left q hx,h,map_zero]

public lemma r_fill {x : Table K d (n+1)} (hx : x ∈ R p) (h : alt x = 0) :
    ∃ y ∈ R p, alt y = x := by
  obtain ⟨q⟩ := rel_partition (K:=K) (ι:=Fin d) cubic.coords p
  exact fill q hx h

public lemma r_start {x : Table K d 0} (hx : x ∈ R p) (h : alt x = 0) : x = 0 := by
  obtain ⟨q⟩ := rel_partition (K:=K) (ι:=Fin d) cubic.coords p
  exact start q hx h

lemma improve {x : Table K d n} (h : alt x ∈ R p) :
    ∃ y ∈ R p, alt (x-y) = 0 := by
  obtain ⟨y,hy,g⟩ := r_fill h (CoAb.alt_alt ..)
  exact ⟨y,hy,by rw [map_sub,g,sub_self]⟩

public lemma fill_mod (l : p < d) {x : Table K d (n+1)}
    (hx : x ∈ L p) (h : alt x ∈ R p) :
    ∃ y ∈ L p, x - alt y ∈ R p := by
  obtain ⟨w,hw,e⟩ := improve h
  obtain ⟨q⟩ := weight_partition (K:=K) (ι:=Fin d) cubic.coords p (-p)
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨y,hy,g⟩ := fill q (sub_mem hx (sub p hw)) e
  exact ⟨y,hy,by rw [g,sub_sub_cancel]; exact hw⟩

public lemma start_mod (l : p < d) {x : Table K d 0}
    (hx : x ∈ L p) (h : alt x ∈ R p) : x ∈ R p := by
  obtain ⟨w,hw,e⟩ := improve h
  obtain ⟨q⟩ := weight_partition (K:=K) (ι:=Fin d) cubic.coords p (-p)
    (by rw [Fintype.card_fin]; omega)
  rw [sub_eq_zero.mp (start q (sub_mem hx (sub p hw)) e)]
  exact hw

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Grid
