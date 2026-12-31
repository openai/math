module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Deck

/-! # Acyclicity criteria -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

namespace Deck

variable {L : Type} [Field L] {R : Subring L} {A : Deck L}
  {v : ValuationSubring L} {n : ℕ}

lemma scale_diff (s : L) (x : W A.I n → L) :
    diff (s • x) = s • diff x := by
  funext w
  rw [diff_at, Pi.smul_apply, diff_at, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm (sgn i) s _

lemma good_scale {x} (hx : x ∈ A.good R n) {s : L} (hs : s ∈ R) :
    s • x ∈ A.good R n := fun w => mul_mem (base hs) (hx w)

lemma common {x : W A.I n → L}
    (hx : ∀ w, x w ∈ ls R (A.join R w) v base) :
    ∃ s ∈ R, v.valuation s = 1 ∧ s • x ∈ A.good R n := by
  classical
  choose s m e h using hx
  let := Fintype.ofFinite (W A.I n)
  refine ⟨∏ w, s w, prod_mem (fun _ _ => m _), by simp [map_prod,e], fun w => ?_⟩
  change (∏ w, s w) * x w ∈ _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ w), mul_assoc]
  exact mul_mem (base (prod_mem fun _ _ => m _)) (h w)

lemma disk_local (h : ∀ v : ValuationSubring L, R ≤ v.toSubring →
    ∃ i, A i ≤ localize R v) : A.Disk R := by
  obtain ⟨a,-⟩ := h ⊤ le_top
  apply exact_disk a
  intro n x hx dx
  let I : Ideal R := {
    carrier := { s | ∃ y ∈ A.good R n, diff y = (s:L) • x }
    zero_mem' := ⟨0,zero_mem _,by simp⟩
    add_mem' := by
      rintro s t ⟨y,m,e⟩ ⟨z,l,d⟩
      exact ⟨_,add_mem m l,by rw [map_add, e, d, ← add_smul]; rfl⟩
    smul_mem' := by
      rintro s t ⟨y,m,e⟩
      exact ⟨_,good_scale m s.property,by rw [scale_diff,e,smul_smul]; rfl⟩ }
  suffices (1 : R) ∈ I by
    obtain ⟨y,m,e⟩ := this
    exact ⟨y,m,by simpa using e⟩
  apply ideal_one
  intro v hv
  obtain ⟨i,hi⟩ := h v hv
  obtain ⟨s,m,e,hy⟩ := common (A := A) (R := R) (v := v) (x := fun w => x (w.cons i))
    (fun w => cons_le le_ls (hi.trans loc_ls) (hx _))
  exact ⟨⟨s,m⟩,⟨_,hy,by rw [scale_diff,diff_cons dx]⟩,e⟩

lemma join_sup (w : W A.I n) (T : Subring L) :
    A.join (R ⊔ T) w = A.join R w ⊔ T := by
  rw [join_def,join_def,sup_right_comm]

lemma good_cons (a : A.I) {x} (hx : x ∈ A.good R (n+1)) :
    (fun w => x (w.cons a)) ∈ A.good (R ⊔ A a) n := by
  intro w
  rw [join_sup]
  exact cons_le le_sup_left le_sup_right (hx _)

/-- Two-patch Mayer–Vietoris criterion; there can be other patches. -/
lemma disk_pair (a b : A.I)
    (split : ∀ D, R ≤ D → ∀ x ∈ D ⊔ A a ⊔ A b,
      ∃ y ∈ D ⊔ A a, ∃ z ∈ D ⊔ A b, y + z = x)
    (meet : (R ⊔ A a) ⊓ (R ⊔ A b) ≤ R)
    (local_pair : ∀ D, R ≤ D → (∃ i, A i ≤ D) →
      ∀ v : ValuationSubring L, D ≤ v.toSubring →
        A a ≤ localize D v ∨ A b ≤ localize D v) :
    A.Disk R := by
  apply exact_disk a
  intro n x hx dx
  let y (i : A.I) (w : W A.I n) := x (w.cons i)
  have hy i : y i ∈ A.good (R ⊔ A i) n := good_cons i hx
  have dy i : diff (y i) = x := diff_cons dx i
  have d : diff (y a - y b) = 0 := by rw [map_sub,dy,dy,sub_self]

  suffices ∃ z ∈ A.good (R ⊔ A a) n, z ∈ A.good (R ⊔ A b) n ∧ diff z = x by
    obtain ⟨z,m,l,e⟩ := this
    refine ⟨z, fun w => ?_,e⟩
    have u := m w
    have v := l w
    rw [join_sup] at u v
    cases n with
    | zero => exact meet ⟨u,v⟩
    | succ n =>
      apply loc_global
      intro t h
      obtain h' | h' := local_pair _ base ⟨_,patch_le w 0⟩ t h
      · exact sup_le le_localize h' u
      · exact sup_le le_localize h' v
  cases n with
  | zero => exact ⟨_,hy a, by rw [sub_eq_zero.mp (diff_inj d a)]; exact hy b, dy a⟩
  | succ n =>
    let t (w : W A.I n) := (y a - y b) (w.cons b)
    have hm (w : W A.I n) : t w ∈ A.join R w ⊔ A a ⊔ A b := by
      refine sub_mem ?_ ?_
      · have h := good_cons b (hy a) w
        rw [join_sup,join_sup] at h
        exact h
      · have h := good_cons b (hy b) w
        rw [sup_assoc,sup_idem,join_sup] at h
        exact sup_le_sup_right (le_sup_left (b := A a)) _ h
    choose u mu v mv e using fun w => split _ base _ (hm w)
    have hu : u ∈ A.good (R ⊔ A a) n := fun w => by rw [join_sup]; exact mu w
    have hv : v ∈ A.good (R ⊔ A b) n := fun w => by rw [join_sup]; exact mv w

    refine ⟨y a - diff u, sub_mem (hy a) (good_diff hu), ?_, by rw [map_sub,dy,diff_diff,sub_zero]⟩
    have e' : diff u + diff v = y a - y b := by
      rw [← map_add, show u+v=t from funext e]
      exact diff_cons d b
    rw [sub_eq_iff_eq_add.mp e'.symm, add_assoc, add_sub_cancel_left]
    exact add_mem (good_diff hv) (hy b)

end Deck
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
