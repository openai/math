module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Koszul

/-!
# Negative-twist bill images
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

open Wall Code

def charge (l : Bill) := sumWidth l.total

theorem charge_nn (l) : Width.Nonneg (charge l) := sum_nonneg (by positivity)

theorem charge_add (l m) : charge (l+m) = charge l + charge m := by
  simp [charge,total_add,sum_add]

theorem charge_zero : charge 0 = 0 := by simp [charge,total_zero,sumWidth]

variable [Division] [TorsionData] [Phases]

def strip (l : Bill) : Fn := along (theta l)

theorem strip_add (l m) : strip (l+m) = strip l * strip m := by
  rw [strip,theta_add]; rfl

namespace Canvas

variable {E : Point}

def Regular (a : Canvas E) : Prop :=
  ∀ l, Function.Injective (a.act (charge l) (strip l) : a.X 0 → _)

def place (a : Canvas E) (l : Bill) : a.X (-charge l) →ₗ[E.R] a.X 0 :=
  a.act 0 (strip l)

namespace Laws

variable {a : Canvas E} {G : Wid → Prop} (h : a.Laws G)
include h

omit [Phases] in
theorem pos (l) : G (charge l) := h.up h.zero (by simpa using charge_nn l)

omit [Phases] in
theorem narrow {l m : Bill} (hm : G (-charge m)) (e : l ≤ m) : G (-charge l) := by
  obtain ⟨k,rfl⟩ := exists_add_of_le e
  apply h.up hm
  simpa [charge_add] using charge_nn k

variable [TorsionLaws] [InfiniteLaws]

theorem place_injective (ha : a.Regular) {l} (hl : G (-charge l)) :
    Function.Injective (a.place l) := by
  obtain ⟨m,d,e⟩ := away l
  have s : Tests (strip l) (-charge l) 0 :=
    along_tests (theta_mem _) (by simp [charge])
  have t : Tests (strip m) (-charge l) 0 :=
    along_tests (theta_mem _) (by simp [charge,e])
  have k : Koszul a (-charge l) 0 0 (charge l) (strip l) (strip m) :=
    h.koszul hl (theta_coprime d) (by simp [charge]) (by simp [charge,e]) (by simp)
  intro u v eq
  change a.act _ _ u = a.act _ _ v at eq
  apply k.ext eq
  apply ha l
  rw [h.swap hl h.zero h.zero (h.pos _) t s (by simp),
      h.swap hl h.zero h.zero (h.pos _) t s (by simp),eq]

private theorem drop {m l k} (hm : G (-charge m)) (e : m = l+k) (u : a.X (-charge m)) :
    a.place l (a.act (-charge l) (strip k) u) = a.place m u := by
  subst m
  have t : Tests (strip k) (-charge (l+k)) (-charge l) := by
    refine along_tests (theta_mem _) ?_
    change _ = charge k
    rw [charge_add]; abel
  have s : Tests (strip l) (-charge l) 0 :=
    along_tests (theta_mem _) (by simp [charge])
  rw [place,place, h.mul hm (h.narrow hm le_self_add) h.zero t s, strip_add]

theorem range_anti {l m} (hm : G (-charge m)) (e : l ≤ m) :
    (a.place m).range ≤ (a.place l).range := by
  obtain ⟨_,hk⟩ := exists_add_of_le e
  rintro _ ⟨u,rfl⟩
  exact ⟨_,h.drop hm hk u⟩

omit h [Division] [TorsionData] [Phases] [TorsionLaws] [InfiniteLaws] in
private theorem split_bills (l m : Bill) :
    ∃ x y z, Disjoint x y ∧ l=z+y ∧ m=z+x ∧ l ⊔ m = l+x ∧ l ⊔ m = m+y := by
  refine ⟨m-l,l-m,l ⊓ m,?_,?_,?_,?_,?_⟩
  · rw [disjoint_iff]
    change _ = 0
    ext; simp; omega
  all_goals ext; simp; omega

omit h [Division] [TorsionData] [Phases] [TorsionLaws] [InfiniteLaws] in
private theorem diff_charge {m l k} (e : m=l+k) :
    -charge l - -charge m = sumWidth k.total := by
  change _ = charge k
  rw [e,charge_add]; abel

theorem range_sup (ha : a.Regular) {l m} (hs : G (-charge (l ⊔ m))) :
    (a.place (l ⊔ m)).range = (a.place l).range ⊓ (a.place m).range := by
  refine le_antisymm (le_inf (h.range_anti hs le_sup_left) (h.range_anti hs le_sup_right)) ?_
  rintro _ ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
  obtain ⟨x,y,z,d,el,em,e₁,e₂⟩ := split_bills l m
  have hl := h.narrow hs le_sup_left
  have hm := h.narrow hs le_sup_right
  have hz : G (-charge z) := h.narrow hl (el ▸ le_self_add)
  have mt : a.act (-charge z) (strip y) u = a.act (-charge z) (strip x) v :=
    h.place_injective ha hz (by rw [h.drop hl el,h.drop hm em,hv])
  obtain ⟨k,ek,_⟩ := (h.koszul hs (theta_coprime d)
    (diff_charge e₁) (diff_charge e₂)
    ((diff_charge em).trans (diff_charge e₁).symm)).lift mt
  refine ⟨k, ?_⟩
  rw [← h.drop hs e₁]
  exact congrArg _ ek

theorem range_iff {l} (hl : G (-charge l)) (u : a.X 0) :
    u ∈ (a.place l).range ↔ ∀ t ∈ unary l.total, ∃ v : a.X 0,
      a.act (charge l) (along t) u = a.act (charge l) (strip l) v := by
  constructor
  · rintro ⟨z,rfl⟩ t ht
    have e : (0 : Wid) - -charge l = sumWidth l.total := by simp [charge]
    exact ⟨_,h.swap hl h.zero h.zero (h.pos _)
      (along_tests (theta_mem l) e) (along_tests ht e) (by simp) z⟩
  · intro g
    obtain ⟨m,d,e⟩ := away l
    have k : Koszul a (-charge l) 0 0 (charge l) (strip l) (strip m) :=
      h.koszul hl (theta_coprime d) (by simp [charge]) (by simp [charge,e]) (by simp)
    obtain ⟨v,hv⟩ := g (theta m) (by rw [← e]; exact theta_mem _)
    obtain ⟨_,hz,_⟩ := k.lift hv
    exact ⟨_,hz⟩

omit [TorsionLaws] [InfiniteLaws] in
theorem range_zero : (a.place 0).range = ⊤ := by
  unfold place
  have s : strip 0 = 1 := by rw [strip,theta_zero]; rfl
  rw [charge_zero,neg_zero,s]
  exact top_unique fun u _ => ⟨u,h.unit h.zero u⟩
