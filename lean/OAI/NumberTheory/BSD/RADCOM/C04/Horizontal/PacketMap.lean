module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Density
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Checking packet preservation on a dense set
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Arr

variable {Λ : Type*} {C : Sheet} {a : ℝ} {X : C.Ob} {P : Λ → ℝ → C.Cut}
variable [Infinite Λ] [C.Length] [C.Ranked] {f : C.Arr} {i j : Λ}

namespace IsFan

lemma map_le_from_rat (p : IsFan ⊥ X.full a P) (hf : f.src = X)
    {u : ℝ → C.Cut} (ha : Antitone u)
    (h : ∀ r : ℚ, 0 ≤ r → (r : ℝ) < a → f.map (P i r) ≤ u r) (t : ℝ) :
    f.map (P i t) ≤ u t := by
  have le := fun b => hf ▸ p.le_hi i b
  apply (map_le_iff_le_comap (le t)).mpr
  apply p.packet_le_of_rat (.ofLen bot_le) bot_le
  rintro _ ⟨hr,k⟩ ⟨r,rfl⟩ ht
  exact (map_le_iff_le_comap (le _)).mp ((h r (Rat.cast_pos.mp hr).le k).trans (ha ht.le))

open OAI.NumberTheory.HeckeWeil.AR

lemma map_eq_from_rat (p : IsFan ⊥ X.full a P) (hf : f.src = X) (hm : f.Mono)
    (h : ∀ r : ℚ, 0 ≤ r → (r : ℝ) < a → f.map (P i r) ≤ P j r) (t : ℝ) :
    f.map (P i t) = P j t := by
  apply eq_of_len_eq (p.map_le_from_rat hf (p.anti j) h t)
  rw [hm.len_map (hf ▸ p.le_hi _ _)]
  exact sub_right_injective ((p.rank_clip (.ofLen bot_le) i t).trans
    (p.rank_clip (.ofLen bot_le) j t).symm)

open Filter
open scoped Topology

omit [C.Ranked] in
lemma continuous_cut (p : IsFan ⊥ X.full a P) (i) : Continuous (P i) :=
  let r := IsValOn.ofLen p.le
  p.continuous_of_dist r (fun _ hx _ hy => r.dist_eq_gap hx hy) i

omit [C.Ranked] in
lemma tendsto_cut_of_rat (p : IsFan ⊥ X.full a P) (i) {b : ℝ} (hb : 0 ≤ b) :
    ∃ u : ℕ → ℚ, (∀ n, 0 ≤ u n) ∧ (∀ n, (u n : ℝ) < a) ∧ (∀ n, (u n : ℝ) ≤ b) ∧
      Tendsto (fun n => P i (u n)) atTop (𝓝 (P i b)) := by
  rcases hb.eq_or_lt with rfl|hb
  · exact ⟨0, fun _ => le_rfl, fun _ => by simpa using p.pos, by simp, by simp; exact tendsto_const_nhds⟩
  obtain ⟨v,_,hv,hq,ht⟩ := ratSeqUp (lt_min hb p.pos)
  choose u hu using hq
  have eu : (fun n => (u n : ℝ)) = v := funext hu
  subst v
  exact ⟨u,
    fun n => Rat.cast_nonneg.mp (hv n).1.le,
    fun n => (lt_min_iff.mp (hv n).2).2,
    fun n => (lt_min_iff.mp (hv n).2).1.le,
    p.min_span i b ▸ ((p.continuous_cut i).tendsto _).comp ht⟩

end IsFan
end OAI.NumberTheory.BSD.RADCOM
