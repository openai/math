module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Raft

/-!
# Reading bands

For a raft on a curve, a depth band is canonically sections of a marked
slot. This allows reading completed Laurent sections on a window
(for caps one will pass to the depth limit). There is no choice of Laurent
series coordinates.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP
open scoped DC

variable {R : Type} [Ring R]

section
variable {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

lemma exists_linear_graph (P : X → Y → Prop)
    (total : ∀ x, ∃ y, P x y)
    (add : ∀ {x y x' y'}, P x y → P x' y' → P (x+x') (y+y'))
    (smul : ∀ (c : R) {x y}, P x y → P (c • x) (c • y))
    (zero : ∀ {y}, P 0 y → y = 0) :
    ∃ f : X →ₗ[R] Y, ∀ x y, P x y ↔ f x = y := by
  have det {x y z} (h : P x y) (k : P x z) : y = z := by
    have m := add h (smul (-1) k)
    rw [neg_one_smul, neg_one_smul, add_neg_cancel] at m
    simpa [← sub_eq_add_neg, sub_eq_zero] using zero m
  choose f hf using total
  let f' : X →ₗ[R] Y := {
    toFun := f
    map_add' := fun _ _ => det (hf _) (add (hf _) (hf _))
    map_smul' := fun c _ => det (hf _) (smul c (hf _)) }
  exact ⟨f', fun x y => ⟨det (hf _), by rintro rfl; exact hf _⟩⟩
end

namespace Raft
variable {Z : DC R} {U : Holes → DC R} {Q : DC R}
variable {C : Curve R}

structure Tag (r : Raft Z U) (d : Holes) (v : VPlace) (t : ℝ)
    (q : U d ⟶d Q) : Prop where
  surj : Surjective q.f
  zero (x) : q.f x = 0 ↔ (r.inc d).f x ∈ r.line v t

/-- Spec of reading y in a marked slot, even on arbitrary cochains. -/
def BandReads (r : Raft Z U) (F : C.Fil) (σ : C.A →ₗ[R] Z)
    (d : Holes) (v : VPlace) (t : ℝ) (q : U d ⟶d Q)
    (f : F.tail v (d v) →ₗ[R] Q.cycles 0) :=
  ∀ (y : F.tail v (d v)) (x : U d),
    r.Matches F σ v t ((r.inc d).f x) y ↔ q.f x = (f y).val

def bandRead (r : Raft Z U) (F : C.Fil) (σ : C.A →ₗ[R] Z)
    (d : Holes) (v : VPlace) (t : ℝ) (q : U d ⟶d Q) :
    F.tail v (d v) →ₗ[R] Q.cycles 0 :=
  if h : ∃ f, r.BandReads F σ d v t q f then h.choose else 0

variable {r : Raft Z U} {F : C.Fil} {σ : C.A →ₗ[R] Z}
variable {d : Holes} {v : VPlace} {t : ℝ} {q : U d ⟶d Q}

namespace On
variable (g : r.On F σ)
include g

lemma approximate (y : F.tail v (d v)) (t : ℝ) :
    ∃ x : U d, (U d).p 0 x = x ∧ r.Matches F σ v t ((r.inc d).f x) y := by
  obtain ⟨x, p, k, h⟩ := g.one_match v y (alter d v (max (d v) t))
  rw [alter_at] at k
  have m : x ∈ r.box d := g.all_box (cases_at v
    ((g.mem_line_iff (k.mono (le_max_left ..))).mpr y.prop)
    (fun w ne => by simpa [ne] using h w ne))
  obtain ⟨x, rfl⟩ := m
  exact ⟨_, g.inc_part p, k.mono (le_max_right ..)⟩

lemma reads (T : r.Tag d v t q) :
    r.BandReads F σ d v t q (r.bandRead F σ d v t q) := by
  unfold bandRead
  split
  · exact Exists.choose_spec _
  rename_i h
  exfalso
  apply h
  let P (y : F.tail v (d v)) (z : Q.cycles 0) :=
    ∃ x : U d, r.Matches F σ v t ((r.inc d).f x) y ∧ q.f x = z
  have total y : ∃ z, P y z := by
    obtain ⟨x, p, k⟩ := g.approximate y t
    have e : Q.d (q.f x) = 0 := by
      rw [DC.Hom.d_f, T.zero, ← DC.Hom.d_f]
      exact g.d_mem k
    exact ⟨⟨q.f x, q.homog p, e⟩, x, k, rfl⟩
  suffices ∃ f : F.tail v (d v) →ₗ[R] Q.cycles 0, ∀ x y, P x y ↔ f x = y by
    obtain ⟨f, hf⟩ := this
    refine ⟨f, fun y x => ?_⟩
    obtain ⟨w, k, e⟩ := (hf y _).mpr rfl
    rw [← e, ← sub_eq_zero, ← map_sub, T.zero, map_sub]
    constructor
    · exact fun j => (g.mem_line_iff (j.sub k)).mpr (by simp)
    · intro j
      simpa using (matches_logs j (F.tail v t).zero_mem).add k
  refine exists_linear_graph (R := R) P total ?_ ?_ ?_
  · rintro _ _ _ _ ⟨x, h, e⟩ ⟨y, k, l⟩
    exact ⟨x+y, by rw [map_add]; exact h.add k, by rw [map_add, e, l]; rfl⟩
  · rintro c _ _ ⟨x, h, e⟩
    exact ⟨c • x, by rw [map_smul]; exact h.smul c, by rw [map_smul, e]; rfl⟩
  · rintro _ ⟨x, h, e⟩
    apply Subtype.ext
    rw [← e]
    exact (T.zero x).mpr ((g.mem_line_iff h).mpr (F.tail v t).zero_mem)

lemma bandRead_zero (T : r.Tag d v t q) (y : F.tail v (d v)) :
    r.bandRead F σ d v t q y = 0 ↔ y.val ∈ F.tail v t := by
  obtain ⟨x, _, k⟩ := g.approximate y t
  rw [← g.mem_line_iff k, ← T.zero, (g.reads T y x).mp k]
  exact Subtype.ext_iff

lemma bandRead_surj (T : r.Tag d v t q) (le : d v ≤ t) :
    Surjective (r.bandRead F σ d v t q) := by
  intro z
  obtain ⟨x', e⟩ := T.surj z
  let x := (U d).p 0 x'
  have k : q.f x = z := by
    unfold x
    rw [← DC.Hom.p_f, e]; exact z.prop.1
  have h : Q.d (q.f x) = 0 := by rw [k]; exact z.prop.2
  rw [DC.Hom.d_f, T.zero, ← DC.Hom.d_f] at h
  obtain ⟨y, m⟩ := g.has_match ((r.inc d).homog ((U d).pp_self ..)) h
  let y0 : F.tail v (d v) :=
    ⟨y, (g.mem_line_iff (m.mono le)).mp ⟨d, le_rfl, x, rfl⟩⟩
  exact ⟨y0, Subtype.ext (((g.reads T y0 x).mp m).symm.trans k)⟩

lemma bandRead_global (T : r.Tag d v t q) (x : (U d).cycles 0) :
    q.f x = (r.bandRead F σ d v t q
      ⟨C.ev v (g.cycleRead d x), F.mem_reg.mp (g.cycleRead_mem x) v⟩).val := by
  apply (g.reads T _ x).mp
  rw [← g.cycleRead_spec]
  exact matches_self _

end On
end Raft

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
