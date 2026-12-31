module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Port
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover

/-!
# Building ports and reading bands

Here the unmarked axioms needed are regularity and pin propagation.
The only cohomological input here is `Raft.Bounds` (cold and hot range).
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]

/-- Injectivity of active-pin increases on a slot. -/
def Dry (F : Fabric R (Paint K)) (k : Set (Paint K)) (s : Finset ℕ) :=
  ∀ i ∈ s, ∀ p, 0 ≤ p → F.Monic k (tack K i p)

variable {F : Fabric R (Paint K)} {k : Set (Paint K)} {Z : DC R}
  {s : Finset ℕ} {i : ℕ} {a b : Paint K}

namespace Dry

/-- All increases on active pins are mono. -/
lemma monic (h : Dry F k s) (p : Pegs K s a) (n : 0 ≤ a) : F.Monic k a := by
  suffices ∃ e, a ≤ e ∧ 0 ≤ e ∧ Pegs K s e ∧ F.Monic k e by
    obtain ⟨e,l,-,-,he⟩ := this
    exact he.of_le n l
  refine p.above ?_ ?_
  · refine ⟨le_rfl, fun d => ?_⟩
    suffices ∀ x (l : x ≤ d), x = d → Function.Injective (F.up k l).f from this _ _ (sub_zero _)
    rintro _ _ rfl x y h
    simpa [F.up_self] using h
  · intro j hj p n c m
    have u := h j hj _ n
    refine ⟨add_nonneg u.nonneg m.nonneg, ?_⟩
    intro d x y eq
    have l : d - (tack K j p + c) ≤ d - tack K j p := by
      rw [← sub_sub]
      exact sub_le_self _ m.nonneg
    apply m.inj_of l (by rw [← sub_sub, sub_add_cancel])
    apply u.inj
    rw [F.up_up,F.up_up]; exact eq

lemma inj (h : Dry F k s) (pa : Pegs K s a) (pb : Pegs K s b) (le : a ≤ b) :
    Function.Injective (F.up k le).f :=
  (h.monic (pb.sub pa) (sub_nonneg.mpr le)).inj_of _ (by simp)

lemma port (h : Dry F k s) (m : i ∈ s) :
    ∃ Z, Nonempty (Port F k Z s i) := by
  obtain ⟨Z,φ,g⟩ := Fog.exists_good ⟨_, Pegs.zero⟩ (directed_mist K s)
    (fun _ p _ q => h.inj p q)
  exact ⟨Z, ⟨φ, g, m⟩⟩

end Dry

namespace Port

variable (r : Port F k Z s i)

/-- Strict root-pin lattice. -/
structure Tight : Prop where
  inf : ∀ {d}, Pegs K s d → ∀ p q,
    r.strand (d + tack K i p) ⊓ r.strand (d + tack K i q) ≤ r.strand (d + tack K i (p ⊓ q))
  sup : ∀ {d}, Pegs K s d → ∀ p q,
    r.strand (d + tack K i (p ⊔ q)) ≤ r.strand (d + tack K i p) ⊔ r.strand (d + tack K i q)

lemma tight (fk : k.Finite) (reg : F.Reg k)
    (crt : ∀ p q, p ⊓ q = 0 → F.CRT (tack K i p) (tack K i q)) :
    r.Tight := by
  suffices ∀ {d}, Pegs K s d → ∀ p q,
      r.strand (d + tack K i p) ⊓ r.strand (d + tack K i q) ≤ r.strand (d + tack K i (p ⊓ q)) ∧
      r.strand (d + tack K i (p ⊔ q)) ≤ r.strand (d + tack K i p) ⊔ r.strand (d + tack K i q) from
    ⟨fun h p q => (this h p q).1, fun h p q => (this h p q).2⟩
  intro d hd p q
  let t u := d + tack K i u
  have m u : Pegs K s (t u) := hd.add (Pegs.tack r.here u)
  have h : Monotone t := fun _ _ le => add_le_add le_rfl (tack_mono K i le)
  have mv := (crt (p - p ⊓ q) (q - p ⊓ q) (by rw [← inf_sub, sub_self])).mv fk reg
    (show t (p ⊓ q) ≤ t p from h inf_le_left) (show t (p ⊓ q) ≤ t q from h inf_le_right)
    (show t p ≤ t (p ⊔ q) from h le_sup_left) (show t q ≤ t (p ⊔ q) from h le_sup_right)
    (by simp [t, add_assoc]) (by simp [t, add_assoc]) (by
      unfold t
      rw [add_assoc, ← map_add, ← add_sub_assoc, ← inf_add_sup p q, add_sub_cancel_left])
  change r.strand (t p) ⊓ r.strand (t q) ≤ r.strand (t (p ⊓ q)) ∧
      r.strand (t (p ⊔ q)) ≤ r.strand (t p) ⊔ r.strand (t q)
  constructor
  · rintro _ ⟨⟨x,rfl⟩,⟨y,e⟩⟩
    obtain ⟨z,hz,-⟩ := mv.glue (b:=x) (c:=y) (r.inj (m _) (by
      rw [r.up (m p) (m _), r.up (m q) (m _), e]))
    exact ⟨z, by rw [← hz, r.up (m _) (m _)]⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨x,y,rfl⟩ := mv.split z
    rw [map_add, r.up (m _) (m _), r.up (m _) (m _)]
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨y,rfl⟩

variable {r}

lemma ok (t : r.Tight) (j : r.Joined) (rates : ∃ c, Raft.Bounds (U := Hold F k i) c) :
    r.raft.OK where
  inj _ := r.inj (Pegs.drip r.here _).neg
  cover := j.cover
  meet d e := by
    have h := t.inf .zero (-jet d) (-jet e)
    rw [← neg_sup, ← jet_sup] at h
    simp only [zero_add, map_neg] at h
    exact h
  join d e := by
    have h := t.sup .zero (-jet d) (-jet e)
    rw [← neg_inf, ← jet_inf] at h
    simp only [zero_add, map_neg] at h
    exact h
  rates := rates

variable (r)

/-- Test vanishing after inserting a tack (or any effective active pin twist). -/
lemma cut_zero (pa : Pegs K s a) (pb : Pegs K s b) (n : 0 ≤ b) (x) :
    (F.cut k b a).f x = 0 ↔ (r.emb a).f x ∈ r.strand (a-b) := by
  rw [F.exact_cut _ n _ x]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,(r.up (pa.sub pb) pa _ _).symm⟩
  · rintro ⟨y,h⟩
    exact ⟨y,r.inj pa ((r.up (pa.sub pb) pa _ _).trans h)⟩

variable {r}

/-- This identifies a band in the raft reading API. -/
lemma tag (o : r.raft.OK) (d v) (t : ℝ) (n : 0 ≤ t) :
    r.raft.Tag d v (d v + t) (F.cut k (drip K i (Finsupp.single v t)) _) where
  surj := F.cut_surj _ _ _
  zero x := by
    let e := Finsupp.single v t
    rw [r.cut_zero (Pegs.drip r.here d).neg (Pegs.drip r.here e)
      (drip_nonneg _ _ (Finsupp.single_nonneg.mpr n)),
      show -drip K i d - drip K i e = -drip K i (d+e) by rw [map_add]; abel]
    have eq : (d+e) v = d v + t := by simp [e]
    rw [← eq]
    exact ⟨fun h => r.raft.box_line h v, fun h => o.all_box (cases_at v h fun w hw => by
      rw [show (d+e) w = d w by simp [e,hw]]
      exact r.raft.box_line ⟨_, rfl⟩ w)⟩

end Port
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
