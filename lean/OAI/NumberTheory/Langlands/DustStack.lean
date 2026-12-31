module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.DustCost
public import OAI.NumberTheory.Langlands.MeterBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Binary assignment calculus
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust
variable {α : Type} [DecidableEq α]
variable {G H : Finset α}

namespace Bits

omit [DecidableEq α] in
theorem ext (s t : Bits G) (h : s.val = t.val) : s = t := Subtype.ext h

@[simp] theorem res_self (s : Bits G) : s.res G = s :=
  ext _ _ (Finset.inter_eq_left.mpr s.sub)

theorem res_res (s : Bits G) {K : Finset α} (h : K ⊆ H) :
    (s.res H).res K = s.res K := by
  apply ext
  exact (Finset.inter_assoc ..).trans (by rw [Finset.inter_eq_right.mpr h]; rfl)

theorem top_res (h : H ⊆ G) : (top G).res H = top H :=
  ext _ _ (Finset.inter_eq_right.mpr h)

omit [DecidableEq α] in
theorem empty_eq (s : Bits (∅ : Finset α)) : s = top ∅ :=
  ext _ _ (Finset.subset_empty.mp s.sub)

def join (s : Bits G) (t : Bits H) : Bits (G ∪ H) :=
  ⟨s.val ∪ t.val, Finset.mem_powerset.mpr (Finset.union_subset_union s.sub t.sub)⟩

theorem join_left (s : Bits G) (t : Bits H) (h : Disjoint G H) :
    (s.join t).res G = s := by
  apply ext
  change (s.val ∪ t.val) ∩ G = s.val
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr s.sub,
      Finset.disjoint_iff_inter_eq_empty.mp (h.symm.mono_left t.sub), Finset.union_empty]

theorem join_right (s : Bits G) (t : Bits H) (h : Disjoint G H) :
    (s.join t).res H = t := by
  apply ext
  change (s.val ∪ t.val) ∩ H = t.val
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr t.sub,
      Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left s.sub), Finset.empty_union]

theorem res_join (s : Bits (G ∪ H)) :
    (s.res G).join (s.res H) = s := by
  apply ext
  change s.val ∩ G ∪ s.val ∩ H = s.val
  rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr s.sub]

def high (s : Bits G) (j : α) : Bool := decide (j ∈ s.val)

theorem high_eq (s : Bits G) (j : α) : s.high j = true ↔ j ∈ s.val := decide_eq_true_iff

def set (s : Bits G) (j : α) : Bool → Bits (insert j G)
  | false => ⟨s.val, Finset.mem_powerset.mpr (s.sub.trans (Finset.subset_insert ..))⟩
  | true => ⟨insert j s.val, Finset.mem_powerset.mpr (Finset.insert_subset_insert _ s.sub)⟩

theorem set_res (s : Bits G) {j} (hj : j ∉ G) (b : Bool) :
    (s.set j b).res G = s := by
  apply ext
  cases b
  · exact Finset.inter_eq_left.mpr s.sub
  · change insert j s.val ∩ G = s.val
    rw [Finset.insert_inter_of_notMem hj, Finset.inter_eq_left.mpr s.sub]

theorem set_high (s : Bits G) {j} (hj : j ∉ G) (b : Bool) :
    (s.set j b).high j = b := by
  cases b
  · rw [Bool.eq_false_iff, ne_eq, high_eq]; exact fun h => hj (s.sub h)
  · rw [high_eq]; exact Finset.mem_insert_self ..

end Bits

namespace AreMates
variable {j : α} {lo hi : Bits G} (h : AreMates j lo hi)
include h

theorem res (hj : j ∈ H) : AreMates j (lo.res H) (hi.res H) where
  notMem n := h.notMem (Finset.mem_inter.mp n).1
  eq := by
    change insert j (lo.val ∩ H) = hi.val ∩ H
    rw [← h.eq, Finset.insert_inter_of_mem hj]

theorem res_eq (hj : j ∉ H) : lo.res H = hi.res H := by
  apply Bits.ext
  change lo.val ∩ H = hi.val ∩ H
  rw [← h.eq, Finset.insert_inter_of_notMem hj]

theorem high_lo : lo.high j = false := by
  rw [Bool.eq_false_iff, ne_eq, Bits.high_eq]
  exact h.notMem

theorem high_hi : hi.high j = true := by
  rw [Bits.high_eq, ← h.eq]
  exact Finset.mem_insert_self ..

theorem high_eq {k : α} (hk : k ≠ j) : lo.high k = hi.high k := by
  simp only [Bits.high, ← h.eq, Finset.mem_insert, hk, false_or]

theorem join_left (s : Bits H) (hj : j ∉ H) :
    AreMates j (lo.join s) (hi.join s) where
  notMem n := (Finset.mem_union.mp n).elim h.notMem (fun m => hj (s.sub m))
  eq := by
    change insert j (lo.val ∪ s.val) = hi.val ∪ s.val
    rw [← h.eq, Finset.insert_union]

theorem join_right (s : Bits H) (hj : j ∉ H) :
    AreMates j (s.join lo) (s.join hi) where
  notMem n := (Finset.mem_union.mp n).elim (fun m => hj (s.sub m)) h.notMem
  eq := by
    change insert j (s.val ∪ lo.val) = s.val ∪ hi.val
    rw [← h.eq, Finset.union_insert]

end AreMates

end OAI.NumberTheory.Langlands.LatticeModifications.Dust

/-!
# Derivative stack estimate

For adjoining a dust axis j we estimate how far the nullity may drop.
We need the ordinary emit squares commute; nothing else.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

lemma bipro.fact {C : Ac} {ι : Type*} [Finite ι] {X Y : C} {Z : ι → C}
    {f : Mor X (bipro Z)} {g : Mor X Y}
    (h : ∀ i, ∃ a, f ≫ₐ bipro.proj Z i = g ≫ₐ a) :
    ∃ a, f = g ≫ₐ a := by
  obtain ⟨a,h⟩ := Classical.axiomOfChoice h
  refine ⟨bipro.lift a, bipro.ext_in (fun i => ?_)⟩
  rw [Mor.seq_assoc, bipro.lift_proj, h]

namespace LatticeModifications.Dust.Mill

open Supply

variable {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α]
variable (m : Mill N α) (A : Finset α) (H G : Finset (Finset α)) (j : Finset α)

abbrev cproj (s : Bits G) : Mor (m.problem A H G).col (m.term A H) :=
  bipro.proj (m.problem A H G).X s

abbrev rproj (e : Pair G) : Mor (m.problem A H G).row (m.term (A ∪ e.j) H) :=
  bipro.proj (m.problem A H G).Y e

theorem d_rproj (e : Pair G) :
    (m.problem A H G).d ≫ₐ m.rproj A H G e =
      (m.cproj A H G e.lo ≫ₐ m.emit _ (A ∪ e.j) H e.j false) -
      (m.cproj A H G e.hi ≫ₐ m.emit _ (A ∪ e.j) H e.j true) :=
  (m.problem A H G).d_proj e

def raiseCol (k : Bool) :
    Mor (m.problem A H G).col (m.problem (A ∪ j) H G).col :=
  bipro.map (fun _ => m.emit _ _ H j k)

def raiseRow (k : Bool) :
    Mor (m.problem A H G).row (m.problem (A ∪ j) H G).row :=
  bipro.map (fun _ => m.emit _ _ H j k)

lemma raise_cproj (k : Bool) (s : Bits G) :
    m.raiseCol A H G j k ≫ₐ m.cproj (A ∪ j) H G s =
    m.cproj A H G s ≫ₐ m.emit _ (A ∪ j) H j k :=
  bipro.map_proj (X := (m.problem A H G).X) (Y := (m.problem (A ∪ j) H G).X) ..

lemma raise_rproj (k : Bool) (e : Pair G) :
    m.raiseRow A H G j k ≫ₐ m.rproj (A ∪ j) H G e =
    m.rproj A H G e ≫ₐ m.emit _ (A ∪ j ∪ e.j) H j k :=
  bipro.map_proj (X := (m.problem A H G).Y) (Y := (m.problem (A ∪ j) H G).Y) ..

def Commutes (k : Bool) : Prop :=
  ∀ l, l ∈ G → ∀ a,
    m.emit A (A ∪ j) H j k ≫ₐ m.emit _ (A ∪ j ∪ l) H l a =
    m.emit A (A ∪ l) H l a ≫ₐ m.emit _ (A ∪ j ∪ l) H j k

theorem Commutes.raise {k : Bool} (h : m.Commutes A H G j k) :
    m.raiseCol A H G j k ≫ₐ (m.problem (A ∪ j) H G).d =
    (m.problem A H G).d ≫ₐ m.raiseRow A H G j k := by
  apply bipro.ext_in
  intro e
  change _ ≫ₐ m.rproj _ _ _ e = _ ≫ₐ m.rproj _ _ _ e
  rw [Mor.seq_assoc, Mor.seq_assoc, d_rproj, raise_rproj, raₐ% d_rproj,
    Mor.seq_sub, raₐ% raise_cproj, raₐ% raise_cproj, h _ e.mates.mem, h _ e.mates.mem,
    Mor.sub_seq, Mor.seq_assoc, Mor.seq_assoc]

private def side (X : N) : Bool → Mor (bip X X) X
  | false => bip.fst
  | true => bip.snd

omit [Tensor N] in
private lemma map_side {X Y : N} (f : Mor X Y) (b : Bool) :
    bip.map f f ≫ₐ side _ b = side _ b ≫ₐ f := by
  cases b <;> simp [side]

private def mesh : Mor
    (bip (m.problem A H G).col (m.problem A H G).col)
    (m.problem A H (insert j G)).col :=
  bipro.lift fun s => side _ (s.high j) ≫ₐ m.cproj A H G (s.res G)

private lemma mesh_cproj (s : Bits (insert j G)) :
    mesh m A H G j ≫ₐ m.cproj _ _ _ s =
    side _ (s.high j) ≫ₐ m.cproj _ _ _ (s.res G) :=
  bipro.lift_proj (X := (m.problem A H (insert j G)).X) ..

private lemma mesh_split (hj : j ∉ G) :
    ∃ a, mesh m A H G j ≫ₐ a = aid _ := by
  let p (b : Bool) : Mor (m.problem A H (insert j G)).col (m.problem A H G).col :=
    bipro.lift fun s => m.cproj _ _ _ (s.set j b)
  have h (b : Bool) : mesh m A H G j ≫ₐ p b = side _ b := by
    apply bipro.ext_in
    intro s
    erw [Mor.seq_assoc, bipro.lift_proj]
    change mesh m A H G j ≫ₐ m.cproj _ _ _ (s.set j b) = side _ b ≫ₐ m.cproj _ _ _ s
    rw [mesh_cproj, Bits.set_high s hj, Bits.set_res s hj]
  refine ⟨bip.lift (p false) (p true), ?_⟩
  rw [bip.seq_lift, h,h]
  exact bip.lift_fst_snd ..

private def block :=
  bip.lift (bip.map (m.problem A H G).d (m.problem A H G).d)
    (bip.fst ≫ₐ m.raiseCol A H G j false - bip.snd ≫ₐ m.raiseCol A H G j true)

private lemma mesh_d (hj : j ∉ G) :
    ∃ a, mesh m A H G j ≫ₐ (m.problem A H (insert j G)).d =
      block m A H G j ≫ₐ a := by
  apply bipro.fact
  intro e
  change ∃ a, _ ≫ₐ m.rproj _ _ _ e = _ ≫ₐ a
  rw [Mor.seq_assoc, d_rproj, Mor.seq_sub, raₐ% mesh_cproj, raₐ% mesh_cproj, block]
  by_cases h : j = e.j
  · rcases e with ⟨l,s,t,g⟩
    change j = l at h
    subst l
    refine ⟨bip.snd ≫ₐ m.cproj (A ∪ j) H G (t.res G), ?_⟩
    dsimp only
    rw [g.high_lo, g.high_hi, g.res_eq hj, bip.lift_snd_seq, Mor.sub_seq,
        Mor.seq_assoc, Mor.seq_assoc, raise_cproj, raise_cproj]
    rfl
  · have mem := (Finset.mem_insert.mp e.mates.mem).resolve_left (Ne.symm h)
    let e' : Pair G := ⟨e.j, e.lo.res G, e.hi.res G, e.mates.res mem⟩
    refine ⟨bip.fst ≫ₐ side _ (e.hi.high j) ≫ₐ m.rproj _ _ _ e', ?_⟩
    rw [bip.lift_fst_seq, raₐ% map_side, d_rproj, Mor.seq_sub, e.mates.high_eq h]

theorem derivative {c : Cost N} (hc : c.Meter) (hj : j ∉ G)
    (sq : ∀ k, m.Commutes A H G j k) :
    (m.problem A H G).null c - (m.problem A H (insert j G)).null c ≤
      c.loss (m.stack A H G j) - c.rank (m.problem A H G).col := by
  have h :
      (m.problem A H G).null c - c.loss (block m A H G j) ≤
      c.loss (m.stack A H G j) - c.rank (m.problem A H G).col :=
    hc.derivative
      (Commutes.raise _ _ _ _ _ (sq false)) (Commutes.raise _ _ _ _ _ (sq true))
  obtain ⟨_,a⟩ := mesh_d m A H G j hj
  obtain ⟨_,b⟩ := mesh_split m A H G j hj
  have d : c.loss (mesh m A H G j) = 0 := sub_eq_zero.mpr (hc.split_mono b).symm
  have g := hc.loss_square a
  rw [d, add_zero] at g
  exact (sub_le_sub_left g _).trans h

end LatticeModifications.Dust.Mill
end OAI.NumberTheory.Langlands
