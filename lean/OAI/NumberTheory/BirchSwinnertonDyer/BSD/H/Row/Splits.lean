module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Limited

/-!
# Blocks over free matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Mat
open scoped Classical

variable {J K : Type} [Field K] {A B C A' B' C' D : Shape J} {m : Hub J K}

namespace Hub

/-- Block splitting B = A+C over OK matrices.
We give all four maps. Split below records two (exact pair). -/
structure Parts (m : Hub J K) (i : Mat B A K) (p : Mat C B K)
    (r : Mat A B K) (j : Mat B C K) : Prop where
  hi : m.OK i
  hp : m.OK p
  hr : m.OK r
  hj : m.OK j
  pi : p ◆ i = 0
  ri : r ◆ i = 1
  pj : p ◆ j = 1
  rj : r ◆ j = 0
  total : i ◆ r + j ◆ p = 1

def Split (m : Hub J K) (i : Mat B A K) (p : Mat C B K) : Prop :=
  ∃ r j, m.Parts i p r j

variable {i : Mat B A K} {p : Mat C B K} {r : Mat A B K} {j : Mat B C K}
variable {i' : Mat B' A' K} {p' : Mat C' B' K} {r' : Mat A' B' K} {j' : Mat B' C' K}

namespace Parts
variable (h : m.Parts i p r j)
include h

theorem split : m.Split i p := ⟨_,_,h⟩

theorem swap : m.Parts j r p i :=
  ⟨h.hj,h.hr,h.hp,h.hi,h.rj,h.pj,h.ri,h.pi,(add_comm ..).trans h.total⟩

theorem frame : m.Frame (cols i j) (rows r p) := by
  refine ⟨⟨by rw [cols_rows,h.total],?_⟩,h.hi.cols h.hj,h.hr.rows h.hp⟩
  apply ext_rows <;> apply ext_cols <;> simp [h.ri,h.pj,h.pi,h.rj]


theorem inl : rows r p ◆ i = Mat.inl A C K := by
  apply ext_rows <;> simp [h.ri,h.pi]

theorem snd : p ◆ cols i j = Mat.snd A C K := by
  apply ext_cols <;> simp [h.pi,h.pj]

theorem tr : m.Parts p.tr i.tr j.tr r.tr :=
  ⟨h.hp.tr,h.hi.tr,h.hj.tr,h.hr.tr,
    by rw [← tr_mm,h.pi,tr_zero], by rw [← tr_mm,h.pj,tr_one],
    by rw [← tr_mm,h.ri,tr_one], by rw [← tr_mm,h.rj,tr_zero],
    by rw [add_comm,← tr_mm,← tr_mm,← tr_add,h.total,tr_one]⟩

theorem bidi (k : m.Parts i' p' r' j') :
    m.Parts (bidi i i') (bidi p p') (bidi r r') (bidi j j') := by
  refine ⟨h.hi.bidi k.hi,h.hp.bidi k.hp,h.hr.bidi k.hr,h.hj.bidi k.hj,
    ?_,?_,?_,?_,?_⟩
  · rw [bidi_mm,h.pi,k.pi]
    apply ext_rows <;> simp
  · rw [bidi_mm,h.ri,k.ri,bidi_one]
  · rw [bidi_mm,h.pj,k.pj,bidi_one]
  · rw [bidi_mm,h.rj,k.rj]
    apply ext_rows <;> simp
  · rw [bidi_mm,bidi_mm]
    apply ext_rows
    · rw [mm_add,fst_bidi,fst_bidi,← add_mm,h.total];simp
    · rw [mm_add,snd_bidi,snd_bidi,← add_mm,k.total];simp


theorem kronR (D : Shape J) :
    m.Parts (i ⍟ (1 : Mat D D K)) (p ⍟ (1 : Mat D D K)) (r ⍟ (1 : Mat D D K)) (j ⍟ (1 : Mat D D K)) := by
  have k := m.ok_one D
  refine ⟨h.hi.kron k,h.hp.kron k,h.hr.kron k,h.hj.kron k,?_,?_,?_,?_,?_⟩
  · simp [kron_mm,h.pi]
  · simp [kron_mm,h.ri]
  · simp [kron_mm,h.pj]
  · simp [kron_mm,h.rj]
  · rw [kron_mm,kron_mm,← add_kron,h.total,one_mm,kron_one]

theorem kronL (D : Shape J) :
    m.Parts ((1 : Mat D D K) ⍟ i) ((1 : Mat D D K) ⍟ p) ((1 : Mat D D K) ⍟ r) ((1 : Mat D D K) ⍟ j) := by
  have k := m.ok_one D
  refine ⟨k.kron h.hi,k.kron h.hp,k.kron h.hr,k.kron h.hj,?_,?_,?_,?_,?_⟩
  · simp [kron_mm,h.pi]
  · simp [kron_mm,h.ri]
  · simp [kron_mm,h.pj]
  · simp [kron_mm,h.rj]
  · rw [kron_mm,kron_mm,← kron_add,h.total,one_mm,kron_one]

theorem ri_assoc (x : Mat A D K) : r ◆ i ◆ x = x := by rw [← mm_assoc,h.ri,one_mm]
theorem pi_assoc (x : Mat A D K) : p ◆ i ◆ x = 0 := by rw [← mm_assoc,h.pi,zero_mm]
theorem pj_assoc (x : Mat C D K) : p ◆ j ◆ x = x := by rw [← mm_assoc,h.pj,one_mm]
theorem rj_assoc (x : Mat C D K) : r ◆ j ◆ x = 0 := by rw [← mm_assoc,h.rj,zero_mm]


theorem incl {i' : Mat B' B K} {p' : Mat C' B' K} {r' j'} (k : m.Parts i' p' r' j') :
    m.Parts (i' ◆ i) (rows (p ◆ r') p') (r ◆ r') (cols (i' ◆ j) j') := by
  refine ⟨k.hi.mm h.hi, (h.hp.mm k.hr).rows k.hp, h.hr.mm k.hr,
    (k.hi.mm h.hj).cols k.hj, ?_,?_,?_,?_,?_⟩
  · apply ext_rows <;> simp [k.ri_assoc,k.pi_assoc,h.pi]
  · simp [k.ri_assoc,h.ri]
  · apply ext_rows <;> apply ext_cols <;> simp [k.ri_assoc,h.pj,k.rj,k.pi_assoc,k.pj]
  · apply ext_cols <;> simp [k.ri_assoc,h.rj,k.rj]
  · rw [cols_rows,← add_assoc, mm_assoc,mm_assoc i', ← mm_add]
    rw [← mm_assoc i,← mm_assoc j,← add_mm,h.total,one_mm,k.total]

theorem proj {i' : Mat C A' K} {p' : Mat C' C K} {r' j'} (k : m.Parts i' p' r' j') :
    m.Parts (cols (j ◆ i') i) (p' ◆ p) (rows (r' ◆ p) r) (j ◆ j') := by
  simpa using (k.tr.incl h.tr).tr


end Parts

namespace Split

variable (h : m.Split i p)
include h

theorem hi : m.OK i := by obtain ⟨_,_,h⟩ := h; exact h.hi

theorem hp : m.OK p := by obtain ⟨_,_,h⟩ := h; exact h.hp

theorem tr : m.Split p.tr i.tr := by obtain ⟨_,_,h⟩ := h; exact h.tr.split

theorem bidi (k : m.Split i' p') : m.Split (bidi i i') (bidi p p') := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact (h.bidi k).split

theorem kronR (D : Shape J) :
    m.Split (i ⍟ (1 : Mat D D K)) (p ⍟ (1 : Mat D D K)) := by
  obtain ⟨_,_,h⟩ := h
  exact (h.kronR D).split

theorem kronL (D : Shape J) :
    m.Split ((1 : Mat D D K) ⍟ i) ((1 : Mat D D K) ⍟ p) := by
  obtain ⟨_,_,h⟩ := h
  exact (h.kronL D).split

theorem incl {i' : Mat B' B K} {p' : Mat C' B' K} (k : m.Split i' p') :
    ∃ q : Mat (C+C') B' K, m.Split (i' ◆ i) q := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact ⟨_,(h.incl k).split⟩


theorem proj {i' : Mat C A' K} {p' : Mat C' C K} (k : m.Split i' p') :
    ∃ l : Mat B (A'+A) K, m.Split l (p' ◆ p) := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact ⟨_,(h.proj k).split⟩

theorem kronIncl (k : m.Split i' p') :
    ∃ q : Mat (C*A'+B*C') (B*B') K, m.Split (i ⍟ i') q := by
  simpa [kron_mm] using (h.kronR A').incl (k.kronL B)

theorem kronProj (k : m.Split i' p') :
    ∃ l : Mat (B*B') (C*A'+A*B') K, m.Split l (p ⍟ p') := by
  simpa [kron_mm] using (h.kronR B').proj (k.kronL C)

end Split

variable (m)

theorem parts_left (A C : Shape J) :
    m.Parts (inl A C K) (snd A C K) (fst A C K) (inr A C K) :=
  ⟨m.ok_inl .., m.ok_snd .., m.ok_fst .., m.ok_inr ..,
    snd_inl,fst_inl,snd_inr,fst_inr,sum_proj⟩

theorem split_left (A C : Shape J) : m.Split (inl A C K) (snd A C K) :=
  (m.parts_left A C).split

theorem split_right (A C : Shape J) : m.Split (inr A C K) (fst A C K) :=
  (m.parts_left A C).swap.split


end Hub

theorem Mat.zero_empty : (0 : Mat (0 : Shape J) 0 K) = 1 := by
  ext j u; cases u

namespace Hub

theorem Frame.parts {i : Mat B A K} {r} (h : m.Frame i r) :
    m.Parts i (0 : Mat 0 B K) r 0 :=
  ⟨h.ha,m.ok_zero ..,h.hb,m.ok_zero ..,by simp,h.ba,
    by rw [zero_mm,zero_empty],by simp,by simp [h.ab]⟩

theorem Frame.splitIncl {i : Mat B A K} {r} (h : m.Frame i r) :
    m.Split i (0 : Mat 0 B K) := h.parts.split

theorem Frame.splitProj {i : Mat B A K} {r} (h : m.Frame i r) :
    m.Split (0 : Mat A 0 K) i := h.symm.parts.swap.split

end Hub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
