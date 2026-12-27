module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Trade

/-!
# Tensor product on presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat
open Mat hiding pull pull_one
open scoped Classical

variable {J K : Type} [Field K] {A B C A' B' C' D : Shape J} {m : Hub J K}

variable {g l : Lot J} {e : Axis}
open Band Plane

variable {x y x' y' : Band m A} {z w : Band m B}
variable {p q : Plane m A} {u : Plane m B}

/-- Tensor product. On presentations it is (after discarding)
*simultaneous* restriction of the product of the two projected planes.
We give a choice-free definition that is functorial even on crazy bands. -/
def bind (x : Band m A) (z : Band m B) : Band m (A*B) :=
  ⨅ (C : Shape J) (a : Mat C A K) (_ : m.Limited a) (p : Plane m C)
      (_ : x ≤ pull a (sheet p))
      (D : Shape J) (b : Mat D B K) (_ : m.Limited b) (u : Plane m D)
      (_ : z ≤ pull b (sheet u)),
    pull (a ⍟ b) (sheet (p.ten u))

theorem le_bind (w : Band m (A*B)) :
    w ≤ bind x z ↔
      ∀ {C} (a : Mat C A K), m.Limited a → ∀ (p : Plane m C), x ≤ pull a (sheet p) →
      ∀ {D} (b : Mat D B K), m.Limited b → ∀ (u : Plane m D), z ≤ pull b (sheet u) →
        w ≤ pull (a ⍟ b) (sheet (p.ten u)) := by
  simp only [bind,le_iInf_iff]

theorem bind_le {a : Mat C A K} {b : Mat D B K} (ha : m.Limited a) (hb : m.Limited b)
    {p : Plane m C} {u : Plane m D}
    (hp : x ≤ pull a (sheet p)) (hu : z ≤ pull b (sheet u)) :
    bind x z ≤ pull (a ⍟ b) (sheet (p.ten u)) :=
  (le_bind _).mp le_rfl _ ha _ hp _ hb _ hu


theorem bind_mono (hx : x ≤ y) (hz : z ≤ w) : bind x z ≤ bind y w :=
  (le_bind _).mpr fun _ ha _ hp _ _ hb _ hu =>
    bind_le ha hb (hx.trans hp) (hz.trans hu)

theorem bind_push {a : Mat C A K} {b : Mat D B K} (ha : m.Limited a) (hb : m.Limited b)
    (x : Band m A) (z : Band m B) :
    push (a ⍟ b) (bind x z) ≤ bind (push a x) (push b z) := by
  rw [le_bind]
  intro _ _ hi _ hp _ _ hj _ hu
  rw [push_le,pull_pull,kron_mm]
  rw [push_le,pull_pull] at hp hu
  exact bind_le (hi.mm ha) (hj.mm hb) hp hu

theorem bind_basis {a : Mat C A K} {b : Mat D B K} {a' b'} (ha : m.Basis a a')
    (hb : m.Basis b b') (x : Band m A) (z : Band m B) :
    push (a ⍟ b) (bind x z) = bind (push a x) (push b z) := by
  refine (bind_push ha.ha hb.ha _ _).antisymm ?_
  rw [← (ha.kron hb).symm.pull_eq,← push_le]
  exact (bind_push ha.hb hb.hb _ _).trans_eq (by rw [ha.push_ba,hb.push_ba])

theorem bind_raise (x : Band m A) (z : Band m B) (v) :
    bind (raise v x) z = raise v (bind x z) := by
  unfold raise
  simpa using (bind_basis (m.cash_basis A v) (m.frame_one B).basis x z).symm


theorem bind_raise' (x : Band m A) (z : Band m B) (v) :
    bind x (raise v z) = raise v (bind x z) := by
  unfold raise
  simpa using (bind_basis (m.frame_one A).basis (m.cash_basis B v) x z).symm

theorem bind_presentation {i : Mat C A K} {j : Mat D B K}
    {a : Mat A' C K} {b : Mat B' D K}
    (s : m.Split i a) (t : m.Split j b) (p : Plane m C) (u : Plane m D) :
    bind (pull i (sheet p)) (pull j (sheet u)) =
      pull (i ⍟ j) (sheet (p.ten u)) := by
  refine (bind_le s.hi.limited t.hi.limited le_rfl le_rfl).antisymm ?_
  rw [le_bind]
  intro _ _ ha _ h _ _ hb _ k
  obtain ⟨_,_,s⟩ := s
  obtain ⟨_,_,t⟩ := t
  obtain ⟨_,ha',rfl,h'⟩ := lift _ _ s.hr.limited s.ri s.hi.limited ha h
  obtain ⟨_,hb',rfl,k'⟩ := lift _ _ t.hr.limited t.ri t.hi.limited hb k
  rw [← kron_mm,← pull_pull]
  apply pull_mono
  rw [le_pull _ _ (ha'.kron hb'), kron_ten]
  exact ten_le h' k'

@[simp] theorem bind_sheet (p : Plane m A) (u : Plane m B) :
    bind (sheet p) (sheet u) = sheet (p.ten u) := by
  simpa using bind_presentation (m.frame_one A).splitIncl (m.frame_one B).splitIncl p u

@[simp] theorem bind_blank :
    bind (blank m A) (blank m B) = blank m (A*B) := by
  simp [blank]


namespace Ready

variable {e' : Axis}

theorem bind_pull {i : Mat A C K} {a : Mat D A K}
    (hx : Ready e g x) (hz : Ready e' l z) (s : m.Split i a) :
    bind (pull i x) z = pull (i ⍟ (1 : Mat B B K)) (bind x z) := by
  obtain ⟨_,_,_,rfl⟩ := hx.out
  obtain ⟨_,_,_,rfl⟩ := hz.out
  rw [bind_presentation (m.split_left ..) (m.split_left ..),pull_pull,pull_pull,kron_mm,mm_one]
  exact bind_presentation (s.incl (m.split_left ..)).choose_spec (m.split_left ..) _ _

theorem bind_pull' {i : Mat B C K} {a : Mat D B K}
    (hx : Ready e g x) (hz : Ready e' l z) (s : m.Split i a) :
    bind x (pull i z) = pull ((1 : Mat A A K) ⍟ i) (bind x z) := by
  obtain ⟨_,_,_,rfl⟩ := hx.out
  obtain ⟨_,_,_,rfl⟩ := hz.out
  rw [bind_presentation (m.split_left ..) (m.split_left ..),pull_pull,pull_pull,kron_mm,mm_one]
  exact bind_presentation (m.split_left ..) (s.incl (m.split_left ..)).choose_spec _ _


theorem bound (hx : Ready e g x) (hz : Ready e l z) :
    Ready e (g*l) (bind x z) := by
  obtain ⟨_,_,hp,rfl⟩ := hx.out
  obtain ⟨_,_,hu,rfl⟩ := hz.out
  rw [bind_presentation (m.split_left ..) (m.split_left ..)]
  exact (hp.ten hu).ready.restrict
    ((m.split_left ..).kronIncl (m.split_left ..)).choose_spec

/-- Tensor swap. -/
theorem bind_swap (hx : Ready e g x) (hz : Ready e' l z) :
    push ((Reindex.swap A B).mat K) (bind x z) = bind z x := by
  obtain ⟨C,p,_,rfl⟩ := hx.out
  obtain ⟨D,u,_,rfl⟩ := hz.out
  rw [bind_presentation (m.split_left ..) (m.split_left ..),
      bind_presentation (m.split_left ..) (m.split_left ..)]
  rw [← (m.frame_mat _).symm.pull_eq,pull_pull]
  conv_rhs => rw [← ten_swap,(m.frame_mat _).basis.sheet_pull,pull_pull]
  congr 1
  rw [← (m.frame_mat (Reindex.swap (A+C) (B+D))).ba_assoc (inl A C K ⍟ inl B D K),
    Reindex.swap_nat]
  simp


theorem bind_assoc {l' : Lot J} {e'' : Axis} {d : Band m C}
    (hx : Ready e g x) (hz : Ready e' l z) (hd : Ready e'' l' d) :
    push ((Reindex.assoc A B C).mat K) (bind (bind x z) d) = bind x (bind z d) := by
  obtain ⟨D,p,_,rfl⟩ := hx.out
  obtain ⟨E,u,_,rfl⟩ := hz.out
  obtain ⟨F,v,_,rfl⟩ := hd.out
  rw [bind_presentation (m.split_left ..) (m.split_left ..),
      bind_presentation ((m.split_left ..).kronIncl (m.split_left ..)).choose_spec (m.split_left ..),
      bind_presentation (m.split_left ..) (m.split_left ..),
      bind_presentation (m.split_left ..) ((m.split_left ..).kronIncl (m.split_left ..)).choose_spec]
  rw [← (m.frame_mat _).symm.pull_eq,pull_pull]
  conv_rhs => rw [← ten_assoc,(m.frame_mat _).basis.sheet_pull,pull_pull]
  congr 1
  rw [← (m.frame_mat (Reindex.assoc _ _ _)).ba_assoc ((inl A D K ⍟ inl B E K) ⍟ inl C F K),
    Reindex.assoc_nat]
  simp

end Ready


theorem bind_push_L {a : Mat C A K} (ha : m.Limited a)
    (x : Band m A) (z : Band m B) :
    push (a ⍟ (1 : Mat B B K)) (bind x z) ≤ bind (push a x) z := by
  simpa using bind_push ha (m.limited_one _) x z

theorem bind_push_R {a : Mat C B K} (ha : m.Limited a)
    (x : Band m A) (z : Band m B) :
    push ((1 : Mat A A K) ⍟ a) (bind x z) ≤ bind x (push a z) := by
  simpa using bind_push (m.limited_one _) ha x z

theorem bind_blocks (x : Band m A) (y : Band m C) (z : Band m B) :
    bind (blockSum x y) z =
      push (inl A C K ⍟ (1 : Mat B B K)) (bind x z) ⊔
      push (inr A C K ⍟ (1 : Mat B B K)) (bind y z) := by
  apply le_antisymm
  · let d := bind (blockSum x y) z
    have h : push (fst A C K ⍟ (1 : Mat B B K)) d ≤ bind x z := by
      simpa using bind_push_L (m.limited_fst ..) (blockSum x y) z
    have k : push (snd A C K ⍟ (1 : Mat B B K)) d ≤ bind y z := by
      simpa using bind_push_L (m.limited_snd ..) (blockSum x y) z
    refine le_trans ?_ (sup_le_sup (push_mono _ h) (push_mono _ k))
    rw [push_push,push_push]
    refine le_trans ?_ (push_add _ _ _)
    rw [kron_mm,kron_mm,← add_kron,sum_proj,one_mm,kron_one,push_one]

  · exact sup_le ((bind_push_L (m.limited_inl ..) x z).trans (bind_mono le_sup_left le_rfl))
      ((bind_push_L (m.limited_inr ..) y z).trans (bind_mono le_sup_right le_rfl))

theorem Ready.bind_inf {e'} (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e' l z) :
    bind (x ⊓ y) z = bind x z ⊓ bind y z := by
  apply le_antisymm (le_inf (bind_mono inf_le_left le_rfl) (bind_mono inf_le_right le_rfl))
  have eq : pull (rows (1 : Mat A A K) (-1)) (blockSum x y) = x ⊓ y := by simp
  conv_rhs => rw [← eq]
  rw [(hx.blocks hy).bind_pull hz (m.split_add A),bind_blocks,← push_le]
  rw [rows_eq,add_kron,mm_one,mm_neg,mm_one,neg_kron]
  refine (push_add _ _ _).trans ?_
  rw [push_neg]
  exact sup_le_sup (push_mono _ inf_le_left) (push_mono _ inf_le_right)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
