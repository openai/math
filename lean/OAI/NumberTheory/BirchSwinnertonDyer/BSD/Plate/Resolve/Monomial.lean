module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Link

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {A B D : Stage k} {m n : ℕ}

open Finset
open scoped Classical

namespace Stage

def indices (A : Stage k) : Finset ℕ := range A.age

def hits (A : Stage k) (x : A.Pt) : Finset ℕ :=
  A.indices.filter (fun i => x ∈ (A.W i).V)

lemma hit {x : A.Pt} {i} : i ∈ A.hits x ↔ x ∈ (A.W i).V := by
  rw [hits,mem_filter,and_iff_right_iff_imp,indices,mem_range]
  exact fun m => lt_of_not_ge fun h => m (by rw [A.pad _ h]; rfl)

lemma hit_sub (A : Stage k) (x) : A.hits x ⊆ A.indices := filter_subset ..

lemma hit_lt {x : A.Pt} {i} (h : i ∈ A.hits x) : i < A.age :=
  mem_range.mp (A.hit_sub _ h)

def tags (A : Stage k) (C : Idl A.X) : Finset ℕ :=
  A.indices.filter (· ∈ A.tag C)

lemma tags_sub {x : A.Pt} {C : Idl A.X} (h : x ∈ C.V) : A.tags C ⊆ A.hits x :=
  fun _ m => hit.mpr (Idl.anti (mem_filter.mp m).2 h)

def corner (A : Stage k) (s : Finset ℕ) := ⨆ i ∈ s, A.W i

lemma corner_perm (A : Stage k) (s : Finset ℕ) : A.Perm (A.corner s) :=
  A.perm_inter s.finite_toSet

lemma corner_V {s : Finset ℕ} {x : A.Pt} : x ∈ (A.corner s).V ↔ s ⊆ A.hits x := by
  rw [corner,← Idl.bad_one, Idl.mem_bad_iSup]
  simp only [Idl.mem_bad_iSup]
  simp only [Idl.bad_one,← hit]
  exact ⟨fun h _ => h _,fun h _ m => h m⟩

lemma corner_tag {s : Finset ℕ} {i} (h : i ∈ s) : i ∈ A.tag (A.corner s) :=
  show A.W i ≤ ⨆ i ∈ s, A.W i from le_iSup₂_of_le i h le_rfl

lemma corner_tags {s : Finset ℕ} {x : A.Pt} (h : x ∈ (A.corner s).V) :
    A.tags (A.corner s) = s := by
  have sub := corner_V.mp h
  refine Subset.antisymm (fun i m => ?_)
    (fun i g => mem_filter.mpr ⟨A.hit_sub _ (sub g),corner_tag g⟩)
  by_contra g
  have a := (A.axes x).cut_many s.finite_toSet (Set.subset_univ _)
    (fun i _ => A.lp i x) (fun i n => hit.mp (sub n))
  obtain ⟨_,b,v⟩ := a.single ⟨Set.mem_univ i,g⟩ (hit.mp (tags_sub h m))
  apply v
  have le : A.W i ≤ A.corner s := (mem_filter.mp m).2
  exact b.mono (by simpa [corner] using le x)

lemma Perm.generic [CharZero k] {C : Idl A.X} (h : A.Perm C) (n : C.V.Nonempty) :
    ∃ x ∈ C.V, A.hits x = A.tags C := by
  obtain ⟨Y,u,p⟩ := Piece.exists_piece C isOpen_univ
  have := p.nice (fun x _ => h.neat x)
  obtain ⟨x,hx,min⟩ := (wellFounded_lt.onFun (f:=A.hits)).has_min C.V n
  obtain ⟨y,rfl⟩ := p.range.symm.subset ⟨trivial,hx⟩
  refine ⟨_,hx,Subset.antisymm (fun i m => mem_filter.mpr ⟨A.hit_sub _ m,?_⟩) (tags_sub hx)⟩
  by_contra g
  have l : ((A.W i).pull u).ord y ≤ 1 :=
    (p.axes_zero.mpr (h.center _ hx)).low g
  obtain ⟨z,s,b⟩ := gen_out (mt Idl.ord_top.mpr (ne_top_of_le_ne_top (by simp) l))
  exact min _ (p.mem z).2
    ⟨fun i m => hit.mpr ((s.map (cont u)).mem_closed (A.W i).closed (hit.mp m)),
      fun r => b ((Idl.mem_pull ..).mpr (hit.mp (r m)))⟩

/-- Wall monomial of exponent vector w (irrelevant how w is padded). -/
def mon (A : Stage k) (w : ℕ → ℕ) :=
  ∏ i ∈ A.indices, (A.W i) ^ w i

lemma mon_zero (A : Stage k) : A.mon (fun _ => 0) = 1 := by simp [mon]

lemma ord_mon [CharZero k] (A : Stage k) (w : ℕ → ℕ) (x) :
    (A.mon w).ord x = (A.hits x).sum w := by
  rw [mon,hits,sum_filter]
  induction A.indices using Finset.induction_on with
  | empty => simp [Idl.one_eq]
  | @insert i s n ih =>
    rw [prod_insert n,sum_insert n,Idl.ord_mul,ih,Nat.cast_add,Idl.ord_pow]
    split
    next m => rw [le_antisymm (A.low i x) (Idl.ord_pos.mpr m)]; simp
    next m => rw [Idl.ord_zero.mpr m]; simp

def put (A : Stage k) (w : ℕ → ℕ) (d : ℕ) : ℕ → ℕ :=
  fun i => if i = A.age then d else w i

lemma put_old (w : ℕ → ℕ) (d) {i} (hi : i ∈ A.indices) :
    A.put w d i = w i := _root_.ite_eq_right (mem_range.mp hi).ne

end Stage

namespace Step

variable (b : Step A B) (w : ℕ → ℕ)

lemma fresh : A.age ∉ A.indices := by simp [Stage.indices]

include b in
lemma indices : B.indices = insert A.age A.indices := by
  simp [Stage.indices,b.age,range_add_one]

lemma shift {d : ℕ} (h : b.C.V.Nonempty → (A.tags b.C).sum w + n = d + m) :
    (A.mon w).pull b.p * b.E^n = B.mon (A.put w d) * b.E^m := by
  simp only [Stage.mon,Idl.pull_prod,Idl.pull_pow]
  rw [b.indices,prod_insert fresh,show A.put w d A.age = d from _root_.ite_eq_left rfl,
    show B.W A.age = b.E from b.new,mul_comm (_ ^ d),mul_assoc, ← pow_add]
  rw [show (∏ i ∈ A.indices, ((A.W i).pull b.p)^w i) =
      (∏ i ∈ A.indices, B.W i ^ A.put w d i) * b.E ^ (A.tags b.C).sum w from ?_,
    mul_assoc,← pow_add]
  · by_cases a : b.C.V.Nonempty
    · rw [h a]
    · have e : b.C.pull b.p = 1 := Eq.trans (
        (Idl.unit ..).mpr fun _ m => a ⟨_,m⟩) Idl.one_eq.symm
      simp [E,e]
  · rw [Stage.tags,sum_filter, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    rw [Stage.put_old _ _ hi,b.eq i (mem_range.mp hi).ne,mul_pow,← pow_mul,E]
    split
    next g => rw [bit_yes g,one_mul]
    next g => rw [bit_no g,zero_mul]

lemma tags_weight [CharZero k] {I : Idl A.X}
    (l : ∀ x ∈ b.C.V, I.ord x ≤ n)
    (h : b.C.V ⊆ (A.mon w * I).bad m)
    (e : b.C.V.Nonempty) :
    m ≤ (A.tags b.C).sum w + n := by

  obtain ⟨x,mx,t⟩ := b.perm.generic e
  rw [← _root_.ENat.natCast_le_natCast,Nat.cast_add, ← t, ← A.ord_mon]
  exact le_trans (Idl.mem_bad.mp (h mx)) (by rw [Idl.ord_mul]; gcongr; exact l x mx)

end Step

namespace Track.Legal

lemma factor [CharZero k] {I J : Idl A.X} {t : Track A B}
    (h : t.Legal m J) (g : t.Legal n I)
    (l : ∀ x ∈ J.bad m, I.ord x ≤ n)
    (w : ℕ → ℕ) (e : J = A.mon w * I) :
    ∃ u, t.act m J = B.mon u * t.act n I := by
  induction t with
  | nil => exact ⟨_,e⟩
  | @snoc B D t b ih =>
    rw [legal_snoc] at h g
    obtain ⟨u,r⟩ := ih h.1 g.1
    have le := b.tags_weight u (fun x mx => g.1.low (l _ (h.1.bad (h.2 mx))))
      (r ▸ h.2)
    refine ⟨B.put u ((B.tags b.C).sum u + n - m),?_⟩
    rw [act_snoc,act_snoc,← (b.cartier.pow m).cancel_eq,← b.exact h.2,r,
      Idl.pull_mul,b.exact g.2,mul_comm _ (_ ^ n), ← mul_assoc,
      mul_right_comm (D.mon _), ← b.shift (n:=n) u (fun a => (Nat.sub_add_cancel (le a)).symm)]

end Track.Legal

namespace Step

lemma misses (b : Step A B) {s : Finset ℕ} (e : b.C = A.corner s)
    (sub : s ⊆ A.indices) (y) : ¬ s ⊆ B.hits y := by
  have g : B.corner s = 1 := by
    rw [← b.cartier.cancel_eq,one_mul]
    calc
      _ = (A.corner s).pull b.p := by
        simp only [Stage.corner,Idl.iSup_mul,Idl.pull_iSup]
        refine iSup_congr fun i => iSup_congr fun hi => ?_
        have t : i ∈ A.tag b.C := by rw [e]; exact Stage.corner_tag hi
        rw [b.eq i (mem_range.mp (sub hi)).ne,bit_yes t,pow_one,E]
      _ = _ := by rw [← e]; rfl
  rw [← Stage.corner_V,g,Idl.one]
  rfl

lemma hit_sub (b : Step A B) (y) :
    B.hits y ⊆ insert A.age (A.hits (im b.p y)) := by
  intro i h
  rcases eq_or_ne i A.age with rfl|n
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (Stage.hit.mpr (b.thru n (Stage.hit.mp h)))

lemma hits_eq (b : Step A B) {y} (n : im b.p y ∉ b.C.V) :
    B.hits y = A.hits (im b.p y) := by
  rw [← Idl.mem_pull] at n
  ext i
  rw [Stage.hit,Stage.hit]
  rcases eq_or_ne i A.age with rfl|z
  · rw [b.new,A.pad _ le_rfl]
    exact iff_of_false n (fun g => g rfl)
  · rw [← Idl.mem_pull, b.eq i z,Idl.mem,Idl.mem,Idl.st_mul,Idl.st_pow,
      (Idl.one _ _).mp n,one_pow,mul_one]

end Step

namespace Stage

def score (A : Stage k) (w : ℕ → ℕ) (x) := (A.hits x).sum w

lemma mon_bad [CharZero k] (A : Stage k) (w : ℕ → ℕ) (x) :
    x ∈ (A.mon w).bad m ↔ m ≤ A.score w x := by
  rw [Idl.mem_bad,A.ord_mon,_root_.ENat.natCast_le_natCast,score]

/-- One monomial step. Scores weakly decreasing; if equal,
hits unchanged and distinct from the distinguished point. -/
lemma mon_step [CharZero k] (w : ℕ → ℕ) (x : A.Pt) (h : m ≤ A.score w x) :
    ∃ B, ∃ t : Track A B, t.Legal m (A.mon w) ∧ (m = 1 → IsIso t.p) ∧
      ∃ v, t.act m (A.mon w) = B.mon v ∧
      ∀ y, let z := im t.p y
           B.score v y < A.score w z ∨
             B.score v y = A.score w z ∧ B.hits y = A.hits z ∧ B.hits y ≠ A.hits x := by

  obtain ⟨s,⟨sub,l⟩,min⟩ := wellFounded_lt.has_min
    {s | s ⊆ A.hits x ∧ m ≤ s.sum w} ⟨_,Subset.rfl,h⟩
  obtain ⟨B,b,e⟩ := (A.corner_perm s).next
  have legal : b.C.V ⊆ (A.mon w).bad m := fun z hz =>
    (A.mon_bad w z).mpr (l.trans (sum_le_sum_of_subset (corner_V.mp (e ▸ hz))))
  have tags : A.tags b.C = s := by rw [e]; exact corner_tags (corner_V.mpr sub)
  let d := s.sum w - m
  refine ⟨_,.snoc .nil b, ⟨trivial,legal⟩,?_, A.put w d,?_,fun y => ?_⟩
  · rintro rfl
    obtain ⟨i,hi,pos⟩ := sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)
      |>.mp (Nat.succ_le_iff.mp l)
    have eq : s = {i} := Eq.symm (eq_of_le_of_not_lt (singleton_subset_iff.mpr hi)
      (min {i} ⟨singleton_subset_iff.mpr (sub hi), by rw [sum_singleton]; exact pos⟩))
    have ec : b.C = A.W i := by simp [e,eq,corner]
    obtain ⟨u,h⟩ := b.blow.iso (.id (ec.symm ▸ A.cartier i))
    rw [Track.p_snoc,Track.p_nil,← h]
    infer_instance
  · rw [Track.act_snoc,Track.act_nil,← (b.cartier.pow m).cancel_eq, ← b.exact legal,
      ← b.shift (n:=0) w (by rw [tags,add_zero]; exact fun _ => (Nat.sub_add_cancel l).symm),
      pow_zero,mul_one]
  · have miss := b.misses e (sub.trans (A.hit_sub _)) y
    let z := im b.p y
    change _ < (A.hits z).sum w ∨ _
    have eq : (A.hits z).sum (A.put w d) = (A.hits z).sum w :=
      sum_congr rfl fun _ hi => put_old _ _ (A.hit_sub z hi)
    by_cases hz : z ∈ b.C.V
    · left
      obtain ⟨i,hi,ni⟩ := not_subset.mp miss
      have iz := corner_V.mp (e ▸ hz) hi

      have small : (s.erase i).sum w < m :=
        lt_of_not_ge fun ge => min _ ⟨(erase_subset _ _).trans sub,ge⟩ (erase_ssubset hi)
      have c : insert i (B.hits y) ⊆ insert A.age (A.hits z) :=
        insert_subset (mem_insert_of_mem iz) (b.hit_sub y)
      have le := sum_le_sum_of_subset (f:=A.put w d) c
      have na : A.age ∉ A.hits z := fun m => (hit_lt m).false
      rw [sum_insert ni, sum_insert na, eq, put_old _ _ (A.hit_sub _ iz),
        show A.put w d A.age = d from _root_.ite_eq_left rfl] at le
      rw [score]
      change w i + (B.hits y).sum (A.put w d) ≤ d + (A.hits z).sum w at le
      have : (s.erase i).sum w + w i = s.sum w := s.sum_erase_add w hi
      omega
    · have p : B.hits y = A.hits z := b.hits_eq hz
      exact .inr ⟨by rw [score,p,eq]; rfl,p,fun r => miss (r.symm ▸ sub)⟩

def peaks (A : Stage k) (w : ℕ → ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  A.indices.powerset.filter (fun r => ∃ x, A.hits x = r ∧ A.score w x = n)

lemma peaks_mem {w : ℕ → ℕ} {r} :
    r ∈ A.peaks w n ↔ ∃ x, A.hits x = r ∧ A.score w x = n := by
  rw [peaks,mem_filter,mem_powerset,and_iff_right_iff_imp]
  rintro ⟨x,rfl,-⟩; exact A.hit_sub _

private lemma mon_bound [CharZero k] (m n : ℕ)
    (w : ℕ → ℕ) (bound : ∀ x, A.score w x ≤ n) :
    ∃ B, ∃ t : Track A B, t.Legal m (A.mon w) ∧
      (t.act m (A.mon w)).bad m = ∅ ∧ (m = 1 → IsIso t.p) := by
  induction n using Nat.strong_induction_on generalizing A w with
  | h n ih =>
    induction c : (A.peaks w n).card using Nat.strong_induction_on generalizing A w with
    | h _ rec =>
      by_cases h : ∃ y, m ≤ A.score w y
      swap
      · exact ⟨A,.nil,trivial,Set.eq_empty_iff_forall_notMem.mpr
          (fun y b => h ⟨_,(A.mon_bad w y).mp b⟩), by rw [Track.p_nil]; intro; infer_instance⟩
      obtain ⟨y,hy⟩ := h
      by_cases g : ∃ x, A.score w x = n
      swap
      · have l x : A.score w x < n := (bound x).lt_of_ne fun e => g ⟨_,e⟩
        exact ih (n-1) (by have := l y; omega) w (fun x => by have := l x; omega)
      obtain ⟨x,hx⟩ := g
      obtain ⟨B,t,leg,iso,v,e,a⟩ := mon_step w x (hy.trans ((bound y).trans hx.ge))

      have step r (p : r ∈ B.peaks v n) : r ∈ A.peaks w n ∧ r ≠ A.hits x := by
        obtain ⟨z,rfl,hz⟩ := peaks_mem.mp p
        obtain ⟨eq,u,h⟩ := (a z).resolve_left (not_lt.mpr ((bound _).trans hz.ge))
        exact ⟨peaks_mem.mpr ⟨_,u.symm,eq.symm.trans hz⟩,h⟩
      have lt : B.peaks v n ⊂ A.peaks w n :=
        ⟨fun _ m => (step _ m).1, fun g => (step _ (g (peaks_mem.mpr ⟨_,rfl,hx⟩))).2 rfl⟩
      have b z : B.score v z ≤ n := le_trans ((a z).elim le_of_lt (fun r => r.1.le))
        (bound (im t.p z))
      obtain ⟨_,u,g,f,i⟩ := rec _ ((card_lt_card lt).trans_le c.le) v b rfl
      refine ⟨_,t.comp u,leg.comp (by rwa [e]), by rwa [Track.act_comp,e], fun h => ?_⟩
      rw [Track.p_comp]
      have := iso h
      have := i h
      infer_instance

lemma mon_solve [CharZero k] (A : Stage k) (w : ℕ → ℕ) (m : ℕ) :
    ∃ B, ∃ t : Track A B, t.Legal m (A.mon w) ∧
      (t.act m (A.mon w)).bad m = ∅ ∧ (m = 1 → IsIso t.p) :=
  mon_bound _ _ w (fun _ => sum_le_sum_of_subset (A.hit_sub _))

end Stage

lemma Track.mon (t : Track A B) : ∃ w, t.E = B.mon w := by
  induction t with
  | nil => exact ⟨_,A.mon_zero.symm⟩
  | @snoc B D t b ih =>
    obtain ⟨w,e⟩ := ih
    rw [E_snoc,e]
    refine ⟨B.put w ((B.tags b.C).sum w + 1),?_⟩
    simpa using b.shift (m:=0) (n:=1) (d:= _ + 1) w (fun _ => (Nat.add_zero _).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
