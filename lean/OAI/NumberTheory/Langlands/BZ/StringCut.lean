module

public import OAI.NumberTheory.Langlands.BZ.Seg.Stretch
public import OAI.NumberTheory.Langlands.BZ.PairStep
import OAI.NumberTheory.Langlands.BZ.SupportProof
import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.BZ.LetterBasic

/-!
# Cut orientation in strings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma Irr.support_zero_iff [SupportTheory K] (x : Irr K) :
    x.support = 0 ↔ x.rank = 0 := by
  rw [← x.sum_support_rank]
  constructor
  · intro h; simp [h]
  intro e
  by_contra n
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero n
  obtain ⟨m,h⟩ := Multiset.exists_cons_of_mem ha
  have := a.pos
  simp [h] at e
  omega

variable [StringTheory K]
variable {s : Seg K} {u v : Irr K} {x y : Letter K}

lemma Seg.support_st_span (s : Seg K) : s.st.support = s.span := s.support_st

lemma Seg.cut_span (c : (u,v) ∈ s.st.cuts) :
    u.support + v.support = s.span :=
  (Irr.support_cut c).trans s.support_st_span

private lemma neighbor (c : (u,v) ∈ s.st.cuts)
    (xu : x ∈ u.support) (ys : y ∈ s.span) (e : x.shift 1 = y) :
    y ∈ u.support := by
  have xs : x ∈ s.span := s.cut_span c ▸ Multiset.mem_add.mpr (.inl xu)
  have ne : x ≠ y := by
    rintro rfl
    have := congrArg Letter.exp e
    simp at this
  have le : ({x,y} : Multiset _) ≤ s.span :=
    (Multiset.le_iff_subset (by simp [ne])).mpr (by simp [xs,ys])
  obtain ⟨m,b⟩ := exists_add_of_le le
  have notin : x ∉ m := by
    have h := s.nodup_span
    rw [b] at h
    exact fun k => Multiset.disjoint_left.mp (Multiset.nodup_add.mp h).2.2 (by simp) k
  let z := Irr.ofSupport ({x,y} : Multiset _)
  have zx : z ∈ x.toIrr.cross y.toIrr := by
    simpa using (Irr.mem_letters_iff (l := [x,y])).mpr (show z.support = {x,y} from
      Irr.support_ofSupport _)
  have h : s.st ∈ z.cross (Irr.ofSupport m) := by
    rw [← packet_pair, mem_packet, Irr.occurs_induce_iff_of_generic s.generic_st]
    simp [s.support_st_span,b,z,Irr.support_ofSupport,Irr.generic_ofSupport]
  obtain ⟨⟨p,q⟩,pc,⟨p',q'⟩,nc,h1,_⟩ := Irr.cut_cross h c
  have su : u.support = p.support + p'.support := Irr.support_cross h1
  rw [su,Multiset.mem_add] at xu ⊢
  left
  have xp : x ∈ p.support := by
    refine xu.resolve_right fun hx => notin ?_
    rw [← Irr.support_ofSupport m, ← Irr.support_cut nc]
    exact Multiset.mem_add.mpr (.inl hx)
  have hp : 0 < p.rank := Nat.pos_of_ne_zero fun n =>
    Multiset.notMem_zero _ ((p.support_zero_iff.mpr n) ▸ xp)
  rcases q.rank.eq_zero_or_pos with w | w
  · rw [(Irr.left_of_mem_cuts pc w).1, Irr.support_ofSupport]
    simp
  have sp := Multiset.mem_of_le (properCuts_generic e zx (Irr.generic_ofSupport _))
    (Irr.mem_properCuts.mpr ⟨pc,hp,w⟩)
  rw [(Prod.mk.inj (Multiset.mem_singleton.mp sp)).1,Letter.support_toIrr]
  simp

private lemma above (c : (u,v) ∈ s.st.cuts)
    {i : ℕ} (hi : i ≤ s.ht) (h : s.letter i ∈ u.support) :
    ∀ j ≤ i, s.letter j ∈ u.support := by
  induction i with
  | zero => rintro _ (_|_); exact h
  | succ i ih =>
    intro j hj
    rcases hj.eq_or_lt with rfl|l
    · exact h
    exact ih (by omega) (neighbor c h (s.letter_mem i (by omega)) (s.shift_up i)) j (by omega)

lemma Seg.cut_order (c : (u,v) ∈ s.st.cuts)
    (xu : x ∈ u.support) (yv : y ∈ v.support) : y.exp < x.exp := by
  have e := s.cut_span c
  have d : Disjoint u.support v.support := (Multiset.nodup_add.mp (e.symm ▸ s.nodup_span)).2.2
  obtain ⟨i,hi,rfl⟩ := s.mem_letters.mp (mem_span.mp
    (e ▸ Multiset.mem_add.mpr (.inl xu)))
  obtain ⟨j,hj,rfl⟩ := s.mem_letters.mp (mem_span.mp
    (e ▸ Multiset.mem_add.mpr (.inr yv)))
  have l : i < j := lt_of_not_ge (fun ge => Multiset.disjoint_left.mp d (above c hi xu j ge) yv)
  simpa using l

private lemma pw {α : Type*} {R : α → α → Prop} (l : List α)
    (h : ∀ a b : List α, a ++ b = l → ∀ x ∈ a, ∀ y ∈ b, R x y) :
    l.Pairwise R := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    exact .cons (h [x] l rfl x (by simp)) (ih (fun a b e y m =>
      h (x::a) b (by simp [e]) y (List.mem_cons_of_mem x m)))

lemma Seg.lies_st (s : Seg K) : s.st.Lies (s.letters.map Letter.toIrr) := by
  obtain ⟨l,h⟩ := s.st.exists_lies_letters
  let R (x y : Letter K) := y.exp < x.exp
  have p : s.letters.Pairwise R := by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ e
    simpa [R,letters] using e
  have q : l.Pairwise R := by
    apply pw
    rintro a b rfl x xa y yb
    rw [List.map_append] at h
    obtain ⟨_,_,c,k,f⟩ := h.cut_append
    exact cut_order c ((Irr.mem_letters_iff.mp k.mem).symm ▸ Multiset.mem_coe.mpr xa)
      ((Irr.mem_letters_iff.mp f.mem).symm ▸ Multiset.mem_coe.mpr yb)
  have e : s.letters = l :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ r r' => (lt_asymm r r').elim) p q
      (Multiset.coe_eq_coe.mp (s.support_st.symm.trans (Irr.mem_letters_iff.mp h.mem)))
  rwa [e]

lemma support_packet_st {l : List (Seg K)} {z : Irr K} (h : z ∈ packet (l.map Seg.st)) :
    z.support = expand (Multiset.ofList l) := by
  rw [Irr.support_packet h]
  clear h
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,← Multiset.cons_coe,expand_cons,s.support_st]

private lemma no_shift {l : List (Seg K)} (hl : PairwiseUnlinked (Multiset.ofList l))
    {z w u v p q : Irr K}
    (hz : z ∈ packet (l.map Seg.st)) (hw : w ∈ packet (l.map Seg.st))
    (c : (u,v) ∈ z.cuts) (d : (p,q) ∈ w.cuts)
    (e : q.support = u.support.map fun x => x.shift 1) : u.support = 0 := by
  have a := (Irr.support_cut c).trans (support_packet_st hz)
  have b := (Irr.support_cut d).trans (support_packet_st hw)
  rcases eq_or_ne (expand (Multiset.ofList l)) 0 with n | n
  · rw [n] at a; exact (add_eq_zero.mp a).1
  obtain ⟨s,g⟩ := Seg.exists_stretch n
  have sm := g.mem hl
  obtain ⟨l',f⟩ : ∃ l', List.Perm l (s::l') := by
    classical
    exact ⟨_,List.perm_cons_erase sm⟩
  rw [packet_perm (f.map Seg.st),List.map_cons] at hz hw
  obtain ⟨z',hz',⟨i,j⟩,cs,⟨u',v'⟩,c',cross1,_⟩ := cut_packet_cons hz c
  obtain ⟨w',hw',⟨k,h⟩,ds,⟨p',q'⟩,d',_,cross2⟩ := cut_packet_cons hw d
  have e1 : u.support = i.support + u'.support := Irr.support_cross cross1
  have e2 : q.support = h.support + q'.support := Irr.support_cross cross2
  have zero1 : i.support = 0 := by
    by_contra nz
    obtain ⟨x,t⟩ := Multiset.exists_mem_of_ne_zero nz
    have xs : x ∈ s.span := s.cut_span cs ▸ Multiset.mem_add.mpr (.inl t)
    obtain ⟨r,hr,rfl⟩ := s.mem_letters.mp xs
    apply g.above
    rw [← b,e,e1]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr
      ⟨_,Multiset.mem_add.mpr (.inl (above cs hr t _ (Nat.zero_le _))),rfl⟩))
  have zero2 : h.support = 0 := by
    have bot : s.letter s.ht ∉ h.support := by
      intro bot
      have m : s.letter s.ht ∈ q.support := e2.symm ▸ Multiset.mem_add.mpr (.inl bot)
      rw [e,← s.shift_up] at m
      obtain ⟨x,xu,r⟩ := Multiset.mem_map.mp m
      have : x = s.letter (s.ht+1) :=
        Letter.ext (by simpa using congrArg Letter.base r) (by simpa using congrArg Letter.exp r)
      apply g.below
      rw [← this,← a]; exact Multiset.mem_add.mpr (.inl xu)
    have ht : s.letter s.ht ∈ k.support := by
      suffices m : s.letter s.ht ∈ k.support + h.support from
        (Multiset.mem_add.mp m).resolve_right bot
      rw [s.cut_span ds]; exact s.letter_mem _ le_rfl
    by_contra nz
    obtain ⟨x,xh⟩ := Multiset.exists_mem_of_ne_zero nz
    have xs : x ∈ s.span := s.cut_span ds ▸ Multiset.mem_add.mpr (.inr xh)
    obtain ⟨r,hr,rfl⟩ := s.mem_letters.mp xs
    have := Seg.cut_order ds ht xh
    simp at this
    omega
  rw [zero1,zero_add] at e1
  rw [zero2,zero_add] at e2
  rw [e1]
  rw [e2,e1] at e
  exact no_shift (hl.subset (fun _ h => f.mem_iff.mpr (List.mem_cons_of_mem _ h)))
    hz' hw' c' d' e
termination_by l.length
decreasing_by rw [f.length_eq]; simp

lemma PairwiseUnlinked.card_one {l : List (Seg K)} (hl : PairwiseUnlinked (Multiset.ofList l)) :
    (packet (l.map Seg.st)).card = 1 := by
  rw [PacketTheory.card_one _ (by simp [Seg.generic_st])]
  intro z hz
  by_contra n
  obtain ⟨u,v,w,p,_,_,c,d⟩ := PacketTheory.shift z n
  have e : (u.nu 1).support = u.support.map fun x => x.shift 1 := by
    rw [← Complex.ofReal_one, Irr.nu,Irr.support_twist]
    simp only [Letter.twist_normPow_real]
  exact p.ne' (u.support_zero_iff.mp (no_shift hl hz hz c d e))

lemma PairwiseUnlinked.packet_st {l : List (Seg K)} (hl : PairwiseUnlinked (Multiset.ofList l)) :
    packet (l.map Seg.st) = {Irr.ofSupport (expand ↑l)} := by
  obtain ⟨z,h⟩ := Multiset.card_eq_one.mp hl.card_one
  have m : z ∈ packet (l.map Seg.st) := by simp [h]
  have g := (PacketTheory.card_one _ (by simp [Seg.generic_st])).mp hl.card_one z m
  rw [h,(z.eq_ofSupport_iff _).mpr ⟨g,support_packet_st m⟩]

end OAI.NumberTheory.Langlands.BZ
