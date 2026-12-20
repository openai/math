module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.VacTop

/-!
# Propagation around a bag

If a hidden vector has positive top order, the move rule proves
the outside letter of any leading word has to be a symbol. Count
that symbol (the payload) and the bag indexing the distribution
term as one larger bag. We can use any slot for the payload, by
moving twice via a third slot. And we can swap in any symbol as
payload, by a single move. This contradicts the anchor.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

variable {s : Stage k C q} {S : Slot k C ι} {v : Vacuum s S}


namespace Stage

variable (s)
include s in
lemma third (i j : Pos q) : ∃ l, l ≠ i ∧ l ≠ j := by
  have h : ({i,j} : Finset (Pos q)).card < (Finset.univ : Finset (Pos q)).card :=
    lt_of_le_of_lt (Finset.card_insert_le ..) (by have := s.q_ge; simp [Pos]; omega)
  simpa using Finset.exists_mem_notMem_of_card_lt_card h

variable {s} {a c : s.D} {z : s.Z}

lemma D.extend (h : s.wt z < a.room) : ∃ c, a.Next z c :=
  ⟨⟨z ::ₘ a.bag, by unfold D.room at h; rw [mass_cons]; omega⟩, rfl⟩

lemma D.Next.ne (h : a.Next z c) : c ≠ 0 := by
  rw [Ne, ← D.deg_eq_zero, h.deg]
  simp

end Stage

namespace VacBasis

open Function
variable {d : VacBasis v} {w : s.W ι} {a b : s.D} {z y : s.Z}
variable {u : Pos q → v.σ} {j i : Pos q}

lemma Lead.swap (h : d.Lead w b (d.mark j z u))
    (step : a.Next y b) (ne : i ≠ j) :
    ∃ c, a.Next z c ∧ d.Lead w c (d.mark i y u) := by
  obtain ⟨z',x,c,n,e,h'⟩ :=
    h.move (by simp [mark, out_symb]) step ne (x := u i) (by simp [mark, ne])
  simp only [mark, update_self] at e
  obtain ⟨rfl,rfl⟩ := d.symb_inj e
  rw [mark, update_comm ne, update_idem, update_eq_self] at h'
  exact ⟨c,n,h'⟩

lemma Lead.slot (h : d.Lead w b (d.mark j z u)) (nb : b ≠ 0) (i : Pos q) :
    d.Lead w b (d.mark i z u) := by
  obtain ⟨l,li,lj⟩ := s.third i j
  obtain ⟨_,_,hb⟩ := Stage.D.some_prev nb
  obtain ⟨_,hc,h'⟩ := h.swap hb lj
  obtain ⟨c,he,h''⟩ := h'.swap hc li.symm
  have : b = c := Stage.D.ext (hb.trans he.symm)
  rwa [this]

lemma Lead.payload_zero (h : d.Lead w b (d.mark j z u)) : b = 0 := by
  have bound : s.wt z < b.room := lt_of_le_of_lt (by
    have e : d.wt (d.mark j z u j) = s.wt z := by simp [mark, wt_symb]
    rw [← e]
    exact Finset.single_le_sum (f := fun i => d.wt (d.mark j z u i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) h.fits
  by_contra nb
  obtain ⟨c,hc⟩ := Stage.D.extend bound
  obtain ⟨a,y,n,zero⟩ := h.hide.anchor c hc.ne
  have ha : d.Lead w a (d.mark 0 y u) := by
    by_cases ey : y = z
    · subst y
      have : a = b := Stage.D.ext ((Multiset.cons_inj_right z).mp (n.symm.trans hc))
      exact this.symm ▸ h.slot nb 0
    have my : y ∈ c.bag := by rw [n]; simp
    rw [hc, Multiset.mem_cons] at my
    obtain ⟨t,step⟩ := Stage.D.prev (my.resolve_left ey)
    obtain ⟨i,ne,-⟩ := s.third 0 j
    obtain ⟨e,step',he⟩ := (h.slot nb i).swap step ne.symm
    have : a = e := by
      apply Stage.D.ext
      apply (Multiset.cons_inj_right y).mp
      rw [← n, hc, step, step', Multiset.cons_swap]
    rwa [this]
  exact ha.has (zero u)

lemma Lead.index_zero {r} (h : d.Lead w b r) : b = 0 := by
  by_contra nb
  obtain ⟨_,_,step⟩ := Stage.D.some_prev nb
  obtain ⟨j,hj⟩ := h.out
  obtain ⟨i,ne,-⟩ := s.third j j
  obtain ⟨x,hx⟩ := h.rest hj ne
  obtain ⟨z,a,_,-,e,-⟩ := h.move hj step ne hx.symm
  have desc (l) : ∃ u, r l = if l = j then d.symb z u else d.sec u := by
    by_cases g : l = j
    · exact ⟨a,by simpa [g]⟩
    obtain ⟨u,f⟩ := h.rest hj g
    exact ⟨u, by simpa [g] using f.symm⟩
  choose u hu using desc
  obtain rfl : r = d.mark j z u := by
    funext l; by_cases g : l = j <;> simp [hu, mark, g]
  exact nb h.payload_zero

lemma Hidden.constant (h : d.Hidden w) : s.Through w 0 := by
  refine Nat.decreasingInduction (motive := fun n _ => s.Through w n)
    ?_ (fun a ha => (not_lt_of_ge a.deg_lt.le ha).elim) (Nat.zero_le q)
  intro n _ ih a ha
  have top : s.Through w a.deg := fun _ gt => ih _ (lt_of_le_of_lt ha gt)
  apply d.wb.ext_elem
  intro r
  change d.coeff r _ = d.coeff r _
  rw [map_zero]
  by_contra nz
  have lead : d.Lead w a r := ⟨h,top,nz⟩
  exact (Nat.ne_of_gt (Nat.zero_le n |>.trans_lt ha)) (Stage.D.deg_eq_zero.mpr lead.index_zero)

lemma Hidden.lead (h : d.Hidden w) {r} (nz : d.coeff r (w 0) ≠ 0) : d.Lead w 0 r :=
  ⟨h, by rw [Stage.D.deg_eq_zero.mpr rfl]; exact h.constant, nz⟩

lemma Hidden.anchor_symbol (h : d.Hidden w) (z u) :
    d.coeff (d.mark 0 z u) (w 0) = 0 := by
  obtain ⟨c,hc⟩ := Stage.D.extend (a := 0) (z := z)
    (by rw [Stage.D.room_zero]; exact s.wt_lt z)
  obtain ⟨a,y,n,zero⟩ := h.anchor c hc.ne
  have : a.deg = 0 := by
    exact Nat.add_right_cancel (n.deg.symm.trans hc.deg)
  obtain rfl := Stage.D.deg_eq_zero.mp this
  obtain rfl := (Multiset.cons_inj_left _).mp (n.symm.trans hc)
  exact zero u

end VacBasis
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
