module
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Tablet
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsLength
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsTransport

/-! # Categorical solutions to codes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph
open OAI.NumberTheory.HeckeWeil AR G
open Sheet Filter
open scoped Topology

namespace Stencil
open Glyph
open scoped Classical

variable {W : Coh} {F : NF} (S : Stencil W F)
variable {I J L : Slots} {n : ℕ}

def X (n : ℕ) := W.η.ob (S.B ^ n)

abbrev cols (n : ℕ) (I : Slots) := (S.X n).colsStack I

/-- Literal/categorical length rule in useful units. -/
lemma link (c d : Code F I n) :
    Tendsto (fun D => (Module.finrank F ↥(c.literal D ⊓ d.literal D) : ℝ) /
      (((D : ℝ)^2)^n)) S.U (𝓝 (len (S.cut c ⊓ S.cut d))) := by
  refine (S.lim c d).congr fun D => ?_
  simp only [Code.overlap, Ix, Fintype.card_prod, card_word, Nat.cast_mul, Nat.cast_pow]
  have : 0 < (Fintype.card I : ℝ) := by positivity
  rw [mul_comm _ (((D : ℝ)^2)^n), ← div_div, mul_div_cancel₀ _ this.ne']

lemma len_cut (c : Code F I n) : len (S.cut c) = Fintype.card (Src c) := by
  have h := S.link c c
  rw [inf_idem (S.cut c)] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [divFilter.eventually_pos.filter_mono S.fine] with D hd
  rw [inf_idem, literal_finrank, card_word, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    mul_div_cancel_right₀ _ (by positivity)]

private lemma len_strict {c d : W.G.Cut} (h : c ≤ d) (e : len c = len d) : c = d :=
  Classical.byContradiction fun n => (strictMono_len (lt_of_le_of_ne h n)).ne e

lemma imply {c d : Code F I n}
    (h : ∀ᶠ D in divFilter, ∀ x : I → Vec n D F, Solution c x → Solution d x) :
    S.cut c ≤ S.cut d := by
  refine inf_eq_left.mp (len_strict inf_le_left ?_)
  have t := S.link c c
  rw [inf_idem (S.cut c)] at t
  refine tendsto_nhds_unique (S.link c d) (t.congr' ?_)
  filter_upwards [h.filter_mono S.fine] with D hl
  have le : c.literal D ≤ d.literal D :=
    fun x hx => literal_solution.mpr (hl _ (literal_solution.mp hx))
  rw [inf_idem, inf_eq_left.mpr le]

lemma cut_perp (c : Code F I n) : S.cut c ⊓ S.cut (perp c) = ⊥ := by
  refine Cut.len_eq_zero.mp (tendsto_nhds_unique (S.link c (perp c))
    (tendsto_const_nhds.congr fun D => ?_))
  rw [literal_perp]
  simp

structure Holds (c : Code F I n) (x : I → W.G.El) : Prop where
  mem : ∀ i, x i ∈ (S.X n).full
  pack : (S.cols n I).pack x ∈ S.cut c

variable {S} {c d : Code F I n} {x y : I → W.G.El}

lemma Holds.imply (hx : S.Holds c x)
    (h : ∀ᶠ D in divFilter, ∀ z : I → Vec n D F, Solution c z → Solution d z) :
    S.Holds d x :=
  ⟨hx.mem, S.imply h hx.pack⟩

lemma Holds.zero : S.Holds c (fun _ => 0) := by
  refine ⟨fun i => Cut.zero_mem _, ?_⟩
  rw [Stack.pack_zero]
  exact Cut.zero_mem _

lemma Holds.add (hx : S.Holds c x) (hy : S.Holds c y) :
    S.Holds c (fun i => x i + y i) := by
  refine ⟨fun i => Cut.add_mem _ (hx.mem i) (hy.mem i), ?_⟩
  rw [Stack.pack_add]
  exact Cut.add_mem _ hx.pack hy.pack

lemma Holds.sub (hx : S.Holds c x) (hy : S.Holds c y) :
    S.Holds c (fun i => x i - y i) := by
  refine ⟨fun i => Cut.sub_mem _ (hx.mem i) (hy.mem i), ?_⟩
  rw [Stack.pack_sub]
  exact Cut.sub_mem _ hx.pack hy.pack

lemma Holds.total {α : Type*} [Fintype α] {x : α → I → W.G.El}
    (h : ∀ j, S.Holds c (x j)) : S.Holds c (fun i => ∑ j, x j i) := by
  generalize (Finset.univ : Finset α) = t
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Holds.zero
  | @insert j t hj ih =>
    simpa [hj] using (h j).add ih

lemma holds_sum {p : J → Code F I n} {e : J × I ≃ L} {u : Code F L n}
    (h : Code.Sum e p u) (x : L → W.G.El) :
    S.Holds u x ↔ ∀ j, S.Holds (p j) (fun i => x (e (j,i))) := by
  constructor
  · intro hx j
    exact ⟨fun i => hx.mem _, (S.sum h x).mp hx.pack j⟩
  · intro hx
    exact ⟨e.forall_congr_right.mp (fun ⟨j,i⟩ => (hx j).mem i),
      (S.sum h x).mpr fun j => (hx j).pack⟩

lemma Holds.axes_elim {s} (hx : S.Holds (axes F I n s) x) (i : I) (hi : s i = false) :
    x i = 0 := by
  have p := hx.pack
  rw [S.axis _ (fun _ => rfl)] at p
  have e := ((S.cols n I).mem_box.mp p).2 i
  rw [Stack.pr_pack_of_mem _ hx.mem] at e
  simpa [axes, hi] using e

lemma Holds.axes_intro {s : I → Bool} (xm : ∀ i, x i ∈ (S.X n).full)
    (e : ∀ i, s i = false → x i = 0) :
    S.Holds (axes F I n s) x := by
  refine ⟨xm, ?_⟩
  rw [S.axis _ (fun _ => rfl)]
  refine (S.cols n I).pack_mem_box fun i => ?_
  change x i ∈ if s i then _ else _
  split
  · exact xm i
  · exact Cut.mem_bot.mpr (e _ (by simp_all))

lemma Holds.unique (hx : S.Holds c x) (hy : S.Holds c y)
    (e : ∀ i, c.src i → x i = y i) : x = y := by
  have p := hx.sub hy
  have q : S.Holds (perp c) (fun i => x i - y i) := Holds.axes_intro p.mem fun i hi =>
    sub_eq_zero.mpr (e _ (by simpa using hi))
  have z : (S.cols n I).pack (fun i => x i - y i) = 0 :=
    Cut.mem_bot.mp (S.cut_perp c ▸ show _ ∈ S.cut c ⊓ S.cut (perp c) from ⟨p.pack, q.pack⟩)
  funext i
  have t := (S.cols n I).pr_pack_of_mem p.mem i
  rw [z, map_zero] at t
  exact sub_eq_zero.mp t.symm

variable (S) [W.Strict]

lemma X_zero : S.X 0 = 1 := by
  rw [X, pow_zero, Map.ob_one]

lemma X_join (n m : ℕ) : S.X (n + m) = S.X n * S.X m := by
  unfold X
  rw [pow_add, Map.ob_mulT]

lemma X_rank (n : ℕ) : (S.X n).rk = 1 := by
  have h : (S.X 1).rk = 1 := by rw [X, pow_one]; exact S.rank
  induction n with
  | zero => rw [S.X_zero, Ob.rk_one]
  | succ n ih => rw [X_join, Ob.rk_mul, ih, h, one_mul]

lemma cut_le (c : Code F I n) : S.cut c ≤ (S.cols n I).total.full := by
  have p := (S.reg c).le
  rw [Map.ob_colsT] at p
  exact p

lemma holds_of_cut {p : W.G.El} (hp : p ∈ S.cut c) :
    S.Holds c (fun i => (S.cols n I).pr i p) := by
  refine ⟨fun i => (S.cols n I).pr_mem i _, ?_⟩
  rwa [Stack.pack_pr_of_mem _ (S.cut_le c hp)]

lemma cut_span (c : Code F I n) : S.cut c ⊔ S.cut (perp c) = (S.cols n I).total.full := by
  refine len_strict (sup_le (S.cut_le _) (S.cut_le _)) ?_
  have e : len (S.cols n I).total.full = Fintype.card I := by
    change ((S.X n).cols I).rk = _
    rw [Ob.rk_cols, S.X_rank, mul_one, Nat.card_eq_fintype_card]
  have card : Fintype.card (Src c) + Fintype.card (Src (perp c)) = Fintype.card I := by
    have f : Src (perp c) ≃ {i // ¬ c.src i} := Equiv.subtypeEquivRight fun i => by
      simp [perp, axes]
    rw [Fintype.card_congr f, Fintype.card_subtype_compl, Nat.add_sub_of_le]
    exact Fintype.card_subtype_le _
  have h := len_val (S.cut c) (S.cut (perp c))
  rw [S.cut_perp, Cut.len_eq_zero.mpr rfl, zero_add, S.len_cut, S.len_cut,
    ← Nat.cast_add, card] at h
  rw [h, e]

/-- Every input extends uniquely. -/
lemma solve (c : Code F I n) {a : I → W.G.El} (ha : ∀ i, a i ∈ (S.X n).full) :
    ∃ x, S.Holds c x ∧ ∀ i, c.src i → x i = a i := by
  let s := S.cols n I
  have : s.pack a ∈ S.cut c ⊔ S.cut (perp c) := S.cut_span c ▸ s.pack_mem a
  obtain ⟨p, hp, q, hq, e⟩ := Cut.mem_sup.mp this
  refine ⟨_, S.holds_of_cut hp, fun i hi => ?_⟩
  have z : s.pr i q = 0 := (S.holds_of_cut hq).axes_elim i (by simp [hi])
  rw [← s.pr_pack_of_mem ha i, ← e, map_add, z, add_zero]

lemma solve_spike (c : Code F I n) (j : I) (hj : c.src j)
    {a : W.G.El} (ha : a ∈ (S.X n).full) :
    ∃ x, S.Holds c x ∧ x j = a ∧ ∀ k, k ≠ j → c.src k → x k = 0 := by
  let p := fun i => if i = j then a else 0
  obtain ⟨x,hx,e⟩ := S.solve c (a := p) (fun i => by
    unfold p; split; exact ha; exact Cut.zero_mem _)
  exact ⟨x,hx,by simp [e j hj, p], fun k hk hs => (e k hs).trans (ite_eq_right hk)⟩

variable {S}

/-- Single input means the stronger code also holds. -/
lemma Holds.thinner (hx : S.Holds c x) (j : I) (hj : c.src j)
    (hz : ∀ k, k ≠ j → c.src k → x k = 0) :
    S.Holds (thin c j hj) x := by
  obtain ⟨y,hy,e⟩ := S.solve (thin c j hj) hx.mem
  have hyc : S.Holds c y := hy.imply (Eventually.of_forall fun _ _ => of_thin)
  suffices y = x from this ▸ hy
  apply hyc.unique hx
  intro k hs
  by_cases h : k = j
  · exact e k (by simp [thin, h])
  have a : S.Holds (axes F I n (fun l => decide (l ≠ k))) y := by
    refine hy.imply (Eventually.of_forall fun D z p => axes_solution.mpr fun i hi => ?_)
    obtain rfl : i = k := by simpa using hi
    exact thin_zero p i h hs
  rw [a.axes_elim k (by simp), hz k h hs]


omit [W.Strict] in
/-- Semantic entailment to a two-slot relation, transferred using two ways
of blocking a doubled set of slots. -/
lemma Holds.pair (hx : S.Holds c x) {d : Code F .two n} {i j : I} (ne : i ≠ j)
    (h : ∀ᶠ D in divFilter, ∀ z : I → Vec n D F, Solution c z →
      Solution d (fun b => if b then z i else z j)) :
    S.Holds d (fun b => if b then x i else x j) := by
  let L := Slots.two.prod I
  obtain ⟨u, hu⟩ := make_sum (J := .two) (L := L) (Equiv.refl _) (fun _ => c)
  let y (p : L) := x p.2
  have hy : S.Holds u y := (holds_sum hu y).mpr fun _ => hx
  let e : I × Slots.two ≃ L := (Equiv.prodComm ..).trans
    (Equiv.swap (true,j) (false,i))
  have es (b : Bool) : e (j,b) = if b then (false,i) else (false,j) := by
    cases b
    · simp [e]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h => Bool.false_ne_true (congrArg Prod.fst h))
        (fun h => ne (congrArg Prod.snd h.symm))
    · simp [e]; exact Equiv.swap_apply_left _ _
  let t (k) := if k = j then d else axes F .two n (fun _ => true)
  obtain ⟨v, hv⟩ := make_sum (J := I) (L := L) e t
  have p : S.Holds v y := by
    refine hy.imply (h.mono fun D hd z hz => (sum_solution hv z).mpr fun k => ?_)
    by_cases hk : k = j
    · subst k
      rw [show t j = d from ite_eq_left rfl]
      convert hd _ ((sum_solution hu z).mp hz false) using 1
      funext b
      rw [es]
      cases b <;> rfl
    · rw [show t k = _ from ite_eq_right hk]
      simp [axes_solution]
  have q := (holds_sum hv y).mp p j
  rw [show t j = d from ite_eq_left rfl] at q
  convert q using 1
  funext b
  rw [es]
  cases b <;> rfl

variable (S)

lemma arrow_exists (d : Code F .two n) (hs : d.src = Bool.not) :
    ∃ g, (g :ₒ S.X n ⟶ S.X n) ∧ ∀ x, S.Holds d x → x true = g (x false) := by
  let s := S.cols n Slots.two
  let i := s.total.incl (S.cut d)
  let f (b : Bool) := s.pr b ⊚ i
  have im : i.im = S.cut d := Ob.im_incl (S.cut_le d)
  have src (b) : (f b).src = i.src := by simp [f]
  have tgt (b) : (f b).tgt = S.X n := by simp [f,s,cols]
  have lift {x} (hx : S.Holds d x) : ∃ y ∈ i.src.full, ∀ b, f b y = x b := by
    obtain ⟨y, hy, ey⟩ := Arr.mem_im.mp (show s.pack x ∈ i.im from im ▸ hx.pack)
    refine ⟨y,hy,fun b => ?_⟩
    unfold f
    rw [Arr.comp_apply, ey, s.pr_pack_of_mem hx.mem]
  have epi : (f false).Epi := by
    rw [Arr.epi_iff, src, tgt]
    intro z hz
    obtain ⟨x,hx,e,_⟩ := S.solve_spike d false (by simp [hs]) hz
    obtain ⟨y,hy,ey⟩ := lift hx
    exact ⟨y,hy,(ey _).trans e⟩
  have eq : (f true).src = (f false).src := by simp [src]
  have ker : (f false).ker ≤ (f true).ker := by
    intro y hy
    obtain ⟨m,z⟩ := Arr.mem_ker.mp hy
    refine Arr.mem_ker.mpr ⟨eq.symm ▸ m, ?_⟩
    have H : S.Holds d (fun b => f b y) := by
      simp only [f, Arr.comp_apply]
      exact S.holds_of_cut (im ▸ i.apply_mem_im y)
    refine congrFun (H.unique Holds.zero ?_) true
    intro b hb
    have : b = false := by simpa [hs] using hb
    subst b; exact z
  refine ⟨(f true).outOf (f false), ⟨by simp [tgt], by simp [tgt]⟩, fun x hx => ?_⟩
  obtain ⟨y,_,e⟩ := lift hx
  rw [← e, ← e false, Arr.outOf_apply_apply epi eq ker]

end Stencil
end OAI.NumberTheory.BSD.RADCOM.Graph
