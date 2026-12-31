module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Split

/-!
# The split and approximating vertex vectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Kit p ι}

variable {W : K.Wing} {V : Type} [AddCommGroup V]

lemma congr_mv {R I J : Type} [CommRing R] [Fintype J]
    (a : Act R V) {x : R} {M N : Matrix I J R} (e : CongMat x M N)
    (t : J → V) (i : I) :
    mv a M t i - mv a N t i ∈ ran (a x) := by
  rw [← Pi.sub_apply,← mv_sub]
  exact row_mem a _ t i (e.entry i)

namespace Panel


variable {d : Panel p} {m : ℕ} (P : d.Split W m) (a : Act (Torch p) V)
variable (t : K.Pos → V)

def Split.spin : (K.Pos → V) →+ (K.Wide → V) := mv a P.S

def Split.Turn (n : ℕ) (u : ι → V) :=
  mv a (d.sheet W (m+n)) t = P.spin a t + pad u

lemma mv_proj {M : Matrix K.Wide K.Pos (Torch p)} (e : M.submatrix Sum.inr id = 1) (i) :
    mv a M t (.inr i) = t i := by
  change mv a (M.submatrix Sum.inr id) t i = _
  rw [e,mv_one]

lemma Split.spin_proj (i) : P.spin a t (.inr i) = t i := mv_proj a t P.proj i

lemma Split.spin_kernel : P.spin a t ∈ (d.display W.over).kernel a := by
  intro i
  rw [spin,← mv_mul]
  exact row_mem a _ t i (P.kernel i)

/-- Lift table minus split through any sufficiently deep vertex inclusion. -/
lemma Split.lift (h : W.Sound.{0}) {U : Type} [AddCommGroup U]
    {f : U →+ V} (deep : ran (a (d.fast ^ m)) ≤ ran f)
    (n : ℕ) : ∃ u, P.Turn a t n (col f u) := by
  have e := (d.sheet_thick h.toFormal (m := m) (n := m+n) (by omega)).trans P.deep
  choose u hu using fun i => AddMonoidHom.mem_range.mp (deep (congr_mv a e t (.inl i)))
  refine ⟨u,?_⟩
  funext i
  cases i with
  | inl i =>
    rw [Pi.add_apply,pad_left,col_apply,hu i,spin,add_sub_cancel]
  | inr i =>
    rw [Pi.add_apply,pad_right,P.spin_proj,mv_proj _ _ (d.sheet_proj h.toFormal _),add_zero]

lemma goal_eval (W : K.Wing) (i : K.Pos) :
    mv a (goal W) t (.inl i.val) = (p ^ W.L : ℕ) • t i := by
  rw [mv_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [goal,Matrix.map_apply,Kit.Wing.mark,Matrix.of_apply]
    change a (Steps.constant (if i.val = i.val then _ else _)) _ = _
    rw [ite_eq_left rfl,map_pow,map_natCast,← Nat.cast_pow,act_nat]
  · intro j _ n
    have : i.val ≠ j.val := fun e => n (Subtype.ext e.symm)
    simp [goal,Kit.Wing.mark,this,act_zero]

variable {P a t} {n : ℕ} {u v : ι → V}

lemma Split.Turn.read (h : W.Sound.{0}) (e : P.Turn a t n u) (i : K.Pos) :
    mv a (d.display K).low.D u i - (p ^ W.L : ℕ) • t i ∈
      ran (a (d.low ^ short K i)) := by
  have bound : short K i ≤ W.over.w := by
    rw [h.w]; exact (short_le ..).trans (wtNat_le h.under.toBasic _)
  have table := ran_le a (pow_dvd_pow _ bound)
    (congr_mv a (d.sheet_read h.toFormal (m+n)) t (.inl i.val))
  have spin := ((d.display W.over).mem_kernel ..).mp (P.spin_kernel a t) (.inl i.val)
  rw [mv_mul,e,map_add,Pi.add_apply,← (d.ld_tri h).pad_mv,pad_left,
      goal_eval,add_sub_assoc] at table
  rw [d.k_left h] at spin
  have := sub_mem table spin
  rwa [add_sub_cancel_left] at this

lemma Split.Turn.criterion (h : W.Sound.{0}) (e : P.Turn a t n u) (v : ι → V) :
    v - u ∈ (d.display K).kernel a ↔
      ∀ i : K.Pos, mv a (d.display K).low.D v i - (p ^ W.L : ℕ) • t i ∈
        ran (a (d.low ^ short K i)) := by
  rw [Scope.mem_kernel,map_sub]
  constructor
  · intro o i
    have := add_mem (o i) (e.read h i)
    rwa [Pi.sub_apply,← add_sub_assoc,sub_add_cancel] at this
  · intro o i
    by_cases pos : 0 < K.wt i
    · have := sub_mem (o ⟨i,pos⟩) (e.read h ⟨i,pos⟩)
      rwa [sub_sub_sub_cancel_right] at this
    · have : (d.display K).k i = 0 := Int.toNat_of_nonpos (le_of_not_gt pos)
      rw [this,pow_zero,act_one]
      exact ⟨_,rfl⟩

lemma Split.Turn.send {U : Type} [AddCommGroup U] {b : Act (Torch p) U}
    (e : P.Turn a t n u) {f : V →+ U} (s : Sync a b f) :
    P.Turn b (col f t) n (col f u) := by
  unfold Split.Turn Split.spin
  rw [← map_mv a b f s,e,map_add,pad_col,Split.spin,map_mv a b f s]

lemma Split.Turn.diff (h : W.Sound.{0})
    (e : P.Turn a t n u) (g : P.Turn a t (n+1) v) :
    v - u ∈ ran (col (a (d.fast ^ (m+n)))) :=
  col_range.mpr fun i => by
    have cmp := d.sheet_thick h.toFormal (show m+n ≤ m+(n+1) by omega)
    have := congr_mv a cmp t (.inl i)
    rwa [e,g,Pi.add_apply,Pi.add_apply,pad_left,pad_left,add_sub_add_left_eq_sub] at this

/-- Lattice bound for consecutive differences of approximants. -/
lemma Split.turn_growth (P : d.Split W m) (h : W.Sound.{0}) (G : AddSubgroup V)
    (stable : ∀ r v, v ∈ G → a (ignite p r) v ∈ G)
    (b : ℕ) (hb : ∀ i, (p^b : ℕ) • t i ∈ G)
    (u : ℕ → ι → V) (e : ∀ n, P.Turn a t n (u n)) :
    ∃ C : ℕ, ∀ n i, (p ^ (C + 3*n/4) : ℕ) • (u (n+1) i - u n i) ∈ G := by
  obtain ⟨c,g⟩ := d.sheet_growth h.toFormal
  let C := c + 3*m + 3
  refine ⟨b+C,fun n i => ?_⟩
  let q := C + 3*n/4
  rw [add_assoc,add_comm b]
  have est (k) (le : k ≤ n+1) :
      (p ^ (q+b) : ℕ) • mv a (d.sheet W (m+k)) t (.inl i) ∈ G := by
    rw [mv_apply,Finset.smul_sum]
    apply sum_mem
    intro j _
    obtain ⟨r,er⟩ := g (m+k) q (by dsimp [q,C]; omega) (.inl i) j
    have := stable r _ (hb j)
    rw [er,act_mul,map_nsmul,← Nat.cast_pow,act_nat,smul_smul,← pow_add] at this
    exact this
  have := sub_mem (est (n+1) le_rfl) (est n (by omega))
  rwa [← smul_sub,e,e,Pi.add_apply,Pi.add_apply,pad_left,pad_left,add_sub_add_left_eq_sub] at this

lemma Split.turn_deep {U : Type} [AddCommGroup U] {b : Act (Torch p) U}
    {f : U →+ V} (h : W.Sound.{0})
    (s : Sync b a f) (inj : Function.Injective f) (deep : ran (a (d.fast ^ m)) ≤ ran f)
    {u v} (e : P.Turn a t n (col f u)) (g : P.Turn a t (n+1) (col f v)) :
    v - u ∈ ran (col (b (d.fast ^ n))) := by
  have := e.diff h g
  rw [← map_sub,add_comm m,pow_add] at this
  apply col_range.mpr
  intro i
  obtain ⟨z,ez⟩ := col_range.mp this i
  obtain ⟨w,ew⟩ := deep (mem_ran _ z)
  exact ⟨w,inj (by rw [s,ew,← act_mul]; exact ez)⟩

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
