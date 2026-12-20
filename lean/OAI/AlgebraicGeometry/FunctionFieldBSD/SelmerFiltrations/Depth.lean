module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Grid

/-!
# Graded pieces and completeness of the deep filtration
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {S : Scheme.{0}} {G : AGp S} {k : Type} [Field k]

abbrev level (G : AGp S) (s : S.pt (O k)) (n : ℕ) := U G s (u k ^ n)

variable {s : S.pt (O k)} {l : ℕ} {x : G.pt s} {t : G.Tan s}

lemma level_dec : Antitone (level G s) :=
  fun _ _ h => U_mono (pow_dvd_pow _ h)

lemma level_complete [S.IsSeparated] : Complete (level G s) 1 := by
  have := u_adic (k := k)
  exact complete_U G s _ (u_small k)

lemma level_exists [S.IsSeparated] [Smooth G.alg.π] (hl : 0 < l) (hx : x ∈ level G s l) :
    ∃ t, Matches (u k ^ l) x t :=
  exists_matches (tan_cut_surj _) (pow_small _ hl) (pow_ne_zero _ (u_reg k)) hx

lemma level_realize [Smooth G.alg.π] (hl : 0 < l) (t : G.Tan s) :
    ∃ x, Matches (u k ^ l) x t := by
  have := u_pow_adic (k := k) hl
  exact realize (pow_small _ hl) t

lemma Matches.level_add [Smooth G.alg.π]
    (m : Matches (u k ^ l) x t) {n : ℕ} (h : n ≤ l) :
    x ∈ level G s (l+n) ↔ ∃ t', t = u k ^ n • t' := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa using m.mem
  · rw [level,pow_add,m.finer (pow_ne_zero _ (u_reg k))
      (pow_small _ hn) (pow_dvd_pow _ h),tan_cut_eq_zero]

lemma Matches.nsmul (m : Matches (u k ^ l) x t) (n : ℕ) :
    Matches (u k ^ l) (n • x) (n • t) := by
  induction n with
  | zero => simpa using (Matches.zero (G := G) (s := s) (u k ^ l))
  | succ n ih => simpa [succ_nsmul] using ih.add m

lemma level_double [S.IsSeparated] [Smooth G.alg.π] (hl : 0 < l) (hx : x ∈ level G s l)
    (n : ℕ) (hn : (n : k) = 0) : n • x ∈ level G s (l+l) := by
  obtain ⟨t,m⟩ := level_exists hl hx
  have h : (n : O k) = 0 := by simpa using congrArg PowerSeries.C hn
  exact ((m.nsmul n).level_add le_rfl).mpr ⟨0, by rw [← Nat.cast_smul_eq_nsmul (R := O k),h]; simp⟩

namespace Grid

variable {I : Type} {g : Grid G I k} {c j : ℕ}

lemma cell_le_level : g.cell c j ≤ level G g.s (j-c) := by
  rintro x ⟨v,t,m,_⟩
  exact m.mem

lemma Hits.mem {x v} (h : g.Hits c j x v) : x ∈ g.cell c j := ⟨_, h⟩

lemma Hits.lower {x v} (h : g.Hits c (j+1) x v) (hj : c ≤ j) :
    g.Hits c j x (u k • v) := by
  obtain ⟨t,m,a⟩ := h
  rw [show j+1-c = j-c+1 by omega, pow_succ] at m
  exact ⟨_, m.scale, a.smul _⟩

lemma cell_dec (hj : c ≤ j) : g.cell c (j+1) ≤ g.cell c j := by
  rintro x ⟨v,h⟩
  exact (h.lower hj).mem

lemma Gap.exists_hit [Smooth G.alg.π] (gap : g.Gap c) (hj : c < j) (v : I → O k) :
    ∃ x, g.Hits c j x v := by
  obtain ⟨t, ht⟩ := gap.up v
  obtain ⟨x, hx⟩ := level_realize (Nat.sub_pos_of_lt hj) t
  exact ⟨x,_,hx,ht⟩

variable [Smooth G.alg.π]

lemma Gap.mem_iff (gap : g.Gap c) (hj : 3*c < j) {x : G.pt g.s} {t}
    (m : Matches (u k ^ (j-c)) x t) :
    x ∈ g.cell c j ↔ t ∈ g.lattice c := by
  constructor
  · rintro ⟨v,t',m',a'⟩
    obtain ⟨s,hs⟩ := ((m.sub m').level_add le_rfl).mp (by simp)
    exact sub_add_cancel t t' ▸ add_mem
      (hs.symm ▸ gap.lattice_mem (by omega : c+c ≤ j-c) s)
      (show t' ∈ g.lattice c from ⟨_,a'⟩)
  · rintro ⟨_,h⟩; exact ⟨_,_,m,h⟩

lemma Gap.level_le_cell [S.IsSeparated] (gap : g.Gap c) (hj : 3*c < j) :
    level G g.s (j+c) ≤ g.cell c j := by
  intro x h
  obtain ⟨t,m⟩ := level_exists (by omega : 0 < j+c) h
  rw [show j+c = j-c+(c+c) by omega, pow_add (u k) (j-c)] at m
  exact (gap.mem_iff hj m.scale).mpr (gap.lattice_mem le_rfl _)

lemma Gap.complete [S.IsSeparated] (gap : g.Gap c) (hj : 3*c < j) : Complete (g.cell c) j :=
  level_complete.cofinal
    (fun n hn => cell_dec (by omega))
    (fun n _ => ⟨n+j+c, by omega, cell_le_level.trans (level_dec (by omega))⟩)
    fun n hn => ⟨_, by omega, gap.level_le_cell (by omega)⟩

abbrev residue (v : I → O k) : I → k := PowerSeries.constantCoeff ∘ v

lemma Gap.residue_zero (gap : g.Gap c) (hj : 3*c < j) {v}
    (h : g.Hits c j 0 v) : residue v = 0 := by
  obtain ⟨t,m,a⟩ := h
  obtain ⟨t',ht⟩ := (m.level_add le_rfl).mp (zero_mem _)
  obtain ⟨v',av⟩ : t ∈ g.lattice (c+1) :=
    ht.symm ▸ gap.lattice_mem (by omega : c+1+c ≤ j-c) t'
  rw [at_add_iff,pow_one] at av
  rw [a.unique_vec av]
  ext; simp [residue,u]

lemma Gap.next [S.IsSeparated] (gap : g.Gap c) (hj : 3*c < j) {x v}
    (h : g.Hits c j x v) :
    x ∈ g.cell c (j+1) ↔ residue v = 0 := by
  constructor
  · rintro ⟨v',h'⟩
    have := gap.residue_zero hj
      (by simpa using h.sub (h'.lower (by omega)) :
        g.Hits c j 0 (v - u k • v'))
    simpa [residue,u,Function.comp_def] using this
  · intro hv
    obtain ⟨v',rfl⟩ : ∃ v', v = u k • v' := by
      choose v' h using (show ∀ i, u k ∣ v i from fun i =>
        PowerSeries.X_dvd_iff.mpr (congrFun hv i))
      exact ⟨v', funext h⟩
    obtain ⟨y,hy⟩ := gap.exists_hit (by omega : c < j+1) v'
    rw [← sub_add_cancel x y]
    refine add_mem (gap.level_le_cell (by omega) ?_) hy.mem
    apply level_dec (by omega : j+1+c ≤ j-c+(j-c))
    obtain ⟨_,m,a⟩ := h.sub (hy.lower (by omega))
    rw [sub_self] at a
    exact (m.level_add le_rfl).mpr ⟨0, by rw [a.unique .zero,smul_zero]⟩

omit [Smooth G.alg.π] in
lemma Hits.nsmul {x v} (h : g.Hits c j x v) (n : ℕ) : g.Hits c j (n • x) (n • v) := by
  induction n with
  | zero => simp [Hits.zero]
  | succ n ih => simpa only [succ_nsmul] using ih.add h

lemma Gap.cell_bij [S.IsSeparated] (gap : g.Gap c) (hj : 3*c < j)
    (n : ℕ) (hn : (n : k) ≠ 0) :
    Set.BijOn (fun x : G.pt g.s => n • x) (g.cell c j) (g.cell c j) := by
  have e := gap.complete hj
  refine ⟨fun x hx => nsmul_mem hx _, ?_, ?_⟩
  · intro x hx y hy h
    apply sub_eq_zero.mp
    apply e.sep
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact sub_mem hx hy
    | succ i hi ih =>
      obtain ⟨v,hv⟩ := ih
      have hni := gap.residue_zero (by omega)
        (show g.Hits c i 0 (n • v) from by simpa [smul_sub,h] using hv.nsmul n)
      apply (gap.next (by omega) hv).mpr
      ext k
      simpa [residue,nsmul_eq_mul,hn] using congrFun hni k
  · intro y hy
    apply e.onto e (nsmulAddMonoidHom n) (fun _ _ _ hx => nsmul_mem hx _) _ y hy
    rintro i hi z ⟨v,hv⟩
    obtain ⟨x,hx⟩ := gap.exists_hit (by omega : c < i)
      (PowerSeries.C (n : k)⁻¹ • v)
    exact ⟨x,hx.mem,(gap.next (by omega) (hv.sub (hx.nsmul n))).mpr (by
      ext; simp [residue,nsmul_eq_mul,← mul_assoc,hn])⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.Grid
