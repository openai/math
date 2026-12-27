module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Lottery

/-!
# Independent coins on a pool

Simultaneous probability for each pattern via ranks against further
external bead tensors. A reserve in each trial area supplies matrix
units for compression.
-/

@[expose] public noncomputable section

/-!
## Independently supported fair coins
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pack
open Log _root_.CategoryTheory CategoryTheory

variable {C : Context}

namespace Fair

abbrev proj (s : Bead.Spec) (P : Pool C) (n) := (s.on C (P.root n)).S

lemma trial (s : Bead.Spec) : TrialObj C.R.plot C.R.palette.live (proj (C := C) s) :=
  (s.shows_S C).reindex (fun j : Pool C × ℕ => j.1.root j.2)

abbrev area (j : Pool C × ℕ) := (j.1.sub j.2).supp

abbrev reserve (j : Pool C × ℕ) := area j \ j.1.trialSet j.2

end Fair

open Fair

structure Fair (C : Context) (s : Bead.Spec) where
  d : ℕ
  [pos : NeZero d]
  c (P : Pool C) (n : ℕ) : Coin d (proj s P n)
  grid (i k : Fin d) :
    Stream C.R.plot (fun j => C.R.palette.live (reserve j))
      (fun j => (c j.1 j.2).g.u i k)

namespace Fair

attribute [instance] pos

lemma area_obj (s : Bead.Spec) :
    C.R.plot.ShowsObj (.basic 0) (fun j => C.R.palette.live (area j))
      (fun j : Pool C × ℕ => proj s j.1 j.2) :=
  (trial s).enlarge fun _ => C.R.palette.live.mono (Pool.root_sub ..)

@[no_expose] def chosen (C : Context) (s : Bead.Spec) : Fair C s := by
  have hx := trial (C := C) s
  let d := (Bounded.embed hx.good.row).choose
  let f := (Bounded.embed hx.good.row).choose_spec.some
  let g := Reserve.grid C.R (Nat.succ_pos d)
  let axis (j : Pool C × ℕ) : ℝ := ((j.1.sub j.2).sub 1).head
  let a := fun j => realAxis (axis j)
  have mem j : axis j ∈ reserve j := by
    let Q := j.1.sub j.2
    have h := (Q.sub 1).active_subset_supp (Q.sub 1).head_mem_active
    exact ⟨Q.sub_supp 1 h, fun hx => Set.disjoint_left.mp (Q.sub_disjoint (by decide : 1≠0)) h
      ((Q.sub 0).head_subset hx)⟩
  have hs i k j : (g (a j)).u i k ∈ C.R.palette.live (reserve j) :=
    C.R.palette.mono (Set.singleton_subset_iff.mpr (mem_physical.mpr (mem j))) (Reserve.grid_mem ..)
  refine { d := d+1, c := fun P n => ⟨g (a (P,n)), f (P,n), ?_⟩
           grid := fun i k => ⟨(Reserve.grid_tame ..).comp a, hs i k⟩ }
  intro i k _ _
  exact C.R.palette.live.commute
    Set.disjoint_sdiff_left
    _ (hs i k (P,n)) _ (hx.over (P,n) _ _)

variable {s : Bead.Spec} (w : Fair C s)

lemma area_grid (i k : Fin w.d) :
    Stream C.R.plot (fun j => C.R.palette.live (area j))
      (fun j => (w.c j.1 j.2).g.u i k) :=
  (w.grid i k).enlarge fun _ => C.R.palette.live.mono Set.sdiff_subset

lemma area_enc :
    C.R.plot.Shows (.basic 0) (fun j => C.R.palette.live (area j))
      (fun j => (w.c j.1 j.2).enc) :=
  Coin.shows_enc _ (area_obj s) w.area_grid

lemma area_dec :
    C.R.plot.Shows (.basic 0) (fun j => C.R.palette.live (area j))
      (fun j => (w.c j.1 j.2).dec) :=
  Coin.shows_dec _ (area_obj s) w.area_grid

lemma area_b :
    Stream C.R.plot (fun j => C.R.palette.live (area j))
      (fun j => (w.c j.1 j.2).b) :=
  Coin.stream_b _ (area_obj s) w.area_grid

variable (P : Pool C)

lemma area_y (n) : (w.c P n).y ∈ C.R.palette.live (reserve (P,n)) :=
  (w.grid 0 0).mem (P,n)

def toss : Lottery C.R.A where
  b n := (w.c P n).b
  idem n := (w.c P n).b_idem
  comm m n := by
    by_cases h : m=n
    · subst m; exact Commute.refl _
    exact C.R.palette.live.commute (P.sub_disjoint h)
      _ (w.area_b.mem (P,m)) _ (w.area_b.mem (P,n))

/-- Pattern projector on the trial areas. -/
abbrev pat (x : Bits) (n : ℕ) := (w.toss P).pat x n

variable (x : Bits)

lemma past (n) {S : Set ℝ} (h : ∀ i < n, area (P,i) ⊆ S) :
    w.pat P x n ∈ C.R.palette.live S :=
  (w.toss P).pat_mem x _ n (fun i hi =>
    C.R.palette.live.mono (h i hi) (w.area_b.mem (P,i)))

lemma q_out {n m} (h : n ≤ m) :
    w.pat P x n ∈ C.R.palette.live (P.supp \ area (P,m)) :=
  w.past P x n fun i hi _ hx =>
    ⟨P.sub_supp i hx, Set.disjoint_left.mp (P.sub_disjoint (hi.trans_le h).ne) hx⟩

lemma q_comm {n m} (h : n ≤ m) {a : C.R.A} (ha : a ∈ C.R.palette.live (area (P,m))) :
    Commute (w.pat P x n) a :=
  C.R.palette.live.commute Set.disjoint_sdiff_left _ (w.q_out P x h) _ ha

end Fair
end BSD.P4.Pack

/-!
## Pattern rank by joint success

For a coin that tests into one wire, success probability is the
normalized rank of the bead divided by the grid size. We track
simultaneously the joint probabilities, not requiring a general
independence theorem for disjoint-support operators.
-/

namespace BSD.P4.Pack.Fair
open Log

variable {C : Context} {s : Bead.Spec}

/-- Support involved in the first n tosses. -/
def zone (P : Pool C) (n : ℕ) : Set ℝ :=
  ⋃ i < n, area (P,i)

abbrev mat (s : Bead.Spec) (l : List C.model.axes) :=
  kronList (fun a => (s.on C a).S.proj) l

abbrev pal (C : Context) := C.R.palette.live

structure Good (s : Bead.Spec) (P : Pool C) (n : ℕ) (l : List C.model.axes) : Prop where
  nodup : l.Nodup
  avoids : ∀ i < n, P.root i ∉ l
  idem : mat s l * mat s l = mat s l
  away : ∀ a b, mat s l a b ∈ pal C (zone P n)ᶜ

lemma rank_plus (C : Context) : Plus C.R.rankA := by
  intro m x y xx yy xy _
  let f : Matrix m m C.R.A → CategoryTheory.End (Raw.free C.R.A m) :=
    fun t => Raw.hom t (Matrix.mul_one _) (Matrix.one_mul _)
  exact C.R.rankA_add_orthogonal (f x) (f y)
    (Proj.Hom.ext_matrix xx) (Proj.Hom.ext_matrix yy) (Proj.Hom.ext_matrix xy)

variable {P : Pool C} {n : ℕ} {l : List C.model.axes}

lemma area_zone (i) (h : i < n) : area (P,i) ⊆ zone P n :=
  Set.subset_iUnion₂_of_subset i h subset_rfl

lemma zone_up : zone P n ⊆ zone P (n+1) :=
  Set.iUnion₂_subset fun i hi => area_zone i (Nat.lt_succ_of_lt hi)

lemma area_next : area (P,n) ⊆ (zone P n)ᶜ := by
  intro x hx hx'
  obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hx'
  exact Set.disjoint_left.mp (P.sub_disjoint hi.ne) hxi hx

lemma Good.down (h : Good s P (n+1) l) : Good s P n l where
  nodup := h.nodup
  avoids i hi := h.avoids i (Nat.lt_succ_of_lt hi)
  idem := h.idem
  away a b := (pal C).mono (Set.compl_subset_compl.mpr zone_up) (h.away a b)

lemma cross (S : Set ℝ) : Cross (pal C S) (pal C Sᶜ) ⊤ :=
  ⟨le_top,le_top,(pal C).commute disjoint_compl_right⟩

lemma area_obj_mem : (proj s P n).over (pal C (area (P,n))) :=
  (area_obj s).over (P,n)

lemma Good.out (h : Good s P (n+1) l) (a b) :
    mat s l a b ∈ pal C (area (P,n))ᶜ :=
  (pal C).mono (Set.compl_subset_compl.mpr (area_zone _ (Nat.lt_succ_self n))) (h.away ..)

lemma Good.cons (h : Good s P (n+1) l) : Good s P n (P.root n :: l) where
  nodup := List.nodup_cons.mpr ⟨h.avoids n (Nat.lt_succ_self n),h.nodup⟩
  avoids i hi := by
    rw [List.mem_cons,not_or]
    refine ⟨fun e => hi.ne ?_, h.down.avoids i hi⟩
    change P.axis (Nat.pair i 0) = P.axis (Nat.pair n 0) at e
    exact (Nat.pair_eq_pair.mp (P.axis.injective e)).1
  idem := by
    change mkron (proj s P n).proj (mat s l) * mkron (proj s P n).proj (mat s l) = _
    rw [(cross _).mul _ _ _ _ area_obj_mem h.out,h.idem,(proj s P n).proj_idem]
    rfl
  away a b :=
    (pal C _).mul_mem ((pal C).mono area_next (area_obj_mem a.1 b.1)) (h.down.away a.2 b.2)

variable (w : Fair C s)

variable (x : Bits)

lemma Good.slide (h : Good s P n l) :
    Slides (w.pat P x n) (mat s l) (w.pat P x n) :=
  fun a b => (cross _).commute _ (w.past P x n area_zone) _ (h.away a b)

def weight (P : Pool C) (n : ℕ) (l : List C.model.axes) :=
  C.R.rankA.mat (w.pat P x n • mat s l)

lemma step (h : Good s P (n+1) l) :
    w.weight x P (n+1) l = if x n then w.weight x P n (P.root n :: l) / w.d
      else w.weight x P n l - w.weight x P n (P.root n :: l) / w.d := by
  let Z := w.pat P x n • mat s l
  let c := w.c P n
  have idZ : Z * Z = Z :=
    (h.down.slide w x).scalar_idem ((w.toss P).pat_idem _ _) h.idem
  have hz (a b) : Z a b ∈ pal C (area (P,n))ᶜ := by
    refine (pal C _).mul_mem ?_ (h.out a b)
    exact (pal C).mono (Set.sdiff_subset_compl _ _) (w.q_out P x le_rfl)
  have hb := w.area_b.mem (P,n)
  have slideB : Slides c.b Z c.b := fun _ _ => (cross _).commute _ hb _ (hz ..)
  have slideQ : Slides (w.pat P x n) (proj s P n).proj (w.pat P x n) :=
    fun _ _ => w.q_comm P x le_rfl (area_obj_mem ..)
  have ht : w.pat P x (n+1) = (if x n then c.b else 1-c.b) * w.pat P x n :=
    (w.toss P).pat_succ' x n
  have hc : (w.d : ℝ) * C.R.rankA.mat (c.b • Z) = w.weight x P n (P.root n :: l) := by
    rw [c.rank (rank_plus C) (cross _) area_obj_mem
      (fun i j => (w.area_grid i j).mem (P,n)) hb (w.area_enc.over (P,n))
      (w.area_dec.over (P,n)) idZ hz]
    exact congrArg C.R.rankA.mat (slideQ.kron_right _).symm
  rw [weight,ht, ← smul_smul, ← hc,
    mul_div_cancel_left₀ _ (by exact_mod_cast (NeZero.ne w.d))]
  split
  · rfl
  · exact Plus.partition (rank_plus C) idZ c.b_idem slideB

abbrev mass (C : Context) (s : Bead.Spec) := s.leg.charge / C.R.b

abbrev fail : ℝ := 1 - mass C s / w.d

lemma exact_weight (h : Good s P n l) :
    w.weight x P n l = (∏ i ∈ Finset.range n, if x i then 1 - w.fail else w.fail) * mass C s ^ l.length := by
  induction n generalizing l with
  | zero =>
    rw [weight,pat,Lottery.pat_zero,one_smul,Finset.range_zero, Finset.prod_empty,one_mul]
    exact s.rank_joint C l h.nodup
  | succ n ih =>
    rw [w.step x h,ih h.down,ih h.cons,Finset.prod_range_succ,List.length_cons,pow_succ]
    unfold fail
    split <;> ring

lemma scalar (P : Pool C) (n) :
    C.R.rankA.scalar (w.pat P x n) = (∏ i ∈ Finset.range n, if x i then 1 - w.fail else w.fail) := by
  have h : Good s P n [] := by
    refine ⟨by simp, by simp, Matrix.one_mul _, ?_⟩
    rintro ⟨⟩ ⟨⟩
    rw [show mat s ([] : List C.model.axes) () () = 1 from Matrix.one_apply_eq _]
    exact (pal C _).one_mem
  have e := w.exact_weight x h
  rw [List.length_nil,pow_zero,mul_one] at e
  rw [← e,Rank.scalar,weight]
  congr 1
  ext ⟨⟩ ⟨⟩
  rw [Matrix.smul_apply,smul_eq_mul,
    show mat s ([] : List C.model.axes) () () = 1 from Matrix.one_apply_eq _,mul_one]
  rfl

lemma fail_lt_one : w.fail < 1 := by
  have hd : (0:ℝ) < w.d := Nat.cast_pos.mpr (NeZero.pos w.d)
  exact sub_lt_self _ (div_pos (div_pos
    (by rw [s.charge]; exact sub_pos.mpr (Real.exp_lt_exp.mpr s.lt)) C.R.b_pos) hd)

lemma fail_nonneg : 0 ≤ w.fail := by
  let P := Classical.ofNonempty (α := Pool C)
  simpa [w.scalar] using C.R.rankA.scalar_nonneg (w.pat P (fun _ => false) 1)

end BSD.P4.Pack.Fair

namespace BSD.P4.Pack.Fair
open Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {s : Bead.Spec}

structure Sieve (w : Fair C s) where
  q : Pool C → ℕ → C.R.A
  out (P n) : q P n ∈ pal C (P.supp \ area (P,n))
  cut : Pool C → Tint → Cut C.R.A
  tight : Tight C.R.plot (C.R.W.logRankA C.R.W_dim)
    (fun j : Pool C × Tint => cut j.1 j.2)
  e (P t n) : (cut P t).e n ∈ pal C P.supp
  success (P n) : (cut P none).e n = q P n * (w.c P n).b

namespace Sieve
variable {w : Fair C s} (r : Sieve w) (P : Pool C)

lemma comm (n) {a} (ha : a ∈ pal C (area (P,n))) :
    Commute (r.q P n) a :=
  (pal C).commute Set.disjoint_sdiff_left _ (r.out P n) _ ha

def win : Window C.R.A where
  cut := r.cut P
  d n := r.q P n * (w.c P n).y

lemma armed : Armed C.R.plot C.R.palette.live r.win where
  builds := r.tight.builds (C.R.W.complete_plotA C.R.W_dim)
  e := r.e
  d P n :=
    (pal C _).mul_mem
      ((pal C).mono (Set.sdiff_subset_sdiff subset_rfl (P.root_sub n)) (r.out P n))
      ((pal C).mono (Set.sdiff_subset_sdiff (P.sub_supp n) subset_rfl) (w.area_y P n))
  closed P _ _ t := r.tight.closed _ (C.R.palette_closed _) (P,t)

lemma prod {n} {a b x} (h : a * x = x * b) (hx : x ∈ C.R.palette.live (area (P,n))) :
    (r.q P n * a) * x = x * (r.q P n * b) := by
  rw [mul_assoc,h,← mul_assoc,(r.comm P n hx).eq,mul_assoc]

def patch : Patch (r.win P) (proj s P) (Raw.unit _) where
  tint _ := none
  enc n := (w.c P n).enc
  dec n := (w.c P n).dec
  loc n i j := r.armed.readyAll.d_comm P n _ ((trial s).over (P,n) _ _)
  glob _ := Slide.one
  enc_slide n i j := by
    change (r.cut P none).e n * _ = _
    rw [r.success]
    exact r.prod P ((w.c P n).slide_enc i j) (w.area_enc.over (P,n) i j)
  dec_slide n i j := by
    change _ = _ * (r.cut P none).e n
    rw [r.success]
    exact r.prod P ((w.c P n).slide_dec i j) (w.area_dec.over (P,n) i j)
  enc_dec n := by
    change (r.cut P none).e n • ((w.c P n).enc.matrix * (w.c P n).dec.matrix) =
      (r.cut P none).e n • (1 : Matrix _ _ _)
    rw [r.success, (w.c P n).enc_dec,smul_smul]
    rw [mul_assoc,Coin.b_idem]
  dec_enc n := by
    change (r.q P n * (w.c P n).y) • ((w.c P n).dec.matrix * (w.c P n).enc.matrix) = _
    rw [(w.c P n).dec_enc,smul_smul]
    rw [mul_assoc,Coin.y_idem]
    rfl

lemma align : Aligned C.R.plot C.R.palette.live r.win (proj s) (fun _ => Raw.unit _) r.patch where
  loc := trial s
  glob := Plot.ShowsObj.standard (.one _)
  enc := w.area_enc.enlarge fun j => C.R.palette.live.mono (j.1.sub_supp j.2)
  dec := w.area_dec.enlarge fun j => C.R.palette.live.mono (j.1.sub_supp j.2)

def kit : Pool.Kit C s :=
  ⟨r.win,r.armed,r.patch,r.align,r.tight⟩

end Sieve
end BSD.P4.Pack.Fair

end OAI.NumberTheory.BirchSwinnertonDyer
