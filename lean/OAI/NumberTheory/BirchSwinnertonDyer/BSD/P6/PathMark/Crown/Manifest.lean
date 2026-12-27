module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Language

/-!
# Integral assembly: the double cone

For assembling a certificate after lifting the rows, the formulas are
especially compact on rows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark.Crown

open Plate

variable {R : Type} [CommRing R]
  {I J : Type} {X : I → VI R} {Y : J → VI R} {a b : VI R}

abbrev Row (X : I → VI R) (a : VI R) :=
  Word (Σ i, a ⟶ X i)

namespace Row

def pull (f : a ⟶ b) (w : Row X b) : Row X a :=
  w.map fun p => ⟨p.1, f ≫ p.2⟩

def act (A : DMat X Y) (w : Row X a) : Row Y a :=
  w.bind fun p => pull p.2 (A p.1)

abbrev shiftX (s : VI R ⥤ VI R) (X : I → VI R) (i : I) := s.obj (X i)

def shift (s : VI R ⥤ VI R) (w : Row X a) : Row (shiftX s X) (s.obj a) :=
  w.map fun p => ⟨p.1, s.map p.2⟩

variable {T D : Dia (VI R)} {d : ℤ}

lemma cone_tip (z : T.Intro (-d)) :
    (corner z).cone.δ (.inl ()) =
      ((corner z).mat ()).map (fun e => ⟨.inr e.1, e.2⟩) := by
  change -(((Dia.of ⟨0⟩).raise d).δ.toLeft T.X ()) + _ = _
  rw [Dia.δ_raise, show (Dia.of _).δ = 0 from rfl, smul_zero, show DMat.toLeft 0 _ () = 0 from rfl,
    neg_zero, zero_add]
  rfl

@[instance_reducible] def dock (z : T.Intro (-d))
    (f : DMat T.X D.X) (h : Row D.X ⟨0⟩)
    (deg_f : f.Deg T.deg D.deg 0)
    (deg_h : h.All (fun p => D.deg p.1 = d+1))
    (chain_f : ∀ i, act D.δ (f i) = act f (T.δ i))
    (chain_h : act D.δ h = act f ((corner z).mat ())) :
    (corner z).cone ⟶ᵈ D :=
  .quick₀ (DMat.elim (fun _ => h) f)
    (by
      rintro (_|i)
      · exact deg_h.mono (fun _ h => show 0 + d + 1 = _ by omega)
      · exact deg_f i)
    (by
      funext e
      rcases e with ⟨⟨⟩⟩|i
      · rw [DMat.seq_apply, cone_tip]
        exact chain_h.symm
      · exact (chain_f i).symm)

lemma dock_in (z : T.Intro (-d))
    (f : DMat T.X D.X) (h : Row D.X ⟨0⟩) (a b c e) :
    ((corner z).ι ≫ᵈ dock z f h a b c e).mat = f :=
  DMat.inr_elim ..

variable {z : T.Intro (-d)} (f : (corner z).cone ⟶ᵈ D) (s : VI R ⥤ VI R)

/-- Matrix for `rowOut`. -/
@[instance_reducible] def rowOutMat
    (g : DMat (shiftX s D.X) D.X) (k : Row D.X (s.obj ⟨0⟩)) :
    DMat (shiftX s f.cone.X) D.X :=
  fun
  | .inr i => g i
  | .inl (.inr _) => 0
  | .inl (.inl _) => k

private lemma rowOut_left (g : DMat (shiftX s D.X) D.X)
    (k : Row D.X (s.obj ⟨0⟩)) (i) :
    act (rowOutMat f s g k) (shift s (f.cone.δ (.inl i))) =
      act g (shift s (f.mat i)) := by
  let F := (corner z).cone
  let m : DMat (shiftX s F.X) D.X := fun i => rowOutMat f s g k (.inl i)
  change - (act m (shift s ((corner z).cone.δ i))) + act g (shift s (f.mat i)) = _
  have h : act m (shift s ((corner z).cone.δ i)) = 0 := by
    rcases i with ⟨⟨⟩⟩|i
    · rw [cone_tip]
      exact Word.bind_zero ((corner z).mat ())
    · exact Word.bind_zero (T.δ i)
  rw [h, neg_zero, zero_add]

@[instance_reducible] def rowOut {n : ℤ}
    (g : DMat (shiftX s D.X) D.X) (k : Row D.X (s.obj ⟨0⟩))
    (deg_g : g.Deg D.deg D.deg (2*n))
    (deg_k : k.All (fun p => D.deg p.1 = d+2 - 2*n))
    (chain_g : ∀ i, act D.δ (g i) = act g (shift s (D.δ i)))
    (kill : ∀ i, act g (shift s (f.mat (.inr i))) = 0)
    (chain_k : act D.δ k = act g (shift s (f.mat (.inl ())))) :
    (f.cone.map s).Hom D (2*n) :=
  .quick (rowOutMat f s g k)
    (by
      rintro ((_|_)|i)
      · exact deg_k.mono fun _ h => show 0 + d + 1 + 1 = _ by omega
      · exact .zero
      · exact deg_g i)
    (by
      rw [Dia.sg, _root_.ite_eq_left (even_two_mul n), one_smul]
      funext i
      change act _ (shift s _) = act D.δ _
      rcases i with i|i
      · rw [rowOut_left]
        rcases i with _|i
        · exact chain_k.symm
        · exact kill i
      · exact (chain_g i).symm)

end Row

section Mirror

/-!
## Realizing rows

Suppose our index set is marked by cells of the given fan over F. We
evaluate rows in that fan.
-/

open Paint

variable {F : Type} [CommRing F] (j : R →+* F) {P Q : Fan F}
  (l : I → P.Cell) (e : J → Q.Cell)

@[instance_reducible] def widths (R : Type) [CommRing R] (l : I → P.Cell) (i : I) : VI R :=
  ⟨(P.width (l i)).rank⟩

def mark (q : Σ i, a ⟶ widths R l i) : P.Idx ((VI.bc j).obj a) :=
  P.mkIdx (l q.1) ((VI.bc j).map q.2)

/-- Evaluate rows. -/
def view (w : Row (widths R l) a) : P.Val ((VI.bc j).obj a) :=
  w.run (fun q => dot (mark j l q))

lemma view_pull (f : a ⟶ b) (w : Row (widths R l) b) :
    view j l (Row.pull f w) = P.pull ((VI.bc j).map f) (view j l w) := by
  unfold view Row.pull
  rw [Word.run_map, Word.map_run]
  refine congrArg w.run (funext ?_)
  intro q
  rw [Fan.pull_dot]
  unfold mark
  rw [P.pre_mkIdx]
  simp only [Functor.map_comp]

lemma view_on (w : Row (widths R l) a) {H : P.Cell → Prop}
    (h : w.All (fun q => H (l q.1))) : P.On H (view j l w) := by
  unfold view
  apply h.run_induction
  · exact fun i hi => .dot (by simpa [mark])
  · exact .zero
  · exact fun _ _ => Fan.On.add
  · intro _ hx
    simpa using hx.smul (-1)

lemma view_bare (w : Row (widths R l) a) :
    P.bare (view j l w) = w.run (fun q => dot (l q.1)) := by
  rw [view, Word.map_run]
  simp [mark]

open scoped Classical in
lemma bare_entry (w : Row (widths R l) a) (hl : Function.Injective l) (i) :
    P.bare (view j l w) (l i) = w.run (fun q => if q.1 = i then 1 else 0) := by
  rw [view_bare]
  induction w using Word.induction_on with
  | single q => simp [dot, Finsupp.single_apply, hl.eq_iff]
  | _ => simp [*]

lemma mark_injective (hj : Function.Injective j) (hl : Function.Injective l) :
    Function.Injective (mark (a := a) j l) := by
  have := VI.bc_faithful hj
  rintro ⟨p, f⟩ ⟨q, g⟩ h
  apply_fun (P.repr _) at h
  simp only [mark, P.repr_mkIdx] at h
  obtain rfl : p = q := hl (congrArg Sigma.fst h)
  obtain rfl : f = g := (VI.bc j).map_injective (by simpa using h)
  rfl

lemma view_injective (hj : Function.Injective j) (hl : Function.Injective l) :
    Function.Injective (view (a := a) j l) := by
  classical
  intro w v h
  apply Word.coeff_ext
  intro i
  have key (w : Row (widths R l) a) :
      view j l w (mark j l i) = (w.coeff i : ℚ) := by
    unfold view
    induction w using Word.induction_on with
    | single q => simp [dot, Finsupp.single_apply, Word.coeff_single,
        (mark_injective j l hj hl).eq_iff, eq_comm]
    | _ => simp [*]
  exact Int.cast_injective (α := ℚ) (by rw [← key, ← key, h])

lemma view_act {w : Row (widths R l) a} {A : I → Prop}
    (hw : w.All (fun q => A q.1))
    (M : DMat (widths R l) (widths R e)) (f : Op P Q) (s : ℚ)
    (h : ∀ i, A i → view j e (M i) = s • f.row (l i)) :
    view j e (Row.act M w) = s • f.app (view j l w) := by
  change w.run (fun q => view j e (Row.pull q.2 (M q.1))) =
    (s • f.app) (view j l w)
  rw [view, Word.map_run]
  apply hw.congr
  rintro ⟨i, g⟩ hi
  change view j e (Row.pull g (M i)) = s • f.app (dot _)
  rw [view_pull, h i hi, map_smul, mark, f.app_mkIdx]
  rfl

lemma view_act_all (w : Row (widths R l) a)
    (M : DMat (widths R l) (widths R e)) (f : Op P Q) (s : ℚ)
    (h : ∀ i, view j e (M i) = s • f.row (l i)) :
    view j e (Row.act M w) = s • f.app (view j l w) :=
  view_act _ _ _ (A := fun _ => True) (.of_forall fun _ => trivial) _ _ _ (fun i _ => h i)

lemma view_shift (w : Row (widths R l) a) (n : ℕ)
    (M : DMat (Row.shiftX (VI.plus n) (widths R l)) (widths R e))
    (f : Op P Q (VI.plus n)) (s : ℚ)
    (h : ∀ i, view j e (M i) = s • f.row (l i)) :
    view j e (Row.act M (Row.shift (VI.plus n) w)) = s • f.app (view j l w) := by
  change w.run (fun q => view j e (Row.pull ((VI.plus n).map q.2) (M q.1))) =
    (s • f.app) (view j l w)
  conv_rhs => rw [view, Word.map_run]
  refine congrArg w.run (funext ?_)
  rintro ⟨i, g⟩
  change view j e (Row.pull ((VI.plus n).map g) (M i)) = s • f.app (dot (mark j l ⟨i, g⟩))
  rw [view_pull, h i, mark, f.app_mkIdx, map_smul, VI.bc_plus]
  rfl

end Mirror
end BSD.P6.PathMark.Crown

/-!
# Rationalizing the request and restricting to finite support
-/

namespace BSD.P6.PathMark.Crown

open Plate Paint

variable {R S F : Type} [CommRing R] [CommRing S] [CommRing F] {r : ℕ} {m : ℤ}

structure Manifest (R : Type) [CommRing R] (r : ℕ) (m : ℤ) where
  d : ℤ
  eqn : d = 2*m - 2
  T : Dia (VI R)
  rank : ∀ i, (T.X i).rank = r
  deg : ∀ i, 0 ≤ T.deg i ∧ T.deg i ≤ d
  t : T.Coda 0
  z : T.Intro (-d)

namespace Manifest

@[instance_reducible] def tag (u : Manifest R r m) (j : R →+* S) : Manifest S r m :=
  ⟨u.d, u.eqn, u.T.map (VI.bc j), u.rank, u.deg, u.t.tag _, u.z.tag _⟩

lemma tag_tag (u : Manifest R r m) (j : R →+* S) (k : S →+* F) :
    (u.tag j).tag k = u.tag (k.comp j) := rfl

variable (u : Manifest F r m)

@[instance_reducible] def P := Fan.of u.T.X

abbrev l (i : u.T.I) : u.P.Cell := i

def op : Op u.P u.P := .ofRow (fun i => view (.id _) u.l (u.T.δ i))

lemma op_row (i) : u.op.row i = view (.id _) u.l (u.T.δ i) :=
  Operator.ofRow_row _ _

lemma op_view {a} (w : Row u.T.X a) :
    u.op.app (view (.id _) u.l w) = view (.id _) u.l (Row.act u.T.δ w) := by
  symm
  exact (view_act_all _ u.l u.l w u.T.δ u.op 1
    (fun i => by rw [one_smul, op_row])).trans (one_smul ..)

@[instance_reducible] def source : Draft F :=
  { toFan := u.P, deg := u.T.deg, δ := u.op
    square := by
      intro a x
      have h (i) : u.op.app (u.op.row i) = 0 := by
        erw [u.op_row, u.op_view]
        change view (.id _) u.l ((u.T.δ ≫ₘ u.T.δ) i) = _
        rw [u.T.δδ]
        rfl
      induction x using Free.ind with
      | atom i => rw [u.op.app_dot, u.op.natural₀, h, map_zero]
      | _ => simp [*]
    deg_δ := by
      intro i
      rw [u.op_row]
      exact view_on _ _ _ ((u.T.δ_deg i).mono (fun _ hi =>
        eq_sub_of_add_eq hi.symm)) }

@[instance_reducible] def request : Request F r m where
  T := u.source
  rank := u.rank
  degrees i := (u.deg i).imp_right (le_trans · u.eqn.le)
  t i := u.t.val i
  deg_t i h := u.t.deg_val i (by exact_mod_cast h)
  closed_t i := by
    change Free.lift _ (u.P.bare (u.op.row i)) = _
    erw [op_row, view_bare, Word.map_run]
    simp only [Free.lift_dot]
    have h := congrArg (Int.castAddHom ℚ) (u.t.closed_val i)
    rw [Word.map_run, map_zero] at h
    exact h
  z := view (.id _) u.l ((corner u.z).mat ())
  deg_z := view_on _ _ _ (((corner u.z).deg ()).mono (fun _ hi =>
    show u.T.deg _ = 2*m - 2 from
      (by simpa using (hi.symm.trans (zero_add u.d)).trans u.eqn)))
  closed_z := by
    change u.op.app _ = _
    erw [op_view]
    change view (.id _) u.l (((corner u.z).mat ≫ₘ u.T.δ) ()) = _
    rw [← Dia.Hom.closed₀, Dia.δ_raise, show (Dia.of _).δ = 0 from rfl,
      smul_zero, DMat.zero_seq]
    rfl

lemma tag_δ (u : Manifest R r m) (j : R →+* F) (i) :
    (u.tag j).request.T.δ.row i = view j (u.tag j).l (u.T.δ i) :=
  (u.tag j).op_row i

lemma tag_z (u : Manifest R r m) (j : R →+* F) :
    (u.tag j).request.z = view j (u.tag j).l ((corner u.z).mat ()) := by
  change u.z.word.run (fun i => dot (mark (.id _) (u.tag j).l ⟨i, VI.empty⟩)) =
    u.z.word.run (fun i => dot (mark j (u.tag j).l ⟨i, VI.empty⟩))
  refine congrArg _ (funext fun i => congrArg dot ?_)
  exact congrArg ((u.tag j).P.mkIdx i)
    (Subsingleton.elim (α := ((⟨0⟩ : VI F) ⟶ (u.tag j).P.width i)) _ _)

end Manifest

namespace Cargo

private lemma closure {α : Type} (d : α → ℤ) (Z : α → Prop)
    (hd : ∀ i, Z i → 0 ≤ d i)
    (step : α → Set α) (fin : ∀ i, (step i).Finite)
    (next : ∀ i, Z i → ∀ j ∈ step i, Z j ∧ d j < d i)
    (n : ℕ) {s : Set α} (sfin : s.Finite)
    (sz : ∀ i ∈ s, Z i ∧ d i < n) :
    ∃ t : Set α, s ⊆ t ∧ t.Finite ∧ (∀ i ∈ t, Z i) ∧ (∀ i ∈ t, step i ⊆ t) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, subset_rfl, sfin, fun i h => (sz i h).1, fun i h => ?_⟩
    obtain ⟨hz, hlt⟩ := sz i h
    exact False.elim ((hd _ hz).not_gt hlt)
  | succ n ih =>
    obtain ⟨t, ht, ft, zt, ct⟩ := ih (sfin.biUnion (fun i _ => fin i)) (by
      intro j h
      obtain ⟨i, hi, hj⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨zi, di⟩ := sz i hi
      obtain ⟨zj, dj⟩ := next i zi j hj
      exact ⟨zj, by omega⟩)
    refine ⟨s ∪ t, Set.subset_union_left, sfin.union ft,
      fun i h => h.elim (fun g => (sz i g).1) (zt i), ?_⟩
    rintro i (hi|hi) j hj
    · exact .inr (ht (Set.mem_iUnion₂.mpr ⟨i, hi, hj⟩))
    · exact .inr (ct i hi hj)

variable {u : Request F r m} (K : Cargo u)

/-- Finite truncation stable under everything. -/
structure Isle where
  s : Set K.C.Cell
  [finite : Finite s]
  zone i : i ∈ s → K.zone i
  crit x : K.crit x ∈ s
  δ i : i ∈ s → K.C.On (· ∈ s) (K.C.δ.row i)
  f i : K.C.On (· ∈ s) (K.f.row i)
  h : K.C.On (· ∈ s) K.h
  L y i : i ∈ s → K.C.On (· ∈ s) ((K.L y).row i)
  k y : K.C.On (· ∈ s) (K.k y)

attribute [instance] Isle.finite

theorem has_isle [Finite u.T.Cell] : Nonempty K.Isle := by
  let supp {a} (x : K.C.Val a) : Set K.C.Cell := Fan.Idx.cell '' (x.support : Set (K.C.Idx a))
  have mem {a} {x : K.C.Val a} {i} (hi : x i ≠ 0) : i.cell ∈ supp x :=
    ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩
  have fin {a} (x : K.C.Val a) : (supp x).Finite :=
    x.support.finite_toSet.image _
  have holds {a} {x : K.C.Val a} {P} (h : K.C.On P x) {i} (hi : i ∈ supp x) : P i := by
    obtain ⟨w, hw, rfl⟩ := hi
    exact h w (Finsupp.mem_support_iff.mp hw)
  obtain ⟨s, ss, fs, zs, cs⟩ := closure K.C.deg K.zone
    (fun i hi => by have := K.rank i hi; have := K.slope i hi; omega)
    (fun i => supp (K.C.δ.row i) ∪ ⋃ y, supp ((K.L y).row i))
    (fun _ => (fin _).union (Set.finite_iUnion fun _ => fin _))
    (by
      rintro i hi j (hj|hj)
      · exact ⟨holds (K.zone_δ _ hi) hj, by have := holds (K.C.deg_δ _) hj; omega⟩
      · obtain ⟨y, h⟩ := Set.mem_iUnion.mp hj
        obtain ⟨z, e⟩ := holds (K.deg_L y i hi) h
        exact ⟨z, by have := K.B.pos y; omega⟩)
    (2*m).toNat
    ((((Set.finite_range K.crit).union (Set.finite_iUnion fun i => fin (K.f.row i))).union
      (fin K.h)).union (Set.finite_iUnion fun y => fin (K.k y)))
    (by
      intro i hi
      suffices z : K.zone i from ⟨z, by have := K.width _ z; omega⟩
      rcases hi with ((⟨x, rfl⟩|h)|h)|h
      · exact K.zone_crit x
      · obtain ⟨j, h⟩ := Set.mem_iUnion.mp h
        exact (holds (K.deg_f _) h).1
      · exact (holds K.deg_h h).1
      · obtain ⟨y, h⟩ := Set.mem_iUnion.mp h
        exact (holds (K.deg_k _) h).1)
  exact ⟨{
    s := s
    finite := fs
    zone := zs
    crit := fun x => ss (.inl (.inl (.inl ⟨_, rfl⟩)))
    δ := fun i hi _ h => cs i hi (.inl (mem h))
    L := fun y i hi _ h => cs i hi (.inr (Set.mem_iUnion.mpr ⟨y, mem h⟩))
    f := fun i _ h => ss (.inl (.inl (.inr (Set.mem_iUnion.mpr ⟨i, mem h⟩))))
    h := fun _ h => ss (.inl (.inr (mem h)))
    k := fun y _ h => ss (.inr (Set.mem_iUnion.mpr ⟨y, mem h⟩))
  }⟩

namespace Isle

variable {K} (I : K.Isle)

abbrev l (i : I.s) : K.C.Cell := i.1
abbrev X (R : Type) [CommRing R] : I.s → VI R := widths R I.l
abbrev deg (i : I.s) := K.C.deg i

abbrev key (x : K.B.X) : I.s := ⟨K.crit x, I.crit x⟩

/-- A lift of a row with prescribed rescaling. -/
structure Copy (j : R →+* F) {a : VI F} (x : K.C.Val a) (c : ℚ) (d : ℤ) where
  w : Row (I.X R) ⟨a.rank⟩
  view_w : view j I.l w = c • x
  deg_w : w.All (fun p => I.deg p.1 = d)

/-- All the rows we need. -/
structure Shore (j : R →+* F) (M : ℤ) where
  faithful : Function.Injective j
  ne : M ≠ 0
  δ (i : I.s) : I.Copy j (K.C.δ.row i) M (I.deg i - 1)
  f i : I.Copy j (K.f.row i) ((M : ℚ)^(2*m - u.T.deg i).toNat) (u.T.deg i)
  h : I.Copy j K.h M (2*m - 1)
  L y (i : I.s) : I.Copy j ((K.L y).row i) ((M : ℚ)^(2*(K.B.wt y).toNat))
    (I.deg i - 2 * K.B.wt y)
  k y : I.Copy j (K.k y) ((M : ℚ)^(2*(K.B.wt y).toNat)) (2*m - 2*K.B.wt y)

end Isle
end Cargo
end BSD.P6.PathMark.Crown

end OAI.NumberTheory.BirchSwinnertonDyer
