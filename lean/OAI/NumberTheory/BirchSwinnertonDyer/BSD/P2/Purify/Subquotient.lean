module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Sync
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Grade

/-!
# Conditioning on a subquotient

Single-grade calculation. Retention of prescribed data including
spectator lengths and exchangeability through synchronized PP lifts.
The entropy law is handled separately, differently in the two splits.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject SharedCat PCut

variable {C : Type*} [Category* C] [Abelian C]

/-- Data for one subquotient calculation. -/
structure Piece (X Y : C) where
  A : C
  i : A ⟶ X
  f : A ⟶ Y
  [mono : Mono i]
  [epi : Epi f]

attribute [instance] Piece.mono Piece.epi

variable {X Y : C}

namespace Piece

variable (G : Piece X Y)

def down (a : Subobject X) := (a.pull G.i).push G.f
def up (b : Subobject Y) := (b.pull G.f).push G.i
def lo := G.up ⊥
def hi := G.up ⊤

lemma down_mono : Monotone G.down :=
  fun _ _ h => push_mono _ (pull_mono _ h)

lemma up_mono : Monotone G.up :=
  fun _ _ h => push_mono _ (pull_mono _ h)

lemma le : G.lo ≤ G.hi := G.up_mono bot_le
lemma up_le (b) : G.up b ≤ G.hi := G.up_mono le_top

lemma down_up (b) : G.down (G.up b) = b := by
  rw [down, up, pull_push_of_mono, push_pull_of_epi]


lemma lo_eq : G.lo = (kernelSubobject G.f).push G.i := by rw [lo, up, pull_bot]
lemma hi_eq : G.hi = imageSubobject G.i := by rw [hi, up, pull_top, push_top]

lemma up_down (a) : G.up (G.down a) = (a ⊓ G.hi) ⊔ G.lo := by
  rw [up, down, pull_push, push_sup, push_pull, lo_eq, hi_eq, inf_comm, sup_comm]

lemma up_inf (a b) : G.up (a ⊓ b) = G.up a ⊓ G.up b := by
  rw [up, pull_inf, push_inf]; rfl

lemma up_sup (a b) : G.up (a ⊔ b) = G.up a ⊔ G.up b := by
  rw [up, pull_sup, push_sup]; rfl

lemma down_inf (a b) : G.down (a ⊓ G.up b) = G.down a ⊓ b := by
  rw [down, up, pull_inf, pull_push_of_mono, push_inf_pull]; rfl

lemma down_inf_hi (a) : G.down (a ⊓ G.hi) = G.down a := by
  rw [hi, down_inf, inf_top_eq]

section
variable [Length C]

lemma size_up (b) : size (G.up b) = size G.lo + size b := by
  rw [up, size_push_of_mono, size_pull, image_eq_top_iff.mpr (by infer_instance),
    top_inf_eq, lo_eq, size_push_of_mono]

lemma len_eq : SharedCat.len Y = size G.hi - size G.lo := by
  rw [hi, size_up, size_top]; ring

lemma size_down (a) :
    size (G.down a) = size (G.hi ⊓ a) - size (G.lo ⊓ a) := by
  have e := size_inf_add_size_sup (a ⊓ G.hi) G.lo
  rw [← up_down, size_up, inf_assoc, inf_eq_right.mpr G.le, inf_comm, inf_comm a] at e
  linarith
end


def grade (p q : Subobject X) : Piece X (p.grade q) where
  A := q
  i := q.arrow
  f := p.gradeπ q

lemma lo_grade {p q : Subobject X} (h : p ≤ q) : (grade p q).lo = p := by
  rw [lo_eq]
  dsimp only [grade]
  rw [kernel_gradeπ, push_pull, image_arrow, inf_eq_right.mpr h]

lemma hi_grade (p q : Subobject X) : (grade p q).hi = q := by
  rw [hi_eq]
  exact image_arrow q

/-! ### Multi-coordinate formulas -/

variable {I J : Type} [Finite I] [Finite J]

def pow (I : Type) [Finite I] : Piece (Power X I) (Power Y I) where
  A := Power G.A I
  i := Power.map I G.i
  f := Power.map I G.f

lemma pow_up (b) : (G.pow I).up (copies I b) = copies I (G.up b) := by
  dsimp only [up, pow]
  rw [pull_map_copies, push_map_copies]

lemma pow_down (a) : (G.pow I).down (copies I a) = copies I (G.down a) := by
  dsimp only [down, pow]
  rw [pull_map_copies, push_map_copies]

variable (I) in
lemma pow_lo : (G.pow I).lo = copies I G.lo := by rw [lo, lo, ← pow_up, copies_bot]

variable (I) in
lemma pow_hi : (G.pow I).hi = copies I G.hi := by rw [hi, hi, ← pow_up, copies_top]

open FM


lemma mem_down {a} {y} :
    y ∈ rows ((G.pow I).down a) ↔
      ∃ z : I → El G.A, (fun i => ap G.i (z i)) ∈ rows a ∧ (fun i => ap G.f (z i)) = y := by
  simp [down, pow]

lemma mem_up {b} {x} :
    x ∈ rows ((G.pow I).up b) ↔
      ∃ z : I → El G.A, (fun i => ap G.f (z i)) ∈ rows b ∧ (fun i => ap G.i (z i)) = x := by
  simp [up, pow]

lemma down_label (i : I) (a : Subobject X) :
    (G.pow I).down (label i a) = label i (G.down a) := by
  classical
  apply rows_ext
  intro y
  rw [mem_down]
  simp only [rows_label, Rows.mem_label, mem_group, down, mem_push, mem_pull]
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨_,h,rfl⟩
  · rintro ⟨w,hw,e⟩
    choose z hz using fun j => surjective_ap G.f (y j)
    refine ⟨Function.update z i w, by simpa, ?_⟩
    funext j
    by_cases h : j = i <;> simp [h, e, hz]

private lemma correct {A : Type*} [AddCommGroup A] (a b c : A) :
    a - (a+b-c) + (b - (a+b-c)) = c - (a+b-c) := by abel

lemma down_add (i j k : I) :
    (G.pow I).down (PCut.add X i j k) = PCut.add Y i j k := by
  apply rows_ext
  intro y
  simp only [mem_down, rows_add, Rows.mem_add, ← map_add, (injective_ap G.i).eq_iff]
  constructor
  · rintro ⟨z,h,rfl⟩
    rw [← map_add,h]
  · intro hy
    choose z hz using fun l => surjective_ap G.f (y l)

    refine ⟨fun l => z l - (z i + z j - z k), correct _ _ _, ?_⟩
    funext l; simp [hz, hy]

lemma down_pull (g : I → J) (a) :
    (G.pow J).down (pullVar g a) ≤ pullVar g ((G.pow I).down a) := by
  apply le_rows
  intro x
  simp only [mem_down, rows_pullVar, Rows.mem_pull]
  rintro ⟨z,h,rfl⟩
  exact ⟨fun i => z (g i),h,rfl⟩

lemma down_push (g : I → J) (a) :
    pushVar g ((G.pow J).down a) ≤ (G.pow I).down (pushVar g a) := by
  apply le_rows
  intro x
  simp only [rows_pushVar, Rows.mem_push, mem_down]
  rintro ⟨_,⟨z,h,rfl⟩,rfl⟩
  exact ⟨fun i => z (g i),⟨_,h,rfl⟩,rfl⟩

lemma down_pull_up (g : I → J) (b) :
    (G.pow J).down (pullVar g ((G.pow I).up b)) = pullVar g b := by
  apply le_antisymm
  · simpa only [down_up] using G.down_pull g ((G.pow I).up b)
  · apply le_rows
    intro y
    simp only [mem_down, rows_pullVar, Rows.mem_pull, mem_up]
    intro h
    choose z hz using fun j => surjective_ap G.f (y j)
    exact ⟨z,⟨fun i => z (g i),by simpa [hz],rfl⟩,funext hz⟩


lemma down_push_up (g : I → J) (b) :
    (G.pow I).down (pushVar g ((G.pow J).up b)) = pushVar g b := by
  apply le_antisymm
  · apply le_rows
    intro y
    simp only [mem_down, rows_pushVar, Rows.mem_push, mem_up]
    rintro ⟨z,⟨_,⟨w,h,rfl⟩,e⟩,rfl⟩
    exact ⟨_,h,funext fun i => congrArg _ (injective_ap G.i (congrFun e i))⟩
  · simpa only [down_up] using G.down_push g ((G.pow J).up b)

/-! ### Graded model -/

variable {P : Blueprint}

def act (M : Model P ℕ X) : Model P ℕ Y :=
  ⟨fun l => G.down (M l)⟩

section
variable [Length C] [Length.Complete C]

/-- Move axes away from `s` before grading. -/
abbrev nextM (M : Model P ℕ X) (e : ℕ → ℕ) := G.act (M.rename e)


variable {M : Model P ℕ X} {T : Family M} {s : Set ℕ} {e : ℕ ↪ ℕ}

structure Good (T : Family M) (s : Set ℕ) (e : ℕ ↪ ℕ) : Prop where
  valid_old : M.Valid
  reserved : Disjoint s (Set.range e)
  lo : T.Safe s G.lo
  hi : T.Safe s G.hi

namespace Good

variable {G} (g : G.Good T s e)
include g
omit [Length.Complete C]

lemma valid_moved : (M.rename e).Valid := g.valid_old.rename e.injective

lemma axes (l : P.Label ℕ) : Disjoint (l.rename e).axes s := by
  rw [Lab.axes_rename]
  exact g.reserved.symm.mono_left (Set.image_subset_range ..)

lemma local_size {K} (h : T.Safe s K) (l : P.Label ℕ) :
    size (K ⊓ M.rename e l) = size K * P.fraction l := by
  rw [inf_comm, Model.rename_apply, h.size_inf _ (g.axes l), P.fraction_rename e.injective]

lemma lengths (l) :
    size (G.nextM M e l) = len Y * P.fraction l := by
  change size (G.down (M.rename e l)) = _
  rw [G.size_down, g.local_size g.hi, g.local_size g.lo, G.len_eq, sub_mul]

/--
Lift and synchronize PP cuts after grading.
-/
lemma pull_sync {σ : Equiv.Perm ℕ} (fix : s.EqOn σ id)
    {t} (ht : s ⊆ t) (f : Fml (P.Label ℕ) I) (sub : e '' f.axes ⊆ t) :
    (T σ t).R ((G.pow I).up (f.eval (G.nextM M e)))
      ((G.pow I).up (f.eval (G.nextM M (σ ∘ e)))) := by
  have both {J : Type} [Finite J] {a b} (h : (T σ t).R a b) :
      (T σ t).R ((G.pow J).up ((G.pow J).down a)) ((G.pow J).up ((G.pow J).down b)) := by
    rw [up_down, up_down, pow_lo, pow_hi]
    exact (T σ t).sup ((T σ t).inf h (g.hi.columns fix ht J)) (g.lo.columns fix ht J)
  induction f with
  | top =>
    change (T σ t).R (G.pow _).hi (G.pow _).hi
    rw [pow_hi]; exact g.hi.columns fix ht _
  | label i l =>
    change (T σ t).R ((G.pow _).up (label i (G.down (M (l.rename e)))))
      ((G.pow _).up (label i (G.down (M (l.rename (σ ∘ e))))))
    rw [← Lab.rename_rename, ← down_label, ← down_label]
    exact both ((T σ t).label _ _ (by rw [Lab.axes_rename]; exact sub))
  | add =>
    rw [Fml.eval, Fml.eval, ← G.down_add]
    exact both ((T σ t).add ..)
  | inf _ _ ih jh =>
    rw [Fml.eval, Fml.eval, up_inf, up_inf]
    rw [Fml.axes, Set.image_union, Set.union_subset_iff] at sub
    exact (T σ t).inf (ih sub.1) (jh sub.2)
  | sup _ _ ih jh =>
    rw [Fml.eval, Fml.eval, up_sup, up_sup]
    rw [Fml.axes, Set.image_union, Set.union_subset_iff] at sub
    exact (T σ t).sup (ih sub.1) (jh sub.2)
  | pull p _ ih =>
    simp only [Fml.eval]
    simpa only [down_pull_up] using both ((T σ t).pull p (ih sub))
  | push p _ ih =>
    simp only [Fml.eval]
    simpa only [down_push_up] using both ((T σ t).push p (ih sub))

lemma exchange : (G.nextM M e).Exchange := by
  intro I _ f τ
  obtain ⟨σ,fix,h⟩ := perm_outside_reserved e τ g.reserved
  have r := g.pull_sync fix (Set.subset_univ _) f (Set.subset_univ _)
  have eq : ((G.nextM M e).rename τ).val = (G.nextM M (σ ∘ e)).val := by
    rw [h]
    exact funext fun l => congrArg (G.down ∘ M) (Lab.rename_rename ..)
  rw [eq]
  have v := (T σ Set.univ).sizes r
  rw [size_up, size_up] at v
  exact (add_left_cancel v).symm

lemma spectator (l : P.Label ℕ) (f : Fml (P.Label ℕ) I)
    (d : Disjoint l.axes f.axes) :
    size (copies I (G.nextM M e l) ⊓ f.eval (G.nextM M e)) =
      size (f.eval (G.nextM M e)) * P.fraction l := by
  let t := s ∪ e '' f.axes
  have r := g.pull_sync (σ:=1) (t:=t) (fun _ _ => rfl) Set.subset_union_left f
    Set.subset_union_right
  have d' : Disjoint (l.rename e).axes t := by
    refine Set.disjoint_union_right.mpr ⟨g.axes l, ?_⟩
    rw [Lab.axes_rename]
    rw [Set.disjoint_left]
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,h⟩
    obtain rfl := e.injective h
    exact Set.disjoint_left.mp d hi hj
  let b := f.eval (G.nextM M e)
  let U := G.pow I
  change size (copies I (G.down (M (l.rename e))) ⊓ b) = size b * _
  rw [← pow_down, ← down_inf, size_down]
  have bot : U.lo ≤ U.up b := U.up_mono bot_le

  have lo : (T 1 t).R (G.pow I).lo (G.pow I).lo := by
    rw [pow_lo]
    exact g.lo.columns (fun _ _ => rfl) Set.subset_union_left _
  rw [inf_left_comm, inf_eq_right.mpr ((G.pow I).up_le b), inf_left_comm (G.pow I).lo,
    inf_eq_left.mpr bot, (T 1 t).spectator _ r d', (T 1 t).spectator _ lo d',
    P.fraction_rename e.injective, size_up]
  ring

end Good
end

section
variable [Length C]

omit [Length C] in
lemma down_sup_of_restrict (x y : Subobject X)
    (h : G.hi ⊓ (x ⊔ y) = (G.hi ⊓ x) ⊔ (G.hi ⊓ y)) :
    G.down (x ⊔ y) = G.down x ⊔ G.down y := by
  have a : (x ⊔ y).pull G.i = x.pull G.i ⊔ y.pull G.i := by
    rw [hi_eq] at h
    apply Function.LeftInverse.injective (pull_push_of_mono G.i)
    rw [push_sup, push_pull, push_pull, push_pull]
    exact h
  rw [down, a, push_sup]; rfl

private lemma spread {u v w z m n : ℝ}
    (hu : m*u + m*v = m*w + m*z)
    (h : 0 ≤ n) (le : n ≤ m) :
    n*u + n*v = n*w + n*z := by
  by_cases hm : m = 0
  · rw [h.antisymm' (hm ▸ le)]
    simp
  rw [← mul_add, ← mul_add] at hu ⊢
  rw [mul_left_cancel₀ hm hu]

private lemma same {x y : Subobject X} (le : x ≤ y) (eq : size x = size y) : x = y :=
  le.eq_or_lt.resolve_right fun l => (size_strictMono l).ne eq

variable {P : Blueprint} {M : Model P ℕ X} {T : Family M} {s : Set ℕ} {e : ℕ ↪ ℕ}


namespace Good

variable {G} (g : G.Good T s e)
include g

lemma square {l m i j} (h : Square (M.rename e l) (M.rename e m)
    (M.rename e i) (M.rename e j)) :
    Square (G.nextM M e l) (G.nextM M e m) (G.nextM M e i) (G.nextM M e j) := by
  have val (n) (h₀ : 0 ≤ n) (hle : n ≤ len X) :
      n * P.fraction i + n * P.fraction j = n * P.fraction l + n * P.fraction m := by
    apply spread _ h₀ hle
    simp only [← g.valid_moved.lengths, ← h.1, ← h.2, size_inf_add_size_sup]
  have add : G.nextM M e l ⊔ G.nextM M e m = G.nextM M e j := by
    change _ = G.down (M.rename e j)
    rw [← h.2]
    symm
    apply G.down_sup_of_restrict
    symm
    apply same (sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right))
    have s := size_inf_add_size_sup (G.hi ⊓ M.rename e l) (G.hi ⊓ M.rename e m)
    rw [inf_inf_inf_comm, h.1, inf_idem, g.local_size g.hi, g.local_size g.hi, g.local_size g.hi] at s
    rw [h.2, g.local_size g.hi]
    linarith only [s, val _ (size_nonneg G.hi) (size_le_len _)]
  refine ⟨?_,add⟩
  symm
  apply same
  · change G.down (M.rename e i) ≤ _
    rw [← h.1]
    exact le_inf (G.down_mono inf_le_left) (G.down_mono inf_le_right)
  · have hlen : len Y ≤ len X := by
      rw [G.len_eq]
      exact (sub_le_self _ (size_nonneg _)).trans (size_le_len _)
    have s := size_inf_add_size_sup (G.nextM M e l) (G.nextM M e m)
    rw [add, g.lengths, g.lengths, g.lengths] at s
    rw [g.lengths]
    linarith only [s, val _ (len_nonneg _) hlen]

lemma valid : (G.nextM M e).Valid where
  lengths := g.lengths
  anti i x _ _ h := G.down_mono (g.valid_moved.anti i x h)
  square f _ _ _ _ sq := g.square (g.valid_moved.square f sq)
  spectator l _ _ := g.spectator l
  free rat := ((g.valid_old.free rat).mono G.i).epi G.f

end Good

variable [Length.Complete C]

open Score

lemma isMap : IsMap G.down :=
  .of_continuous G.down_mono ((continuous_push _).comp (continuous_pull _))
    (bot_unique ((G.down_mono bot_le).trans (G.down_up ⊥).le))
    (top_unique ((G.down_up ⊤).ge.trans (G.down_mono le_top)))

variable {G}

lemma Good.flag (g : G.Good T s e) (k) :
    (G.nextM M e).flags k = ((M.rename e).flags k).map _ G.isMap :=
  Score.ext fun t => by
    rw [g.valid.hasFlags.level, level_map, g.valid_moved.hasFlags.level]; rfl

def band {p q} (hp : G.lo = p) (hq : G.hi = q) :
    Subobject Y ≃o Set.Icc p q where
  toFun b := ⟨G.up b, hp.ge.trans (G.up_mono bot_le), (G.up_le b).trans hq.le⟩
  invFun a := G.down a
  left_inv := G.down_up
  right_inv a := Subtype.ext (show G.up (G.down a) = a from by
    rw [G.up_down, hp, hq, inf_eq_left.mpr a.property.2, sup_eq_left.mpr a.property.1])
  map_rel_iff' {x y} := by
    change G.up x ≤ G.up y ↔ _
    exact ⟨fun h => by simpa only [down_up] using G.down_mono h, fun h => G.up_mono h⟩

lemma Good.trace (g : G.Good T s e) {p q} [Fact (p ≤ q)] (hp : G.lo = p) (hq : G.hi = q)
    (x : Term (ℕ × P.F)) :
    (x.eval (G.nextM M e).flags).trace =
      (x.eval (fun k => ((M.rename e).flags k).grade p q)).trace := by
  let d := band hp hq
  have sz (b) : size (d b) = size b := by
    rw [size_Icc]
    change size (G.up b) - size p = _
    rw [G.size_up, hp]
    ring
  have st : size (⊤ : Set.Icc p q) = size (⊤ : Subobject Y) := by
    simpa using sz ⊤
  have h := IsMap.of_orderIso d
  have flag (k) : ((G.nextM M e).flags k).map d h =
      ((M.rename e).flags k).grade p q := by
    rw [g.flag]
    apply Score.ext
    intro t
    apply Subtype.ext
    change G.up (G.down _) = (_ ⊓ q) ⊔ p
    rw [G.up_down, hp, hq]
  simp_rw [← flag]
  rw [← x.map_eval _ _ h (fun _ _ => map_inf d ..) (fun _ _ => map_sup d ..)]
  have b := x.bounded_eval g.valid.hasFlags.bounded
  rw [trace_layer b.l1, trace_layer (b.map h).l1]
  simp only [level_map, sz, st]

end
end Piece
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
