module

public import OAI.NumberTheory.Langlands.Fock.Sequence
public import OAI.NumberTheory.Langlands.Fock.Tally
public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
public import OAI.NumberTheory.Langlands.PiAbel
public import OAI.CategoryTheory.Langlands.PiQLinear
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
The abelian category of sequences with growth bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

variable (C : ℕ → Ac.{0}) [∀ n, Abel (C n)]

structure Rail where
  gauge (n) : C n → Ink
  tally (n) : Tally (gauge n)
  nonneg (n X) : 0 ≤ gauge n X
  ker (n) {X Y} (f : Mor X Y) : gauge n f.ker.obj ≤ gauge n X + gauge n Y
  coker (n) {X Y} (f : Mor X Y) : gauge n f.range.quot ≤ gauge n X + gauge n Y

variable {C}

@[instance_reducible] def Span.rail {r : ∀ n, C n → Ink} (h : ∀ n, Span (r n)) : Rail C where
  gauge := r
  tally n := (h n).tally
  nonneg n := (h n).nonneg
  ker n _ _ f := ((h n).length.sb_le f.ker).trans (le_add_of_nonneg_right ((h n).nonneg _))
  coker n _ _ f :=
    ((le_add_of_nonneg_left ((h n).length.sb_nonneg f.range)).trans_eq
      ((h n).length.sb_add_quot _)).trans (le_add_of_nonneg_left ((h n).nonneg _))

namespace Rail

variable (r : Rail C)

def slow (X : ∀ n, C n) : Prop := Decent (fun n => r.gauge n (X n))

lemma of_le {X : ∀ n, C n} {f : Table} (b : Decent f)
    (h : ∀ n, r.gauge n (X n) ≤ f n) : r.slow X :=
  b.of_le (fun n => r.nonneg n (X n)) h

lemma of_eq {X : ∀ n, C n} {f : Table} (b : Decent f)
    (h : ∀ n, r.gauge n (X n) = f n) : r.slow X :=
  r.of_le b (fun n => (h n).le)

def sub : FullSub (Ac.pi C) where
  mem X := r.slow X
  zero := r.of_eq .zero (fun n => (r.tally n).zero)
  add x y := r.of_eq (Decent.add x y) (fun n => (r.tally n).add ..)

abbrev cat := r.sub.cat

instance : r.sub.Stable := by
  apply r.sub.stable_of_chosen
  · intro X Y f x y
    refine r.of_le (Decent.add x y) (fun n => ?_)
    obtain ⟨e⟩ := ker_iso (Ac.eval_exact C n) f
    exact ((r.tally n).iso e).trans_le (r.ker n _)
  intro X Y f x y
  refine r.of_le (Decent.add x y) (fun n => ?_)
  obtain ⟨e⟩ := coker_iso (Ac.eval_exact C n) f
  exact ((r.tally n).iso e).trans_le (r.coker n _)

abbrev ev (n) : AF r.cat (C n) := r.sub.incl.seq (Ac.eval C n)

variable {X Y Z : r.cat}

lemma ext {f g : Mor X Y} (h : ∀ n, (r.ev n).map f = (r.ev n).map g) : f = g :=
  r.sub.incl_faithful (Mor.pi_ext h)

abbrev obj (x : ∀ n, C n) (b : r.slow x) : r.cat := ⟨Ac.piObj x, b⟩

abbrev arr (f : ∀ n, Mor (X.1 n) (Y.1 n)) : Mor X Y :=
  r.sub.liftMor (Ac.piMor f)

abbrev iso (e : ∀ n, IsoA (X.1 n) (Y.1 n)) : IsoA X Y :=
  r.sub.liftIso (Ac.piIso e)

lemma short {f : Mor X Y} {g : Mor Y Z} :
    ShortExactA f g ↔ ∀ n, ShortExactA ((r.ev n).map f) ((r.ev n).map g) := by
  constructor
  · intro s
    exact (ShortExactA.pi_iff ..).mp (r.sub.incl_exact s)
  intro h
  have s := (ShortExactA.pi_iff (r.sub.incl.map f) (r.sub.incl.map g)).mpr h
  exact ⟨s.monic, s.exact, s.epic⟩

lemma ev_exact (n) : (r.ev n).Exact :=
  fun _ _ _ _ _ s => (r.short.mp s) n

variable (f : ∀ n, C n → Ink)

abbrev table (X : r.cat) : Table := fun n => f n (X.1 n)

abbrev avg (X : r.cat) := weightSeq (r.table f X)

lemma decent (X : r.cat) : Decent (r.table r.gauge X) := X.2

variable {f}

lemma avg_add {x y z : r.cat} (h : ∀ n, f n (x.1 n) = f n (y.1 n) + f n (z.1 n)) :
    r.avg f x = r.avg f y + r.avg f z := by
  have : r.table f x = r.table f y + r.table f z := funext h
  rw [avg, this, map_add]

lemma avg_tally (t : ∀ n, Tally (f n)) : Tally (r.avg f) where
  zero := by
    have : r.table f 0 = 0 := funext (fun n => (t n).zero)
    rw [avg, this, map_zero]
  add _ _ := r.avg_add (fun n => (t n).add ..)
  iso e := congrArg weightSeq (funext (fun n => (t n).iso ((r.ev n).iso e)))

lemma avg_counts (t : ∀ n, Counts (f n)) : Adds (r.avg f) :=
  fun _ _ _ _ _ s => r.avg_add (fun n => t n (r.short.mp s n))

@[instance_reducible] def length (h : ∀ n, Span (f n))
    (b : ∀ X, Decent (r.table f X)) : Length r.cat ℝ where
  toFun := r.avg f
  zero := (r.avg_tally (fun n => (h n).tally)).zero
  add s := r.avg_counts (fun n => (h n).adds) s
  nonneg X := weightSeq.nonneg (b X) (fun n => (h n).nonneg _)

variable {D : Ac.{0}} (F : ∀ n, AF D (C n))

def Fits : Prop := ∀ X, r.slow (fun n => F n X)

abbrev functor (h : r.Fits F) : AF D r.cat :=
  r.sub.lift (AF.pi F) h

variable {F} in
lemma exact [Abel D] (h : r.Fits F) (e : ∀ n, (F n).Exact) : (r.functor F h).Exact := by
  intro _ _ _ _ _ s
  exact r.short.mpr (fun n => e n s)

end Rail

end OAI.NumberTheory.Langlands.Fock
