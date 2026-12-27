module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Port

/-!
# Bundles of physical taps, deployable at any place and label symbol
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open World

/-- Physical tapes produced uniformly just from the temperature,
with their baseline for pricing. -/
structure Archive (K D : Type) [CommSemiring K] where
  t : Temp → Tape K D
  charge : Temp → ℝ

abbrev Wire (K D : Type) [CommSemiring K] := Temp → Vec K D

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z}
variable {D : Type}

abbrev Feed (v : View K z) (D : Type) := (i : ι) → (v.s i).L → D

/-- Move the operator, rename rows in fresh colors and supply symbols from labels. -/
structure Plug (v : View K z) (D : Type) where
  feed : Feed v D
  f : ι → Point → Point
  inj (i) : Function.Injective (f i)
  off : ι → ℕ

def shift (c : Base) : Point → Point := Space.map (· + c)

lemma shift_iso (c : Base) : Isometry (shift c) :=
  Space.isometry_map (isometry_add_right _)

lemma shift_origin (c : Base) : shift c 0 = c.place := by
  rw [← Space.ofBase_zero,shift,Space.map_ofBase,zero_add]

namespace Plug

def center (c : ι → Base) (r : Feed v D) (off : ι → ℕ) : Plug v D :=
  ⟨r,fun i => shift (c i),fun i => (shift_iso (c i)).injective,off⟩

variable (e : Plug v D)

def row (i : ι) (r : Row) : Row :=
  (r.1.mapX (e.f i), e.off i + r.2)

lemma inj_row (i : ι) : Function.Injective (e.row i) := by
  intro a b h
  exact Prod.ext (Prod.ext (e.inj i (congrArg (fun r => r.1.1) h))
    (congrArg (fun r => r.1.2) h)) (Nat.add_left_cancel (congrArg Prod.snd h))

lemma loc_row (i : ι) (r) :
    loc (e.row i r) = (loc r).mapX (e.f i) := rfl

def play : Wire K D →+* Run v :=
  RingHom.pi fun i => (Signal.rename (e.row i)).comp
    ((Signal.pull (e.feed i)).comp (Pi.evalRingHom _ (z.t i)))

lemma run (x : Wire K D) (i) :
    e.play x i = Signal.rename (e.row i) (Signal.pull (e.feed i) (x (z.t i))) := rfl

lemma play_X (u : Temp → Row) :
    e.play (fun t => Signal.X (u t)) =
      rowX v (fun i => e.row i (u (z.t i))) := by
  funext i
  simp [run,rowX]

lemma play_C (x : D → K) :
    e.play (fun _ => Signal.C x) = beam e.feed x := by
  funext i
  simp [run]

def tape (i : ι) (a : Tape K D) : Tape K (v.s i).L :=
  Bose.rename (e.row i) (Bose.move (Pair.mapX (e.f i)) (Bose.pull (e.feed i) a))

lemma tape_mask {I : Type} [Fintype I] (i : ι) (M : Mask Plane I)
    (g : Plane → Point) (u : I → Row) (x : Wire K D) :
    e.tape i (M.taps g u (x (z.t i))) =
      M.taps (e.f i ∘ g) (e.row i ∘ u) (e.play x i) := by
  rw [tape,Mask.pull_taps,Mask.move_taps,Mask.rename_taps]
  rfl

lemma tape_append (i : ι) (a b : Tape K D) :
    e.tape i (a ++ b) = e.tape i a ++ e.tape i b := by
  simp only [tape,Bose.pull,Bose.move,Bose.rename,List.map_append]

lemma unnormalized (i : ι) (a : Tape K D) :
    Bose.fac (z.t i) loc (e.tape i a) =
      Factor.map (e.f i) (Factor.pull (e.feed i) (Bose.fac (z.t i) loc a)) := by
  rw [← Bose.fac_pull,← Bose.fac_move]
  exact Bose.fac_rename _ _ (e.inj_row i).injOn (fun _ _ => rfl)

lemma offset (i : ι) (a : Tape K D) {r} (h : r ∈ Bose.vars (e.tape i a)) :
    e.off i ≤ r.2 := by
  obtain ⟨_,_,rfl⟩ := Bose.vars_rename _ _ h
  exact Nat.le_add_right ..

end Plug

def Colors (n : ι → ℕ) (S : ι → Set Row) : Prop :=
  ∀ i, ∀ r ∈ S i, r.2 < n i

abbrev Trim (n : ι → ℕ) (w : World v) : Prop := Colors n w.vars

abbrev Low (n : ι → ℕ) (x : Run v) : Prop := Colors n (fun i => Signal.vars (x i))

namespace Colors

variable {n m : ι → ℕ} {S T : ι → Set Row} {w r : World v} {x y : Run v}

lemma exists_colors (f : ∀ i, (S i).Finite) : ∃ n, Colors n S := by
  choose n h using fun i => ((f i).image Prod.snd).bddAbove
  exact ⟨fun i => n i + 1, fun i _ m => Nat.lt_succ_of_le (h i ⟨_,m,rfl⟩)⟩

lemma mono (h : Colors m S) (l : ∀ i, m i ≤ n i) : Colors n S :=
  fun i r mr => lt_of_lt_of_le (h i r mr) (l i)

lemma sub (h : Colors n T) (l : ∀ i, S i ⊆ T i) : Colors n S :=
  fun i r mr => h i r (l i mr)

lemma union (h : Colors n S) (k : Colors n T) : Colors n (fun i => S i ∪ T i) := by
  rintro i r (l|l)
  exacts [h i _ l,k i _ l]

lemma bot : Trim n (⊥ : World v) := by
  intro i; simp [vars]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.trim_append :
    Trim n (w ++ r) ↔ Trim n w ∧ Trim n r := by
  simp only [Trim,Colors,append_vars,Set.mem_union,or_imp,forall_and]

lemma append (h : Trim n w) (k : Trim n r) : Trim n (w ++ r) :=
  trim_append.mpr ⟨h,k⟩

lemma beam (r : Feed v D) (x : D → K) : Low n (beam (v := v) r x) := by
  intro i; simp

lemma row {r} (h : ∀ i, (r i : Row).2 < n i) : Low n (rowX v r) := by
  intro i j m
  obtain rfl := Set.mem_singleton_iff.mp (Signal.vars_X _ m)
  exact h _

lemma add (h : Low n x) (k : Low n y) : Low n (x+y) :=
  (h.union k).sub fun _ => Signal.vars_add ..

lemma mul (h : Low n x) (k : Low n y) : Low n (x*y) :=
  (h.union k).sub fun _ => Signal.vars_mul ..

lemma neg (h : Low n x) : Low n (-x) := by
  apply h.sub
  simp

lemma job {I : Type} [Fintype I] (j : Job v I) (hx : Low n j.x)
    {u : ι → I → Row} (h : ∀ i k, (u i k).2 < n i) :
    Trim n (j.taps u) := by
  intro i r m
  rcases j.vars_taps u i m with ⟨k,rfl⟩ | s
  exacts [h i k,hx i r s]

end Colors

lemma Job.fits {I : Type} (j : Job v I) {n : ι → ℕ} {w : World v}
    (hw : Trim n w) (hx : Low n j.x)
    {u : ι → I → Row} (hi : ∀ i, Function.Injective (u i))
    (hl : ∀ i k, loc (u i k) = (j.M i).loc (place j.c j.P i) k)
    (hn : ∀ i k, n i ≤ (u i k).2) :
    j.Fits w u := by
  refine .of_forall fun i => ⟨hi i,hl i,?_,?_⟩ <;>
    refine Set.disjoint_left.mpr ?_ <;>
    rintro _ ⟨k,rfl⟩ m
  exacts [not_lt_of_ge (hn i k) (hw i _ m),not_lt_of_ge (hn i k) (hx i _ m)]

namespace Archive

def factor (a : Archive K D) (t : Temp) : Factor Point K D :=
  Bose.fac t loc (a.t t) * Factor.cash (-a.charge t)

def mount (a : Archive K D) (e : Plug v D) : World v :=
  ⟨fun i => e.tape i (a.t (z.t i))⟩

def base (a : Archive K D) (z : Zoom ι) (i : ι) : ℝ := a.charge (z.t i)

lemma factor_mount (a : Archive K D) (e : Plug v D) (i) :
    (a.mount e).factor i =
      Factor.map (e.f i) (Factor.pull (e.feed i) (a.factor (z.t i))) *
        Factor.cash (a.base z i) := by
  simpa [mount,World.factor,factor,base,mul_assoc,← Factor.cash_add] using
    e.unnormalized i (a.t (z.t i))

lemma joint_mount (a : Archive K D) (e : Plug v D)
    {w : World v} (h : Trim e.off w) (i) :
    (a.mount e ++ w).joint i =
      w.joint i * Factor.map (e.f i) (Factor.pull (e.feed i) (a.factor (z.t i))) *
        Factor.cash (a.base z i) := by
  rw [joint_append, factor_mount, mul_assoc]
  exact Set.disjoint_left.mpr fun r m n =>
    not_lt_of_ge (e.offset i _ m) (h i r n)

instance : Append (Archive K D) :=
  ⟨fun a b => ⟨fun t => a.t t ++ b.t t, a.charge + b.charge⟩⟩

@[simp] lemma mount_append (a b : Archive K D) (e : Plug v D) :
    (a ++ b).mount e = a.mount e ++ b.mount e := by
  refine World.ext (funext fun i => ?_); exact e.tape_append ..

@[simp] lemma base_append (a b : Archive K D) :
    (a ++ b).base z = a.base z + b.base z := rfl

def empty : Archive K D := ⟨fun _ => [],0⟩

@[simp] lemma mount_empty (e : Plug v D) : empty.mount e = ⊥ := rfl

@[simp] lemma base_empty : (empty : Archive K D).base z = 0 := rfl

def tap (x : Wire K D) (b : ℝ) : Archive K D :=
  ⟨fun t => [(x t,(0,b))],0⟩

lemma mount_tap (x : Wire K D) (b : ℝ) (c : ι → Base) (r : Feed v D) (off) :
    (tap x b).mount (.center c r off) =
      BN.tap ((Plug.center (v := v) c r off).play x) (fun i => (locs c i,b)) := by
  refine World.ext (funext fun i => ?_)
  rw [tap_t]
  change _ = [(_,(Base.place (c i),b))]
  rw [← shift_origin]
  rfl

@[simp] lemma base_tap (x : Wire K D) (b) : (tap x b).base z = 0 := rfl

end Archive

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
