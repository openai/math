module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Continuous
import Mathlib.Algebra.Order.Archimedean.Real.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.OddTest
open _root_.CategoryTheory CategoryTheory P4.Wide

/-- Geometry and depths of tests. -/
structure Script (I E : Type) where
  /-- Vertex variable starting depth. -/
  start : ℝ
  /-- Target variable starting depth. -/
  head : E → ℝ
  /-- Target depth where edge read is monic. -/
  detect : E → ℝ
  root : E → I
  leaf : E → I
  /-- Fee for the edge's leaf map. (Root map always strict.) -/
  toll : E → Toll
  head_root e : head e ≤ start
  head_leaf e : head e ≤ (toll e).edge start
  /-- Distinguished 'amplifying' edges. -/
  fast : Set E
  cover : ∀ i, ∃ e ∈ fast, root e = i
  /-- End depth of vertex prefixes. -/
  stop : ℕ → ℝ
  stop_mono : Monotone stop
  stop_high (k) : ∃ n, k ≤ stop n
  /-- End depth tested on e. -/
  range : E → ℕ → ℝ
  range_mono (e) : Monotone (range e)
  range_high (e k) : ∃ n, k ≤ range e n
  reaches (e n) : detect e ≤ range e n
  range_le (e n) : range e n ≤ stop n
  range_edge (e n) : range e n ≤ (toll e).edge (stop n)
  range_fast {e} : e ∈ fast → ∀ n, range e n = stop n
  stop_quick {e} : e ∈ fast → ∀ n, stop (n+1) ≤ (toll e).edge (stop n)

variable {I E : Type} (S : Script I E)

structure Rig (C : Type*) [Category* C] [Preadditive C] where
  X : I → Band C
  Y : E → Band C
  rt e : X (S.root e) ⟶ Y e
  lf e : X (S.leaf e) ⟶ Y e
  rt_fits e : (rt e).Fits 1
  lf_fits e : (lf e).Fits (S.toll e)
  Piece : E → C
  read : ∀ e k, Piece e ⟶ (Y e).B (S.head e) k
  read_tr (e) {k l : ℝ} (h : k ≤ l) : read e l ≫ (Y e).tr le_rfl h = read e k

namespace Rig

variable {C : Type*} [Category* C] [Preadditive C]
variable {S} (R : Rig S C)

abbrev vertex (n : ℕ) (i : I) : C := (R.X i).B S.start (S.stop n)

lemma rt_head (e) : (R.rt e).Allows S.start (S.head e) :=
  (R.rt_fits e).le (S.head_root e)

lemma lf_head (e) : (R.lf e).Allows S.start (S.head e) :=
  (R.lf_fits e).allows (S.head_leaf e)

lemma rt_stop (e n) : (R.rt e).Allows (S.stop n) (S.range e n) :=
  (R.rt_fits e).le (S.range_le e n)

lemma lf_stop (e n) : (R.lf e).Allows (S.stop n) (S.range e n) :=
  (R.lf_fits e).allows (S.range_edge e n)

attribute [reassoc (attr := simp)] read_tr

variable {U : C}

def Reads (n : ℕ) (x : ∀ i, U ⟶ R.vertex n i) (e : E) (j : U ⟶ R.Piece e) : Prop :=
  j ≫ R.read e (S.range e n) =
    x (S.root e) ≫ (R.rt e).app (R.rt_head e) (R.rt_stop e n) -
    x (S.leaf e) ≫ (R.lf e).app (R.lf_head e) (R.lf_stop e n)

def Valid (s : ℕ) (x : ∀ i, U ⟶ R.vertex s i) : Prop :=
  ∀ e, ∃ j, R.Reads s x e j

structure Sharp : Prop where
  read (e k) : S.detect e ≤ k → Mono (R.read e k)
  root (e) : e ∈ S.fast → ∀ k, Mono ((R.rt e).app (R.rt_head e) ((R.rt_fits e).refl k))

abbrev cut {m n : ℕ} (h : m ≤ n) (x : ∀ i, U ⟶ R.vertex n i) (i) :
    U ⟶ R.vertex m i :=
  x i ≫ (R.X i).tr le_rfl (S.stop_mono h)

variable {R} {m n : ℕ} {e : E}

lemma Reads.cut {x : ∀ i, U ⟶ R.vertex n i} {j}
    (r : R.Reads n x e j) (h : m ≤ n) :
    R.Reads m (R.cut h x) e j := by
  unfold Reads at *
  simpa [cut, Preadditive.sub_comp] using
    congrArg (· ≫ (R.Y e).tr le_rfl (S.range_mono e h)) r

lemma Reads.earlier {x : ∀ i, U ⟶ R.vertex n i} {j}
    (r : R.Reads n x e j) (he : e ∈ S.fast)
    (h : m+1 ≤ n) :
    j ≫ R.read e (S.stop (m+1)) =
      (R.cut h x (S.root e)) ≫
        (R.rt e).app (R.rt_head e) ((R.rt_fits e).refl (S.stop (m+1))) -
      (R.cut (Nat.le_of_succ_le h) x (S.leaf e)) ≫
        (R.lf e).app (R.lf_head e) ((R.lf_fits e).allows (S.stop_quick he m)) := by
  have hh : S.stop (m+1) ≤ S.range e n := by
    rw [S.range_fast he]
    exact S.stop_mono h
  simpa [Rig.cut, Preadditive.sub_comp] using
    congrArg (· ≫ (R.Y e).tr le_rfl hh) r

lemma Valid.cut {s t : ℕ} {x : ∀ i, U ⟶ R.vertex t i}
    (v : R.Valid t x) (h : s ≤ t) :
    R.Valid s (R.cut h x) := by
  intro a
  obtain ⟨j,r⟩ := v a
  exact ⟨j,r.cut h⟩

lemma Sharp.unique (p : R.Sharp)
    {x : ∀ i, U ⟶ R.vertex n i} {j j'}
    (he : S.detect e ≤ S.range e n)
    (r : R.Reads n x e j) (r' : R.Reads n x e j') :
    j = j' := by
  have := p.read _ _ he
  exact (cancel_mono _).mp (Eq.trans r (Eq.symm r'))

/-- The amplifying arcs force equality given equality of starting
vertex prefixes. -/
lemma amplify (p : R.Sharp)
    {s : ℕ} {x y : ∀ i, U ⟶ R.vertex s i}
    (hx : R.Valid s x) (hy : R.Valid s y)
    (h₀ : R.cut (Nat.zero_le _) x = R.cut (Nat.zero_le _) y) :
    x = y := by
  suffices ∀ m, ∀ h : m ≤ s, R.cut h x = R.cut h y by
    funext i
    simpa [cut] using congrFun (this _ le_rfl) i
  intro m
  induction m with
  | zero => exact fun _ => h₀
  | succ m ih =>
    intro h
    funext i
    obtain ⟨a, ha, rfl⟩ := S.cover i
    obtain ⟨j,r⟩ := hx a
    obtain ⟨j',r'⟩ := hy a
    have rx := r.cut (Nat.zero_le _)
    rw [h₀] at rx
    have eq := p.unique (S.reaches a _) rx (r'.cut (Nat.zero_le _))
    subst j'
    have e := (r.earlier ha h).symm.trans (r'.earlier ha h)
    rw [ih, sub_left_inj] at e
    have := p.root a ha (S.stop (m+1))
    exact (cancel_mono _).mp e

end Rig
end BSD.P3.OddTest

namespace BSD.P3.OddTest.Rig
open _root_.CategoryTheory CategoryTheory Limits SharedCat P4.Wide

variable {I E : Type} {S : Script I E}
variable {C : Type*} [Category* C] [Preadditive C]

lemma cut_cut {R : Rig S C} {U : C} {k m n : ℕ} (h : k ≤ m) (h' : m ≤ n)
    (x : ∀ i, U ⟶ R.vertex n i) :
    R.cut h (R.cut h' x) = R.cut (h.trans h') x := by funext i; simp [cut]

variable (R : Rig S C) {U : C} (a : ∀ i, U ⟶ R.vertex 0 i)

/-- Input on starting prefix comes from a solution through stage s. -/
def Accept (s : ℕ) : Prop :=
  ∃ x, R.Valid s x ∧ R.cut (Nat.zero_le _) x = a

variable {R a}

lemma Accept.antitone {s t} (ht : R.Accept a t) (h : s ≤ t) : R.Accept a s := by
  obtain ⟨x,v,hx⟩ := ht
  refine ⟨_,v.cut h,?_⟩
  rw [cut_cut,hx]

lemma lift_all (p : R.Sharp) (h : ∀ s, R.Accept a s) :
    ∃ x : ∀ n i, U ⟶ R.vertex n i,
      x 0 = a ∧
      (∀ {m n} (k : m ≤ n), R.cut k (x n) = x m) ∧
      ∀ e, ∃ j, ∀ n, R.Reads n (x n) e j := by
  choose x hx ax using h
  have res {s t : ℕ} (k : s ≤ t) : R.cut k (x t) = x s :=
    amplify p ((hx t).cut k) (hx s) (by rw [cut_cut, ax, ax])
  refine ⟨x, ?_, @res, ?_⟩
  · funext i
    simpa [cut] using congrFun (ax 0) i
  · intro e
    obtain ⟨j,q⟩ := hx 0 e
    refine ⟨j,fun n => ?_⟩
    obtain ⟨j',q'⟩ := hx n e
    have d := q'.cut (Nat.zero_le n)
    rw [res] at d
    rw [p.unique (S.reaches e _) q d]
    exact q'

end BSD.P3.OddTest.Rig

/-!
## Full solutions

In an abelian realization with limits and lengths, all stages cut out
the solution to the full system (vertices with jets of infinite depth).
We take the length of the full solution as a supremum over jointly monic
test objects, attained — the infimum of the lengths of stages.
-/

namespace BSD.P3.OddTest.Rig
open _root_.CategoryTheory CategoryTheory Limits Opposite SharedCat P4.Wide

variable {I E : Type} {S : Script I E} {C : Type*} [Category* C] [Abelian C]
  [HasLimitsOfSize.{0,0} C] (R : Rig S C) {U : C}

def ray (e) : R.Piece e ⟶ (R.Y e).J (S.head e) :=
  (R.Y e).jetLift _ fun h => R.read_tr e h

@[reassoc] lemma ray_π (e k) : R.ray e ≫ (R.Y e).jetπ _ k = R.read e k :=
  Band.jetLift_π ..

abbrev Variable (U : C) := ∀ i, U ⟶ (R.X i).J S.start

def Solves (x : R.Variable U) : Prop :=
  ∀ e, ∃ j : U ⟶ R.Piece e,
    j ≫ R.ray e =
    x (S.root e) ≫ (R.rt e).mapJ (R.rt_head e) -
    x (S.leaf e) ≫ (R.lf e).mapJ (R.lf_head e)

abbrev trunc (x : R.Variable U) (n) (i) : U ⟶ R.vertex n i :=
  x i ≫ (R.X i).jetπ _ _

private lemma ext_iff (X : Band C) (k : ℝ) {z : ℕ → ℝ} (hz : Monotone z)
    (h : ∀ x, ∃ n, x ≤ z n) (f g : U ⟶ X.J k) :
    f = g ↔ ∀ n, f ≫ X.jetπ k (z n) = g ≫ X.jetπ k (z n) :=
  ⟨fun e => by rw [e]; exact fun _ => rfl,
    fun e => (X.jetTowerLimit k hz h).hom_ext fun n => e n.unop⟩

lemma solves_iff (x : R.Variable U) :
    R.Solves x ↔ ∀ e, ∃ j, ∀ n, R.Reads n (R.trunc x n) e j := by
  unfold Solves
  apply forall_congr'
  intro e
  apply exists_congr
  intro j
  rw [ext_iff _ _ (S.range_mono e) (S.range_high e)]
  apply forall_congr'
  intro n
  simp only [Category.assoc, ray_π, Preadditive.sub_comp,
    (R.rt e).mapJ_π _ (R.rt_stop e n), (R.lf e).mapJ_π _ (R.lf_stop e n),
    Reads, trunc]

lemma cut_trunc (x : R.Variable U) {m n} (h : m ≤ n) :
    R.cut h (R.trunc x n) = R.trunc x m := by funext i; simp [cut,trunc]

variable {R} {x : R.Variable U}

lemma Solves.valid (h : R.Solves x) (s : ℕ) :
    R.Valid s (R.trunc x s) := by
  intro e
  obtain ⟨j,q⟩ := (R.solves_iff x).mp h e
  exact ⟨j,q _⟩

lemma Solves.accept (h : R.Solves x) (s) :
    R.Accept (R.trunc x 0) s :=
  ⟨_, h.valid s, R.cut_trunc ..⟩

lemma Solves.ext (p : R.Sharp) {y} (hx : R.Solves x) (hy : R.Solves y)
    (h : R.trunc x 0 = R.trunc y 0) : x = y := by
  funext i
  rw [ext_iff _ _ S.stop_mono S.stop_high]
  intro n
  exact congrFun (amplify p (hx.valid n) (hy.valid _) (by
    rw [cut_trunc,cut_trunc,h])) i

lemma Solves.pre {Z : C} (f : Z ⟶ U) (hx : R.Solves x) : R.Solves (fun i => f ≫ x i) := by
  intro e
  obtain ⟨j,r⟩ := hx e
  exact ⟨f ≫ j, by simp [r,Preadditive.comp_sub]⟩

lemma solves_of_accept (p : R.Sharp) {a : ∀ i, U ⟶ R.vertex 0 i}
    (h : ∀ s, R.Accept a s) :
    ∃ x : R.Variable U, R.Solves x ∧ R.trunc x 0 = a := by
  obtain ⟨x,xa,c,r⟩ := lift_all p h
  have make (i : I) :
      ∃ y : U ⟶ (R.X i).J S.start,
      ∀ n, y ≫ (R.X i).jetπ _ (S.stop n) = x n i := by
    let t := (R.X i).jetTowerLimit S.start S.stop_mono S.stop_high
    let b : Cone (S.stop_mono.functor.op ⋙ (R.X i).jetSystem S.start) := {
      pt := U
      π := {
        app n := x n.unop i
        naturality m n f :=
          (Category.id_comp _).trans (congrFun (c (leOfHom f.unop)) i).symm
      }
    }
    exact ⟨t.lift b,fun n => t.fac b (op n)⟩
  choose y hy using make
  have q (n) : R.trunc y n = x n := funext fun i => hy i n
  refine ⟨y,?_,(q 0).trans xa⟩
  rw [solves_iff]
  simpa only [q]

def Detects (R : Rig S C) (x : R.Variable U) : Prop :=
  ∀ ⦃Z : C⦄ (f g : Z ⟶ U), (∀ i, f ≫ x i = g ≫ x i) → f = g

lemma mono_prefix (p : R.Sharp) (hx : R.Solves x) (hd : R.Detects x)
    {V : C} (P : Parts (R.vertex 0) V) :
    Mono (P.lift (R.trunc x 0)) where
  right_cancellation f g e := by
    have q : (fun i => f ≫ x i) = (fun i => g ≫ x i) := by
      apply Solves.ext p (hx.pre _) (hx.pre _)
      funext i
      simpa [trunc] using congrArg (· ≫ P.π i) e
    exact hd f g (congrFun q)

open scoped ENNReal
variable [LengthInf C]

def mass (R : Rig S C) : ℝ≥0∞ :=
  ⨆ U, ⨆ x : R.Variable U, ⨆ (_ : R.Solves x), ⨆ (_ : R.Detects x), elen U

lemma le_mass (hx : R.Solves x) (hd : R.Detects x) : elen U ≤ R.mass :=
  le_iSup_of_le U (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le hd le_rfl)))

lemma mass_le (t : ℝ≥0∞)
    (h : ∀ {U : C} (x : R.Variable U), R.Solves x → R.Detects x → elen U ≤ t) :
    R.mass ≤ t :=
  iSup_le fun _ => iSup_le fun x => iSup_le fun hx => iSup_le (h x hx)

/-- Representable identification of a stage. -/
structure Check (R : Rig S C) (s : ℕ) where
  pt : C
  val : ∀ i, pt ⟶ R.vertex s i
  unique : ∀ {U : C} (f g : U ⟶ pt), (∀ i, f ≫ val i = g ≫ val i) → f = g
  good : ∀ {U : C} (x : ∀ i, U ⟶ R.vertex s i),
    R.Valid s x ↔ ∃ f, ∀ i, f ≫ val i = x i

namespace Check

variable {s} (M : R.Check s)

omit [HasLimitsOfSize.{0,0} C] [LengthInf C]

lemma valid (u : U ⟶ M.pt) : R.Valid s (fun i => u ≫ M.val i) :=
  (M.good _).mpr ⟨u,fun _ => rfl⟩

variable {V : C} (P : Parts (R.vertex 0) V)

def stamp : M.pt ⟶ V := P.lift (R.cut (Nat.zero_le _) M.val)

lemma cut_eq (u : U ⟶ M.pt) :
    R.cut (Nat.zero_le _) (fun i => u ≫ M.val i) =
      fun i => (u ≫ M.stamp P) ≫ P.π i := by funext i; simp [stamp,cut]

lemma stamp_mono (p : R.Sharp) : Mono (M.stamp P) where
  right_cancellation u v h :=
    M.unique _ _ (congrFun (amplify p (M.valid u) (M.valid v)
      (by rw [cut_eq M P, cut_eq M P, h])))

lemma factors (u : U ⟶ V) :
    (∃ f, f ≫ M.stamp P = u) ↔ R.Accept (fun i => u ≫ P.π i) s := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_,M.valid f, M.cut_eq P f⟩
  · rintro ⟨x,hx,h⟩
    obtain ⟨f,hf⟩ := (M.good _).mp hx
    rw [← funext hf, cut_eq M P] at h
    exact ⟨f,P.π_ext (congrFun h)⟩

end Check

lemma mass_le_check {V : C} (P : Parts (R.vertex 0) V)
    (p : R.Sharp) {s} (M : R.Check s) :
    R.mass ≤ elen M.pt := by
  apply mass_le
  intro U x hx hd
  obtain ⟨f,q⟩ := (M.factors P (P.lift (R.trunc x 0))).mpr (by
    simp only [Parts.lift_π]; exact hx.accept _)
  have : Mono (f ≫ M.stamp P) := q.symm ▸ mono_prefix p hx hd P
  have := mono_of_mono f (M.stamp P)
  exact elen_le_of_mono f

variable [SubobjectComplete C] [LengthInf.Continuous C]

omit [HasLimitsOfSize.{0,0} C] in
private lemma cont {L : Type} [Nonempty L] {V : C} (h : elen V ≠ ∞)
    (B : L → Subobject V) (hb : Directed (· ≥ ·) B) :
    (⨅ s, esize (B s)) ≤ esize (⨅ s, B s) := by
  have q := esize_add_elen_quot (⨅ s, B s)
  have d : elen (⨅ s, B s).quot ≠ ∞ := (ENNReal.add_ne_top.mp (q.symm ▸ h)).2
  rw [← ENNReal.add_le_add_iff_left d, add_comm _ (⨅ _, esize _), add_comm _ (esize _), q,
    elen_quot_iInf hb, ENNReal.add_iSup]
  exact iSup_le fun i => (add_le_add (iInf_le _ i) le_rfl).trans_eq (esize_add_elen_quot _)

lemma attain {V : C} (P : Parts (R.vertex 0) V) (hV : elen V ≠ ∞)
    (p : R.Sharp) (M : ∀ s, R.Check s) :
    ∃ (U : C) (x : R.Variable U), R.Solves x ∧ R.Detects x ∧
      (⨅ s, elen (M s).pt) ≤ elen U := by
  have mm s := (M s).stamp_mono P p
  let B s := Subobject.mk ((M s).stamp P)
  have ant : Antitone B := by
    intro s t h
    have a : R.Accept _ t := ((M t).factors P ((M t).stamp P)).mp ⟨𝟙 _,by simp⟩
    obtain ⟨f,q⟩ := ((M s).factors P _).mpr (a.antitone h)
    exact Subobject.mk_le_mk_of_comm f q
  let U := ⨅ s, B s
  have a s : R.Accept (fun i => U.arrow ≫ P.π i) s := by
    apply ((M s).factors P _).mp
    refine ⟨U.ofLE (B s) (iInf_le _ _) ≫ (Subobject.underlyingIso _).hom, ?_⟩
    simp [B]
  obtain ⟨x,hx,q⟩ := solves_of_accept p a
  refine ⟨U, x, hx, ?_, ?_⟩
  · intro Z f g h
    rw [← cancel_mono U.arrow]
    refine P.π_ext (fun i => ?_)
    rw [Category.assoc, Category.assoc, ← congrFun q i]
    simp only [trunc, ← Category.assoc, h]
  · change _ ≤ esize U
    simpa [B] using cont hV B ant.directed_ge

theorem mass_eq {V : C} (P : Parts (R.vertex 0) V) (hV : elen V ≠ ∞)
    (p : R.Sharp) (M : ∀ s, R.Check s) :
    R.mass = ⨅ s, elen (M s).pt := by
  apply le_antisymm (le_iInf fun s => mass_le_check P p (M s))
  obtain ⟨_,_,hx,hd,t⟩ := attain P hV p M
  exact t.trans (le_mass hx hd)

end BSD.P3.OddTest.Rig

end OAI.NumberTheory.BirchSwinnertonDyer
