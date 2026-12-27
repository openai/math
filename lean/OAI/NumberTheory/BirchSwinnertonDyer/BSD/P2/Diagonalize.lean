module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ok
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DiagonalPanel

/-!
## Multiplication for corresponding scores
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

open BSD.SharedCat _root_.CategoryTheory CategoryTheory MonoidalCategory Limits

namespace BSD.P2.Score

lemma Bounded.finite_mesh {L : Type*} [CompleteLattice L] [HasGap L]
    {f g : Score L} {t r} (hf : f.Bounded) (h : t < r) :
    ∃ s : Finset ℝ, (f+g).level r ≤ s.sup (fun a => f.level a ⊓ g.level (t-a)) := by
  obtain ⟨l,u,hl,hu⟩ := hf
  obtain ⟨m,hm,hm'⟩ := exists_between h
  obtain ⟨s,hs⟩ := (isCompact_Icc (a := l) (b := u)).elim_finite_subcover
    (fun a => Set.Ioo a (a + (m-t))) (fun _ => isOpen_Ioo) (fun x _ =>
      Set.mem_iUnion.mpr ⟨x - (m-t)/2, by linarith, by linarith⟩)
  refine ⟨insert l s, ((f+g).level_le_strict hm').trans (strict_add_le_iff.mpr ?_)⟩
  intro a b hab
  by_cases hal : a < l
  · refine le_trans ?_ (Finset.le_sup (Finset.mem_insert_self l s))
    exact inf_le_inf (le_trans le_top (by simpa [level_const] using hl l))
      (g.antitone (by linarith))
  by_cases hau : a ≤ u
  · obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hs ⟨not_lt.mp hal,hau⟩)
    obtain ⟨hx,ha,hb⟩ := Set.mem_iUnion.mp hx
    refine le_trans ?_ (Finset.le_sup (Finset.mem_insert_of_mem hx))
    exact inf_le_inf (f.antitone ha.le) (g.antitone (by linarith))
  · exact inf_le_left.trans (le_trans (hu a) (by simp [level_const,hau]))

end BSD.P2.Score
namespace BSD.P2.Sampling

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C] {V X Y Z : C}

@[expose] def OkScore (p : Sampling V) (x : X ⟶ V) (y : Y ⟶ V) (z : Z ⟶ V)
    (f : Score (Subobject X)) (g : Score (Subobject Y)) (h : Score (Subobject Z)) : Prop :=
  ∀ a b, p.Ok ((f.level a).push x) ((g.level b).push y) ((h.level (a+b)).push z)

variable {p : Sampling V} {x : X ⟶ V} {y : Y ⟶ V} {z : Z ⟶ V}
  {f f' : Score (Subobject X)} {g g' : Score (Subobject Y)} {h h' : Score (Subobject Z)}

lemma Ok.of_lower {A B : Subobject V} {t : ℝ}
    (H : ∀ s < t, p.Ok A B ((h.level s).push z)) :
    p.Ok A B ((h.level t).push z) := by
  apply Ok.of_slack
  intro ε hε
  obtain ⟨s,d,hs⟩ := (((h.tendsto_level_left t).eventually
    (Metric.ball_mem_nhds _ hε)).and (Filter.eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨_, lt_of_le_of_lt ((dirDist_push_le ..).trans (dirDist_le_dist ..)) d, H s hs⟩

omit [Length.Multiplicative C] in
lemma OkScore.const (H : p.Ok (Subobject.push x ⊤) (Subobject.push y ⊤)
    (Subobject.push z ⊤)) (c d : ℝ) :
    p.OkScore x y z (.const c) (.const d) (.const (c+d)) := by
  intro a b
  simp only [Score.level_const]
  split
  · split
    · rwa [_root_.ite_eq_left (add_le_add ‹_› ‹_›)]
    · rw [Subobject.push_bot]; exact .bot_right
  · rw [Subobject.push_bot]; exact .bot_left

omit [TensorExact C] [Length.Multiplicative C] in
lemma OkScore.shift (H : p.OkScore x y z f g h) (c d : ℝ) :
    p.OkScore x y z (f.shift c) (g.shift d) (h.shift (c+d)) := by
  intro a b
  rw [Score.level_shift, Score.level_shift, Score.level_shift,
    show a+b-(c+d) = a-c+(b-d) by ring]
  exact H ..

omit [TensorExact C] [Length.Multiplicative C] in
lemma OkScore.scale (H : p.OkScore x y z f g h) {c : ℝ} (hc : 0 < c) :
    p.OkScore x y z (f.scale c) (g.scale c) (h.scale c) := by
  intro a b
  simp only [Score.level_scale _ hc, add_div]
  exact H ..

omit [Length.Multiplicative C] [Length.Complete C] in
lemma Ok.inf_push [Mono z] {A A' B B' T T'}
    (H : p.Ok (Subobject.push x A) (Subobject.push y B) (Subobject.push z T))
    (H' : p.Ok (Subobject.push x A') (Subobject.push y B') (Subobject.push z T')) :
    p.Ok ((A ⊓ A').push x) ((B ⊓ B').push y) ((T ⊓ T').push z) := by
  rw [Subobject.push_inf z]
  exact (H.inf H').mono
    (le_inf (Subobject.push_mono _ inf_le_left) (Subobject.push_mono _ inf_le_right))
    (le_inf (Subobject.push_mono _ inf_le_left) (Subobject.push_mono _ inf_le_right)) le_rfl

omit [Length.Multiplicative C] in
lemma OkScore.inf [Mono z] (H : p.OkScore x y z f g h) (H' : p.OkScore x y z f' g' h') :
    p.OkScore x y z (f ⊓ f') (g ⊓ g') (h ⊓ h') :=
  fun a b => (H a b).inf_push (H' a b)

lemma OkScore.add [Mono z] (H : p.OkScore x y z f g h) (H' : p.OkScore x y z f' g' h')
    (hf : f.Bounded) (hg : g.Bounded) :
    p.OkScore x y z (f+f') (g+g') (h+h') := by
  intro a b
  apply Ok.of_lower
  intro t ht
  obtain ⟨r,hr,hr'⟩ := exists_between (show t-b < a by linarith)
  obtain ⟨s,hs⟩ := hf.finite_mesh (g := f') hr'
  obtain ⟨u,hu⟩ := hg.finite_mesh (g := g') (show t-r < b by linarith)
  refine Ok.mono ?_ (Subobject.push_mono x hs) (Subobject.push_mono y hu) le_rfl
  rw [Subobject.push_finset_sup, Subobject.push_finset_sup]
  refine Ok.finset_sup_left fun i _ => Ok.finset_sup_right fun j _ => ?_
  exact ((H i j).inf_push (H' (r-i) (t-r-j))).mono le_rfl le_rfl
    (Subobject.push_mono z (Score.inf_le_level_add (by linarith)))

end BSD.P2.Sampling

end

/-!
## Outputs of the diagonal argument

* Total vanishing at full depth.
* Samples for multiplication, synchronized across axes.
-/

@[expose] public noncomputable section

namespace BSD.P2

open _root_.CategoryTheory CategoryTheory SharedCat

variable {ι : Type}
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {P : ι → Pencil}

attribute [local instance 2000] Preorder.smallCategory

namespace Wire

variable {W : Wire C}

/-- Total vanishing through the width forces zero. -/
def Total (J : W.Jets P) (a : ι → ℚ) : Prop :=
  ∀ (p : Pole) (i) (s : Finset (P i).Point) (d : (P i).Point → ℝ),
    (a i : ℝ) ≤ ∑ x ∈ s, d x →
    (⨅ x ∈ s, (J p i x).level (d x)) = ⊥

end Wire

/-- Slight restriction of the master rectangles needed for sampling:
common curve width, integer master pole width, pole dominating H. -/
def Rectangle.Master (M : Rectangle ι) : Prop :=
  Pole.H ≤ M.1 ∧ (∃ n : ℕ, M.1.width = n) ∧
    ∃ A : ℚ, 0 < A ∧ M.2 = fun _ => A

variable [MonoidalCategory C]

namespace Panel

structure Clean (T : Panel P C) {M} (p : Sampling (T.W.obj M)) : Prop where
  base {X Y} (x : X ≤ M) (y : Y ≤ M) (z : X+Y ≤ M) :
    p.Ok (T.W.cut x) (T.W.cut y) (T.W.cut z)
  jet {X Y} (x : X ≤ M) (y : Y ≤ M) (z : X+Y ≤ M) i s :
    p.OkScore (T.W.incl x) (T.W.incl y) (T.W.incl z)
      (T.jet X i s) (T.jet Y i s) (T.jet (X+Y) i s)

variable [Fintype ι]

/-- Synchronized family of samples on a finite product. -/
structure Sync (T : Panel P C) (M : Rectangle ι) (I : Type) [Fintype I] where
  single : I → Sampling (T.W.obj M)
  whole : Sampling (tensorPi (fun _ : I => T.W.obj M))
  clean (i) : T.Clean (single i)
  ok {A B W : I → Subobject (T.W.obj M)} :
    (∀ i, (single i).Ok (A i) (B i) (W i)) →
    whole.Ok (Subobject.tensorAll A) (Subobject.tensorAll B) (Subobject.tensorAll W)

structure Diagonalized (T : Panel P C) : Prop where
  laws : T.Laws
  total (a) : Wire.Total (T.jets a) a
  sync (M : Rectangle ι) (h : M.Master) (I : Type) [Fintype I] [Nonempty I] :
    Nonempty (T.Sync M I)

end Panel
end BSD.P2

end
end OAI.NumberTheory.BirchSwinnertonDyer
