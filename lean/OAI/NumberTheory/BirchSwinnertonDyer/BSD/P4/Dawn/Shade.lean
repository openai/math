module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Dawn.Shade
open _root_.CategoryTheory CategoryTheory
open Snake SharedCat P2
open scoped Cut
variable {T : Theme} {s : Finset ℝ}

/-- Archimedean pin. -/
def toe (a : Cut ℝ) : Cut Pole :=
  ⟨a.val • Pole.H, smul_nonneg a.prop Pole.H_nonneg⟩

/-- Archimedean extra. -/
def mark (x : ℝ) (a : Cut ℝ) : Cut Form :=
  unaryCut x (toe a)

/-- Signed width at a vacuum vertex. -/
def ground (T : Theme) (x : ℝ) : ℝ :=
  if x ∈ T.A then -T.b else T.b

/-- At most one (null) incident seam; width zero. -/
structure Leaf (T : Theme) (x y : ℝ) (d : Form) : Prop where
  outside (z : ℝ) : z ≠ y → d.seam x z = 0
  null : d.seam x y ∈ nulls Seam
  width : ground T x + (d.pole x).width + mass (d.seam x y) = 0

/-- A lit forest away from the leaf. -/
structure Far (s : Finset ℝ) (x : ℝ) (F : List (Edge ℝ)) : Prop where
  forest : Snake.Forest F
  lit : ∀ e ∈ F, Live s e
  far : ∀ e ∈ F, e.1 ≠ x ∧ e.2 ≠ x

/-- Clearance of extras on the list $J$, via nominal costs. -/
structure Safe (T : Theme) (J : Finset ℝ) (bonus : ℝ → ℝ) (r : ℝ → Cut ℝ) : Prop where
  le : ∀ x ∈ J, (r x).val ≤ bonus x
  cost {x y} : x ∈ J → y ∈ J → x < y →
    costPin (T.clock (x,y)).seam (toe (r x)).val (toe (r y)).val

variable {C : Type*} [Category* C] [Abelian C]

structure Table (s : Finset ℝ) (V : Bundle T.scene (CochainComplex C ℤ)) : Prop where
  vanish {x y d F} (l : Live s (x,y)) (f : Far s x F) (h : Leaf T x y d) :
    ((V.slot F).obj d).Acyclic
  regular {x} (hx : x ∈ s) (a : Cut ℝ) {F} (f : Far s x F) :
    QSlot.Reg (V.slot F) (mark x a)
  guard {x y} (l : Live s (x,y)) {a b} (g : Cut Seam)
      (h : costPin g.val (toe a).val (toe b).val) :
    QSlot.Regular V.obj [seamCut x y g, mark x a] ∧
      QSlot.Killed (QSlot V.obj [seamCut x y g, mark x a]) (mark y b)

structure RiderUp (D : Deck T T.BA (CochainComplex C ℤ)) (bonus : ℝ → ℝ) :
    Prop extends Table T.BA D.vac where
  final {i} (hi : i ∈ T.B) (a : Cut ℝ) :
    (D.vac.obj.obj (-(T.scene.prev T.B i : Form) +
      (T.scene.div T.A i : Form) + (mark i a : Form))).Acyclic
  bill {r} (h : Safe T T.B bonus r) : D.coeval.Bill (fun i => mark i (r i))

structure RiderDown (D : Deck T T.AL (CochainComplex C ℤ)) (bonus : ℝ → ℝ) :
    Prop extends Table T.AL D.vac where
  final {i} (hi : i ∈ T.A) (a : Cut ℝ) :
    (D.vac.obj.obj ((T.scene.prev T.A i : Form) -
      (T.scene.div T.L i : Form) - (mark i a : Form))).Acyclic
  bill {r} (h : Safe T T.A bonus r) : D.eval.Bill (fun i => mark i (r i))

end BSD.P4.Dawn.Shade

namespace BSD.P4.Dawn.Shade
open _root_.CategoryTheory CategoryTheory
open Snake SharedCat P2
open scoped Cut
variable {T : Theme} {s : Finset ℝ}

/-- Length used on a leaf. -/
def size (T : Theme) : Cut ℝ := ⟨T.b, T.good.b_pos.le⟩

/-- Padding witness: a seam which subtracts from E to give
null seam of mass b, guarded with a leaf pin by a root pin. -/
structure Fill (T : Theme) (e : Edge ℝ) (g : Cut Seam) (r : Cut ℝ) : Prop where
  null : (T.clock e).seam - g.val ∈ nulls Seam
  mass_eq : mass ((T.clock e).seam - g.val) = T.b
  cost : costPin g.val (toe (size T)).val (toe r).val

/-- Length increments suffice, and stay affordable. -/
structure Enough (T : Theme) (bonus : ℝ → ℝ) (r : ℝ → Cut ℝ) : Prop where
  safe {n : ℕ} : n ≤ T.A.card →
    Safe T T.all bonus (fun x => (n+1) • r x)
  fill {e : Edge ℝ} : Live T.all e → T.b < (T.clock e).mass →
    ∃ g, Fill T e g (r e.2)

/-- The bonus affords a sufficient schedule of root increases.
Need not exhibit it. -/
def Reserve (T : Theme) (bonus : ℝ → ℝ) : Prop := ∃ r, Enough T bonus r

variable {bonus : ℝ → ℝ} {r : ℝ → Cut ℝ} {a b : Cut ℝ} {x y : ℝ}

lemma Safe.mono (h : Safe T T.all bonus r) (l : s ⊆ T.all) :
    Safe T s bonus r :=
  ⟨fun _ hx => h.le _ (l hx), fun hx hy => h.cost (l hx) (l hy)⟩

@[simp] lemma toe_width (a : Cut ℝ) : (toe a).val.width = a := by simp [toe]

lemma mark_val (x a) : (mark x a : Form) = Twist.unary x (toe a).val := rfl

lemma mark_add (x a b) : mark x (a+b) = mark x a + mark x b := by
  apply Subtype.ext
  change Twist.unary x ((a.val+b.val) • Pole.H) = (_ : Form)
  rw [add_smul,Twist.unary_add]; rfl

lemma mark_mono (x : ℝ) : Monotone (mark x) := by
  intro a b hab
  change (mark x a : Form) ≤ (mark x b : Form)
  rw [mark_val, mark_val]
  exact map_rel (Twist.unaryHom x) (smul_le_smul_of_nonneg_right hab Pole.H_nonneg)

lemma Far.nil : Far s x [] := ⟨by simp, by simp, by simp⟩

/-- Untouched by this formal twist. -/
structure Off (x : ℝ) (d : Form) : Prop where
  seam (z : ℝ) : d.seam x z = 0
  pole : d.pole x = 0

namespace Off

variable {d h : Form}

lemma zero : Off x 0 := ⟨by simp, by simp⟩

lemma add (a : Off x d) (b : Off x h) : Off x (d+h) :=
  ⟨by simp [a.seam,b.seam], by simp [a.pole,b.pole]⟩

lemma neg (a : Off x d) : Off x (-d) :=
  ⟨by simp [a.seam], by simp [a.pole]⟩

lemma sub (a : Off x d) (b : Off x h) : Off x (d-h) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

lemma extra (n : x ≠ y) (a) : Off x (mark y a) := by
  rw [mark_val]
  exact ⟨by simp, by simp [n]⟩

lemma cut (T : Theme) {e : Edge ℝ} (n : x ≠ e.1) (m : x ≠ e.2) :
    Off x (T.scene.cut e) := by
  by_cases l : Live T.all e
  · rw [Theme.cut_live l]
    exact ⟨by simp [SeamTuple.pair_apply,n,m], by simp⟩
  rw [Theme.cut_dead l]
  exact zero

lemma cuts (T : Theme) {F : List (Edge ℝ)}
    (n : ∀ e ∈ F, x ≠ e.1 ∧ x ≠ e.2) :
    Off x (T.scene.cuts F).sum := by
  induction F with
  | nil => exact zero
  | cons e F ih =>
    have ne := n e (by simp)
    rw [Scene.cuts, List.map_cons, List.sum_cons]
    exact (cut T ne.1 ne.2).add (ih (fun _ he => n _ (List.mem_cons_of_mem _ he)))

lemma div (T : Theme) (hx : x ∉ s) (n : x ≠ y) :
    Off x (T.scene.div s y) :=
  cuts T fun _ he =>
    let ⟨h,k⟩ := mem_arms.mp he
    ⟨fun p => hx (p ▸ h), k.symm ▸ n⟩

lemma prev (T : Theme) (hx : x ∉ s) (n : x ≠ y) :
    Off x (T.scene.prev s y) :=
  div T (by simp [hx]) n


lemma pos_pin (a : Off x d) (m : x ∉ T.A) (y) :
    Leaf T x y (d - mark x (size T)) := by
  rw [mark_val]
  refine ⟨by simp [a.seam], by simp [a.seam], ?_⟩
  simp [ground,m,a.pole,a.seam,size]

lemma neg_pin (a : Off x d) (m : x ∈ T.A) (y) :
    Leaf T x y (d + mark x (size T)) := by
  rw [mark_val]
  refine ⟨by simp [a.seam], by simp [a.seam], ?_⟩
  simp [ground,m,a.pole,a.seam,size]

lemma plus_pair (a : Off x d) (n : x ≠ y)
    {p : Seam} (hp : p ∈ nulls Seam) (he : mass p = -ground T x) :
    Leaf T x y (d + Twist.pair x y p) := by
  constructor
  · intro z hz; simp [a.seam, SeamTuple.pair_apply,n,hz]
  · simp [a.seam,n,hp]
  · simp [a.seam,a.pole,n,he]


variable {g : Cut Seam} {k : Cut ℝ}

lemma pos_fill (a : Off x h) (l : Live T.all (x,y))
    (m : x ∉ T.A) (w : Fill T (x,y) g k)
    (eq : h = d + T.scene.cut (x,y) + mark y k) :
    Leaf T x y (d + (seamCut x y g : Cut Form).val) := by
  have b : Off x (h - (mark y k).val) := a.sub (extra l.lt.ne k)
  have he : d + (seamCut x y g : Cut Form).val =
      h - (mark y k).val + Twist.pair x y (-((T.clock (x,y)).seam - g.val)) := by
    rw [eq, add_sub_cancel_right, Theme.cut_live l, Twist.pair_neg, Twist.pair_sub]
    dsimp [seamCut]; abel
  rw [he]
  exact b.plus_pair l.lt.ne ((nulls Seam).neg_mem w.null)
    (by rw [map_neg, w.mass_eq, ground, _root_.ite_eq_right m])

lemma neg_fill (a : Off x d) (l : Live T.all (x,y))
    (m : x ∈ T.A) (w : Fill T (x,y) g k)
    (eq : h = d + T.scene.cut (x,y) + (mark y k).val) :
    Leaf T x y (h - (seamCut x y g : Cut Form).val) := by
  have b : Off x (d + (mark y k).val) := a.add (extra l.lt.ne k)
  have he : h - (seamCut x y g : Cut Form).val =
      d + (mark y k).val + Twist.pair x y ((T.clock (x,y)).seam - g.val) := by
    rw [eq, Theme.cut_live l, Twist.pair_sub]
    dsimp [seamCut]; abel
  rw [he]
  exact b.plus_pair l.lt.ne w.null (by rw [w.mass_eq, ground, _root_.ite_eq_left m, neg_neg])

end Off
end BSD.P4.Dawn.Shade

namespace BSD.P4.Dawn
open Filter

/-- Assign sufficiently large values recursively in a finite chain. -/
lemma wait_long_enough {α β : Type*} [LinearOrder α]
    (s : Finset α) (l : Filter β) [l.NeBot]
    (P : α → β → Prop) (Q : α → β → α → β → Prop)
    (h₁ : ∀ i ∈ s, ∀ᶠ b in l, P i b)
    (h₂ : ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ a, ∀ᶠ b in l, Q i a j b) :
    ∃ f : α → β, (∀ i ∈ s, P i (f i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → Q i (f i) j (f j) := by
  induction s using Finset.induction_on_max with
  | empty =>
    obtain ⟨a⟩ := Filter.nonempty_of_neBot l
    exact ⟨fun _ => a, by simp⟩
  | insert x t last ih =>
    have hx : x ∈ insert x t := Finset.mem_insert_self ..
    have mem : t ⊆ insert x t := Finset.subset_insert ..
    obtain ⟨f,hf,kf⟩ := ih (fun i hi => h₁ i (mem hi))
      (fun i hi j hj => h₂ i (mem hi) j (mem hj))
    have : ∀ᶠ b in l, ∀ i ∈ t, Q i (f i) x b := by
      rw [eventually_all_finset]
      exact fun i hi => h₂ i (mem hi) x hx (last i hi) _
    obtain ⟨b,hb,kb⟩ := ((h₁ x hx).and this).exists
    refine ⟨fun i => if i = x then b else f i, ?_, ?_⟩ <;> dsimp only
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | a
      · simpa
      rw [_root_.ite_eq_right (last i a).ne]
      exact hf i a
    · intro i hi j hj lt
      have lj : j ≤ x :=
        (Finset.mem_insert.mp hj).elim le_of_eq (fun a => (last j a).le)
      have n := (lt.trans_le lj).ne
      have a := (Finset.mem_insert.mp hi).resolve_left n
      rw [_root_.ite_eq_right n]
      split
      · next e => subst j; exact kb i a
      · next e => exact kf i a j ((Finset.mem_insert.mp hj).resolve_left e) lt

end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
