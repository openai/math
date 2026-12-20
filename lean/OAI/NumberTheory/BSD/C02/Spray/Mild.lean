module
public import OAI.NumberTheory.BSD.C02.Spray.Prize
public import OAI.NumberTheory.BSD.C02.Spray.Take
public import OAI.NumberTheory.BSD.C02.Shear.Calipers

/-!
Mildness on the row poset, for comparing lengthened markings. We display a center
leg implementing matrix units on the extra legs at bounded cost. This predicate
allows any choice of representative *before* displaying the center leg.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

namespace SprayRoom

open Filter Format
open scoped Classical

variable {K : Type} [Field K]

private def comb {X A : Type} [Fintype A] (x : X) (m : A → K) :
    (X × A → K) →ₗ[K] K where
  toFun t := ∑ a, m a * t (x,a)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm]

private def diag {A B X Y R : Type} (s : A → X → R) (t : B → Y → R) [Zero R] :
    A ⊕ B → X ⊕ Y → R
  | .inl a, .inl x => s a x
  | .inr b, .inr y => t b y
  | _, _ => 0

private lemma portable_merge {c : HeckeWeil.T.Tariff K} {A B X Y M R : Type}
    [Fintype A] [Fintype B] {f : A → ℝ} {g : B → ℝ}
    {s : A → X → R → M → K} {t : B → Y → R → M → K} {b : ℝ}
    (hs : Portable c.scalar f (fun a (x : X × M) i => s a x.1 i x.2) b)
    (ht : Portable c.scalar g (fun a (x : Y × M) i => t a x.1 i x.2) b) :
    Portable c.scalar (Sum.elim f g)
      (fun a (x : (X ⊕ Y) × M) i => diag s t a x.1 i x.2) b := by
  intro i j
  obtain ⟨m,hm,em⟩ := hs i j
  obtain ⟨n,hn,en⟩ := ht i j
  refine ⟨Matrix.of (diag m n),?_,?_⟩
  · rintro (a|a) (d|d)
    · exact hm ..
    · simp [diag]
    · simp [diag]
    · exact hn ..
  · rintro (a|a) ⟨x|y,u⟩ k <;> simp [diag,Fintype.sum_sum_type]
    · exact em a (x,u) k
    · exact en a (y,u) k

private lemma match_merge {A B : Slot} {X Y : Format Arena2}
    {R : Type} [Zero R]
    (f : A → ℝ) (g : B → ℝ) (s : A → X → R) (t : B → Y → R) :
    ((atom (0 : Arena2) A f * X).direct (atom (0 : Arena2) B g * Y) {0} (Finset.singleton_nonempty 0)).Match
      (atom (0 : Arena2) (A+B) (Sum.elim f g) * X.direct Y {0} (Finset.singleton_nonempty 0))
      (Sum.elim (fun x => s x.1 x.2) (fun y => t y.1 y.2)) (fun z => diag s t z.1 z.2) := by
  have ht : (atom (0 : Arena2) A f * X).tags (atom (0 : Arena2) B g * Y) {0} = X.tags Y {0} := by
    unfold tags
    rw [supp_mul, supp_mul, Finset.coe_singleton]
    have := supp_atom (0 : Arena2) A f
    have := supp_atom (0 : Arena2) B g
    grind
  let e : A × X ⊕ B × Y → (A ⊕ B) × (X ⊕ Y) :=
    Sum.elim (fun x => (.inl x.1,.inl x.2)) (fun y => (.inr y.1,.inr y.2))
  refine Emb.match_of (e := e) ⟨?_,?_⟩ (by rintro (x|x) <;> rfl) ?_
  · have hz : 0 ∈ X.tags Y {0} := .inl (Finset.mem_singleton_self _)
    rintro p (x|x) (y|y) <;> simp [e,ht]
    · exact fun _ => forall_congr' fun _ => Sum.inl.inj_iff
    · rintro n rfl; exact n hz
    · rintro n rfl; exact n hz
    · exact fun _ => forall_congr' fun _ => Sum.inr.inj_iff
  · rintro (x|x) <;> simp [e]
  · rintro ⟨a|a,x|x⟩ h
    · exact ⟨.inl (a,x),rfl⟩
    · exact (h rfl).elim
    · exact (h rfl).elim
    · exact ⟨.inr (a,x),rfl⟩

universe u
variable {I : Type u} {c : Canvas I K} {A D : Row I} {B C : Slot}

structure Display (c : Canvas I K) (B : Slot) (A : Row I) where
  center : I → Slot
  score : ∀ i, center i → ℝ
  side : I → Format Arena2
  tiny : Tiny c.U (fun i => (side i).supp)
  data : ∀ i, center i → side i → B → A i → K

@[implicit_reducible]
def Display.mist (d : Display c B A) : Mist c.U K B A where
  val i := {
    fmt := atom (0 : Arena2) (d.center i) (d.score i) * d.side i
    val z := d.data i z.1 z.2
  }
  near := (Tiny.union (Tiny.zero _) d.tiny).mono (.of_forall fun _ =>
    (supp_mul ..).subset.trans (Set.union_subset_union (supp_atom ..) le_rfl))

def Display.carry (d : Display c B A) (b : ℝ) : Prop :=
  ∀ᶠ i in c.U, Portable (c.tariff i).scalar (d.score i)
    (fun a (x : d.side i × A i) r => d.data i a x.1 r x.2) b

def Carried (y : Pool c B A) (b : ℝ) : Prop :=
  ∃ d : Display c B A, put c d.mist = y ∧ d.carry b

theorem Display.carry.pair {S : Catalog Arena2} {r : Rack S} {b : ℝ}
    {d : Display c r.slot A} (h : d.carry b) (j : ℝ) (x : Stream K 1 A) :
    (Stream.pairTile r j x d.mist).Carried c b := by
  filter_upwards [h] with i hi
  let F := ((x i).offset j).fmt
  let M := atom (0 : Arena2) (d.center i) (d.score i)
  refine ⟨_,_,d.side i * F,_,hi.post (fun z => comb z.1 ((x i).val z.2 ())),?_⟩
  exact Format.Match.trans ((emb_comm F (M * _)).match_equiv (u := fun (z : (M * d.side i * F)) =>
    Spray.contract j (x i) (d.mist i) (z.2,z.1)) (fun _ => rfl)) ((emb_assoc ..).match_equiv (fun _ => rfl))

/-- Suitable for comparing different marking lengths. -/
def Mild (y : Pool c B A) : Prop := ∃ b : ℝ, 0 ≤ b ∧ Carried y b

namespace Mild

variable {y : Pool c B A}

theorem one (y : Pool c 1 A) : Mild y := by
  obtain ⟨x,rfl⟩ := put_surj y
  refine ⟨0,le_rfl,{
    center := fun _ => 1
    score := fun _ => 0
    side := fun i => (x i).fmt
    tiny := x.near
    data := fun i _ => (x i).val
  },put_each fun i => ?_, .of_forall fun _ => Portable.single (ι := Unit) _ _ _⟩
  apply Match.of_equiv (Equiv.punitProd _)
  · intro s x y
    exact (and_iff_right (fun _ => rfl)).symm
  · exact fun _ => (zero_add _).symm
  · exact fun _ => rfl

theorem push (h : Mild y) (m : ∀ i, Matrix (D i) (A i) K) : Mild (push m y) := by
  obtain ⟨b,hb,d,rfl,hd⟩ := h
  refine ⟨b,hb,{ d with
    data := fun i a x r z => ∑ u, m i z u * d.data i a x r u
  },rfl,hd.mono fun i hi => hi.post (fun x : d.side i × D i => comb x.1 (m i x.2))⟩

theorem pass (h : Mild y) (f : B ≃ C) : Mild (pass f y) := by
  obtain ⟨b,hb,d,rfl,hd⟩ := h
  exact ⟨b,hb,{ d with
    data := fun i a x r => d.data i a x (f.symm r)
  },rfl,hd.mono fun _ hi => hi.index _ f.symm.injective⟩

theorem tensor (h : Mild y) {y' : Pool c C D} (h' : Mild y') : Mild (tensor y y') := by
  obtain ⟨b,hb,d,rfl,hd⟩ := h
  obtain ⟨b',hb',d',rfl,hd'⟩ := h'
  rw [tensor_put]
  refine ⟨_,add_nonneg hb hb',{
    center := fun i => d.center i * d'.center i
    score := fun i a => d.score i a.1 + d'.score i a.2
    side := fun i => d.side i * d'.side i
    tiny := (d.tiny.union d'.tiny).mono (.of_forall fun _ => (supp_mul ..).subset)
    data := fun i a x r z => d.data i a.1 x.1 r.1 z.1 * d'.data i a.2 x.2 r.2 z.2
  },Eq.symm (put_each fun i => ?_), ?_⟩
  · apply Match.of_equiv (Equiv.prodProdProdComm ..)
    · intro s x y
      exact (and_congr (show (s = (0 : Arena2) → (x.1.1,x.2.1) = (y.1.1,y.2.1)) ↔
        (s = 0 → x.1.1 = y.1.1) ∧ (s = 0 → x.2.1 = y.2.1) by simp [imp_and]) Iff.rfl).trans
        and_and_and_comm
    · exact fun _ => add_add_add_comm ..
    · exact fun _ => rfl
  · filter_upwards [hd,hd'] with i hi hi'
    exact (hi.prod hi').spectator (Equiv.prodProdProdComm ..)

theorem sup (h : Mild y) {y' : Pool c B A} (h' : Mild y') : Mild (y ⊔ y') := by
  obtain ⟨b,hb,d,rfl,hd⟩ := h
  obtain ⟨b',_,d',rfl,hd'⟩ := h'
  rw [← put_merge _ _ _ 0]
  refine ⟨max b b',hb.trans (le_max_left ..),{
    center := fun i => d.center i + d'.center i
    score := fun i => Sum.elim (d.score i) (d'.score i)
    side := fun i => (d.side i).direct (d'.side i) {0} (Finset.singleton_nonempty 0)
    tiny := ((0 : Tags c.U).tiny.union (d.tiny.union d'.tiny)).mono
      (.of_forall fun _ => (supp_direct ..).subset)
    data := fun i => diag (d.data i) (d'.data i)
  },Eq.symm (put_each fun _ => match_merge ..), ?_⟩
  filter_upwards [hd,hd'] with i hi hi'
  exact portable_merge (hi.mono (le_max_left ..)) (hi'.mono (le_max_right ..))

end Mild

private lemma wire_origin (t : HeckeWeil.T.Tariff K) (B A : Slot) :
    Portable t.scalar (Spray.origin K B A).fmt.score
      (fun x a r => (Spray.origin K B A).val x r a) 0 ∧
    Portable t.scalar (Spray.origin K B A).fmt.score
      (Spray.origin K B A).val 0 := by
  constructor
  · have p := Portable.wire_right (B := B) t (A := A) 0
      (fun a a' => if a = a' then 1 else 0)
    have e : (fun x a r => (Spray.origin K B A).val x r a) =
        (fun (x : A × B) a r => if x.2 = r then (if x.1 = a then 1 else 0) else 0) := by
      funext ⟨a,b⟩ i j
      erw [← ite_and]
      exact if_congr ((Iff.of_eq (Prod.mk.injEq ..)).trans and_comm) rfl rfl
    rw [e]
    exact p
  · have p := (Portable.wire_right (B := A) t (A := B) 0
      (fun b b' => if b = b' then 1 else 0)).center (Equiv.prodComm ..)
    have e : (Spray.origin K B A).val =
        (fun (x : A × B) r a => if x.1 = a then (if x.2 = r then 1 else 0) else 0) := by
      funext ⟨a,b⟩ i j
      erw [← ite_and]
      exact if_congr (Iff.of_eq (Prod.mk.injEq ..)) rfl rfl
    rw [e]
    exact p

variable {y : Mist c.U K B A} {b : ℝ}

lemma wires_compare (hy : y.Compare c.toAtmos b) {d : ℝ} (h : 2*b < d) :
    ∀ᶠ i in c.U,
      Portable (c.tariff i).scalar (y i).fmt.score (fun x a r => (y i).val x r a) d ∧
      Portable (c.tariff i).scalar (y i).fmt.score (y i).val d := by
  have hb : b < d/2 := by linarith
  filter_upwards [hy.2.1 _ hb, hy.2.2 _ hb] with i ⟨m,hm,f⟩ ⟨n,hn,g⟩
  obtain ⟨p,q⟩ := wire_origin (c.tariff i) B (A i)
  rw [show d = d/2+0+d/2 by ring]
  exact ⟨p.change_center (c.na i) f g (fun _ _ _ => (hm ..).symm) (fun _ _ _ => (hn ..).symm),
    q.change_center (c.na i) f g (fun _ _ _ => (hm ..).symm) (fun _ _ _ => (hn ..).symm)⟩

lemma carried_center (hc : y.Centered)
    (hp : ∀ᶠ i in c.U, Portable (c.tariff i).scalar (y i).fmt.score
      (fun x a r => (y i).val x r a) b) :
    Carried (put c y) b := by
  refine ⟨{
    center := fun i => (y i).fmt.slot
    score := fun i => (y i).fmt.score
    side := fun _ => 1
    tiny := Tiny.of_centered (.of_forall fun _ => by simp)
    data := fun i x _ => (y i).val x
  }, put_match ?_, hp.mono fun _ h => h.spectator Prod.snd⟩
  filter_upwards [hc] with i h
  apply Match.of_equiv (Equiv.prodPUnit _)
  · exact fun _ _ _ => (rel_center h ..).trans (and_iff_left trivial).symm
  · exact fun _ => (add_zero _).symm
  · exact fun _ => rfl

theorem Mild.origin (c : Canvas I K) (B : Slot) (A : Row I) :
    Mild (put c (.origin c.U K B A)) :=
  ⟨0,le_rfl,carried_center (.of_forall fun _ => supp_atom ..)
    (.of_forall fun _ => (wire_origin ..).1)⟩

theorem carried_compare (hy : y.Compare c.toAtmos b) {d : ℝ} (h : 2*b < d) :
    Carried (put c y) d :=
  carried_center hy.1 ((wires_compare hy h).mono fun _ hi => hi.1)

theorem Mild.compare (hy : y.Compare c.toAtmos b) : Mild (put c y) :=
  ⟨|2*b|+1, by positivity, carried_compare hy
    ((le_abs_self _).trans_lt (lt_add_one _))⟩

end SprayRoom
end OAI.NumberTheory.BSD.C02
