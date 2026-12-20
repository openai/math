module
public import OAI.NumberTheory.BSD.C02.Spray.Algebra
public import OAI.NumberTheory.BSD.C02.Spray.Bill
public import OAI.NumberTheory.BSD.C02.Mark.Canvas

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open scoped Classical SprayWeather Kronecker
open Filter Topology

variable {K : Type} [Field K]

namespace Spray

variable {A B C D : Slot} {w x y : Spray K B A}

lemma By.refl (x : Spray K B A) [DecidableEq x.fmt] : x.By x 1 := by
  intro i b a
  simp [Matrix.one_apply]

lemma By.mulAux {I : Type} {m : Matrix I x.fmt K} {n : Matrix x.fmt y.fmt K}
    (h : x.By y n) (i b a) :
    ∑ j, (m*n) i j * y.val j b a = ∑ j, m i j * x.val j b a := by
  simp_rw [Matrix.mul_apply, Finset.sum_mul, h _ _ _, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma By.trans {m : Matrix w.fmt x.fmt K} {n : Matrix x.fmt y.fmt K}
    (h : w.By x m) (k : x.By y n) : w.By y (m*n) :=
  fun i b a => (h ..).trans (k.mulAux (m := m) i b a).symm

lemma By.post {m : Matrix x.fmt y.fmt K}
    (h : x.By y m) (n : Matrix D A K) : (x.post n).By (y.post n) m := by
  intro i b d
  change ∑ a, n d a * x.val i b a = ∑ j, m i j * ∑ a, n d a * y.val j b a
  simp_rw [h i b, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma By.kron {x' y' : Spray K C D}
    {m : Matrix x.fmt y.fmt K} {n : Matrix x'.fmt y'.fmt K}
    (h : x.By y m) (k : x'.By y' n) : (x.kron x').By (y.kron y') (m ⊗ₖ n) := by
  intro i b a
  simp only [Spray.kron]
  rw [h i.1, k i.2, Finset.sum_mul, Format.sum_mul_slot]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

end Spray

namespace Mist

universe u
variable {I : Type u} {U : Ultrafilter I}
variable {B C : Slot} {A D : Row I}

def Dense (x : Mist U K B A) : Prop :=
  ∀ᶠ i in U, (x i).fmt.IsBox

lemma Dense.prod {x : Mist U K B A} {y : Mist U K C D}
    (hx : x.Dense) (hy : y.Dense) : (x.kron y).Dense :=
  (hx.and hy).mono fun _ h => h.1.mul h.2

@[implicit_reducible]
def expanded (x : Mist U K B A) : Mist U K B A where
  val i := (x i).expanded
  near := x.near.mono (.of_forall fun i => (x i).supp_expanded.subset)

lemma dense_expanded (x : Mist U K B A) : x.expanded.Dense :=
  .of_forall fun i => (x i).fmt.isBox_expand

/-- Witness preorder on dense tensors; smaller tensor is obtained from larger. -/
structure Wit (c : Canvas I K) (x y : Mist c.U K B A) : Prop where
  dst : x.Dense
  src : y.Dense
  get : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in c.U, ∃ m, (x i).By (y i) m ∧
    Format.bill (c.price i) (y i).fmt (x i).fmt m ≤ ↑ε

namespace Wit

variable {c : Canvas I K} {x y z : Mist c.U K B A}

lemma of_local (hx : x.Dense) (hy : y.Dense)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in c.U, ∃ m, (x i).By (y i) m ∧
      (y i).fmt.IsLocal (x i).fmt m ∧ (y i).fmt.Bounds (x i).fmt (c.tariff i).scalar m ε) :
    Wit c x y := by
  refine ⟨hx,hy,fun ε hε => ?_⟩
  filter_upwards [h ε hε, hx, hy] with i hi hx hy
  exact ⟨hi.choose, hi.choose_spec.1, Format.bill_local _ (c.na i) hy hx
    hi.choose_spec.2.1 hi.choose_spec.2.2⟩

lemma refl (hx : x.Dense) : Wit c x x :=
  of_local hx hx fun _ hε => .of_forall fun _ =>
    ⟨1,.refl _,Format.isLocal_one,Format.bounds_one.mono hε.le⟩

lemma zero (hx : x.Dense) : Wit c 0 x :=
  of_local (.of_forall fun _ => Format.isBox_one) hx fun _ _ => .of_forall fun _ =>
    ⟨0, by intro i b a; simp; rfl,
      Format.isLocal_zero,Format.bounds_zero⟩

lemma trans (h : Wit c x y) (k : Wit c y z) : Wit c x z := by
  refine ⟨h.dst,k.src,fun ε hε => ?_⟩
  filter_upwards [h.src,h.get _ (half_pos hε),k.get _ (half_pos hε)]
    with i hy ⟨m,f,b⟩ ⟨n,g,d⟩
  refine ⟨m*n,f.trans g,(Format.bill_mul _ (c.na i) hy m n).trans ?_⟩
  exact (add_le_add b d).trans_eq (by rw [← WithBot.coe_add, add_halves])

lemma kron {x' y' : Mist c.U K C D} (h : Wit c x y) (k : Wit c x' y') :
    Wit c (x.kron x') (y.kron y') := by
  refine ⟨h.dst.prod k.dst,h.src.prod k.src,fun ε hε => ?_⟩
  filter_upwards [h.get _ (half_pos hε),k.get _ (half_pos hε)]
    with i ⟨m,f,b⟩ ⟨n,g,d⟩
  refine ⟨m ⊗ₖ n,f.kron g, (Format.bill_kron _ m n).trans_le ?_⟩
  exact (add_le_add b d).trans_eq (by rw [← WithBot.coe_add, add_halves])

lemma post (h : Wit c x y) (m : ∀ i, Matrix (D i) (A i) K) :
    Wit c (x.post m) (y.post m) :=
  ⟨h.dst,h.src,fun ε hε => (h.get ε hε).mono fun _ ⟨_,f,b⟩ => ⟨_,f.post _,b⟩⟩

lemma remap (h : Wit c x y) (e : B ≃ C) :
    Wit c (x.remap e) (y.remap e) :=
  ⟨h.dst,h.src,fun ε hε => (h.get ε hε).mono fun _ ⟨m,f,b⟩ =>
    ⟨m,fun i b' => f i (e.symm b'),b⟩⟩

/-- The key additivity property. -/
lemma combine {w : Mist c.U K B A} (h : Wit c x z) (k : Wit c y z) (hw : w.Dense)
    (aux : ∀ᶠ i in c.U, ∃ m n,
      Format.bill (c.price i) (x i).fmt (w i).fmt m ≤ 0 ∧
      Format.bill (c.price i) (y i).fmt (w i).fmt n ≤ 0 ∧
      ∀ j b a, (w i).val j b a =
        (∑ l, m j l * (x i).val l b a) + ∑ l, n j l * (y i).val l b a) :
    Wit c w z := by
  refine ⟨hw,h.src,fun ε hε => ?_⟩
  let t := w.tags.union z.tags
  have err := t.width_limit.mul_const (Real.log 2)
  rw [zero_mul] at err
  filter_upwards [h.dst, k.dst, aux, h.get _ (half_pos hε), k.get _ (half_pos hε),
      err.eventually (ge_mem_nhds (half_pos hε))]
    with i hx hy ⟨m,n,b,d,f⟩ ⟨p,g,b'⟩ ⟨q,j,d'⟩ he
  refine ⟨m*p+n*q, ?_, ?_⟩
  · intro l b a
    simp_rw [Matrix.add_apply, add_mul]
    rw [Finset.sum_add_distrib, g.mulAux, j.mulAux]
    exact f ..
  · have bm := (Format.bill_mul (c.price i) (c.na i) hx m p).trans (add_le_add b b')
    have bn := (Format.bill_mul (c.price i) (c.na i) hy n q).trans (add_le_add d d')
    rw [zero_add] at bm bn
    have sz : (z i).fmt.supp ⊆ ↑(t.sites i) := by
      rw [Tags.sites_union]
      exact Set.Subset.trans (z.supp_tags i) Set.subset_union_right
    have sw : (w i).fmt.supp ⊆ ↑(t.sites i) := by
      rw [Tags.sites_union]
      exact Set.Subset.trans (w.supp_tags i) Set.subset_union_left
    refine (Format.bill_add _ (c.na i) (t.ne i) sz sw bm bn).trans ?_
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    exact (add_le_add_right he _).trans_eq (add_halves ε)

lemma post_add {x : Mist c.U K B A} (hx : x.Dense)
    {m n : ∀ i, Matrix (D i) (A i) K} {z}
    (h : Wit c (x.post m) z) (k : Wit c (x.post n) z) :
    Wit c (x.post (m+n)) z := by
  apply h.combine k hx
  filter_upwards [hx] with i hi
  have b := Format.bill_local (c.price i) (c.na i) hi hi Format.isLocal_one Format.bounds_one
  refine ⟨(1 : Matrix (x i).fmt (x i).fmt K), (1 : Matrix (x i).fmt (x i).fmt K), b, b, ?_⟩
  intro j a d
  simp [Mist.post, Spray.post, Matrix.one_apply, add_mul, Finset.sum_add_distrib]

lemma of_restrict (hx : x.Dense) (hy : y.Dense)
    (h : ∀ᶠ i in c.U, ∃ e, (x i).fmt.Emb (y i).fmt e ∧
      ∀ j, (y i).val (e j) = (x i).val j) :
    Wit c x y := by
  apply of_local hx hy
  intro ε hε
  filter_upwards [h] with i ⟨e,em,f⟩
  refine ⟨_,?_,em.isLocal_incl.transpose,(em.bounds_proj _).mono hε.le⟩
  intro j b a
  simp [f]

end Wit
end Mist

namespace Spray

variable {A B : Slot} (x : Spray K B A)

lemma expanded_embed (i : x.fmt) :
    x.expanded.val (x.fmt.embed i) = x.val i :=
  x.fmt.embed.injective.extend_apply _ _ _

lemma expanded_delta [DecidableEq x.expanded.fmt] (j b a) :
    x.expanded.val j b a =
      ∑ i, (if j = x.fmt.embed i then 1 else 0) * x.val i b a := by
  by_cases h : j ∈ Set.range x.fmt.embed
  · obtain ⟨i,rfl⟩ := h
    rw [x.expanded_embed]
    simp [x.fmt.embed.injective.eq_iff]
  · have hn i : j ≠ x.fmt.embed i := fun e => h ⟨i,e.symm⟩
    have e : x.expanded.val j = 0 := Function.extend_apply' _ _ _ h
    simp [e,hn]

end Spray

namespace Mist.Wit

universe u
variable {I : Type u} {c : Canvas I K} {A : Row I} {B : Slot}
variable {x y z : Mist c.U K B A}

lemma merge_fst (t : Tags c.U) (hx : x.Dense) (y : Mist c.U K B A) :
    Wit c x (x.merge t y).expanded :=
  of_restrict hx (dense_expanded _) <| .of_forall fun i =>
    ⟨_,(Format.emb_direct_inl _ _ _ (t.ne i)).trans (Format.emb_embed _),
      fun j => ((x.merge t y) i).expanded_embed (.inl j)⟩

lemma merge_snd (t : Tags c.U) (x : Mist c.U K B A) (hy : y.Dense) :
    Wit c y (x.merge t y).expanded :=
  of_restrict hy (dense_expanded _) <| .of_forall fun i =>
    ⟨_,(Format.emb_direct_inr _ _ _ (t.ne i)).trans (Format.emb_embed _),
      fun j => ((x.merge t y) i).expanded_embed (.inr j)⟩

/-- Merging then expanding is a join for matrix witnesses. -/
lemma of_merge (h : Wit c x z) (k : Wit c y z) (t : Tags c.U) :
    Wit c (x.merge t y).expanded z := by
  let w := x.merge t y
  apply h.combine k (dense_expanded _)
  filter_upwards [h.dst,k.dst] with i hx hy
  let e := (w i).fmt.embed
  have l : (x i).fmt.Emb (w i).expanded.fmt (fun j => e (.inl j)) :=
    (Format.emb_direct_inl ..).trans (Format.emb_embed _)
  have r : (y i).fmt.Emb (w i).expanded.fmt (fun j => e (.inr j)) :=
    (Format.emb_direct_inr ..).trans (Format.emb_embed _)
  have box : (w i).expanded.fmt.IsBox := Format.isBox_expand _
  refine ⟨_,_,Format.bill_local _ (c.na i) hx box l.isLocal_incl (l.bounds_incl _),
    Format.bill_local _ (c.na i) hy box r.isLocal_incl (r.bounds_incl _), ?_⟩
  intro j b a
  exact ((w i).expanded_delta ..).trans (Fintype.sum_sum_type _)

end Mist.Wit

end OAI.NumberTheory.BSD.C02
