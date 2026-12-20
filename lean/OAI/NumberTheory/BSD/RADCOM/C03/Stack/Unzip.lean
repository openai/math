module
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Ops
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Ten
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip

/-!
# Rearranging products of bundles

`isom_unzipTen`: canonical shuffle of products as a bundle isomorphism.
`stable_tensors_unzip`: stable decomposition of a product of bundles
given decompositions which factor on parts but needn't factor on the total.

Used in C11 to carry cellwise shifts on a pad from a letter to words.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} [W.Strict]

theorem Form.isom_interchange
    {A B C D : W.C.Ob} {a b c d : W.G.Ob}
    (ha : W.Form A a) (hb : W.Form B b) (hc : W.Form C c) (hd : W.Form D d) :
    W.Isom ((A*B)*(C*D)) ((A*C)*(B*D)) (Ob.interchange a b c d) := by
  unfold Ob.interchange
  simpa only [mul_assoc] using
    (ha.isom_id.mul (hb.isom_swap hc)).mul hd.isom_id

section
variable {I : Type*} {A B : I → W.C.Ob} {X Y : I → W.G.Ob}

theorem isom_unzipWord {l : List I}
    (h : ∀ i ∈ l, W.Form (A i) (X i))
    (k : ∀ i ∈ l, W.Form (B i) (Y i)) :
    W.Isom (l.ten fun i => A i * B i) (l.ten A * l.ten B) (Ob.unzipWord l X Y) := by
  induction l with
  | nil =>
    simp only [List.ten_nil, Ob.unzipWord_nil, mul_one]
    exact W.isom_one
  | cons i l ih =>
    rw [Ob.unzipWord_cons, List.ten_cons, List.ten_cons, List.ten_cons]
    have h₁ := h i List.mem_cons_self
    have k₁ := k i List.mem_cons_self
    have h₂ := fun j hj => h j (.tail _ hj)
    have k₂ := fun j hj => k j (.tail _ hj)
    exact (h₁.isom_interchange k₁ (W.form_list_ten h₂) (W.form_list_ten k₂)).comp
      ((h₁.mul k₁).isom_id.mul (ih h₂ k₂))

theorem isom_unzipTen {s : Finset I}
    (h : ∀ i ∈ s, W.Form (A i) (X i))
    (k : ∀ i ∈ s, W.Form (B i) (Y i)) :
    W.Isom (s.ten fun i => A i * B i) (s.ten A * s.ten B) (Ob.unzipTen s X Y) :=
  isom_unzipWord (l := s.toList)
    (fun i hi => h i (Finset.mem_toList.mp hi))
    (fun i hi => k i (Finset.mem_toList.mp hi))

theorem isom_unzipTen_univ [Fintype I]
    (h : ∀ i, W.Form (A i) (X i))
    (k : ∀ i, W.Form (B i) (Y i)) :
    W.Isom (Finset.univ.ten fun i => A i * B i) (Finset.univ.ten A * Finset.univ.ten B)
      (Ob.unzipTen Finset.univ X Y) :=
  isom_unzipTen (fun i _ => h i) (fun i _ => k i)

end

omit [W.Strict] in
/-- Transfer integrality across bundle isomorphisms. -/
theorem Integral.transfer {A B C D : W.C.Ob} {f g r t : W.G.Arr}
    (h : W.Integral A B f) (hr : W.Isom A C r) (ht : W.Isom B D t)
    (m : r.tgt = g.src) (e : t ⊚ f = g ⊚ r) :
    W.Integral C D g := by
  have k := (ht.toIntegral.comp h).comp hr.inv.toIntegral
  rwₒ [e, Arr.comp_assoc, hr.iso.comp_inv, Arr.comp_id] at k
  exact k

section

variable {I : Type} [Fintype I] {γ : I → Type*} [∀ i, Finite (γ i)]
variable {s : ∀ i, W.G.Stack (γ i)} {X : I → W.G.Ob}
variable {a b : ∀ i, γ i → W.C.Ob} {M : I → W.C.Ob}

/-- If each bundle `M i` decomposes as a stack with parts `a i j * b i j`,
then the product decomposes over tuples `p`, with parts the product of
the corresponding `a` bundles times the product of the `b` bundles.

Here at position i the generic fibers for `a` are common (`X i`),
and the generic stack is obtained by tensoring stack `s i` with
`X i` on the left. We take the product bundle transported along
the canonical shuffle of the X factors to the front. On the generic
fiber this yields the product stack tensored on the left by
the product of X.
-/
theorem stable_tensors_unzip
    (ha : ∀ i j, W.Form (a i j) (X i))
    (hb : ∀ i j, W.Form (b i j) ((s i).part j))
    (h : ∀ i, W.Stable ((s i).tensorLeft (X i)) (fun j => a i j * b i j) (M i)) :
    W.Stable ((Stack.tensors s).tensorLeft (Finset.univ.ten X))
      (fun p =>
        (Finset.univ.ten fun i => a i (p i)) *
          (Finset.univ.ten fun i => b i (p i)))
      (W.transport (Finset.univ.ten M)
        (Ob.unzipTen Finset.univ X (fun i => (s i).total))) := by
  have v := W.stable_tensors h
  have μ := Ob.unzipTen_on Finset.univ X (fun i => (s i).total)
  have ht := v.toForm.transport_isom μ.src (Ob.iso_unzipTen ..)
  have hp (p : ∀ i, γ i) :=
    isom_unzipTen_univ (fun i => ha i (p i)) (fun i => hb i (p i))
  let t := (Stack.tensors s).tensorLeft (Finset.univ.ten X)
  refine ⟨ht.form_right μ.tgt, ?_, ?_, ?_⟩
  · exact fun p => (hp p).form_right (Ob.tgt_unzipTen ..)
  · intro p
    refine (v.inc p).transfer (hp p) ht
      ((Ob.tgt_unzipTen ..).trans (t.inc_on p).src.symm) ?_
    rw [Stack.tensorLeft_inc, Ob.id_ten]
    exact Ob.unzipTen_nat_on (f := fun i => (X i).id)
      (fun i _ => by wt) (fun i _ => (s i).inc_on _)
  · intro p
    refine (v.pr p).transfer ht (hp p)
      (μ.tgt.trans (t.pr_on p).src.symm) ?_
    rw [Stack.tensorLeft_pr, Ob.id_ten]
    exact Ob.unzipTen_nat_on (f := fun i => (X i).id)
      (fun i _ => by wt) (fun i _ => (s i).pr_on _)

end

end OAI.NumberTheory.BSD.RADCOM.Coh
