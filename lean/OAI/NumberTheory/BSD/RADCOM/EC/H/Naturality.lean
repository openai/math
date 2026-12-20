module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Exact
import OAI.NumberTheory.BSD.RADCOM.EC.H.Witness

/-! # Naturality of connecting homomorphisms -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


namespace Bundle

variable {m' p' q' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p']
  [Fintype q'] [DecidableEq q']
variable {V : Bundle X m} {P : Bundle X p} {V' : Bundle Y m'} {P' : Bundle Y p'}
variable {a : Matrix p m X.Fn} {a' : Matrix p' m' Y.Fn}
variable {ha : a ∈ V.hom P} {ha' : a' ∈ V'.hom P'}
variable {c : Matrix m' m Y.Fn} {d : Matrix p' p Y.Fn}
variable {n : ℕ}

section Family

variable {W : ι → Space A} {W' : κ → Space A}
variable {Q : ∀ i, Bundle (W i) q} {Q' : ∀ j, Bundle (W' j) q'}
variable {u : ∀ i, W i ⟶ X} {u' : ∀ j, W' j ⟶ Y}
variable {b : ∀ i, Matrix q p (W i).Fn} {b' : ∀ j, Matrix q' p' (W' j).Fn}
variable {hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i)}
variable {hb' : ∀ j, b' j ∈ (P'.pull (u' j)).hom (Q' j)}

/-- Naturality for a map from a pulled-back sequence. Each target
component on the right receives its input from one source component
(or zero). -/
lemma ChartSESFamily.natural [X.Admissible] [Y.Admissible]
    (e : ChartSESFamily ha u hb) (e' : ChartSESFamily ha' u' hb')
    (v : Y ⟶ X) (hc : c ∈ (V.pull v).hom V') (hd : d ∈ (P.pull v).hom P')
    {x : ∀ i, (Q i).H n} {x' : ∀ j, (Q' j).H n}
    (left : a' * c = d * a.map v.comap)
    (right : ∀ j, (b' j * d.map (u' j).comap = 0 ∧ x' j = 0) ∨
      ∃ (i : ι) (r : W' j ⟶ W i) (s : Matrix q' q (W' j).Fn)
          (hs : s ∈ ((Q i).pull r).hom (Q' j)),
        r ≫ u i = u' j ≫ v ∧
        b' j * d.map (u' j).comap = s * (b i).map r.comap ∧
        Hmap hs n ((Q i).Hpull r n (x i)) = x' j) :
    boundaryFamily ha' u' hb' n x' =
      Hmap hc _ (V.Hpull v _ (boundaryFamily ha u hb n x)) :=
  have := e.admissible
  have := e'.admissible
  e'.family_iff.mp ((e.family_iff.mpr rfl).map ha' hb' v hc hd left right)

lemma ChartSESFamily.natural_base [X.Admissible]
    (e : ChartSESFamily ha u hb) (φ : A →+* B)
    {a₂ : Matrix p m (X.base φ).Fn} {ha₂ : a₂ ∈ (V.base φ).hom (P.base φ)}
    {b₂ : ∀ i, Matrix q p ((W i).base φ).Fn}
    {hb₂ : ∀ i, b₂ i ∈ ((P.base φ).pull ((u i).base φ)).hom ((Q i).base φ)}
    (e₂ : ChartSESFamily ha₂ (fun i => (u i).base φ) hb₂)
    (left : a₂ = a.map (X.extend φ)) (right : ∀ i, b₂ i = (b i).map ((W i).extend φ))
    (x : ∀ i, (Q i).H n) :
    boundaryFamily ha₂ (fun i => (u i).base φ) hb₂ n
        (fun i => (Q i).Hbase φ n (x i)) =
      V.Hbase φ _ (boundaryFamily ha u hb n x) := by
  have := e.admissible
  have k := funext right
  subst a₂ b₂
  exact e₂.family_iff.mp ((e.family_iff.mpr rfl).base φ)

end Family

section Single

variable {Z' : Space A} {u : Z ⟶ X} {u' : Z' ⟶ Y}
variable {Q : Bundle Z q} {Q' : Bundle Z' q'}
variable {b : Matrix q p Z.Fn} {b' : Matrix q' p' Z'.Fn} {s : Matrix q' q Z'.Fn}
variable {hb : b ∈ (P.pull u).hom Q} {hb' : b' ∈ (P'.pull u').hom Q'}

lemma ChartSES.natural [X.Admissible] [Y.Admissible]
    (e : ChartSES ha u hb) (e' : ChartSES ha' u' hb')
    (v : Y ⟶ X) (hc : c ∈ (V.pull v).hom V') (hd : d ∈ (P.pull v).hom P')
    (r : Z' ⟶ Z) (hs : s ∈ (Q.pull r).hom Q')
    (eq : r ≫ u = u' ≫ v)
    (left : a' * c = d * a.map v.comap)
    (right : b' * d.map u'.comap = s * b.map r.comap)
    (x : Q.H n) :
    boundary ha' u' hb' n (Hmap hs n (Q.Hpull r n x)) =
      Hmap hc _ (V.Hpull v _ (boundary ha u hb n x)) :=
  e.family.natural e'.family v hc hd left (fun _ => .inr ⟨(),r,s,hs,eq,right,rfl⟩)
    (x := fun _ => x) (x' := fun _ => Hmap hs n (Q.Hpull r n x))

lemma ChartSES.natural_base [X.Admissible] (e : ChartSES ha u hb) (φ : A →+* B)
    {a₂ : Matrix p m (X.base φ).Fn} {ha₂ : a₂ ∈ (V.base φ).hom (P.base φ)}
    {b₂ : Matrix q p (Z.base φ).Fn}
    {hb₂ : b₂ ∈ ((P.base φ).pull (u.base φ)).hom (Q.base φ)}
    (e₂ : ChartSES ha₂ (u.base φ) hb₂)
    (left : a₂ = a.map (X.extend φ)) (right : b₂ = b.map (Z.extend φ)) (x : Q.H n) :
    boundary ha₂ (u.base φ) hb₂ n (Q.Hbase φ n x) =
      V.Hbase φ _ (boundary ha u hb n x) :=
  e.family.natural_base φ e₂.family left (fun _ => right) (fun _ => x)

end Single

section Delta

variable {Q : Bundle X q} {Q' : Bundle Y q'}
variable {b : Matrix q p X.Fn} {b' : Matrix q' p' Y.Fn} {s : Matrix q' q Y.Fn}
variable [X.Admissible]

lemma delta_natural [Y.Admissible]
    (ha : a ∈ V.hom P) (hb : b ∈ P.hom Q) (e : Mat.Split a b)
    (ha' : a' ∈ V'.hom P') (hb' : b' ∈ P'.hom Q') (e' : Mat.Split a' b')
    (v : Y ⟶ X) (hc : c ∈ (V.pull v).hom V') (hd : d ∈ (P.pull v).hom P')
    (hs : s ∈ (Q.pull v).hom Q')
    (left : a' * c = d * a.map v.comap)
    (right : b' * d = s * b.map v.comap)
    (x : Q.H n) :
    delta ha' hb' n (Hmap hs n (Q.Hpull v n x)) =
      Hmap hc _ (V.Hpull v _ (delta ha hb n x)) :=
  (ChartSES.of_split ha hb e).natural (.of_split ha' hb' e') v hc hd v hs rfl left right x

lemma Hpull_delta [Y.Admissible]
    (ha : a ∈ V.hom P) (hb : b ∈ P.hom Q) (e : Mat.Split a b)
    (v : Y ⟶ X) (x : Q.H n) :
    V.Hpull v _ (delta ha hb n x) =
      delta (comap_mem v ha) (comap_mem v hb) n (Q.Hpull v n x) := by
  have k := delta_natural ha hb e (comap_mem v ha) (comap_mem v hb) (e.map _) v
    (one_mem _) (one_mem _) (one_mem _)
    (by rw [Matrix.mul_one,Matrix.one_mul]) (by rw [Matrix.mul_one,Matrix.one_mul]) x
  rw [Hmap_one,Hmap_one] at k
  exact k.symm

lemma Hbase_delta (ha : a ∈ V.hom P) (hb : b ∈ P.hom Q) (e : Mat.Split a b)
    (φ : A →+* B) (x : Q.H n) :
    V.Hbase φ _ (delta ha hb n x) =
      delta (extend_mem φ ha) (extend_mem φ hb) n (Q.Hbase φ n x) :=
  ((ChartSES.of_split ha hb e).natural_base φ
    (.of_split (extend_mem φ ha) (extend_mem φ hb) (e.map _)) rfl rfl x).symm

end Delta
end Bundle

namespace Line

variable {L M : Line X} {L' M' : Line Y}
variable {s : X.Fn} {s' a b : Y.Fn}
variable {n : ℕ}

/-- The right vertical multiplier in a restriction diagram. -/
lemma comap_mem_sq {Z' : Space A} {u : Z ⟶ X} {u' : Z' ⟶ Y} {v : Y ⟶ X} {r : Z' ⟶ Z}
    (hb : b ∈ (M' - M.pull v).sects) (sq : r ≫ u = u' ≫ v) :
    u'.comap b ∈ (M'.pull u' - (M.pull u).pull r).sects := by
  change _ ∈ (M'.pull u' - M.pull (r ≫ u)).sects
  rw [sq]
  exact (comap_mem_sub u' hb : _)

variable [X.Admissible]

section Family

variable {W : ι → Space A} {W' : κ → Space A}
variable {u : ∀ i, W i ⟶ X} {u' : ∀ j, W' j ⟶ Y}

/-- Compare connecting maps for restriction to divisor families.

The ambient vertical arrows: pull along `v`, then multiply by
`a` resp. `b`. On a component `j` either the pullback of `b` is zero
(and we take `x' j = 0`), or there is a compatible map to a component
`i`, and `x' j` is given by pulling back `x i` and multiplying.
-/
lemma boundaryFamily_natural [Y.Admissible]
    (hs : s ∈ (M-L).sects) (h : DivisorFamily s u)
    (hs' : s' ∈ (M'-L').sects) (h' : DivisorFamily s' u')
    (v : Y ⟶ X) (ha : a ∈ (L' - L.pull v).sects) (hb : b ∈ (M' - M.pull v).sects)
    (left : s' * a = b * v.comap s)
    {x : ∀ i, (M.pull (u i)).H n} {x' : ∀ j, (M'.pull (u' j)).H n}
    (right : ∀ j, ((u' j).comap b = 0 ∧ x' j = 0) ∨
      ∃ (i : ι) (r : W' j ⟶ W i) (sq : r ≫ u i = u' j ≫ v),
        Hmap (comap_mem_sq hb sq) n ((M.pull (u i)).Hpull r n (x i)) = x' j) :
    boundaryFamily hs' u' n x' =
      Hmap ha _ (L.Hpull v _ (boundaryFamily hs u n x)) := by
  refine (chartSESFamily hs h).natural (chartSESFamily hs' h') v
    (bundle_hom ha : _) (bundle_hom hb : _) ?_ ?_ (x := x) (x' := x')
  · exact Matrix.ext fun _ _ => by simpa [Matrix.mul_apply] using left
  · intro j
    rw [Matrix.one_mul]
    rcases right j with ⟨hz,hx⟩ | ⟨i,r,sq,hx⟩
    · exact .inl ⟨Matrix.ext fun _ _ => hz, hx⟩
    · exact .inr ⟨i,r,_,(bundle_hom (comap_mem_sq hb sq) : _),sq,
        by rw [Mat.map_one,Matrix.mul_one]; rfl, hx⟩

lemma Hbase_boundaryFamily
    (hs : s ∈ (M-L).sects) (h : DivisorFamily s u) (φ : A →+* B)
    (h₂ : DivisorFamily (X.extend φ s) (fun i => (u i).base φ))
    (x : ∀ i, (M.pull (u i)).H n) :
    L.Hbase φ _ (boundaryFamily hs u n x) =
      boundaryFamily (extend_mem_sub φ hs) (fun i => (u i).base φ) n
        (fun i => (M.pull (u i)).Hbase φ n (x i)) :=
  ((chartSESFamily hs h).natural_base φ
    (chartSESFamily (extend_mem_sub φ hs) h₂) rfl (fun _ => (Mat.map_one _).symm) x).symm

end Family

lemma boundary_natural {Z' : Space A} [Y.Admissible]
    (hs : s ∈ (M-L).sects) {u : Z ⟶ X} (h : Divisor s u)
    (hs' : s' ∈ (M'-L').sects) {u' : Z' ⟶ Y} (h' : Divisor s' u')
    (v : Y ⟶ X) (ha : a ∈ (L' - L.pull v).sects) (hb : b ∈ (M' - M.pull v).sects)
    (left : s' * a = b * v.comap s)
    (r : Z' ⟶ Z) (sq : r ≫ u = u' ≫ v)
    (x : (M.pull u).H n) :
    boundary hs' u' n (Hmap (comap_mem_sq hb sq) n ((M.pull u).Hpull r n x)) =
      Hmap ha _ (L.Hpull v _ (boundary hs u n x)) :=
  boundaryFamily_natural hs h.family hs' h'.family v ha hb left
    (x := fun _ => x) (x' := fun _ => Hmap (comap_mem_sq hb sq) n ((M.pull u).Hpull r n x))
    (fun _ => .inr ⟨(),r,sq,rfl⟩)

lemma Hbase_boundary (hs : s ∈ (M-L).sects) {u : Z ⟶ X} (h : Divisor s u)
    (φ : A →+* B) (h₂ : Divisor (X.extend φ s) (u.base φ)) (x : (M.pull u).H n) :
    L.Hbase φ _ (boundary hs u n x) =
      boundary (extend_mem_sub φ hs) (u.base φ) n ((M.pull u).Hbase φ n x) :=
  Hbase_boundaryFamily hs h.family φ h₂.family (fun _ => x)

end Line
end OAI.NumberTheory.BSD.RADCOM.AG
