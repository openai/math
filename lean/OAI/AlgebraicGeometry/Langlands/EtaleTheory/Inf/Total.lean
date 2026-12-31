module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Complex
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix.Extra

/-!
# Mixed bicomplex and the arrow from the infinitesimal complex
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

namespace Basin
variable (P : Basin)

@[instance_reducible]
def piece (i : ℕ) : Ab := .of (ULift (P.bit i))

def val (i) : P.piece i →+ P.FormsQ :=
  AddMonoidHom.mk' (fun x ↦ x.down.val) (fun _ _ ↦ rfl)

lemma graded {i} (x) : P.val i x ∈ P.bit i := x.down.property

lemma val_inj (i) : Function.Injective (P.val i) :=
  Subtype.val_injective.comp ULift.down_injective

def put {i z} (h : z ∈ P.bit i) : P.piece i := ⟨⟨z,h⟩⟩

def build {A : Ab} {i} (f : A →+ P.FormsQ) (h : ∀ x, f x ∈ P.bit i) :
    A →+ P.piece i :=
  AddMonoidHom.mk' (fun x ↦ P.put (h x)) (fun x y ↦ P.val_inj i (map_add f x y))

@[instance_reducible]
def cx : Cx where
  X := P.piece
  d i := P.build (P.slope.comp (P.val i)) (fun x ↦ slope_bit (P.graded x))
  d_d _ _ := P.val_inj _ (P.slope_slope _)

lemma val_d (i x) : P.val _ (P.cx.d i x) = P.slope (P.val i x) := rfl

def pair : P.cx.Pair P.cx P.cx where
  cup {i j k} e :=
    bi (fun x y ↦ P.put (z := P.val i x * P.val j y)
      (e ▸ bit_mul (P.graded x) (P.graded y)))
      (fun x y z ↦ P.val_inj _ (add_mul (P.val i x) (P.val i y) (P.val j z)))
      (fun x y z ↦ P.val_inj _ (mul_add (P.val i x) (P.val j y) (P.val j z)))
  d_cup {i j k} e x y := by
    apply P.val_inj
    rw [map_add,map_zsmul]
    exact slope_mul (P.graded x) (P.val j y)

lemma val_cup {i j k} (e : i+j=k) (x y) :
    P.val k (P.pair.cup e x y) = P.val i x * P.val j y := rfl

variable {P} {Q : Basin}
def Tangent.step (t : Tangent P Q) (i) : P.piece i →+ Q.piece i :=
  Q.build (t.map.toAddMonoidHom.comp (P.val i)) (fun x ↦ t.map_bit (P.graded x))

namespace Hom
variable (t : Hom P Q)

def chain : P.cx.Hom Q.cx where
  f := t.tangent.step
  comm i x := Q.val_inj _ (t.map_slope (P.val i x)).symm

lemma val (i x) : Q.val i (t.chain.f i x) = t.map (P.val i x) := rfl

lemma comm : P.pair.Comm Q.pair t.chain t.chain t.chain := by
  intro i j k _ x y
  apply Q.val_inj
  rw [val,val_cup,val_cup,val,val,map_mul]

end Hom
end Basin

namespace Mix

variable {R A : Type} [CommRing R] [CommRing A]
  (d : ℕ) (x : R →+* A)

abbrev stage (n : ℕ) := tube d x (Fin n)

lemma face_face {I J K : Type} (f : J → K) (g : I → J) (z) :
    (face d x f).map ((face d x g).map z) = (face d x (f ∘ g)).map z :=
  DFunLike.congr_fun
    (move_comp x x (.id A) (fun _ ↦ rfl) g (le_refl d)
      x (.id A) (fun _ ↦ rfl) f le_rfl) z

@[instance_reducible]
def cos : CoCx where
  c n := (stage d x n).cx
  map α := (face d x α).chain
  map_id n j z := by
    apply (stage d x n).val_inj
    exact DFunLike.congr_fun (move_id (I:=Fin n) (d:=d) x) ((stage d x n).val j z)
  map_comp α β j z :=
    (stage d x _).val_inj _ (face_face d x α β ((stage d x _).val j z)).symm

abbrev double := (cos d x).bix

@[instance_reducible]
def cx := (cos d x).total

def pairCos : (cos d x).Pair (cos d x) (cos d x) where
  pair n := (stage d x n).pair
  natural α := (face d x α).comm

def pair : (cx d x).Pair (cx d x) (cx d x) := (pairCos d x).total

def omitFirst (n : ℕ) : Fin (n+1) → Option (Fin n) := Fin.cases none some

def extra (j) : ((cos d x).row j).Extra where
  h n := (reset d x (omitFirst n)).step j
  left n z := by
    apply (stage d x n).val_inj
    exact DFunLike.congr_fun
      (reset_face d x (omitFirst n) (Δ.id n).skip (by simp [omitFirst]))
      ((stage d x n).val j z)
  natural {m n} α z := by
    apply (stage d x n).val_inj
    exact DFunLike.congr_fun
      (reset_naturality d x (omitFirst m) (omitFirst n) α.take α (by
        intro i; cases i using Fin.cases <;> simp [omitFirst]))
      ((stage d x (m+1)).val j z)

lemma qi_aug : (cos d x).aug.QI :=
  (cos d x).aug_qi (fun j ↦ (extra d x j).qi)

abbrev source := box 0 (d+1) x

def bases (i) : (source d x).X i →+ ((cos d x).c (i+1)).X 0 :=
  (stage d x _).build
    ((stage d x _).base.toAddMonoidHom.comp (entry 0 (d+1) x i).toAddMonoidHom)
    (fun _ ↦ (stage d x _).c_bit _)

lemma val_bases (i z) : (stage d x (i+1)).val 0 (bases d x i z) =
    (stage d x (i+1)).base (entry 0 (d+1) x i z) := rfl

lemma face_base {I J : Type} (g : I → J) (b) :
    (face d x g).map ((tube d x I).base b) =
      (tube d x J).base (Env.face 0 (d+1) x g b) :=
  move_base x x (.id A) (fun _ ↦ rfl) g le_rfl _

def borders : Bix.Augment (source d x) (double d x).flip where
  map := {
    f := bases d x
    comm i z := by
      apply (stage d x (i+2)).val_inj
      rw [val_bases,entry_d,map_sum]
      change (stage d x (i+2)).val 0 (((cos d x).row 0).alt (i+1) _) = _
      rw [CoAb.alt_apply,map_sum]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [map_zsmul,map_zsmul]
      exact congrArg (sgn j • ·) (face_base d x (Δ.δ (i+1) j) (entry _ _ _ _ z)) }
  d i z := by
    apply (stage d x (i+1)).val_inj
    rw [map_zero]
    change (stage d x _).slope ((stage d x _).base (entry _ _ _ _ z)) = 0
    exact (stage d x _).slope_const _

def left : (source d x).Hom (cx d x) :=
  (double d x).flip.swap.comp (borders d x).total

lemma left_f (i z) :
    (left d x).f i z = (double d x).single (Nat.add_zero _) (bases d x i z) := by
  change (double d x).flip.swapX i ((borders d x).total.f i z) = _
  rw [Bix.Augment.total_f,Bix.swapX_single,zero_mul,sgn_zero,one_smul]
  rfl

lemma bases_cup {i j k} (e : i+j=k) (z w) :
    bases d x k ((mulbox 0 (d+1) x).cup e z w) =
      ((pairCos d x).bix.col e).cup rfl (bases d x i z) (bases d x j w) := by
  apply (stage d x (k+1)).val_inj
  rw [val_bases,entry_cup,map_mul]
  let g : Δ (i+1) (k+1) := .front (by omega)
  let h : Δ (j+1) (k+1) := .back (by omega)
  exact congrArg₂ (· * ·)
    (face_base d x g (entry _ _ _ _ z)).symm
    (face_base d x h (entry _ _ _ _ w)).symm

lemma left_pair :
    (mulbox 0 (d+1) x).Comm (pair d x) (left d x) (left d x) (left d x) := by
  intro i j k e z w
  rw [left_f,left_f,left_f,bases_cup]
  change _ = (pairCos d x).bix.total.cup e _ _
  rw [Bix.Pair.total_single _ e _ _ e rfl,zero_mul,sgn_zero,one_smul]

lemma qi_left (h : ∀ i, (stage d x (i+1)).Poincare) : (left d x).QI := by
  refine (double d x).flip.swap_qi.comp ((borders d x).total_qi (fun i ↦ ?_))
  let P := stage d x (i+1)
  have closed {j z} (e : P.cx.d j z = 0) :
      P.slope (P.val j z) = 0 := by rw [← P.val_d,e,map_zero]
  apply Cx.qi_augment
  · change Function.Injective (bases d x i)
    intro z w e
    exact (entry 0 (d+1) x i).injective
      ((h i).injective (by rw [← val_bases,← val_bases,e]))
  · intro z hz
    obtain ⟨b,hb⟩ := (h i).closed _ (P.graded z) (closed hz)
    obtain ⟨w,rfl⟩ := (entry 0 (d+1) x i).surjective b
    change ∃ w, bases d x i w = z
    exact ⟨w,P.val_inj 0 ((val_bases ..).trans hb)⟩
  · intro j z hz
    obtain ⟨w,hw,e⟩ := (h i).exact j _ (P.graded z) (closed hz)
    change ∃ y, P.cx.d j y = z
    exact ⟨P.put hw,P.val_inj _ ((P.val_d ..).trans e)⟩

end Mix
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
