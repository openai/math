module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Basis

/-! # Word bases

The phase basis for a cutoff, the matrix expressing the chosen lattice
basis in étale coordinates. For positive letters this is `MatRep.phaseEt`
of the primary coefficient; negative letters use the dual basis. A word
uses tensor products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Common.Hodge Disk P3 _root_.MeasureTheory MeasureTheory SimpleFunc

variable {L M I J : Type}

namespace WW

section
variable {R S : Type} [CommRing R] [CommRing S]

def actIso (D : (a : Letter) → L → MIso a.ι a.ι R) (x : WW L) : MIso x.ι x.ι R :=
  .ofUnit (x.actUnit fun a l => (D a l).toUnit)

variable (D E : (a : Letter) → L → MIso a.ι a.ι R) (x y : WW L)

lemma val_actIso : (x.actIso D).val = x.act (fun a l => (D a l).val) := rfl
lemma inv_actIso : (x.actIso D).inv = x.act (fun a l => (D a l).inv) := rfl
lemma map_actIso (φ : R →+* S) : (x.actIso D).map φ = x.actIso (fun a l => (D a l).map φ) :=
  MIso.ext (by rw [MIso.val_map, val_actIso, val_actIso, map_act]; rfl)
lemma actIso_muls : x.actIso (fun a l => D a l * E a l) = x.actIso D * x.actIso E :=
  MIso.ext (act_muls ..)
lemma dual_actIso : (x.actIso D).dual = x.actIso (fun a l => (D a l).dual) :=
  MIso.ext (transpose_act ..)

@[simp] lemma actIso_base (s : Shape) : (base s).actIso D = 1 := rfl
@[simp] lemma actIso_one : (1 : WW L).actIso D = 1 := rfl
@[simp] lemma actIso_atom (a : Letter) (l : L) : (atom a l).actIso D = D a l := rfl
@[simp] lemma actIso_mul : (x * y).actIso D = (x.actIso D).tensor (y.actIso D) := rfl

@[simp] lemma actIso_ones : x.actIso (fun _ _ => (1 : MIso _ _ R)) = 1 :=
  MIso.ext (act_ones ..)
@[simp] lemma actIso_dual : x.dual.actIso D = x.actIso (fun a => D a.dual) :=
  MIso.ext (act_dual ..)
@[simp] lemma actIso_map (x : WW M) (f : M → L) :
    (x.map f).actIso D = x.actIso (fun a m => D a (f m)) :=
  MIso.ext (act_map ..)

variable {D E x}
lemma actIso_congr (h : x.All (fun a l => D a l = E a l)) : x.actIso D = x.actIso E :=
  MIso.ext (act_congr (h.imp (fun _ _ => congrArg MIso.val)))

end
end WW

namespace Letter

def diskBasis (a : Letter) (p : Nat.Primes) (j : ℤ) : MIso a.ι a.ι (Mer p) :=
  let B := (a.prim.obj.localRep p).frame j
  if a.neg then B.dual else B

def phaseEt (a : Letter) (p : Nat.Primes) (n : ℕ) (c : ℝ) :
    MIso a.ι a.ι (SimpleFunc (Phase p) (WLoc p n)) :=
  let B := (a.prim.obj.matRep p).phaseEt n c
  if a.neg then B.dual else B

variable (A : Primary) (a : Letter) (p : Nat.Primes) (n : ℕ) (c : ℝ) (j : ℤ)

lemma diskBasis_plus :
    (plus A).diskBasis p j = (A.obj.localRep p).frame j := rfl
lemma diskBasis_minus :
    (minus A).diskBasis p j = ((A.obj.localRep p).frame j).dual := rfl
@[simp] lemma diskBasis_dual : a.dual.diskBasis p j = (a.diskBasis p j).dual := by
  rcases a with ⟨_, _|_⟩ <;> rfl

lemma phi_diskBasis (i : ℤ) :
    (a.diskBasis p j).map (Mer.phi p i) = a.diskBasis p (j+i) := by
  simp only [diskBasis]
  split
  · rw [MIso.map_dual, MatRep.map_phi_frame]
  · rw [MatRep.map_phi_frame]

lemma phaseEt_plus :
    (plus A).phaseEt p n c = (A.obj.matRep p).phaseEt n c := rfl
lemma phaseEt_minus :
    (minus A).phaseEt p n c = ((A.obj.matRep p).phaseEt n c).dual := rfl
@[simp] lemma phaseEt_dual : a.dual.phaseEt p n c = (a.phaseEt p n c).dual := by
  rcases a with ⟨_, _|_⟩ <;> rfl

lemma phaseEt_reduce {m} (h : m ≤ n) :
    (a.phaseEt p n c).map (mapRingHom (WLoc.reduce h)) = a.phaseEt p m c := by
  simp only [phaseEt]
  split
  · rw [MIso.map_dual, MatRep.phaseEt_reduce]
  · rw [MatRep.phaseEt_reduce]

lemma phaseEt_eval (q : Phase p) :
    (a.phaseEt p n c).map (evalRingHom q) =
      ((a.coeff.matRep p).actIso q.rep.g).map (algebraMap _ (WLoc p n)) *
        (a.diskBasis p (freq p c q)).map (Mer.toWLoc p n) := by
  rcases a with ⟨T, _|_⟩
  · exact MatRep.phaseEt_eval ..
  · rw [show Letter.mk T true = minus T from rfl, phaseEt_minus, MIso.map_dual,
      MatRep.phaseEt_eval, MIso.dual_mul, diskBasis_minus]
    have h : (((minus T).coeff.matRep p).actIso q.rep.g) =
        ((T.obj.matRep p).actIso q.rep.g).dual := MIso.ext (Coeff.dual_act ..)
    rw [h]
    rfl

end Letter

namespace WW

def diskBasis (x : WW L) (p) (j : L → ℤ) : MIso x.ι x.ι (Mer p) :=
  x.actIso fun a l => a.diskBasis p (j l)

def phaseEt (x : WW L) (p) (n) (c : L → ℝ) :
    MIso x.ι x.ι (SimpleFunc (Phase p) (WLoc p n)) :=
  x.actIso fun a l => a.phaseEt p n (c l)

variable (x y : WW L) (p : Nat.Primes) (n : ℕ) (c : L → ℝ) (j : L → ℤ)

lemma phaseEt_eval (q : Phase p) :
    (x.phaseEt p n c).map (evalRingHom q) =
      ((x.coeff.matRep p).actIso q.rep.g).map (algebraMap _ (WLoc p n)) *
        (x.diskBasis p fun l => freq p (c l) q).map (Mer.toWLoc p n) := by
  rw [phaseEt, map_actIso]
  simp only [Letter.phaseEt_eval]
  rw [actIso_muls, ← map_actIso, ← map_actIso]
  rfl

@[simp] lemma diskBasis_base (s : Shape) : (base s).diskBasis p j = 1 := rfl
@[simp] lemma diskBasis_one : (1 : WW L).diskBasis p j = 1 := rfl
@[simp] lemma diskBasis_atom (a : Letter) (l : L) :
    (atom a l).diskBasis p j = a.diskBasis p (j l) := rfl
@[simp] lemma diskBasis_mul :
    (x * y).diskBasis p j = (x.diskBasis p j).tensor (y.diskBasis p j) := rfl
@[simp] lemma diskBasis_dual :
    x.dual.diskBasis p j = (x.diskBasis p j).dual := by simp [diskBasis, dual_actIso]
@[simp] lemma diskBasis_map (x : WW M) (f : M → L) :
    (x.map f).diskBasis p j = x.diskBasis p (fun m => j (f m)) :=
  actIso_map ..

@[simp] lemma phaseEt_base (s : Shape) : (base s).phaseEt p n c = 1 := rfl
@[simp] lemma phaseEt_one : (1 : WW L).phaseEt p n c = 1 := rfl
@[simp] lemma phaseEt_atom (a : Letter) (l : L) :
    (atom a l).phaseEt p n c = a.phaseEt p n (c l) := rfl
@[simp] lemma phaseEt_mul :
    (x * y).phaseEt p n c = (x.phaseEt p n c).tensor (y.phaseEt p n c) := rfl
@[simp] lemma phaseEt_dual :
    x.dual.phaseEt p n c = (x.phaseEt p n c).dual := by simp [phaseEt, dual_actIso]
@[simp] lemma phaseEt_map (x : WW M) (f : M → L) :
    (x.map f).phaseEt p n c = x.phaseEt p n (fun m => c (f m)) :=
  actIso_map ..

lemma phi_diskBasis (i : ℤ) :
    (x.diskBasis p j).map (Mer.phi p i) = x.diskBasis p (fun l => j l + i) := by
  simp only [diskBasis, map_actIso, Letter.phi_diskBasis]

lemma phaseEt_reduce {m} (h : m ≤ n) :
    (x.phaseEt p n c).map (mapRingHom (WLoc.reduce h)) = x.phaseEt p m c := by
  simp only [phaseEt, map_actIso, Letter.phaseEt_reduce]

open Classical in
def phaseAxis (x : Wrd I) (p) (n) (i : I) :
    MIso x.ι x.ι (SimpleFunc (Phase p) (WLoc p n)) :=
  x.actIso fun a t => if i = t.1 then a.phaseEt p n t.2 else 1

variable (i : I) (x y : Wrd I)

@[simp] lemma phaseAxis_base (s : Shape) : (base s).phaseAxis p n i = 1 := rfl
@[simp] lemma phaseAxis_one : (1 : Wrd I).phaseAxis p n i = 1 := rfl
@[simp] lemma phaseAxis_mul :
    (x * y).phaseAxis p n i = (x.phaseAxis p n i).tensor (y.phaseAxis p n i) := rfl

lemma phaseAxis_of_not_mem (hi : i ∉ x.axes) : x.phaseAxis p n i = 1 := by
  refine (actIso_congr ?_).trans (actIso_ones x)
  refine ((x.axes_subset _).mp Set.Subset.rfl).imp fun a t ht => _root_.ite_eq_right ?_
  rintro rfl
  exact hi ht

lemma phaseAxis_unary (h : x.axes ⊆ {i}) :
    x.phaseAxis p n i = x.phaseEt p n Prod.snd :=
  actIso_congr (((x.axes_subset _).mp h).imp fun _ _ ht => _root_.ite_eq_left (Eq.symm ht))

@[simp] lemma phaseAxis_ins (a : Letter) (r : ℝ) :
    (Wrd.ins a i r).phaseAxis p n i = a.phaseEt p n r :=
  _root_.ite_eq_left rfl

@[simp] lemma phaseAxis_dual :
    x.dual.phaseAxis p n i = (x.phaseAxis p n i).dual := by
  rw [phaseAxis, actIso_dual, phaseAxis, dual_actIso]
  refine actIso_congr (fun a t _ => ?_)
  dsimp only
  split
  · exact Letter.phaseEt_dual ..
  · exact MIso.dual_one.symm

lemma phaseAxis_reduce {m} (h : m ≤ n) :
    (x.phaseAxis p n i).map (mapRingHom (WLoc.reduce h)) = x.phaseAxis p m i := by
  rw [phaseAxis, map_actIso, phaseAxis]
  refine actIso_congr (fun a t _ => ?_)
  dsimp only
  split
  · exact Letter.phaseEt_reduce _ _ _ _ h
  · exact MIso.map_one _

lemma phaseAxis_reaxis {f : I → J} (hf : Function.Injective f) :
    (x.reaxis f).phaseAxis p n (f i) = x.phaseAxis p n i := by
  unfold reaxis; rw [phaseAxis, actIso_map, phaseAxis]
  refine actIso_congr (fun a t _ => ?_)
  dsimp only
  split
  · rename_i h; rw [_root_.ite_eq_left (hf h)]; rfl
  · rename_i h; rw [_root_.ite_eq_right (h.imp (congrArg f))]

@[simp] lemma phaseAxis_focus (u : WW L) (r : ℝ) :
    (u.focus i r).phaseAxis p n i = u.phaseEt p n (fun _ => r) := by
  simp [phaseAxis, focus, phaseEt]

end WW
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
