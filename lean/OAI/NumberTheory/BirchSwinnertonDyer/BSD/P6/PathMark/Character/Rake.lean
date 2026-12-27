module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Cross

/-!
# Vertical differential with integral coefficients

Lift the differential back to integral words (`rake` below);
characterized by compatibility with the rational differential.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark.Character

open BSD.Plate Paint Function

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']

variable {A : Type*}

/-- Embedding of words into rational chains. -/
def rice : Word A →+ Free A where
  toFun w := Finsupp.ofSupportFinite (fun a => (w.coeff a : ℚ)) <|
    w.finite_support.subset <| fun _ h h0 => h (by simp [h0])
  map_add' w v := by ext; simp
  map_zero' := by ext; simp

lemma rice_apply (w : Word A) (a) : rice w a = (w.coeff a : ℚ) := rfl

lemma rice_inj : Injective (rice (A := A)) :=
  fun _ _ h => Word.coeff_ext fun a => by
    simpa [rice_apply] using DFunLike.congr_fun h a

@[simp] lemma rice_single (a : A) : rice (Word.single a) = dot a := by
  classical
  ext
  simp [rice_apply, Word.coeff_single,dot,Finsupp.single_apply, eq_comm]


lemma at_rice {d : ℤ} {w : Word (Tile C)} :
    At d (rice w) ↔ w.All (fun t => (t.n : ℤ) = d) := by
  simp [at_iff,Word.all_iff,rice_apply,Word.support]

lemma exists_rice (x : Free A) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ w, rice w = n • x := by
  induction x using Free.ind with
  | atom a => exact ⟨1, one_ne_zero, Word.single a, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨n,hn,w,hw⟩ := hx
    obtain ⟨m,hm,v,hv⟩ := hy
    refine ⟨m*n, mul_ne_zero hm hn, m • w + n • v, ?_⟩
    simp [hw,hv,mul_smul,smul_comm m n]
  | smul c x hx =>
    obtain ⟨n,hn,w,hw⟩ := hx
    refine ⟨n*c.den, mul_ne_zero hn (by exact_mod_cast c.den_ne_zero), c.num • w, ?_⟩
    rw [map_zsmul,hw,mul_smul,smul_comm c.num n]
    simp_rw [← Int.cast_smul_eq_zsmul ℚ]
    rw [← mul_smul, ← mul_smul, ← mul_smul]
    simp [mul_assoc, Rat.den_mul_eq_num]


lemma sg_cast (i : ℤ) : (Dia.sg i : ℚ) = crimp i := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n h =>
    rw [Dia.sg_add, crimp_add, Int.cast_mul,h]
    simp [crimp]
  | pred n h =>
    rw [sub_eq_add_neg, Dia.sg_add, crimp_add, Int.cast_mul,h]
    simp [crimp]

lemma rice_push (w : Word (Tile C)) (F : C ⥤ C') :
    rice (w.map (Tile.push F)) = push F (rice w) := by
  induction w using Word.induction_on <;> simp [*]

lemma rice_cross (w : Word (Tile C)) (v : Word (Tile C')) :
    rice (w.bind (fun t => v.map t.cross)) = cross (rice w) (rice v) := by
  induction w using Word.induction_on with
  | single t =>
    induction v using Word.induction_on <;> simp_all
  | _ => simp [*]

lemma rice_cross_left (w : Word (Tile C)) (u : Tile C') :
    rice (w.map (fun t => t.cross u)) = cross (rice w) (dot u) := by
  simpa using rice_cross w (Word.single u)

lemma rice_cross_right (t : Tile C) (v : Word (Tile C')) :
    rice (v.map t.cross) = cross (dot t) (rice v) := by
  simpa using rice_cross (Word.single t) v

lemma rice_aug (w : Word (Tile C)) :
    aug (rice w) = ((w.run (fun _ => 1) : ℤ) : ℚ) := by
  induction w using Word.induction_on <;> simp [*]

/-- Integral differential of a tile. -/
def rake : Tile C → Word (Tile C)
  | ⟨0,_⟩ => 0
  | ⟨n+1,p⟩ => ∑ i : Fin (n+1), Dia.sg i.val •
      (Word.single ⟨n,pin i 1 ⋙ p⟩ - Word.single ⟨n,pin i 0 ⋙ p⟩)

lemma rice_rake (t : Tile C) : rice (rake t) = bd (dot t) := by
  obtain ⟨_|n,p⟩ := t
  · simpa [rake,dab] using (bd_vertex p).symm
  rw [rake,map_sum, ← dab, bd_dab]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_sub,rice_single,rice_single, ← Int.cast_smul_eq_zsmul ℚ,
    sg_cast,crimp_nat]
  rfl

lemma rice_bind (w : Word (Tile C)) :
    rice (w.bind rake) = bd (rice w) := by
  induction w using Word.induction_on <;> simp [*, rice_rake]

lemma rake_deg (t : Tile C) : (rake t).All (fun x => (x.n : ℤ) = (t.n : ℤ) - 1) := by
  rw [← at_rice,rice_rake]
  exact (at_dab t.p).bd

lemma rake_rake (t : Tile C) : (rake t).bind rake = 0 := by
  apply rice_inj
  rw [rice_bind,rice_rake,bd_bd,map_zero]

lemma rake_aug (t : Tile C) : (rake t).run (fun _ => (1 : ℤ)) = 0 := by
  have h := rice_aug (rake t)
  rw [rice_rake, aug_bd] at h
  exact_mod_cast h.symm

lemma rake_push (t : Tile C) (F : C ⥤ C') :
    rake (t.push F) = (rake t).map (Tile.push F) := by
  apply rice_inj
  rw [rice_push,rice_rake,rice_rake,push_bd,push_dot]

lemma rake_cross (t : Tile C) (u : Tile C') :
    rake (t.cross u) =
      (rake t).map (·.cross u) + Dia.sg t.n • (rake u).map t.cross := by
  apply rice_inj
  have h : At t.n (dot t) := at_dab t.p
  rw [map_add,map_zsmul,rice_cross_left,rice_cross_right,rice_rake,rice_rake,rice_rake,
    ← Int.cast_smul_eq_zsmul ℚ, sg_cast, ← cross_dot,bd_cross h]

/-! ### The sign for insertion -/

/-- The sign `(-1)^(d choose 2)`. -/
def hook (d : ℤ) := Dia.sg (d*(d-1)/2)

lemma hook_zero : hook 0 = 1 := Dia.sg_zero
lemma hook_one : hook 1 = 1 := Dia.sg_zero
lemma hook_self (d) : hook d * hook d = 1 := Dia.sg_mul_self _

private lemma even_aux (d : ℤ) : Even (d*(d-1)) := by
  rw [Int.even_mul]
  simp [Int.even_or_odd]

lemma hook_add (d e) : hook (d+e) = Dia.sg (e*d) * (hook d * hook e) := by
  obtain ⟨v,hv⟩ := even_aux d
  obtain ⟨w,hw⟩ := even_aux e
  unfold hook
  rw [← Dia.sg_add, ← Dia.sg_add]
  have : (d+e)*(d+e-1) = d*(d-1)+e*(e-1)+2*(e*d) := by ring
  congr 1
  omega

end BSD.P6.PathMark.Character

end OAI.NumberTheory.BirchSwinnertonDyer
