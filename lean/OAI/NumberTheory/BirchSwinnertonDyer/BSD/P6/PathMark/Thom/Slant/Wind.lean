module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant.Detector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.API

/-!
# Reading a shifted arrow
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant

open Plate Dia CategoryTheory

open scoped Classical

open Common Function Crown

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (x : R →+* Qbar)
variable {D E : Dia (VI R)} {d n t : ℤ}

open Hang

abbrev Shift (D E : Dia (VI R)) (s : ℤ) :=
  (D.map (VI.plus s.toNat)).Hom E (2*s)

variable {s : ℤ} (hs : 0 ≤ s) (n)

def pull (f : Shift D E s) :
    high k a ha x n E →ₗ[ℚ] high k a ha x n D :=
  ((((line k a ha s.toNat).sus x D).compose (visit k a ha x f)).cast (show _ = 0 by omega)).sliceQ n

lemma pull_val (f : Shift D E s) (z) :
    (pull k a ha x n hs f z).val = (line k a ha s.toNat).sus x D (visit k a ha x f z.val) := by
  rfl

lemma pull_post {F} (f : Shift D E s) (g : E ⟶ᵈ F) (z) :
    pull k a ha x n hs (f ≫ᵈ g) z =
      pull k a ha x n hs f ((visit k a ha x g).sliceQ n z) := by
  apply Subtype.ext
  rw [pull_val,pull_val,visit_post]; rfl

lemma pull_pre {F} (f : Shift D E s) (g : F ⟶ᵈ D) (z) :
    pull k a ha x n hs (f.pre (g.map _)) z =
      (visit k a ha x g).sliceQ n (pull k a ha x n hs f z) := by
  apply Subtype.ext
  change _ = visit k a ha x g (pull k a ha x n hs f z).val
  rw [pull_val,pull_val,Line.natural,visit_pre]

abbrev ray (r : ℕ) (u : VI R) (t : ℤ) := ori k a ha x u ((r:ℤ)-t).toNat

def Bright (r k : ℕ) (u : VI R) (t : ℤ) : Prop :=
  (u.rank : ℤ) ≤ (r:ℤ)-t ∧ (r:ℤ)-t ≤ u.rank+k

variable {k a ha x n} {r : ℕ}

/-- Isolated reading of a lowest layer (here the target of a shifted arrow). -/
structure Solo (r : ℕ) (t : ℤ) (j : E.I) (c : ℚ) (z : vista k a ha x E) : Prop where
  lo : Floor E (2*t)
  at_j : E.deg j = 2*t
  rank : ((E.X j).rank : ℤ) = (r:ℤ)-t
  value (l hl) : visit k a ha x (peg lo l hl) z =
    if l = j then c • ray k a ha x r (E.X l) t else 0

variable {u : VI R} {j : E.I} {c : ℚ}

private lemma ray_move (b : Bright r k u t) {v : VI R} (g : u ⟶ v)
    (h : (v.rank : ℤ) = (r:ℤ)-t) :
    visit k a ha x (ofHom g) (ray k a ha x r v t) = ray k a ha x r u t := by
  unfold Bright at b
  exact visit_ori k a ha x g (by omega) (by omega)

private lemma Solo.row {z : vista k a ha x E} (so : Solo r t j c z)
    (b : Bright r k u t) (e : d = -(2*t)) (f : (of u).Hom E d) :
    visit k a ha x f z = (Crown.coeff f () j * c) • ray k a ha x r u t := by
  refine floor_induction so.lo (d:=0) (fun _ => le_rfl) (by omega)
    (fun f => visit k a ha x f z = (Crown.coeff f () j * c) • ray k a ha x r u t)
    (fun l hl g => ?_) ?_ ?_ ?_ f
  · rw [visit_rez,visit_seq,so.value]
    simp only [Crown.coeff,Hom.mat_rez,Hom.mat_seq,DMat.seq_apply,peg_mat,
      Word.run_bind,Word.run_map,Word.run_single]
    split
    · rename_i he; subst l
      have val : ((g.mat ()).run (fun _ => (1 : ℚ))) =
          (((g.mat ()).run (fun _ => 1) : ℤ) : ℚ) := by
        simpa using ((g.mat ()).map_run (Int.castRingHom ℚ) (fun _ => (1 : ℤ))).symm
      rw [map_rat_smul,visit_consts k a ha x g (fun h => ray_move b h so.rank),
        val,mul_smul,Int.cast_smul_eq_zsmul,smul_comm]
    · simp
  · simp [visit_zero,Crown.coeff]
  · intro f g hf hg
    simp [visit_add,hf,hg,Crown.coeff,add_mul,add_smul]
  · intro f hf
    simp [visit_neg,hf,Crown.coeff]

variable {w : ℤ}

include hs in
private lemma Solo.turn_row {z : vista k a ha x E} (so : Solo r t j c z)
    (le : w ≤ s+t) (b : Bright r k u w)
    (f : (of ((VI.plus s.toNat).obj u)).Hom E (-(2*w) + 2*s)) :
    (line k a ha s.toNat).sus x (of u) (visit k a ha x f z) =
      (if w = s+t then Crown.coeff f () j * c else 0) • ray k a ha x r u w := by
  split
  · unfold Bright at b
    have bb : Bright r k ((VI.plus s.toNat).obj u) t := by
      unfold Bright
      rw [show ((VI.plus s.toNat).obj u).rank = s.toNat+u.rank from rfl]
      omega
    rw [so.row bb (by omega), map_rat_smul]
    unfold ray
    rw [show ((r:ℤ)-t).toNat = s.toNat + ((r:ℤ)-w).toNat by omega,
      Line.cell _ x u (by omega)]
  · have v : f = 0 := by
      apply Hom.ext; funext i
      exact (f.deg i).eq_zero (fun j => by
        change 0 ≠ E.deg j.1 + (-(2*w) + 2*s)
        have := so.lo j.1; omega)
    rw [v,visit_zero,map_zero,zero_smul]

/-- Shift pull transports a class with an isolated leading reading.
Conclusion: the result lifts to the appropriate tail, with known readings
from critical entries. -/
lemma Solo.wind {z : high k a ha x n E} (so : Solo r t j c z.val)
    (f : Shift D E s) (le : w ≤ s+t) :
    ∃ y, release k a ha x n D (2*w) y = pull k a ha x n hs f z ∧
      ∀ i e, Bright r k (D.X i) w →
        visit k a ha x (hit i e) y.val =
          (if w = s+t then Crown.coeff f i j * c else 0) • ray k a ha x r (D.X i) w := by
  let F := VI.plus (R := R) s.toNat
  obtain ⟨g,eq,row⟩ := factor (d:=2*w) so.lo (by omega) f
  change Shift (tail D (2*w)) E s at g
  have sq : g.pre ((exit D (2*w)).map F) = f := by rw [Stable.map_π]; exact eq
  refine ⟨pull k a ha x n hs g z,?_,fun i e b => ?_⟩
  · rw [← sq,pull_pre]
  rw [pull_val,Line.natural,← visit_seq]
  refine (so.turn_row hs le b (((hit i e).map F).seq g)).trans ?_
  have v : (((hit i e).map F).seq g).mat () = f.mat i := by
    rw [Hom.mat_seq,DMat.seq_apply,Hom.mat_map]
    rw [DMat.map,peg_mat,Word.map_single]
    rw [Word.single_bind,row]
    change ((f.mat i).map fun b => ⟨b.1,F.map (𝟙 (D.X i)) ≫ b.2⟩) = f.mat i
    rw [F.map_id]
    exact (f.deg i).map_congr (g := fun b => b) (fun b _ => by erw [Category.id_comp b.2])
  unfold Crown.coeff; rw [v]; rfl

lemma Solo.see {z : high k a ha x n E} (so : Solo r t j c z.val)
    (rdr : Detector k a ha x n D)
    (f : Shift D E s) (le : w ≤ s+t) (i) (e : D.deg i = 2*w)
    (b : Bright r k (D.X i) w) :
    rdr.eye i (pull k a ha x n hs f z) =
      (if w = s+t then Crown.coeff f i j * c else 0) • ray k a ha x r (D.X i) w := by
  obtain ⟨y,eq,v⟩ := so.wind hs f le
  rw [← eq,rdr.leading _ e, v i e b]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant
