module

public import OAI.NumberTheory.Langlands.ED.Pivot
public import OAI.NumberTheory.Langlands.ED.Framed.FrameBasic
public import OAI.NumberTheory.Langlands.AbelEnd
import OAI.NumberTheory.Langlands.ED.Division.DivisionBasic

/-!
# Framed point from loop coefficients

Choose a word path from each width back to zero. If all loops at zero
are realised over a commutative coefficient algebra acting faithfully,
we get a framed point giving the calibrated arrow operators.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Pivoting

open Division
open scoped Ac

variable [Division] {d : Type} [Fintype d] {C : Ac} {A : Diagram d C}
variable (p : Pivoting A) {U V W : Width d}

public section

open Classical in
/-- A return path, the identity at zero. -/
def path (W) : IsoA (A W) (A 0) :=
  if h : W = 0 then h.symm ▸ (show IsoA (A 0) _ from IsoA.refl _) else (p.iso_word W 0).choose

lemma path_zero : p.path 0 = IsoA.refl _ := by rw [path, dite_eq_left rfl]

lemma path_word (W) : p.Word (p.path W).hom ∧ p.Word (p.path W).inv := by
  rcases eq_or_ne W 0 with rfl | h
  · rw [path_zero]
    exact ⟨.id _, .id _⟩
  · rw [path, dite_eq_right h]
    exact (p.iso_word W 0).choose_spec

@[expose] def cal (f : Mor (A W) (A V)) : Mor (A 0) (A 0) :=
  (p.path W).inv ≫ₐ f ≫ₐ (p.path V).hom

lemma cal_word {f : Mor (A W) (A V)} (h : p.Word f) : p.Word (p.cal f) :=
  .seq (p.path_word W).2 (.seq h (p.path_word V).1)


lemma cal_seq (f : Mor (A W) (A V)) (g : Mor (A V) (A U)) :
    p.cal (f ≫ₐ g) = p.cal g * p.cal f := by
  change p.cal _ = p.cal f ≫ₐ p.cal g
  simp [cal]

lemma cal_id (W) : p.cal (aid (A W)) = 1 := by rw [cal, Mor.aid_seq, IsoA.inv_hom]; rfl

lemma cal_add (f g : Mor (A W) (A V)) :
    p.cal (f + g) = p.cal f + p.cal g := by simp [cal, Mor.seq_add, Mor.add_seq]

lemma cal_natural (q : ∀ X, Mor (A X) (A X))
    (hn : ∀ {X Y} (a : Arrow X Y), q X ≫ₐ A.map a = A.map a ≫ₐ q Y)
    (hc : ∀ X, q X ≫ₐ p.z X = p.z X ≫ₐ q X) (W) :
    p.cal (q W) = q 0 := by
  rw [cal, p.word_natural q hn hc (p.path_word W).1, IsoA.inv_hom_seq]

lemma cal_z (W) : p.cal (p.z W) = p.z 0 :=
  p.cal_natural p.z p.natural (fun _ => rfl) W


variable [Laws]

lemma cal_scalar (W) (a : K0) :
    p.cal (A.map (a • Division.id W)) = A.map (a • Division.id 0) := by
  refine p.cal_natural (fun X => A.map (a • Division.id X)) ?_
    (fun X => (p.natural _).symm) W
  intro X Y b
  rw [← p.map_comp, ← p.map_comp, Laws.smul_comp, Laws.comp_smul,
    Division.id_comp, Division.comp_id]

variable {k B : Type} [Field k] [Algebra K0 k] [CommRing B] [Algebra k B]

theorem exists_framed (hid : ∀ W, A.map (Division.id W) = aid (A W))
    (hadd : ∀ {W V} (a b : Arrow W V), A.map (a+b) = A.map a + A.map b)
    (ρ : B →+* Mor (A 0) (A 0))
    (hinj : Function.Injective ρ)
    (hs : ∀ a : K0, ρ (algebraMap k B (algebraMap K0 k a)) = A.map (a • Division.id 0))
    (hc : ∀ f, p.Word f → f ∈ Set.range ρ) :
    ∃ x : Framed k d B, (∀ {W V} (a : Arrow W V), ρ (x.eval a) = p.cal (A.map a)) ∧
      ∃ z : B, ρ z = p.z 0 ∧ ∀ W u, IsUnit (x.eval (sqS W u) + z * x.eval (sqT W u)) := by
  choose e he using fun {W V} (a : Arrow W V) => hc _ (p.cal_word (.arrow a))
  obtain ⟨z,hz⟩ := hc _ (.z _)
  have hp (W u) : IsUnit (e (sqS W u) + z * e (sqT W u)) := by
    obtain ⟨b,hb⟩ := hc _ (p.cal_word (.back W u))
    refine isUnit_iff_exists_inv.mpr ⟨b, hinj ?_⟩
    rw [mul_comm z, map_mul, map_add, map_mul, he, he, hz, hb, map_one,
      ← p.cal_z W, ← cal_seq, ← cal_add, ← pivot, ← cal_seq, IsoA.inv_hom, cal_id]
  refine ⟨⟨e, ?_, ?_, ?_, ?_, ?_⟩, he, z,hz,hp⟩
  · intro W; exact hinj (by rw [he,hid,cal_id,map_one])
  · intro W V U a b
    exact hinj (by rw [he,p.map_comp,cal_seq,mul_comm (e a),map_mul,he,he])
  · intro W V a b
    exact hinj (by rw [he,hadd,cal_add,map_add,he,he])
  · intro W V c a
    apply hinj
    rw [he, Algebra.smul_def, mul_comm _ (e a), map_mul, he, hs,
      ← p.cal_scalar W, ← cal_seq, ← p.map_comp, Laws.smul_comp, Division.id_comp]
  · intro W u
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (hp W u)
    exact ⟨b,b*z, by rw [mul_assoc, ← mul_add, mul_comm]; exact hb⟩

end
end OAI.NumberTheory.Langlands.ED.Pivoting

