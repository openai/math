module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches

/-!
# Meromorphic inverse algebra
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio Fabric Function DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {A B C T : Fabric R D} {J : Set D} {r s t q : D}

def Firm (f : A.Op B J r) : Prop :=
  ∀ d, Injective (f.map (le_refl (d+r))).f

abbrev Returns (f : A.Op B J r) (g : B.Op A J s) : Prop :=
  (g.comp f).Matches (Op.id _ _)

variable {f : A.Op B J r} {g : B.Op A J s}

lemma Returns.firm (h : Returns f g) (n : 0 ≤ r+s) (p : A.Floating J (r+s)) : Firm f := by
  intro d
  have e : (g.map (add_assoc d r s).le).comp (f.map le_rfl) =
      A.up J (le_add_of_nonneg_right n) := by
    rw [← Op.comp_map,h.map _ ((add_zero _).le.trans (le_add_of_nonneg_right n))]
    rfl
  intro x y eq
  apply (p.monic n).inj_add
  rw [← e,Hom.comp_f,LinearMap.comp_apply,LinearMap.comp_apply,eq]

lemma Firm.comp {k : B.Op C J t} (v : Firm k) (u : Firm f) : Firm (k.comp f) := by
  intro d
  rw [Op.comp_map']

  intro x y eq
  have i : ∀ e (h : d+r+t=e), Injective (k.map h.le).f := by rintro _ rfl; exact v _
  exact u d (i _ (add_assoc ..) eq)

lemma Returns.after {z : A.Op C J t} {k : C.Op A J q} (hz : Returns z k)
    {j : B.Op C J s} (through : (j.comp f).Matches z) (p : A.Floating J (t+q)) :
    Returns f (k.comp j) := by
  unfold Returns
  rw [Op.comp_assoc]
  exact ((through.compLeft k).trans' hz (by simpa)).pay_left _

lemma Returns.symm (h : Returns f g) (k : Firm g) :
    Returns g f := by
  apply Op.Matches.cancelLeft g k
  intro u i j
  have i' : s+(r+s) ≤ u := (add_assoc ..).symm.le.trans i
  have j' : s+0 ≤ u := by simpa using j
  have ju : s ≤ u := by simpa using j
  have z : ((g.comp f).comp g).pay i' = (g.comp (f.comp g)).pay i := by rw [Op.comp_assoc]; rfl
  rw [← z]
  exact ((h.compRight g) i' j').trans ((Op.id_comp_match g j' ju).trans
    (Op.comp_id_match g j ju).symm)

structure Round (f : A.Op B J r) (g : B.Op A J s) : Prop where
  forward : Returns f g
  backward : Returns g f

lemma Round.reprice (h : Round f g) (p : A.Floating J (r+s)) (p' : B.Floating J (s+r))
    (k : A.Grants J (t-s)) :
    ∃ g' : B.Op A J t, Round f g' := by
  obtain ⟨g',z⟩ := k.extend_to g
  exact ⟨g',(z.compRight f).trans' h.forward (by simpa),
    (z.compLeft f).trans' h.backward (by simpa)⟩

lemma Returns.cut (h : Returns f g) {N} (sub : J ⊆ N) :
    Returns (f.cut sub) (g.cut sub) := by
  simpa [Op.cut_comp] using Op.Matches.cut h sub

lemma Returns.arrow (h : Returns f g) {a b c} (hf : a+r ≤ b) (hg : b+s ≤ c)
    (le : a ≤ c) (j) :
    ((g.map hg).H j).comp ((f.map hf).H j) =
      (A.up J le).H j := by
  rw [← Hom.comp_H,← Op.comp_map,h.map _ ((add_zero a).le.trans le),Op.id_map]

lemma Returns.ker (h : Returns f g) {a b c} (hf : a+r ≤ b) (hg : b+s ≤ c)
    (le : a ≤ c) (j) :
    ((f.map hf).H j).ker ≤ ((A.up J le).H j).ker := by
  rw [← h.arrow hf hg le]
  intro x hx
  simp only [LinearMap.mem_ker] at hx ⊢
  rw [LinearMap.comp_apply,hx,map_zero]

lemma Returns.range (h : Returns f g) {a b c} (hf : a+r ≤ b) (hg : b+s ≤ c)
    (le : a ≤ c) (j) :
    ((A.up J le).H j).range ≤ ((g.map hg).H j).range := by
  rw [← h.arrow hf hg le]
  exact LinearMap.range_comp_le_range ..

lemma Returns.inside (h : Returns f g) {j : B.Op C J 0} {k : C.Op B J 0}
    (e : k.putL j = Op.id _ _) :
    Returns (j.putL f) (g.putR k) := by
  unfold Returns
  rw [Op.putR_comp, ← Op.putL_assoc,e,Op.id_putL]
  exact h

lemma Returns.outside (h : Returns f g) {j : C.Op A J 0} {k : A.Op C J 0}
    (e : k.putL j = Op.id _ _) :
    Returns (f.putR j) (k.putL g) := by
  unfold Returns
  rw [← Op.putL_comp, ← Op.comp_putR]
  have m := (Op.Matches.putRight h j).putLeft k
  rwa [Op.putR_zeroFee (Op.id ..), Op.id_putL,e] at m

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
