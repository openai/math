module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Expected.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Intersection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stats
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat Synthetic

attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {I : Type*}
variable {R : ChDiagram (Divisor I) C}

namespace Prescription

variable (P : Prescription) (e : Bool ≃ I)

def cut : Cut (Divisor I) :=
  seamCut (e false) (e true) ⟨P.p, P.pos⟩ +
    unaryCut (e false) ⟨P.a, P.nonneg⟩

lemma seam_cut : (P.cut e).val.seam (e false) (e true) = P.p := by
  simp [cut]

lemma width_cut0 : (P.cut e).val.width (e false) = P.mu := by
  have := Finite.of_equiv _ e
  simp [cut,mu,Seam.mass_eq]

lemma width_cut1 : (P.cut e).val.width (e true) = P.nu := by
  have := Finite.of_equiv _ e
  simp [cut,nu,Seam.mass_rev]

variable {P} {Q : Prescription}

lemma expected {G : Rules (Divisor I)}
    (h : IsFrame 0 0 G R) (hd : P.Disjoint Q) :
    Expected R [P.cut e, Q.cut e] := by
  unfold cut
  apply Expected.plus <;>
    refine (Expected.plus ?_ ?_).perm (.swap ..)
  · exact h.contact (.separated (axes_ne e)
      (Seam.separated_of_compact Q.compact P.compact (apart_comm.mp hd.1)))
  · exact (h.contact (.seam (axes_ne e) _ _)).perm (.swap ..)
  · exact h.contact (.seam (axes_ne e) _ _)
  · exact SlotAcyclic.expected (h.cr _ (apart_comm.mp hd.2))

variable {G : Rules (Divisor I)}

lemma vanish (h : IsFrame 0 0 G R) (hd : P.Disjoint Q) (D) {k} (hk : k ≠ 0) :
    IsZero (((KSlot R [P.cut e, Q.cut e]).obj D).homology k) := by
  rcases hk.lt_or_gt with hk|hk
  · have := (expected e h hd).ge D
    exact (CochainComplex.exactAt_of_isGE _ _ _ hk).isZero_homology
  · have hle := (expected e h hd).le D
    rw [← Nat.card_congr e] at hle
    norm_num at hle
    exact (CochainComplex.exactAt_of_isLE _ _ _ hk).isZero_homology

private lemma four_energy (p q r : Seam) :
    r.energy - (r - p).energy - (r - q).energy + (r - p - q).energy = p.cross q := by
  rw [sub_sub r]
  simp only [Seam.toProfile_sub, Seam.toProfile_add]
  rw [r.bv.energy_sub p.bv, r.bv.energy_sub q.bv, r.bv.energy_sub (p.bv.add q.bv),
      r.bv.cross_add_right p.bv q.bv, Profile.energy_add]
  ring

/-- Mixed difference, ending at D. -/
def difference (P Q : Prescription) (f : Divisor I → ℝ) (D : Divisor I) :=
  f D - f (D - (P.cut e).val) - f (D - (Q.cut e).val) + f (D - (P.cut e).val - (Q.cut e).val)

variable [Fintype I] {b : SlotStat (Divisor I)} {c : ℝ}

theorem difference_formula (hb : b.Agrees Finset.univ [] c) (D) :
    P.difference e Q (b.euler []) D = c * (P.mu * Q.nu + Q.mu * P.nu - P.p.cross Q.p) := by
  classical
  rw [← univ_axes_finset e] at hb
  simp only [difference, hb.rr_pair (axes_ne e), Twist.width_sub, Pi.sub_apply,
    width_cut0, width_cut1, Twist.seam_sub, SeamTuple.sub_apply, seam_cut, Seam.rrEnergy_eq]
  rw [← four_energy P.p Q.p (D.seam (e false) (e true))]
  ring

lemma difference_slot (hb : b.Agrees Finset.univ [] c) (D) :
    P.difference e Q (b.euler []) D = b.euler [P.cut e, Q.cut e] D := by
  rw [difference,hb.isLES.euler_cons, hb.isLES.euler_cons, hb.isLES.euler_cons]
  ring

variable {F : Level} {L : LocalLen C}

theorem double_slot
    (hp : P.AtLevel F) (hq : Q.AtLevel F) (hd : P.Disjoint Q)
    (h : IsFrame 0 0 G R) (hb : (L.slotStat R).Agrees Finset.univ [] c)
    (D) :
    let K := (KSlot R [P.cut e, Q.cut e]).obj D
    (∀ k, k ≠ 0 → IsZero (K.homology k)) ∧
    L.len (K.homology 0) = c * ∑' w : Place F, P.number Q w := by
  rw [(total hp hq hd).tsum_eq, ← difference_formula e hb D, difference_slot e hb]
  let b := L.slotStat R
  have hz (k) (hk : k ≠ 0) : b.betti [P.cut e, Q.cut e] D k = 0 :=
    L.zero (vanish e h hd D hk)
  exact ⟨fun _ => vanish e h hd D, by rw [SlotStat.euler_concentrated hz]; simp; rfl⟩

end Prescription

variable [Length C] [MonoidalCategory C] [TensorExact C]
variable [Fintype I] {W : Wire C}

theorem Synthetic.System.intersection (S : System W 1 I) (e : Bool ≃ I)
    {F : Level} {P Q : Prescription}
    (hp : P.AtLevel F) (hq : Q.AtLevel F) (hd : P.Disjoint Q) (D : Divisor I) :
    let i := ∑' w : Place F, P.number Q w
    let K := (KSlot S.R [P.cut e, Q.cut e]).obj D
    P.difference e Q (euler S.R) D = i ∧
    (∀ k, k ≠ 0 → IsZero (K.homology k)) ∧
    ∃ X : C, Nonempty (Ind.yoneda.obj X ≅ K.homology 0) ∧ len X = i := by
  have h := S.stat_one
  obtain ⟨hz,hlen⟩ := Prescription.double_slot e hp hq hd h.frame h.agrees D
  obtain ⟨X,⟨j⟩⟩ := h.worksOn [P.cut e, Q.cut e] D 0
  refine ⟨?_,hz,X,⟨j⟩,?_⟩
  · rw [funext h.euler_eq, Prescription.difference_formula e h.agrees,
      (Prescription.total hp hq hd).tsum_eq, one_mul]
  · rw [one_mul] at hlen
    exact (LocalLen.essential_len_eq _ _ j).symm.trans hlen

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
