module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Rent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Voyage

/-!
# Pixel: coin propagation

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Studio Scale Real  Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open scoped Slices
variable {I : ℕ → Type}


open Light

lemma rent_qp {x : RowSeq I ℝ} (h : RowQP x) : RowQP (fun n i => rent (x n i)) :=
  RowQP.one.add ((RowQP.const 10).mul
    (((((RowQP.const 2).mul h).mul h).mul ((RowQP.const 4).mul h)).add h))

def Minted (v : RowSeq I (Place ℚ)) (a : HB I) (x : HP I K) : Prop :=
  Draw x (fun n i => coin K (v n i) (reps a n i))

variable {v : RowSeq I (Place ℚ)} {a : HB I} {x : HP I K}

lemma minted (v : RowSeq I (Place ℚ)) (h : 0 ≤ a) :
    ∃ x : HP I K, Minted v a x := by
  refine ⟨_,HP.draw_mk _ (PoleFit.of_nonneg ?_ ?_)⟩
  · ultra [h] with n h i
    exact coin_nonneg (h i)
  · simpa only [coin_width] using a.qp

lemma Minted.width (m : Minted v a x) : HP.width x = a :=
  (Draw.width m |>.eq (draw _)).mpr (.of_forall fun _ _ => coin_width)

lemma Minted.rep (m : Minted v a x) :
    ∀ᶠ n in uf.f, ∀ i, reps x n i = coin K (v n i) (reps a n i) :=
  ((draw x).eq m).mp rfl

variable [HaveSpray] {E : HS I K}


lemma propagate (per : RowQP (fun n i => (v n i).period))
    (h : 0 ≤ a) (p : 0 ≤ E) (s : E.Short) :
    ∃ c : HB I, 0 ≤ c ∧ ∀ {b x y i j}, c ≤ b →
      Minted v a x → Minted v b y → i ≠ j →
      HEligible (seam i j E) (mark i x) (mark j y) := by
  obtain ⟨_,e⟩ := (allow_print p s).exists
  obtain ⟨A,g,t,u⟩ := (e.and ((allow per).and (allow a.qp))).exists
  refine ⟨HB.mk _ ((rent_qp A.rows).mul A.rows),?_,?_⟩
  · ultra with n i
    exact rent_nonneg (A.one_le n) (A.one_le n)
  intro b x y i j le mx my ij
  ultra [h,le,g,t,u,mx.rep,my.rep] with n ha le g t u x y k
  obtain ⟨_,p,f⟩ := g k
  rw [x,y]
  have hy := (rent_nonneg (A.one_le n) (A.one_le n)).trans (le k)
  exact eligible_coin ij p (ha k) hy
    (covers_rent f p.gentle le_rfl (t k) (ha k) (A.one_le n) (u k) (le k))


omit [HaveSpray] in
private lemma apart {v w : Place ℚ} (n : v ≠ w) {b y}
    (hx : Minted (fun _ _ => v) a x) (hy : Minted (fun _ _ => w) b y)
    (u : 0 ≤ a) (t : 0 ≤ b) : x ⊓ y = 0 := by
  ultra [hx.rep,hy.rep,u,t] with n' z m u t k
  rw [z,m]
  exact coin_dry n (u k) (t k)

lemma pass {i j : ℕ} (ij : i ≠ j) (p : 0 ≤ E) (s : E.Short) (b) :
    ∃ a c d e : HP I K,
      a ⊓ c = 0 ∧ d ⊓ e = 0 ∧ b ≤ HP.width a ∧ b ≤ HP.width c ∧
      HEligible (seam i j E) (mark i a) (mark j d) ∧
      HEligible (seam i j E) (mark i c) (mark j e) := by
  have h : 0 ≤ b ⊔ 0 := le_sup_right
  obtain ⟨v,w,n⟩ := place_pair
  obtain ⟨_,x⟩ := minted (K := K) (fun _ _ => v) h
  obtain ⟨_,y⟩ := minted (K := K) (fun _ _ => w) h
  obtain ⟨_,u,r⟩ := propagate (v := fun _ _ => v) (.const _) h p s
  obtain ⟨_,t,l⟩ := propagate (v := fun _ _ => w) (.const _) h p s
  obtain ⟨_,z⟩ := minted (K := K) (fun _ _ => v) u
  obtain ⟨_,m⟩ := minted (K := K) (fun _ _ => w) t
  exact ⟨_,_,_,_,apart n x y h h, apart n z m u t,
    le_sup_left.trans x.width.ge, le_sup_left.trans y.width.ge,
    r le_rfl x z ij,l le_rfl y m ij⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
