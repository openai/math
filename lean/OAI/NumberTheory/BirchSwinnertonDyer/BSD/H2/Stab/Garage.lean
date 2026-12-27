module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stab.BudSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.SystemUL

/-!
# Parking in ultralimits

Spaces for holding countable collections of spectators come for free
if the spectators are allowed stagewise and have count one. Choose each
component to be a tensor product of a growing number of factors; the
needed symmetry then comes from eventual divisibility of the product.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device

open CAT _root_.Filter Filter

section

variable {G : Rig}

def Contains (W Z : G) : Prop := ∃ T, Nonempty (W ≅ Z ⊗ T)

lemma Allows.floor (S : Allows G) (Z : ℕ → G) (hz : ∀ n, S.ok (Z n)) (m : ℕ) :
    ∃ W, S.ok W ∧ ∀ n < m, Contains W (Z n) := by
  induction m with
  | zero => exact ⟨_, S.unit, by simp⟩
  | succ m ih =>
    obtain ⟨W,hW,h⟩ := ih
    refine ⟨_,S.ten hW (hz m),fun n hn => ?_⟩
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | hnm
    · exact ⟨W,⟨β_ _ _⟩⟩
    obtain ⟨T,⟨e⟩⟩ := h _ hnm
    exact ⟨_,⟨e ▷ᵢ Z m ≪≫ α_ _ _ _⟩⟩

lemma Contains.parks {Z W : G} (h : Contains W Z) (X : Raw G) : Parks X Z W := by
  obtain ⟨T,⟨e⟩⟩ := h
  refine ⟨(Z ◁ᵢ (e ≪≫ β_ Z T)) ≪≫ (α_ _ _ _).symm ≪≫ (e.symm ▷ᵢ Z), fun A x =>
    ⟨(A ◁ᵢ e.symm) ◃ pad T x, ?_⟩⟩
  -- split W fresh as Z,T
  apply X.act_injective ((A ◁ᵢ e) ▷ᵢ Z)
  gem_ext
  intro a i j k
  simp [slots, pad]

  ac_rfl

def Allows.bare (G : Rig) : Allows G where
  ok Z := cnt Z = 1
  unit := cnt_unit G
  ten hz hw := by rw [cnt_tensor,hz,hw,one_mul]

end

variable {G : ℕ → Rig}

def Allows.pi (S : ∀ i, Allows (G i)) : Allows (piRig G) where
  ok Z := ∀ i, (S i).ok (Z i)
  unit i := (S i).unit
  ten hz hw i := (S i).ten (hz i) (hw i)

variable {S : ∀ i, Allows (G i)}

lemma pi_bare (Z : piRig G) (h : cnt Z = 1) :
    (Allows.pi (fun i => .bare (G i))).ok Z :=
  fun i => (piRig_cnt Z i).trans h

lemma ample_pi (h : ∀ i Z, (S i).ok Z → cnt Z = 1)
    (X : Raw (piRig G))
    (park : ∀ Z W : piRig G, (∀ᶠ i in atTop, Contains (W i) (Z i)) → Parks X Z W) :
    Ample (Allows.pi S) X := by
  intro Z hz
  choose W hw hw' using fun i =>
    (S i).floor (fun n => Z n i) (fun n => hz n i) i
  exact ⟨piObj W 1 (fun i => h i _ (hw i)), hw,
    fun n => park _ _ ((eventually_gt_atTop n).mono fun i hi => hw' i n hi)⟩

variable {Z W : piRig G}

lemma joint_park (h : ∀ᶠ i in atTop, Contains (W i) (Z i))
    (X : ∀ i, Raw (G i)) :
    ∃ e : Z ⊗ W ≅ W ⊗ Z, ∀ (A : piRig G) (x : ∀ i, (X i).pt (A i ⊗ Z i)),
      ∃ y : ∀ i, (X i).pt (A i ⊗ W i), ∀ᶠ i in atTop,
        (piEval G i).mapIso (slots A e) ◃ (x i ⊗ₛ (0 : (X i).pt (W i))) =
          y i ⊗ₛ (0 : (X i).pt (Z i)) := by
  have ex (i) : ∃ e : Z i ⊗ W i ≅ W i ⊗ Z i,
      ∀ (B) (x : (X i).pt (B ⊗ Z i)), ∃ y : (X i).pt (B ⊗ W i),
        Contains (W i) (Z i) → slots B e ◃ (x ⊗ₛ 0) = y ⊗ₛ 0 := by
    by_cases hi : Contains (W i) (Z i)
    · obtain ⟨e,k⟩ := hi.parks (X i)
      refine ⟨e,fun B x => ?_⟩
      obtain ⟨y,hy⟩ := k B x
      exact ⟨y,fun _ => hy⟩
    · exact ⟨β_ _ _, fun _ _ => ⟨0,fun hc => (hi hc).elim⟩⟩
  choose e he using ex
  refine ⟨piIso e,fun A x => ?_⟩
  choose y hy using fun i => he i (A i) (x i)
  exact ⟨y,h.mono fun i => hy i⟩

open Raw

def peels {H : Rig} {V : Raw H} (p : V.Region) : Prop :=
  ∀ A B (x : V.pt A), x ⊗ₛ 0 ∈ p.set (A ⊗ B) → x ∈ p.set A

lemma peels_tight {H : Rig} (V : Raw H) : peels V.tightRegion := by
  intro A B x h
  change Near 0 (x ⊗ₛ (0 : V.pt B)) at h
  change Near 0 x
  rw [near_iff_tendsto_crop, tendsto_iff_dist_tendsto_zero] at h ⊢
  refine h.congr (fun t => ?_)
  rw [← V.ten_zero_zero A B, crop, crop, ← V.shift_ten, ← V.shift_ten]
  simp only [← V.inf_ten, ← V.sup_ten, dist_ten_right]

variable {l : Ultrafilter ℕ} {X : ∀ i, Raw (G i)} {p : (piAmbient l X).Region}

lemma peel_joint {u : p.raw.pt (Z ⊗ W)} {y : ∀ i, (X i).pt (Z i)}
    (hp : peels p)
    (k : Sits u (fun i => y i ⊗ₛ 0)) :
    ∃ v : p.raw.pt Z, u = v ⊗ₛ 0 := by
  have hb : UL.Bd l 0 y := UL.bd_of_le k.bd.tendsto (.of_forall fun i => by
    change dist (y i) 0 ≤ dist (y i ⊗ₛ (0 : (X i).pt (W i))) 0
    rw [← (X i).ten_zero_zero (Z i) (W i), dist_ten_right])
  have hv := sits_mk (p := (piAmbient l X).univRegion) hb trivial
  have e := k.seat.unique (hv.ten (sits_zero (A := W))).seat
  change u.1 = piMk l X (A := Z) y ⊗ₛ (0 : (piAmbient l X).pt W) at e
  exact ⟨⟨_,hp Z W _ (e ▸ u.2)⟩,Subtype.ext e⟩

lemma ample_ul
    (hl : (l : Filter ℕ) ≤ atTop)
    (h : ∀ i Z, (S i).ok Z → cnt Z = 1)
    (hp : peels p) : Ample (Allows.pi S) p.raw := by
  apply ample_pi h
  intro Z W h
  obtain ⟨e,k⟩ := joint_park h X
  refine ⟨e,fun A x => ?_⟩
  obtain ⟨y,hy⟩ := k A (piRow x)
  exact peel_joint (y := y) hp
    ((((sits x).ten sits_zero).act (slots A e)).congr (hl hy))

theorem room_ul
    (hl : (l : Filter ℕ) ≤ atTop)
    (h : ∀ i Z, (S i).ok Z → cnt Z = 1)
    {P : Places} (U : ∀ i, System P (G i)) :
    Room (Allows.pi S) (System.ul l U) where
  gen := ample_ul hl h (peels_tight _)
  loc _ := ample_ul hl h (fun _ _ _ _ => trivial)

end Stab
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
