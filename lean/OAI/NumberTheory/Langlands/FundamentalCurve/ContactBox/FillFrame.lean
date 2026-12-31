module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Brick
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Filling frames to bricks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open MeasureTheory Set

variable {I : Type} [Fintype I] {w : Shape I}

lemma Shape.law_pi (w : Shape I) :
    w.law = Measure.pi fun i => volume.restrict (Icc (-w i) 0) := by
  rw [Shape.law, volume_pi, ← pi_univ_Icc, Measure.restrict_pi_pi]
  rfl

omit [Fintype I] in
lemma Shape.split (w : Shape I) (p : I → Prop) :
    Shape.Split (w.restrict Subtype.val) (w.restrict Subtype.val) w
      (Function.Embedding.subtype p) (Function.Embedding.subtype (fun i => ¬ p i)) :=
  by classical exact ⟨(Equiv.sumCompl p).bijective, fun _ => rfl, fun _ => rfl⟩

namespace Frame

def Fillable (B : Frame w) : Prop :=
  ∃ G : Grid (I → ℝ) B.L, G.law = w.law ∧ ∀ i t, G.cut (ray i t) = B.axis i t

def fill (B : Frame w) (h : B.Fillable) : Brick w where
  toFrame := B
  cube := h.choose
  law := h.choose_spec.1
  cut := h.choose_spec.2

variable (B : Frame w)

lemma fillable_empty [IsEmpty I] : B.Fillable := by
  classical
  let G : Grid (I → ℝ) B.L := Grid.of w.law (fun s => if 0 ∈ s then ⊤ else ⊥)
    (fun {s t} _ _ => by by_cases hs : 0 ∈ s <;> simp [hs])
    (fun {s t} _ _ => by by_cases hs : 0 ∈ s <;> simp [hs]) (by simp)
    (fun {s} _ => by
      split
      · rename_i h
        rw [show s = univ from eq_univ_of_forall fun x => Subsingleton.elim 0 x ▸ h,
          w.total,B.rk_top]
      · rename_i h
        rw [show s = ∅ from eq_empty_iff_forall_notMem.mpr fun x => Subsingleton.elim 0 x ▸ h,
          measureReal_empty,rk_bot])
  exact ⟨G,rfl,fun i => isEmptyElim i⟩

lemma fillable_subsingleton [Subsingleton I] : B.Fillable := by
  cases isEmpty_or_nonempty I
  · exact B.fillable_empty
  rename_i h
  obtain ⟨i⟩ := h
  have chain {s t : Set (I → ℝ)} (hs : UpperEvent s) (ht : UpperEvent t) : s ⊆ t ∨ t ⊆ s := by
    by_contra! n
    obtain ⟨x,hx,hxt⟩ := not_subset.mp n.1
    obtain ⟨y,hy,hys⟩ := not_subset.mp n.2
    rcases le_total (x i) (y i) with h|h
    · exact hys (hs.upper (fun j => Subsingleton.elim i j ▸ h) hx)
    · exact hxt (ht.upper (fun j => Subsingleton.elim i j ▸ h) hy)
  have v : w.vol = w i := Fintype.prod_subsingleton _ i
  let g (s) := B.axis i (w.law.real s)
  have m : Monotone g := fun _ _ h => B.mono i (measureReal_mono h)
  have r (s) : rk (g s) = w.law.real s := by
    unfold g
    rw [B.rk_axis,v,div_self (w.pos i).ne',one_mul,max_eq_left measureReal_nonneg,
      min_eq_left ((measureReal_mono (subset_univ _)).trans (w.total.trans v).le)]
  let G := Grid.of w.law g
    (fun hs ht => by
      rcases chain hs ht with h|h
      · rw [union_eq_self_of_subset_left h, sup_eq_right.mpr (m h)]
      · rw [union_eq_self_of_subset_right h, sup_eq_left.mpr (m h)])
    (fun hs ht => by
      rcases chain hs ht with h|h
      · rw [inter_eq_self_of_subset_left h, inf_eq_left.mpr (m h)]
      · rw [inter_eq_self_of_subset_right h, inf_eq_right.mpr (m h)])
    (by simp [g,w.total,v])
    (fun _ => r _)
  refine ⟨G,rfl,fun j t => ?_⟩
  rw [Subsingleton.elim j i]
  unfold G
  rw [Grid.cut_of _ _ _ _ _ _ (ray_upper ..)]
  have e : rk (g (ray i t)) = rk (B.axis i t) := by
    let z : I → ℝ := fun _ => -t
    have ray_eq : ray i t = Ici z := Set.ext fun _ =>
      ⟨fun h j => by rwa [Subsingleton.elim j i], fun h => h i⟩
    rw [r, B.rk_axis,v,div_self (w.pos i).ne',one_mul,Measure.real,Shape.law,
      Measure.restrict_apply (ray_upper i t).meas, ray_eq, show Ici z ∩ Icc (-w.size) 0 =
        Icc (z ⊔ -w.size) 0 by ext; simp [and_assoc],
      Real.volume_Icc_pi,Fintype.prod_subsingleton _ i]
    simp [z, ENNReal.toReal_ofReal']
    rcases le_total t (w i) with h|h
    · rw [max_eq_left (neg_le_neg h), neg_neg,min_eq_left (max_le h (w.pos i).le)]
    · rw [max_eq_right (neg_le_neg h), neg_neg,max_eq_left (w.pos i).le,
        min_eq_right (h.trans (le_max_left ..))]
  rcases le_total (w.law.real (ray i t)) t with h|h
  · exact eq_of_le_of_rk_ge (B.mono i h) e.ge
  · exact (eq_of_le_of_rk_ge (B.mono i h) e.le).symm

lemma fillable_of_split (p : I → Prop) [DecidablePred p]
    (A : Frame (w.restrict (Subtype.val : Subtype p → I)))
    (C : Frame (w.restrict (Subtype.val : {i // ¬p i} → I))) (P : IndepPair A.L C.L B.L)
    (hl : ∀ i t, P.left (A.axis i t) = B.axis i.val t)
    (hr : ∀ i t, P.right (C.axis i t) = B.axis i.val t)
    (ha : A.Fillable) (hc : C.Fillable) : B.Fillable := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p
  have mono : Monotone e.symm := by
    intro x y h i
    have g : e (e.symm x) ≤ e (e.symm y) := by simpa
    by_cases hi : p i
    · exact g.1 ⟨i,hi⟩
    · exact g.2 ⟨i,hi⟩
  obtain ⟨G,rG,cG⟩ := ha
  obtain ⟨H,rH,cH⟩ := hc
  have j := P.joint_tensorGrid G H
  refine ⟨(P.tensorGrid G H).map e.symm e.symm.measurable mono, ?_, fun i t => ?_⟩
  · rw [Grid.law_map, IndepPair.law_tensorGrid, rG, rH, Shape.law_pi, Shape.law_pi, Shape.law_pi]
    exact (MeasurePreserving.symm e (measurePreserving_piEquivPiSubtypeProd
      (fun i => volume.restrict (Icc (-w i) 0)) p)).map_eq
  rw [Grid.cut_map _ _ _ _ (ray_upper ..)]
  by_cases hi : p i
  · have eq : e.symm ⁻¹' ray i t = Prod.fst ⁻¹' ray ⟨i,hi⟩ t := Set.ext fun x => by
      change -t ≤ (e (e.symm x)).1 ⟨i,hi⟩ ↔ -t ≤ x.1 ⟨i,hi⟩
      simp
    rw [eq,j.cut_fst (ray_upper ..), RankHom.cut_mapGrid,cG]
    exact hl ⟨i,hi⟩ _
  · have eq : e.symm ⁻¹' ray i t = Prod.snd ⁻¹' ray ⟨i,hi⟩ t := Set.ext fun x => by
      change -t ≤ (e (e.symm x)).2 ⟨i,hi⟩ ↔ -t ≤ x.2 ⟨i,hi⟩
      simp
    rw [eq,j.cut_snd (ray_upper ..), RankHom.cut_mapGrid,cH]
    exact hr ⟨i,hi⟩ _

lemma fillable (F : ∀ {J : Type} [Fintype J] (v : Shape J), Frame v)
    (h : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      (u : Shape I) (v : Shape J) (w : Shape K) (e : I ↪ K) (f : J ↪ K),
      Shape.Split u v w e f →
      ∃ P : IndepPair (F u).L (F v).L (F w).L,
        (∀ i t, P.left ((F u).axis i t) = (F w).axis (e i) t) ∧
        (∀ j t, P.right ((F v).axis j t) = (F w).axis (f j) t)) :
    (F w).Fillable := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases subsingleton_or_nontrivial I
    · exact fillable_subsingleton _
    obtain ⟨a,b,ne⟩ := exists_pair_ne I
    obtain ⟨p,ha,hb⟩ : ∃ p : I → Prop, p a ∧ ¬p b := ⟨(a = ·),rfl,ne⟩
    obtain ⟨P,hl,hr⟩ := h _ _ _ _ _ (w.split p)
    subst n
    refine fillable_of_split _ p _ _ P hl hr (ih _ ?_ rfl) (ih _ ?_ rfl)
    · exact Fintype.card_subtype_lt (x := b) hb
    · exact Fintype.card_subtype_lt (x := a) (not_not.mpr ha)

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
