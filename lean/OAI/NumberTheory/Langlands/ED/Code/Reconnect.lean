module

public import OAI.NumberTheory.Langlands.ED.Code.Masks
public import OAI.NumberTheory.Langlands.ED.CoreExtension

/-!
# Reconstructing maps from axis data

Transport by masks to a common high diagonal width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev axes (i : n) := (Pi.single i 1 : n → P)

lemma axes_free : LinearIndependent P (axes (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  simpa [axes, Pi.single_apply] using congrFun h i

lemma box_axes_inj : Function.Injective (boxWidth (axes (n := n))) := by
  intro d e h
  simp only [boxWidth_axes] at h
  funext i
  have := congrArg (fun W : Width n => W.val i i) h
  simpa [Width.diag_val] using this

lemma box_axes_int (d : n → ℕ) : boxWidth axes d ∈ integerDiag n := by
  use fun i => d i
  simp [boxWidth_axes]

omit [DecidableEq n] in
lemma zero_int : (0 : Width n) ∈ integerDiag n := by
  classical
  simpa using box_axes_int (0 : n → ℕ)

lemma int_diff {W : Width n} (hw : W ∈ integerDiag n) :
    ∃ d e, boxWidth axes e - W = boxWidth axes d := by
  obtain ⟨x,rfl⟩ := hw
  let d i := (-x i).toNat
  let e i := (x i).toNat
  refine ⟨d,e,?_⟩
  simp only [boxWidth_axes, sub_eq_iff_eq_add, ← Width.diag_add]
  congr 1
  funext i
  change (e i : ℚ) = d i + (x i : ℚ)
  exact_mod_cast (show (e i : ℤ) = d i + x i by unfold d e; omega)

variable [Division] [TorsionData] [Phases] {C : Ac}
    {T : Target C} {A B : Diagram n C} {W V U : Width n}

structure Sync (T : Target C) (A B : Diagram n C) : Prop where
  hT : T.Effective
  ha : IsPencil T Set.univ A
  hb : IsPencil T Set.univ B
  da (i : n) : Denominators A (axes i)
  db (i : n) : Denominators B (axes i)

namespace Sync

abbrev Wire (A B : Diagram n C) (W : Width n) := Mor (A W) (B W)

variable {f : Wire A B W} {g : Wire A B V}
structure Link (d : n → ℕ) (f : Wire A B W) (g : Wire A B V) : Prop where
  width : V-W = boxWidth axes d
  mask_eq : A.act W V (mask axes d) ≫ₐ g = f ≫ₐ B.act W V (mask axes d)

def Zig (f : Wire A B W) (g : Wire A B V) : Prop :=
  ∃ (U : Width n) (t : Wire A B U) (d e : n → ℕ), Link d f t ∧ Link e g t

def Inter (f : Wire A B W) : Prop :=
  ∀ i t, ratio A (axes i) t W ≫ₐ f = f ≫ₐ ratio B (axes i) t W

lemma Zig.symm (h : Zig f g) : Zig g f := by
  obtain ⟨_,_,_,_,h,k⟩ := h
  exact ⟨_,_,_,_,k,h⟩

variable [TorsionLaws] (s : Sync T A B)
include s

lemma refl (f : Wire A B W) : Link 0 f f := by
  constructor
  · simp
  · rw [mask_zero, s.ha.act_one, s.hb.act_one]
    simp

variable [InfiniteLaws] {d e : n → ℕ}

lemma trans {j : Wire A B U} (h : Link d f g) (k : Link e g j) :
    Link (d+e) f j := by
  have hd : mask axes d ∈ gamma (V-W) := by rw [h.width]; exact mask_mem ..
  have he : mask axes e ∈ gamma (U-V) := by rw [k.width]; exact mask_mem ..
  constructor
  · rw [boxWidth_add, ← h.width, ← k.width]
    abel
  · rw [mask_add, s.ha.act_mul hd he, s.hb.act_mul hd he, Mor.seq_assoc,
      k.mask_eq, ← Mor.seq_assoc, h.mask_eq, Mor.seq_assoc]

lemma out (h : V-W = boxWidth axes d) (f : Wire A B W) :
    ∃ g : Wire A B V, Link d f g := by
  let e := (mask_iso s.ha s.da h).iso
  refine ⟨e.inv ≫ₐ f ≫ₐ B.act W V (mask axes d), h, ?_⟩
  change e.hom ≫ₐ _ = _
  simp

lemma into (h : V-W = boxWidth axes d) (g : Wire A B V) :
    ∃ f : Wire A B W, Link d f g := by
  let e := (mask_iso s.hb s.db h).iso
  refine ⟨(A.act W V (mask axes d) ≫ₐ g) ≫ₐ e.inv, h, ?_⟩
  change _ = _ ≫ₐ e.hom
  simp

lemma uniq {g' : Wire A B V} (h : Link d f g) (k : Link e f g') : g = g' := by
  obtain rfl := box_axes_inj (h.width.symm.trans k.width)
  exact (mask_iso s.ha s.da h.width).cancel_left.mp
    (h.mask_eq.trans k.mask_eq.symm)

lemma zig_trans {j : Wire A B U} (h : Zig f g) (k : Zig g j) : Zig f j := by
  obtain ⟨X,x,_,d,hx,h⟩ := h
  obtain ⟨Y,y,e,_,k,ky⟩ := k
  let Z := X + boxWidth axes e
  obtain ⟨a,ha⟩ := s.out (show Z-X = _ from add_sub_cancel_left ..) x
  have hw : Z-Y = boxWidth axes d := by
    dsimp [Z]
    rw [← k.width, ← h.width]
    abel
  obtain ⟨b,hb⟩ := s.out hw y
  obtain rfl := s.uniq (s.trans h ha) (s.trans k hb)
  exact ⟨_,_,_,_,s.trans hx ha,s.trans ky hb⟩

lemma zig_eq {g : Wire A B W} (h : Zig f g) : f = g := by
  obtain ⟨_,_,_,_,h,k⟩ := h
  obtain rfl := box_axes_inj (h.width.symm.trans k.width)
  exact (mask_iso s.hb s.db h.width).cancel_right.mp
    (h.mask_eq.symm.trans k.mask_eq)

lemma inter_iff (h : Link d f g) : Inter f ↔ Inter g := by
  unfold Inter
  refine forall_congr' fun i => forall_congr' fun t => ?_
  rw [← (mask_iso s.hb s.db h.width).cancel_right,
    ← (mask_iso s.ha s.da h.width).cancel_left (g := _ ≫ₐ g)]
  have ha := ratio_natural s.ha (s.da i) t (Set.mem_univ W) (Set.mem_univ V)
    (arrowOf W V (mask axes d))
  have hb := ratio_natural s.hb (s.db i) t (Set.mem_univ W) (Set.mem_univ V)
    (arrowOf W V (mask axes d))
  change A.act _ _ _ ≫ₐ _ = _ ≫ₐ A.act _ _ _ at ha
  change B.act _ _ _ ≫ₐ _ = _ ≫ₐ B.act _ _ _ at hb
  rw [Mor.seq_assoc, Mor.seq_assoc, ← hb, ← Mor.seq_assoc (A.act ..), ha,
    ← Mor.seq_assoc (A.act ..), h.mask_eq, Mor.seq_assoc, h.mask_eq, Mor.seq_assoc]

lemma carry (h : Zig f g) (hf : Inter f) : Inter g := by
  obtain ⟨_,_,_,_,h,k⟩ := h
  exact (s.inter_iff k).mpr ((s.inter_iff h).mp hf)

lemma high (W : Width n) (hw : W ∈ integerDiag n) (x : Wire A B 0) :
    ∃ y : Wire A B W, Zig x y := by
  obtain ⟨d,e,h⟩ := int_diff hw
  obtain ⟨a,ha⟩ := s.out (sub_zero (boxWidth axes e)) x
  obtain ⟨y,hy⟩ := s.into h a
  exact ⟨y,_,_,_,_,ha,hy⟩

omit s [InfiniteLaws] [TorsionLaws] in
lemma nat_zig {f : ∀ W, Mor (A W) (B W)}
    (h : A.Natural B (integerDiag n) f) (hw : W ∈ integerDiag n) :
    Zig (f 0) (f W) := by
  obtain ⟨d,e,he⟩ := int_diff hw
  exact ⟨_, f (boxWidth axes e), e, d,
    ⟨sub_zero _, h zero_int (box_axes_int e) _⟩, he, h hw (box_axes_int e) _⟩

omit [TorsionLaws] [InfiniteLaws] in
lemma link_one {i : n} (h : Link (Pi.single i 1) f g) (hf : Inter f) (t) :
    A.act W V (thetaAlong (axes i) t) ≫ₐ g = f ≫ₐ B.act W V (thetaAlong (axes i) t) := by
  have hw := h.width
  rw [boxWidth_single] at hw
  have h0 := h.mask_eq
  rw [mask_single] at h0
  rw [← ratio_comp (s.da i) t hw, ← ratio_comp (s.db i) t hw, Mor.seq_assoc, h0,
    ← Mor.seq_assoc, hf, Mor.seq_assoc]

variable [Division.Laws]

lemma link_act (hf : Inter f) (h : Link d f g) {a} (ha : a ∈ gamma (V-W)) :
    A.act W V a ≫ₐ g = f ≫ₐ B.act W V a := by
  induction d using slots_induction generalizing V a with
  | zero =>
    have hv : V = W := by simpa [sub_eq_zero] using h.width
    subst V
    obtain rfl := s.uniq (s.refl f) h
    rw [sub_self] at ha
    obtain ⟨c,rfl⟩ := gamma_constants ha
    rw [show (fun _ : n → P => c) = c • 1 by ext; simp, s.ha.act_smul_left,
      s.hb.act_smul_left, s.ha.act_one, s.hb.act_one, Mor.seq_aid, Mor.seq_aid]
    exact s.hT.natural ..
  | step d i ih =>
    let U := W + boxWidth axes d
    have hu : U-W = boxWidth axes d := add_sub_cancel_left ..
    have hv : V-U = boxWidth axes (Pi.single i 1) := by
      rw [show V-U = V-W-(U-W) by abel, h.width, hu, boxWidth_add, add_sub_cancel_left]
    obtain ⟨b,hb⟩ := s.out hu f
    obtain ⟨e,he⟩ := s.out hv b
    have hg : Link (Pi.single i 1) b g := s.uniq (s.trans hb he) h ▸ he
    rw [h.width] at ha
    let P₀ a := A.act W V a ≫ₐ g = f ≫ₐ B.act W V a
    change P₀ a
    refine gamma_peel axes_free _ _ ?_ ?_ ha (motive := P₀)
    all_goals unfold P₀
    · intro t p hp
      rw [← hu] at hp
      have ht : thetaAlong (axes i) t ∈ gamma (V-U) := by
        rw [hv, boxWidth_single]
        exact thetaAlong_mem ..
      rw [mul_comm, s.ha.act_mul hp ht, s.hb.act_mul hp ht, Mor.seq_assoc,
        s.link_one hg ((s.inter_iff hb).mp hf), ← Mor.seq_assoc, ih hb hp, Mor.seq_assoc]
    · intro _ _ hx hy
      rw [s.ha.act_add, s.hb.act_add, Mor.add_seq, hx, hy, Mor.seq_add]

lemma zig_map (h : Zig f g) (hf : Inter f) (a : Division.Arrow W V) :
    A.map a ≫ₐ g = f ≫ₐ B.map a := by
  obtain ⟨U,t,d,e,h,k⟩ := h
  have he : mask axes e ∈ gamma (U-V) := by rw [k.width]; exact mask_mem ..
  apply (mask_iso s.hb s.db k.width).cancel_right.mp
  have ha := arEval_mem a
  rw [← A.act_arEval, ← B.act_arEval, Mor.seq_assoc, ← k.mask_eq, ← Mor.seq_assoc,
    ← s.ha.act_mul ha he, Mor.seq_assoc f, ← s.hb.act_mul ha he]
  apply s.link_act hf h
  rw [show U-W = V-W+(U-V) by abel]
  exact gamma_mul ha he

lemma reconstruction (api : CoreExtension T (integerDiag n) Set.univ)
    (x : Wire A B 0) (hx : Inter x) :
    ∃! u, A.Natural B Set.univ u ∧ u 0 = x := by
  classical
  choose! y hy using (fun W hw => s.high W hw x)
  have nat : A.Natural B (integerDiag n) y := by
    intro W V hw hv
    exact s.zig_map (s.zig_trans (hy W hw).symm (hy V hv)) (s.carry (hy W hw) hx)
  obtain ⟨u,hu,he⟩ := api.full s.ha s.hb nat
  refine ⟨u, ⟨hu, (he _ zero_int).trans (s.zig_eq (hy _ zero_int).symm)⟩, ?_⟩
  rintro v ⟨hv,h0⟩
  funext W
  refine api.faithful s.ha s.hb hv hu ?_ W (Set.mem_univ _)
  intro V hV
  have hv' : A.Natural B (integerDiag n) v :=
    fun _ _ _ _ => hv (Set.mem_univ _) (Set.mem_univ _)
  have hz := nat_zig hv' hV
  rw [h0] at hz
  exact (s.zig_eq (s.zig_trans hz.symm (hy V hV))).trans (he _ hV).symm

end Sync

theorem ratioLaws [Division.Laws] [TorsionLaws] [InfiniteLaws] [CoreAPI.{0}] :
    RatioLaws where
  natural h _ hd t := ratio_natural h hd t
  polynomial h _ _ _ hp hd _ _ _ hw := by
    refine ⟨mask_iso h hd hw, fun S hs hr a => ?_⟩
    rw [← Diagram.act_arEval]
    apply polynomial h hp hd S hs hr hw
    unfold boxWidth
    exact hw ▸ arEval_mem a
  axis_reconstruction ht _ _ ha hb da db f hf :=
    Sync.reconstruction ⟨ht,ha,hb,da,db⟩ (CoreAPI.extend ht) f hf

end OAI.NumberTheory.Langlands.ED.Code
