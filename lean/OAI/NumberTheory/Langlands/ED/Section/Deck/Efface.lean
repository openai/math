module

public import OAI.NumberTheory.Langlands.ED.Section.Deck
public import OAI.NumberTheory.Langlands.ED.Section.Frag

import OAI.NumberTheory.Langlands.ED.Section.Branch
import OAI.NumberTheory.Langlands.ED.Section.Short
import OAI.NumberTheory.Langlands.ShortExactA.Three
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Pencil effacement and exactness

Given a left exact functor on bundles, exact on the pencil sequences,
we prove simultaneously:

* Cokernels between positives are positive (if short exact in bundles).
* The functor is exact on positives.

For leftmost term a line, push forward along a pencil tree until split
(encoding the cumulative operation as an "excellent" mono). Then use
induction on that term.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac} [Abel C]

namespace Deck

open Mor bip

variable {J : Deck d C} {D : Set (Width d)} {X Y Z : C}

lemma extend_power {i : Mor X Y} {p : Mor Y Z} (hs : ShortExactA i p) (hz : J.vb Z)
    (z : Sec d) (h : z.width = ample d) (W) (u : Mor X (J.line W)) :
    ∃ (n : ℕ) (V : Width d) (f : Arrow W V), symbol f = z ^ n ∧
      ∃ g, i ≫ₐ g = u ≫ₐ J.line.map f := by
  obtain ⟨W, rfl⟩ : ∃ W', W = W' + 0 := ⟨W, (add_zero W).symm⟩
  obtain ⟨_,j,_,g,hj,hg,_⟩ := push hs (u ≫ₐ (J.mul W 0).inv)
  obtain ⟨n,f,hf,b,hb⟩ := J.efface (J.vb_line W) hz hj z h
  refine ⟨n,_, Division.tensor (Division.id W) f, ?_, g ≫ₐ b ≫ₐ (J.mul W _).hom, ?_⟩
  · rw [symbol_tensor, symbol_id, hf, one_mul]
  · rw [← seq_assoc, hg, seq_assoc, seq_assoc, ← seq_assoc j, hb, J.mul_nat, IsoA.inv_hom_seq]

/-- If extensible maps belong to P, and P is closed backwards under axis-pencil pairs,
then all maps to lines belong to P. -/
lemma saturation (hd : Front D) {i : Mor X Y} {p : Mor Y Z}
    (hs : ShortExactA i p) (hz : J.vb Z)
    (P : ∀ ⦃W⦄, Mor X (J.line W) → Prop)
    (base : ∀ ⦃W⦄, W ∈ D → ∀ f, P (i ≫ₐ f : Mor X (J.line W)))
    (step : ∀ ⦃W⦄, W ∈ D → ∀ (u : Mor X (J.line W)) j,
      P (u ≫ₐ J.line.map (s W j)) → P (u ≫ₐ J.line.map (t W j)) → P u)
    {W} (hw : W ∈ D) (u : Mor X (J.line W)) :
    P u := by
  rw [← seq_aid u, ← J.line_id]
  apply branch hd hw (fun _ f => P (u ≫ₐ J.line.map f))
  · intro z h
    obtain ⟨n,V,f,hf,g,hg⟩ := extend_power hs hz z h W u
    refine ⟨n,V,f,hf,?_⟩
    intro U hU a
    rw [J.line_comp, ← seq_assoc, ← hg, seq_assoc]
    exact base hU _
  · intro V hv f j hs ht
    apply step hv _ j
    · rwa [seq_assoc, ← J.line_comp]
    · rwa [seq_assoc, ← J.line_comp]

variable {R : Ac} [Abel R]

structure Good (J : Deck d C) (D : Set (Width d)) (F : Frag J.vb R) : Prop where
  left {X Y Z : C} (hx : J.vb X) (hz : J.vb Z)
    {i : Mor X Y} {p : Mor Y Z} (s : ShortExactA i p) :
    (F.map i).Monic ∧ ExactA (F.map i) (F.map p)
  axis {W} (hw : W ∈ D) (j : d) :
    (F.map (desc (-J.line.map (t (W + ED.axis j) j))
      (J.line.map (s (W + ED.axis j) j)))).Epic

variable (J D) in
def Excellent (F : Frag J.vb R) (i : Mor X Y) : Prop :=
  ∃ (Z : C) (p : Mor Y Z), ShortExactA i p ∧ J.Pos D Z ∧ (F.map p).Epic

variable {F : Frag J.vb R}

lemma Excellent.seq (hF : J.Good D F) (hx : J.Pos D X)
    {i : Mor X Y} (hi : J.Excellent D F i)
    {j : Mor Y Z} (hj : J.Excellent D F j) :
    J.Excellent D F (i ≫ₐ j) := by
  obtain ⟨A,p,s₁,ha,hp⟩ := hi
  obtain ⟨B,q,s₂,hb,hq⟩ := hj
  obtain ⟨T,r,f,g,s₃,s₄,hf,hg⟩ := join s₁ s₂
  have hy := hx.extension ha s₁
  have hz := hy.extension hb s₂
  have ht := ha.extension hb s₄
  refine ⟨_,r,s₃,ht,?_⟩
  intro x
  obtain ⟨z,hz'⟩ := hq (F.map g x)
  have h : F.map g (x - F.map r z) = 0 := by
    rw [Mor.map_sub, ← seq_apply, ← F.seq hz.vb ht.vb hb.vb, hg, hz', sub_self]
  obtain ⟨a,ha'⟩ := (hF.left ha.vb hb.vb s₄).2.exists_of_eq_zero h
  obtain ⟨y,rfl⟩ := hp a
  refine ⟨F.map j y + z, ?_⟩
  rw [Mor.map_add, ← seq_apply, ← F.seq hy.vb hz.vb ht.vb, ← hf,
    F.seq hy.vb ha.vb ht.vb, seq_apply, ha', sub_add_cancel]

lemma Excellent.id (F : Frag J.vb R) (hx : J.Pos D X) : J.Excellent D F (aid X) := by
  refine ⟨0,0,⟨?_,?_,?_⟩,hx.zero_left,?_⟩
  · exact fun x y h => by simpa using h
  · intro; simp
  · intro z; refine ⟨0, ?_⟩
    simpa using Mor.congr (Mor.aid_zero C).symm z
  · have hz : aid (F 0) = 0 := by
      rw [← F.id hx.zero_left.vb, Mor.aid_zero, F.zero hx.zero_left.vb hx.zero_left.vb]
    intro z; refine ⟨0, ?_⟩
    simpa using Mor.congr hz.symm z

lemma Excellent.both (hx : J.Pos D X) {X' Y' : C} (hx' : J.Pos D X')
    {i : Mor X Y} (hi : J.Excellent D F i)
    {j : Mor X' Y'} (hj : J.Excellent D F j) :
    J.Excellent D F (bip.map i j) := by
  obtain ⟨A,p,s₁,ha,hp⟩ := hi
  obtain ⟨B,q,s₂,hb,hq⟩ := hj
  refine ⟨_,bip.map p q,s₁.bip s₂,ha.bip hb,?_⟩
  have hy := hx.extension ha s₁
  have hy' := hx'.extension hb s₂
  intro x
  obtain ⟨y,e⟩ := hp (F.map fst x)
  obtain ⟨z,f⟩ := hq (F.map snd x)
  refine ⟨F.map inl y + F.map inr z, ?_⟩
  rw [Mor.map_add, ← seq_apply, ← F.seq hy.vb (hy.bip hy').vb (ha.bip hb).vb,
    ← seq_apply (F.map inr), ← F.seq hy'.vb (hy.bip hy').vb (ha.bip hb).vb, inl_map, inr_map,
    F.seq hy.vb ha.vb (ha.bip hb).vb, F.seq hy'.vb hb.vb (ha.bip hb).vb, seq_apply,
    seq_apply, e, f]
  simpa using Mor.congr (F.total ha.vb hb.vb (ha.bip hb).vb) x

lemma Good.excellent (hF : J.Good D F) (hd : Front D)
    {i : Mor X Y} {p : Mor Y Z} (hs : ShortExactA i p) (hz : J.vb Z)
    {W} (hw : W ∈ D) (u : Mor X (J.line W)) :
    ∃ (A : C) (f : Mor (J.line W) A), J.Excellent D F f ∧ ∃ g, i ≫ₐ g = u ≫ₐ f := by
  apply saturation hd hs hz (fun W u => ∃ (A : C) (f : Mor (J.line W) A),
    J.Excellent D F f ∧ ∃ g, i ≫ₐ g = u ≫ₐ f) _ _ hw
  · intro W hw g
    exact ⟨_,_, Excellent.id F (.line hw),g,(seq_aid _).symm⟩
  · rintro W hw u j ⟨A,f,hf,a,ha⟩ ⟨B,g,hg,b,hb⟩
    let r := lift (J.line.map (s W j)) (J.line.map (t W j))
    have hv := hd.step hw j
    have hr : J.Excellent D F r :=
      ⟨_,_, J.axis_short W j, .line (hd.step hv j), hF.axis hw j⟩
    refine ⟨_,_, hr.seq hF (.line hw) (hf.both (.line hv) (.line hv) hg), lift a b, ?_⟩
    apply ext_in <;> simp [ha, hb, r]

/-- Propagation along all short exact sequences with leftmost positive. -/
lemma Good.status (hF : J.Good D F) (hd : Front D) (hx : J.Pos D X)
    (hy : J.Pos D Y) (hz : J.vb Z)
    {i : Mor X Y} {p : Mor Y Z} (hs : ShortExactA i p) :
    J.Pos D Z ∧ (F.map p).Epic := by
  induction hx generalizing Y Z with
  | retract hx f r e ih =>
    obtain ⟨_,_,_,m,u,v,s,h,hu⟩ := retract_short hs f r e
    have hy' := (hy.bip hx).retract u v hu
    obtain ⟨hz',hq⟩ := ih hy' hz s
    rw [← h, F.seq hy'.vb hy.vb hz] at hq
    exact ⟨hz', hq.of_seq⟩
  | extension ha hb s ih jh =>
    obtain ⟨_,r,f,g,s₁,s₂,_,h⟩ := join s hs
    obtain ⟨ht,hr⟩ := ih hy (J.closed.extension hb.vb hz s₂) s₁
    obtain ⟨hz',hg⟩ := jh ht hz s₂
    rw [← h, F.seq hy.vb ht.vb hz]
    exact ⟨hz', hr.seq hg⟩
  | line hw =>
    obtain ⟨A, f, ⟨B,g,s,hb,hg⟩, h,e⟩ := hF.excellent hd hs hz hw (aid _)
    rw [aid_seq] at e
    obtain ⟨k,t,hk⟩ := cross hs s h e
    have ht := hy.extension hb t
    have ha := Pos.extension (.line hw) hb s
    refine ⟨ht.retract _ _ (inl_fst Z A), ?_⟩
    intro z
    let b := F.map (inl : Mor Z (bip Z A)) z
    obtain ⟨a, ea⟩ := hg (F.map k b)
    have : F.map k (b - F.map inr a) = 0 := by
      rw [Mor.map_sub, ← seq_apply (F.map inr), ← F.seq ha.vb ht.vb hb.vb, hk, ea, sub_self]
    obtain ⟨y, ey⟩ := (hF.left hy.vb hb.vb t).2.exists_of_eq_zero this
    use y
    rw [← lift_fst p h, F.seq hy.vb ht.vb hz, seq_apply, ey, Mor.map_sub]
    unfold b
    rw [← seq_apply, ← seq_apply, ← F.seq hz ht.vb hz, ← F.seq ha.vb ht.vb hz]
    simp [F.id hz, F.zero ha.vb hz]

lemma Pos.cok (hx : J.Pos D X) (hd : Front D) (hy : J.Pos D Y) (hz : J.vb Z)
    {i : Mor X Y} {p : Mor Y Z} (hs : ShortExactA i p) : J.Pos D Z := by
  have g : J.Good D (.ofAF _ (.id _)) :=
    ⟨fun {_ _ _} _ _ {_ _} s => ⟨s.monic, s.exact⟩, fun {W} _ j => (J.axis_short W j).epic⟩
  exact (g.status hd hx hy hz hs).1

lemma Good.short (hF : J.Good D F) (hd : Front D)
    (hx : J.Pos D X) (hz : J.Pos D Z)
    {i : Mor X Y} {p : Mor Y Z} (hs : ShortExactA i p) :
    ShortExactA (F.map i) (F.map p) :=
  ⟨(hF.left hx.vb hz.vb hs).1, (hF.left hx.vb hz.vb hs).2,
    (hF.status hd hx (hx.extension hz hs) hz.vb hs).2⟩

end Deck

end OAI.NumberTheory.Langlands.ED.Section
