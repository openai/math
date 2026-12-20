module

public import OAI.NumberTheory.BSD.C13.Mixed.Spec
public import OAI.NumberTheory.BSD.C13.Light.Walk
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C06.Lex.Length

import OAI.NumberTheory.BSD.C13.Mixed.Market
import OAI.NumberTheory.BSD.C13.Frame.Positive
import OAI.NumberTheory.BSD.C13.Factor
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.C13.Light.Charge
import OAI.NumberTheory.BSD.C13.Light.Call
import OAI.NumberTheory.BSD.C03.Ops
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C03.Slope.Sum
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import Mathlib.Tactic.LinearCombination

noncomputable section

/-! ## Split frames -/

namespace OAI.NumberTheory.BSD.C13.Mixed

open Filter Topology
open scoped ComplexOrder

variable {J : Scope} (S : Split J)

def vectors : Submodule ℚ Width where
  carrier := {x | GoodWidthIn J x}
  zero_mem' := GoodWidthIn.zero
  add_mem' := GoodWidthIn.add
  smul_mem' t _ h := GoodWidthIn.qsmul h S.allDiv t

lemma good {S : Split J} (x : vectors S) : GoodWidthIn J x := x.2

def blocks : Blocks (vectors S) where
  m := S.mm.restrict (fun _ h => GoodWidthIn.mm' S h)
  b := S.mu.restrict (fun _ h => GoodWidthIn.mu S h)
  u := S.uu.restrict (fun _ h => GoodWidthIn.uu' S h)
  split x := Subtype.ext (S.parts x)
  mm x := Subtype.ext (S.mm_mm x)
  mu x := Subtype.ext (S.mm_uu x)
  um x := Subtype.ext (S.uu_mm x)
  uu x := Subtype.ext (S.uu_uu x)
  ub x := Subtype.ext (S.uu_mu x)
  bm x := Subtype.ext (S.mu_mm x)
  bu x := Subtype.ext (S.mu_uu x)
  bb x := Subtype.ext (S.mu_mu x)
  mb x := Subtype.ext (S.mm_mu x)

lemma complete (x : vectors S) : ∃ p : vectors S, 0 ≤ (p:Width) ∧ S.mu x = S.mu p := by
  obtain ⟨p, g, h, e⟩ := S.exists_nonneg_mu (good x)
  exact ⟨⟨p,g⟩, h, e.symm⟩

def space : Space (vectors S) where
  toBlocks := blocks S
  Step x := EStep J x
  Up x := 0 ≤ (x:Width)
  m_step h := (h.mm S).mono S.m_sub
  u_step h := (h.uu S).mono S.u_sub
  scale_step t _ h := h.scale S t
  smul_step ht h := h.smul ht
  up h := h.nonneg
  scale_up t x h := S.scale_nonneg (good x).2 h t
  smul_up {t x} ht h := by
    change 0 ≤ t • (x:Width)
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact smul_nonneg (Rat.cast_nonneg.mpr ht) h
  complete x := by
    obtain ⟨p, h, e⟩ := complete S x
    exact ⟨p, h, Subtype.ext e⟩
  gen P h0 ha hs x := by
    obtain ⟨p, h, e⟩ := complete S x
    have : P p := S.psd_induction (p := fun z => ∀ g, P ⟨z,g⟩) (good p) h (fun _ => h0)
      (fun z hz _ => hs _ ⟨_, hz, rfl⟩)
      (fun z y gz gy _ _ p q _ => ha _ _ (p gz) (q gy)) (good p)
    rw [← sub_add_cancel x p]
    exact ha _ _ (hs _ ⟨0, EStep.zero, by
      rw [map_sub, map_zero, sub_eq_zero]
      exact Subtype.ext e⟩) this

def region (T : Width) : Region (space S) where
  ok x := S.pos x ∧ S.inTail T x
  along {x y} h e := by
    have e' : S.mm y = S.mm x := congrArg Subtype.val e
    exact ⟨h.1.mono_mm (good y) e'.ge, h.2.mono_mm (good y) e'.ge⟩
  step h p := ⟨h.1.add_step p, h.2.add_step p⟩
  small h p := (h.1.open_add (good p)).and (h.2.open_add (good p))

abbrev Sales (d : Width → ℝ) := Market (space S) (fun x => d x)

variable {S} {d e : Width → ℝ} {Q : Sales S d}

lemma hasLeading (H : Sound (region S 0) Q) : S.HasLeading d where
  scale_shift {x w} hx hw h :=
    H.leading_scale_shift (x := ⟨x,hx.good⟩) (w := ⟨w,hw.good⟩)
      ⟨hw,hw⟩ (Subtype.ext h.symm)
  nonpos {x} hx hu := by
    have a : S.leading d x ≤ d (S.mm x + S.uu x) - d (S.mm x) :=
      H.leading_le (x := ⟨x,hx.good⟩) ⟨hx,hx⟩
    rwa [hu, add_zero, sub_self] at a

lemma leading_nested (H : Sound (region S 0) Q)
    {P : Sales S e} (G : Sound (region S 0) P) (M : Sales S (d-e))
    {x} (hx : S.pos x) (hu : S.uu x = 0) :
    S.leading d x ≤ S.leading e x :=
  H.leading_compare G M (x := ⟨x,hx.good⟩) ⟨hx,hx⟩ (Subtype.ext hu)

lemma hasFlatLeading {T} (H : Sound (region S T) Q)
    (h : (region S T).DConvex (fun x => d x)) :
    S.HasFlatLeading T d where
  degree_second {x p} hx ht hp := by
    rw [two_mul, two_mul, ← sub_sub, ← sub_sub]
    exact H.second h (x := ⟨x,hx.good⟩) (p := ⟨p,hp.good⟩) ⟨hx,ht⟩ hp
  affine {x p} hx ht hp := by
    rw [← sub_eq_zero, add_sub_right_comm, two_mul, ← sub_sub]
    exact H.affine h (x := ⟨x,hx.good⟩) (p := ⟨p,hp.good⟩) ⟨hx,ht⟩ hp

end OAI.NumberTheory.BSD.C13.Mixed

/-! ## Row-swap inequality -/

namespace OAI.NumberTheory.BSD.C13.Mixed

open ShaFiniteness Stage Obj

section chase

variable {S : Stage} {U V C X Y M Z K : S.Obj}

theorem lift_along {i : K ⟶ₒ X} {r : X ⟶ₒ Y} (hi : i.LExact r) (u : U ⟶ₒ X)
    (h : ∀ x, r (u x) = 0) :
    ∃ p : U ⟶ₒ K, ∀ x, i (p x) = u x := by
  let e := i.subIso hi.injective hi.exact.range
  have hker : u.range ≤ r.ker := Hom.range_le_ker.mpr (Hom.ext h)
  let g := u.restrict r.ker hker
  exact ⟨e.symm.hom ∘ₒ g, fun x => congrArg r.ker.incl (e.apply_symm_apply (g x))⟩

theorem outer_row {u : U ⟶ₒ X} {r : X ⟶ₒ Y} {v : V ⟶ₒ Y} {s : Y ⟶ₒ Z} {i : K ⟶ₒ X}
    (hu : u.LExact r) (hv : v.LExact s) (hi : i.LExact (s ∘ₒ r)) :
    ∃ (p : U ⟶ₒ K) (q : K ⟶ₒ V), p.LExact q := by
  obtain ⟨p, hp⟩ := lift_along hi u (fun x => by rw [Hom.comp_apply, hu.exact.apply_eq_zero, _root_.map_zero])
  obtain ⟨q, hq⟩ := lift_along hv (r ∘ₒ i) hi.exact.apply_eq_zero
  simp only [Hom.comp_apply] at hq
  refine ⟨p, q, ?_, Hom.exact_iff.mpr fun x => ⟨?_, ?_⟩⟩
  · intro a b e
    exact hu.injective (by rw [← hp, ← hp, e])
  · rintro ⟨a,rfl⟩
    apply hv.injective
    rw [hq, hp, hu.exact.apply_eq_zero, map_zero]
  · intro h
    have hz : r (i x) = 0 := by rw [← hq, h, map_zero]
    obtain ⟨a,ha⟩ := hu.exact.exists_eq hz
    exact ⟨a, hi.injective ((hp a).trans ha)⟩

theorem inner_row {i : K ⟶ₒ X} {f : X ⟶ₒ M} {c : C ⟶ₒ M} {t : M ⟶ₒ Z}
    (hc : c.LExact t) (hi : i.LExact (t ∘ₒ f)) :
    ∃ (p : K ⟶ₒ X ×ₒ C) (q : X ×ₒ C ⟶ₒ M), p.LExact q := by
  obtain ⟨g,hg⟩ := lift_along hc (f ∘ₒ i) hi.exact.apply_eq_zero
  simp only [Hom.comp_apply] at hg
  refine ⟨i.prod g, f ∘ₒ fst X C - c ∘ₒ snd X C,
    fun _ _ e => hi.injective (congrArg (fst X C) e),
    Hom.exact_iff.mpr fun x => ?_⟩
  rw [Hom.sub_apply, sub_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨a,rfl⟩
    exact (hg a).symm
  · rcases x with ⟨x,y⟩
    intro (h : f x = c y)
    have hz : (t ∘ₒ f) x = 0 := by rw [Hom.comp_apply, h, hc.exact.apply_eq_zero]
    obtain ⟨a,ha⟩ := hi.exact.exists_eq hz
    have hb : g a = y := hc.injective (by rw [hg, ha, h])
    exact ⟨a, Prod.ext ha hb⟩

end chase

section rows
variable {S : Stage} {U X Y Z M : S.Obj}

theorem twice_lex {u : U ⟶ₒ X} {r : X ⟶ₒ Y} (h : u.LExact r) :
    (u.prodMap u).LExact (r.prodMap r) := by
  constructor
  · intro a b e
    exact Prod.ext (h.injective (congrArg (fst X X) e)) (h.injective (congrArg (snd X X) e))
  · refine Hom.exact_iff.mpr fun a => ⟨?_, ?_⟩
    · rintro ⟨⟨x,y⟩,rfl⟩
      exact Prod.ext (h.exact.apply_eq_zero x) (h.exact.apply_eq_zero y)
    · rcases a with ⟨x,y⟩
      intro e
      obtain ⟨w,hw⟩ := h.exact.exists_eq (show r x = 0 from congrArg (fst Y Y) e)
      obtain ⟨z,hz⟩ := h.exact.exists_eq (show r y = 0 from congrArg (snd Y Y) e)
      exact ⟨(w,z), Prod.ext hw hz⟩

def row (a b : X ⟶ₒ Y) : X ×ₒ X ⟶ₒ Y := a ∘ₒ fst X X + b ∘ₒ snd X X

def lifts (t : M ⟶ₒ Z) (r : X ⟶ₒ Z) : Prop := ∃ f, t ∘ₒ f = r

theorem comp_row (f : M ⟶ₒ Z) (a b : X ⟶ₒ M) :
    f ∘ₒ row a b = row (f ∘ₒ a) (f ∘ₒ b) := by unfold row; rw [Hom.comp_add]; rfl

theorem lifts_row {t : M ⟶ₒ Z} {a b : X ⟶ₒ Z} (ha : lifts t a) (hb : lifts t b) :
    lifts t (row a b) := by
  rcases ha with ⟨f,rfl⟩
  rcases hb with ⟨g,rfl⟩
  exact ⟨row f g, comp_row _ _ _⟩

theorem lifts_square {t : M ⟶ₒ Z} {r r' : X ⟶ₒ Y} {s s' : Y ⟶ₒ Z}
    (h : lifts t (s ∘ₒ r)) (h' : lifts t (s ∘ₒ r'))
    (i : lifts t (s' ∘ₒ r)) (i' : lifts t (s' ∘ₒ r')) :
    lifts t (row s s' ∘ₒ (row r r').prodMap (row r r')) := by
  change lifts t (row (s ∘ₒ row r r') (s' ∘ₒ row r r'))
  rw [comp_row, comp_row]
  exact lifts_row (lifts_row h h') (lifts_row i i')

theorem lifts_combo {a b : M ⟶ₒ Z} {r : X ⟶ₒ Z} (f g : X ⟶ₒ M)
    (e : a ∘ₒ f + b ∘ₒ g = r) : lifts (row a b) r :=
  ⟨f.prod g, e⟩

end rows

section price
variable {A : AC}

/-- Properties of call price at a fixed strike. -/
structure Price (P : A.Bundle → ℝ) : Prop where
  prod (X Y) : P (X ×ᵦ Y) = P X + P Y
  lexact (U X Y : A.Bundle) {i : U.obj ⟶ₒ X.obj} {r : X.obj ⟶ₒ Y.obj} :
    i.LExact r → P X ≤ P U + P Y

variable {P : A.Bundle → ℝ}

theorem Price.ineq (H : Price P)
    (U V C X Y M Z : A.Bundle)
    {u : U.obj ⟶ₒ X.obj} {r : X.obj ⟶ₒ Y.obj}
    {v : V.obj ⟶ₒ Y.obj} {s : Y.obj ⟶ₒ Z.obj}
    {c : C.obj ⟶ₒ M.obj} {t : M.obj ⟶ₒ Z.obj}
    (hu : u.LExact r) (hv : v.LExact s) (hc : c.LExact t) (l : lifts t (s ∘ₒ r)) :
    P X + P C ≤ P U + P V + P M := by
  rcases l with ⟨f,hf⟩
  let g := s ∘ₒ r
  let K := AC.Bundle.mkObj A g.ker.sub (X.free.sub _)
  obtain ⟨_, _, h⟩ := outer_row hu hv g.lexact_ker
  have hi : g.ker.incl.LExact (t ∘ₒ f) := hf.symm ▸ g.lexact_ker
  obtain ⟨_, _, h'⟩ := inner_row hc hi
  rw [← H.prod]
  exact (H.lexact K (X ×ᵦ C) M h').trans (add_le_add_left (H.lexact U K V h) _)

variable {W : Type*} [AddCommGroup W]

def RowOK (F : W → A.Bundle) (x p : W)
    (r : ((F (x-p)).obj ×ₒ (F (x-p)).obj) ⟶ₒ (F x).obj) : Prop :=
  ∃ i : (F (x-p-p)).obj ⟶ₒ _, i.LExact r

theorem Price.swap (H : Price P)
    (F : W → A.Bundle) (x z u v : W)
    {r s t}
    (hr : RowOK F (x-v) u r) (hs : RowOK F x v s) (ht : RowOK F x z t)
    (l : lifts t (s ∘ₒ r.prodMap r)) :
    Swap (fun w => P (F w)) x z u v := by
  obtain ⟨_, h⟩ := hr
  obtain ⟨_, k⟩ := hs
  obtain ⟨_, j⟩ := ht
  constructor
  · have a := H.lexact (F (x-z-z)) (F (x-z) ×ᵦ F (x-z)) (F x) j
    rw [H.prod] at a
    dsimp only [d2]
    linear_combination a
  · let twice (w : W) := F w ×ᵦ F w
    have a := H.ineq (twice (x-v-u-u)) (F (x-v-v)) (F (x-z-z))
      (twice (x-v-u) ×ᵦ twice (x-v-u)) (twice (x-v)) (twice (x-z)) (F x)
      (twice_lex h) k j l
    simp only [twice, H.prod] at a
    dsimp only [d2]
    linear_combination a

end price

open RankCircuits.EC (Geo)
open AG

variable {E : Geo} {J : Scope} {A : AC} (F : BLex (widthChart E J) A)

def markRow (x : Width) {u} (f : MarkPair E u) :=
  row (F.over.act (x-u) x f.s) (F.over.act (x-u) x f.t)

variable [EncodeAPI] [stage.GradeAPI]

theorem rowOK (x : Width) {u} (hu : GoodWidthIn J u) (f : MarkPair E u) :
    RowOK F.eval x u (markRow F x f) := by
  have n : NoBase f.t (-f.s) := fun p =>
    (f.noBase p).symm.imp id (fun h => neg_ne_zero.mpr h)
  have h := F.over.lExact_pencil (x-u-u) hu hu f.t_mem (neg_mem f.s_mem) n
  rw [sub_add_cancel, sub_add_cancel, neg_neg] at h
  exact ⟨_, h⟩

theorem factors_lift {x z u v}
    (hx : GoodWidthIn J x) (hz : GoodWidthIn J z)
    (hu : GoodWidthIn J u) (hv : GoodWidthIn J v)
    {f : MarkPair E u} {g : MarkPair E v} {j : MarkPair E z}
    (h : f.Factors g j) {a b} (ha : f.Uses a) (hb : g.Uses b) :
    lifts (markRow F x j) (F.over.act (x-v) x b ∘ₒ F.over.act (x-v-u) (x-v) a) := by
  obtain ⟨s, hs, t, ht, e⟩ := h ha hb
  apply lifts_combo (F.over.act _ _ s) (F.over.act _ _ t)
  have d := (hx.sub hv).sub hu
  have sub : x-z-(x-v-u)=u+v-z := by abel
  rw [← F.over.act_mul d (hx.sub hv) hx (by simpa using hb.mem) (by simpa using ha.mem),
      mul_comm b, e, LexMod.act_add,
      F.over.act_mul d (hx.sub hz) hx (by simpa using j.s_mem) (by rwa [sub]),
      F.over.act_mul d (hx.sub hz) hx (by simpa using j.t_mem) (by rwa [sub])]

theorem factors_swap (t : ℝ) {x z u v}
    (hx : GoodWidthIn J x) (hz : GoodWidthIn J z)
    (hu : GoodWidthIn J u) (hv : GoodWidthIn J v)
    (factor : ∃ f : MarkPair E u, ∃ g : MarkPair E v, ∃ j : MarkPair E z, f.Factors g j) :
    Swap (fun w => (F.eval w).call t) x z u v := by
  obtain ⟨f,g,j,h⟩ := factor
  have price : Price (fun W : A.Bundle => W.call t) :=
    ⟨fun X Y => X.call_prod Y t, fun U X Y _ _ a => U.call_le_of_lexact X Y a t⟩
  refine price.swap _ _ _ _ _
    (rowOK F _ hu f) (rowOK F _ hv g) (rowOK F _ hz j) ?_
  apply lifts_square <;> apply factors_lift F hx hz hu hv h <;>
    first | exact .inl rfl | exact .inr rfl

variable [MarkAPI] [MarkRR]

omit [EncodeAPI] [stage.GradeAPI] in
theorem factor (E : Geo) (S : Split J) {p} (hp : EStep J p) :
    ∃ f : MarkPair E ((8:ℚ) • S.mm p), ∃ g : MarkPair E ((8:ℚ) • S.uu p),
      ∃ j : MarkPair E p, f.Factors g j := by
  obtain ⟨x,r,hx,hr,rfl⟩ := hp
  rw [map_smul, map_smul, S.mm_outer, S.uu_outer, smul_smul, smul_smul]
  obtain ⟨f,h⟩ := MarkPair.factor E (hx.mRow S).1 (show (4:ℚ)<8 by decide) hr.le
  specialize h (hx.uRow S).1
  rw [S.row_parts hx.2] at h
  exact ⟨f,h⟩

/-- Swap inequality for call prices of a left-exact bundle module. -/
theorem swap_call {S : Split J} (t : ℝ) (x : vectors S)
    {p} (hp : (space S).Step p) :
    Swap (fun w : vectors S => (F.eval w).call t) x p
      ((8:ℚ) • (space S).m p) ((8:ℚ) • (space S).u p) :=
  factors_swap F t (good x) (good p)
    (good ((8:ℚ) • (space S).m p)) (good ((8:ℚ) • (space S).u p))
    (factor E S hp)

end OAI.NumberTheory.BSD.C13.Mixed

/-! ## Markets and Light -/

namespace OAI.NumberTheory.BSD.C13.Mixed

open RankCircuits.EC (Geo)
open BLex AG Filter Topology
open scoped ComplexOrder

section

variable {E : Geo} {J : Scope} {A : AC} {F : BLex (widthChart E J) A}
variable {S : Split J} {X Y : F.RCut} {d : Width → ℝ}

def call (X Y : F.RCut) (t : ℝ) (x : Width) : ℝ :=
  (F.eval x).D.callBetween (X.eval x) (Y.eval x) (-t)

lemma put_eq (X Y : F.RCut) (t : ℝ) (x : Width) :
    (F.eval x).D.putBetween (X.eval x) (Y.eval x) (-t) =
    call X Y t x - (Y.degree x - X.degree x) + (-t) * (Y.len x - X.len x) := rfl

lemma call_bot (Y : F.RCut) (t : ℝ) (x : Width) :
    call ⊥ Y t x = (Y.sat.eval x).call (-t) :=
  congrFun ((F.eval x).call_sub (Y.rational_eval x)).symm (-t)

variable [LexLength] [ChargeAPI]
variable (L : Light S F) (B : F.gen.Blind S)

include L B in
lemma twist (Y : F.RCut) (x p : vectors S) (t : ℚ) :
    Y.degree ((x:Width) + t • S.uu p) =
    Y.degree x + t * S.charge Y.degree x p := by
  rw [← L.charge_qsmul B Y (good x) (good p),
    L.charge_eq B Y (good x) ((good p).qsmul S.allDiv t), map_smul, add_sub_cancel]

variable [MarkAPI]

/-- A market for any interval of cuts (needed also for comparison). -/
def sales (h : X ≤ Y) (e : d = Y.degree - X.degree) : Sales S d where
  r x := Y.len x - X.len x
  call t x := call X Y t x
  rank {x y} m :=
    congrArg₂ _ (Y.blind_length B (good x) (good y) (congrArg Subtype.val m))
      (X.blind_length B (good x) (good y) (congrArg Subtype.val m))
  le t x := by
    have a := (F.eval x).D.putBetween_nonneg
      (show X.eval x ≤ Y.eval x from h _) (Y.rational_eval x) (-t)
    rw [put_eq] at a
    rw [e, Pi.sub_apply]
    linear_combination a
  tendsto x := by
    have a := ((F.eval x).closed_D.tendsto_putBetween
      (X.rational_eval x) (show X.eval x ≤ Y.eval x from h _) (Y.rational_eval x)).comp
        tendsto_neg_atTop_atBot
    have b := a.add_const (d x)
    rw [zero_add] at b
    apply b.congr
    intro t
    rw [Function.comp_apply, put_eq, e, Pi.sub_apply]
    ring
  mono t {x y} hxy :=
    RCut.callBetween_mono h (good x) (good y) (sub_nonneg.mp hxy) (-t)
  put t {x y} hxy hr := by
    have a := RCut.putBetween_anti h (good x) (good y) (sub_nonneg.mp hxy) hr (-t)
    rw [put_eq, put_eq, hr] at a
    rw [e, Pi.sub_apply, Pi.sub_apply]
    linear_combination a
  twist x p t := by
    change d ((x:Width) + t • S.uu p) = d x + t * S.charge d x p
    rw [e, Pi.sub_apply, twist L B Y, twist L B X]
    simp only [Split.charge, Pi.sub_apply]
    ring

def absSales (Y : F.RCut) : Sales S Y.degree :=
  sales L B (bot_le (a := Y)) (by ext; simp)

variable [EncodeAPI] [stage.GradeAPI]

omit [ChargeAPI] in
lemma convex {T} (flat : ∀ x, S.pos x → S.inTail T x → Y.Good x) :
    (region S T).DConvex (fun x => Y.degree x) ∧
    (region S T).DConvex (fun x => Y.len x) := by
  constructor
  · intro x p hx hp
    have a : 2 * Y.degree (x+p : vectors S) ≤ Y.degree x + Y.degree (x+p+p : vectors S) :=
      Y.degree_convex_of_good (flat x hx.1 hx.2) (EStep.toSquareStep hp)
    dsimp only [diff]
    linear_combination a
  · intro x p hx hp
    have a : 2 * Y.len (x+p : vectors S) = Y.len x + Y.len (x+p+p : vectors S) :=
      (flat x hx.1 hx.2).len_affine (EStep.toSquareStep hp)
    dsimp only [diff]
    linear_combination a.le

variable [MarkRR]

lemma sound (g : ∀ W, S.pos W → F.gen.Good W) (Y : F.RCut) (T) :
    Sound (region S T) (absSales L B Y) where
  swap t x {_} hp := by
    have e : (absSales L B Y).call t = fun w : vectors S => (Y.sat.eval w).call (-t) :=
      funext fun w => call_bot Y t w
    rw [e]
    exact swap_call _ _ x hp
  complement := by
    let Z : F.RCut := ⊤
    let P := sales L B (show Y ≤ Z from le_top) rfl
    refine ⟨_, P, ?_⟩
    have d : (fun x : vectors S => Y.degree x) + (fun x : vectors S => (Z.degree-Y.degree) x)
        = fun x : vectors S => Z.degree x := by ext x; simp
    have r : (absSales L B Y).r + P.r = fun x : vectors S => Z.len x := by
      ext x
      change Y.len x - (⊥ : F.RCut).len x + (Z.len x - Y.len x) = Z.len x
      simp
    rw [d, r]
    exact convex fun x h _ => LexMod.Cut.top_good.mpr (g x h)

end

public theorem api [LexLength] [ChargeAPI] [MarkAPI] [MarkRR] [EncodeAPI] [stage.GradeAPI] :
    MixedAPI where
  hasLeading {_ _ _ S F} L g X :=
    hasLeading (sound L (F.gen.blind_of_good S (fun x => g x)) g X 0)
  leading_nested {_ _ _ S F} L g {_ _} h {_} hx hu := by
    have b := F.gen.blind_of_good S (fun x => g x)
    exact leading_nested (sound L b g _ 0) (sound L b g _ 0) (sales L b h rfl) hx hu
  hasFlatLeading {_ _ _ S F} L g X {_} flat :=
    hasFlatLeading (sound L (F.gen.blind_of_good S (fun x => g x)) g X _) (convex flat).1

end OAI.NumberTheory.BSD.C13.Mixed
