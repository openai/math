module

public import OAI.NumberTheory.BSD.C13.Amplify.Step
public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth
public import OAI.NumberTheory.BSD.C12.BLex.Width
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.CutProd

set_option autoImplicit false
@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.EC (Geo)

-- Speed up synthesis of Module Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C13.Amplify
variable {E : Geo} {I : Scope} {C : Stage}
    (F : LexMod (widthChart E I) C)

/-- Cut family (independent of any compatibility). -/
abbrev Screen := ∀ W, (F.eval W).Cut

/-- Section compatibility on valid widths. -/
def Steady (X : Screen F) : Prop :=
  ∀ ⦃U V⦄, GoodWidthIn I U → GoodWidthIn I V →
    ∀ s ∈ marks E (V-U), (F.act U V s).map (X U) ≤ X V

variable {U V W H : Width}

/-- Pencil row arrow. -/
def row (h : MarkPair E H) (U V : Width) :
    (F.eval U ×ₒ F.eval U) ⟶ₒ F.eval V :=
  (F.act U V (-h.t)).desc (F.act U V h.s)

/-- Image by a section. -/
def after (N : Screen F) (H : Width) (s : MarkVal) : Screen F :=
  fun V => (F.act _ V s).map (N (V-H))

def span (N : Screen F) (h : MarkPair E H) : Screen F :=
  fun V => (row F h _ V).map ((N (V-H)).prod (N (V-H)))

variable (N X : Screen F)

/-- Inputs in N landing in X, called L. -/
def room (H : Width) (s : MarkVal) : Screen F :=
  fun U => N U ⊓ (F.act U (U+H) s).comap (X (U+H))

/-- Extension of X also containing the images of N. -/
def wing (H : Width) (s : MarkVal) : Screen F :=
  fun V => X V ⊔ after F N H s V

/-- Missing rank of inputs. -/
def defect (H : Width) (s : MarkVal) (U : Width) : ℝ :=
  len (N U) - len (room F N X H s U)

section elementary

lemma span_apply (h : MarkPair E H) (e : V = U+H) :
    span F N h V = (row F h U V).map ((N U).prod (N U)) := by
  have : V-H = U := sub_eq_iff_eq_add.mpr e
  rw [span, this]

lemma span_eq (h : MarkPair E H) (V) :
    span F N h V = after F N H (-h.t) V ⊔ after F N H h.s V := by
  rw [span, Obj.Cut.prod_eq_sup, Obj.Hom.map_sup, ← Obj.Hom.comp_map, ← Obj.Hom.comp_map]
  simp [row, after]

lemma room_apply (s : MarkVal) (e : V = U+H) :
    room F N X H s U = N U ⊓ (F.act U V s).comap (X V) := by
  subst V; rfl

lemma room_le (H s U) : room F N X H s U ≤ N U := inf_le_left

lemma gap_room (H s U) : gap (N U) (room F N X H s U) = defect F N X H s U :=
  gap_of_ge (room_le ..)

lemma defect_wing (H s U) :
    defect F N X H s U = len (wing F N X H s (U+H)) - len (X (U+H)) := by
  rw [wing, sup_comm, ← gap_eq_sup, after, add_sub_cancel_right, Obj.Hom.gap_map]
  exact (gap_eq ..).symm

variable {F N X}

lemma lands [C.Strict] {s} (h : defect F N X H s U ≤ 0) (e : V = U+H) :
    (F.act U V s).map (N U) ≤ X V := by
  apply Obj.Hom.map_le.mpr
  rw [defect, room_apply F N X s e, ← gap_eq] at h
  exact gap_eq_zero.mp (h.antisymm (gap_nonneg ..))

lemma defect_le_add {J s a b}
    (h : room F N X J a U ⊓ room F N X J b U ≤ room F N X H s U) :
    defect F N X H s U ≤ defect F N X J a U + defect F N X J b U := by
  rw [← gap_room, ← gap_room, ← gap_room]
  apply (gap_anti_right (N U) h).trans
  simpa only [inf_idem] using gap_inf_le (N U) (N U) (room F N X J a U) (room F N X J b U)

lemma steady_sup (hn : Steady F N) (hx : Steady F X) :
    Steady F (fun W => N W ⊔ X W) := by
  intro U V hu hv s hs
  rw [Obj.Hom.map_sup]
  exact sup_le_sup (hn hu hv s hs) (hx hu hv s hs)

lemma Steady.mem (hn : Steady F N) (hu : GoodWidthIn I U) (hv : GoodWidthIn I V)
    {s : MarkVal} (hs : s ∈ marks E H) (e : V-U = H)
    {x : F.eval U} (hx : x ∈ N U) : F.act U V s x ∈ N V :=
  Obj.Hom.map_le.mp (hn hu hv s (e.symm ▸ hs)) hx

end elementary

/-- Multiplication identity we will use. -/
def Multiplies : Prop :=
  ∀ ⦃U V W⦄, GoodWidthIn I U → GoodWidthIn I V → GoodWidthIn I W →
  ∀ s ∈ marks E (V-U), ∀ t ∈ marks E (W-V),
    (F.act V W t).comp (F.act U V s) = F.act U W (s*t)

variable {F N X} (hm : Multiplies F)
include hm

lemma Multiplies.apply {D G s t}
    (hu : GoodWidthIn I U) (hv : GoodWidthIn I V) (hw : GoodWidthIn I W)
    (hs : s ∈ marks E D) (ht : t ∈ marks E G) (e : V-U = D) (d : W-V = G) (x : F.eval U) :
    F.act V W t (F.act U V s x) = F.act U W (s*t) x :=
  DFunLike.congr_fun (hm hu hv hw s (e.symm ▸ hs) t (d.symm ▸ ht)) x

lemma steady_after {s} (hn : Steady F N)
    (hh : GoodWidthIn I H) (hs : s ∈ marks E H) :
    Steady F (after F N H s) := by
  intro U V hu hv t ht
  apply Obj.Hom.map_le.mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Obj.Hom.mem_map.mp hy
  have u := hu.sub hh
  have v := hv.sub hh
  refine Obj.Hom.mem_map.mpr ⟨_, hn.mem u v ht (by abel) hx, ?_⟩
  rw [hm.apply u v hv ht hs (by abel) (by abel), hm.apply u hu hv hs ht (by abel) rfl, mul_comm]

lemma steady_span (hn : Steady F N) (hh : GoodWidthIn I H) (h : MarkPair E H) :
    Steady F (span F N h) := by
  rw [funext (span_eq F N h)]
  exact steady_sup (steady_after hm hn hh (neg_mem h.t_mem)) (steady_after hm hn hh h.s_mem)

lemma steady_wing {s} (hn : Steady F N) (hx : Steady F X)
    (hh : GoodWidthIn I H) (hs : s ∈ marks E H) :
    Steady F (wing F N X H s) :=
  steady_sup hx (steady_after hm hn hh hs)

lemma steady_room {s} (hn : Steady F N) (hx : Steady F X)
    (hh : GoodWidthIn I H) (hs : s ∈ marks E H) :
    Steady F (room F N X H s) := by
  intro U V hu hv t ht
  apply Obj.Hom.map_le.mpr
  rintro x ⟨n, hx'⟩
  refine ⟨hn.mem hu hv ht rfl n, ?_⟩
  have u := hu.add hh
  have v := hv.add hh
  change F.act U (U+H) s x ∈ X (U+H) at hx'
  change F.act V (V+H) s (F.act U V t x) ∈ X (V+H)
  rw [hm.apply hu hv v ht hs rfl (by abel), mul_comm,
    ← hm.apply hu u v hs ht (by abel) (by abel)]
  exact hx.mem u v ht (by abel) hx'

/-- A fixed through-pair can be replaced by another pair as in
`MarkPair.factor`, bounding defects by a sum, assuming the second
pencil of the product permits cancellation. -/
lemma defect_factor {K D J}
    (hx : Steady F X)
    (hk : GoodWidthIn I K) (hd : GoodWidthIn I D) (hj : GoodWidthIn I J)
    {f : MarkPair E K} {g : MarkPair E D} {j : MarkPair E J}
    (fac : f.Factors g j)
    (cancel : ∀ W, GoodWidthIn I W → ∀ x : F.eval W,
      F.act W (W+D) g.s x ∈ X (W+D) →
      F.act W (W+D) g.t x ∈ X (W+D) → x ∈ X W)
    {s} (hs : f.Uses s) (hu : GoodWidthIn I U) :
    defect F N X K s U ≤ defect F N X J j.s U + defect F N X J j.t U := by
  have a := hu.add hk
  have b := a.add hd
  have c := hu.add hj
  have e : U+K+D-(U+J) = K+D-J := by abel
  have d : U+J-U = J := by abel
  apply defect_le_add
  rintro x ⟨⟨n,sx⟩,-,tx⟩
  have go {t} (ht : g.Uses t) :
      F.act _ (U+K+D) t (F.act U (U+K) s x) ∈ X (U+K+D) := by
    obtain ⟨u, uok, v, vok, eq⟩ := fac hs ht
    rw [hm.apply hu a b hs.mem ht.mem (by abel) (by abel), eq, F.act_add]
    rw [Obj.Hom.add_apply, ← hm.apply hu c b j.s_mem uok d e,
      ← hm.apply hu c b j.t_mem vok d e]
    exact (X _).add_mem (hx.mem c b uok e sx) (hx.mem c b vok e tx)
  exact ⟨n, cancel _ a (F.act U (U+K) s x) (go (.inl rfl)) (go (.inr rfl))⟩

end OAI.NumberTheory.BSD.C13.Amplify

namespace OAI.NumberTheory.BSD.C13.Amplify
variable {E : Geo} {I : Scope} {C : Stage} {F : LexMod (widthChart E I) C}
    (N : F.Cut)
variable {U V W H : Width}

lemma act_le (U V s) : (F.act U V s).map (N.eval U) ≤ N.eval V :=
  N.map_le ..

lemma steady : Steady F N.eval :=
  fun _ _ _ _ _ _ => act_le ..

lemma span_le (h : MarkPair E H) (V) :
    span F N.eval h V ≤ N.eval V := by
  rw [span_eq]
  exact sup_le (act_le ..) (act_le ..)

/-- Commute along each entry and inclusion. -/
lemma after_eq (H s V) :
    after F N.eval H s V =
      (N.eval V).incl.map (N.sub.act (V-H) V s).range := by
  rw [after, Obj.Hom.range, ← Obj.Hom.comp_map]
  have nat : (N.eval V).incl.comp (N.sub.act (V-H) V s) =
      (F.act (V-H) V s).comp (N.eval (V-H)).incl :=
    N.incl.naturality_act ..
  rw [nat, Obj.Hom.comp_map, ← Obj.Hom.range, Obj.Cut.range_incl]

lemma span_range (h : MarkPair E H) (V) :
    span F N.eval h V =
      (N.eval V).incl.map (row N.sub h (V-H) V).range := by
  rw [span_eq, after_eq, after_eq, ← Obj.Hom.map_sup]
  congr 1
  simpa only [after, span, Obj.Cut.prod_top_top, Obj.Hom.map_top] using
    (span_eq N.sub (fun _ => ⊤) h V).symm

private lemma len_range {A M Z : C.Obj} {l : A ⟶ₒ M} {r : M ⟶ₒ Z}
    (he : l.LExact r) :
    len r.range = M.vol - A.vol := by
  rw [Obj.Hom.range, Obj.Hom.len_map, gap_of_ge le_top, ← he.2, Obj.Hom.range,
      Obj.Hom.len_map_of_injective he.1]
  rfl

lemma span_len (h : MarkPair E H) (V : Width)
    {l : N.sub.eval (V-H-H) ⟶ₒ N.sub.eval (V-H) ×ₒ N.sub.eval (V-H)}
    (he : l.LExact (row N.sub h (V-H) V)) :
    len (span F N.eval h V) =
      2 * len (N.eval (V-H)) - len (N.eval (V-H-H)) := by
  have vol (W) : (N.sub.eval W).vol = len (N.eval W) := N.sub_vol _
  rw [span_range, Obj.Hom.len_map_of_injective (N.eval V).incl_injective,
      len_range he, Obj.vol_prod, vol, vol, two_mul]

lemma span_onto (h : MarkPair E H) (e : V = U+H)
    (he : Function.Surjective (row N.sub h U V)) :
    span F N.eval h V = N.eval V := by
  rw [span_range, sub_eq_iff_eq_add.mpr e, Obj.Hom.range_eq_top.mpr he,
      Obj.Hom.map_top, Obj.Cut.range_incl]

end OAI.NumberTheory.BSD.C13.Amplify

/-! ## Price of a simultaneous lift -/

open OAI.NumberTheory.BSD.AC

namespace OAI.NumberTheory.BSD.C13.Amplify

variable {C : AC} {A M Z B : C.Bundle}
variable (f : A ⟶ᵦ M) (g : M ⟶ᵦ Z)

/-- Degree estimate modulo an arbitrary denominator. -/
lemma price_gap (s : B ⟶ᵦ Z) {T : B.Cut} {U : Z.Cut}
    (ht : B.Good T) (hu : Z.Good U) :
    B.price T - B.price (T ⊓ s.fiber.comap U) ≤
      Z.price (U ⊔ s.fiber.map T) - Z.price U := by
  have hker : (U.proj ∘ₒ s.fiber).ker = s.fiber.comap U := by
    change s.fiber.comap U.proj.ker = _
    rw [Obj.Cut.ker_proj]
  have p := ((Z.proj U hu) ∘ᵦ s).price_le T ht
  rw [Bundle.Hom.comp_fiber, Bundle.proj_fiber, hker,
    Obj.Hom.comp_map, Z.price_proj_map hu (ht.map s)] at p
  exact sub_le_iff_le_add'.mpr p

lemma price_le_call {X : A.Cut} (hx : A.Good X) : A.price X ≤ A.call 0 := by
  simpa using A.le_call hx 0

lemma price_le_image (h : f.obj.LExact g.obj)
    {X : M.Cut} (hx : M.Good X) :
    M.price X ≤ A.call 0 + Z.price (g.fiber.map X) :=
  (f.price_split g h hx).trans (add_le_add_left (price_le_call (hx.comap f)) _)

lemma price_preimage (h : f.obj.Short g.obj)
    {Y : Z.Cut} (hy : Z.Good Y) :
    M.price (g.fiber.comap Y) = A.mass + Z.price Y := by
  rw [g.price_comap h.surjective hy, g.price_ker, ← h.exact.range, C.dlen_range h.injective]
  rfl

variable {ι : Type*}

private lemma loss_one (h : f.obj.LExact g.obj)
    {P X : M.Cut} (hp : M.Good P) (hx : M.Good X)
    (hle : g.fiber.map P ≤ g.fiber.map X) :
    M.price P - M.price (P ⊓ X) ≤ A.call 0 + Z.price (g.fiber.map X) - M.price X := by
  have cost := M.price_super hp hx
  have cap := price_le_image f g h (hp.sup hx)
  rw [Obj.Hom.map_sup, sup_eq_right.mpr hle] at cap
  cash only [cost,cap]

private lemma loss_iter (h : f.obj.LExact g.obj)
    {P : M.Cut} (hp : M.Good P)
    (u : Finset ι) (X : ι → M.Cut)
    (hx : ∀ i ∈ u, M.Good (X i))
    (hle : ∀ i ∈ u, g.fiber.map P ≤ g.fiber.map (X i)) :
    M.Good (P ⊓ u.inf X) ∧
    M.price P - M.price (P ⊓ u.inf X) ≤
      ∑ i ∈ u, (A.call 0 + Z.price (g.fiber.map (X i)) - M.price (X i)) := by
  classical
  induction u using Finset.induction with
  | empty => simpa
  | @insert i u hi ih =>
    rw [Finset.forall_mem_insert] at hx hle
    obtain ⟨gp,ih⟩ := ih hx.2 hle.2
    have step := loss_one f g h gp hx.1 ((g.fiber.map_mono inf_le_left).trans hle.1)
    rw [Finset.inf_insert, Finset.sum_insert hi, inf_comm (X i), ← inf_assoc]
    exact ⟨gp.inf hx.1, by cash only [ih,step]⟩

/-- In a short exact sequence, the image of the intersection may be smaller than
the intersection of the images. The price of a cut between the two, relative
to that of the former, is bounded above. -/
lemma loss (h : f.obj.Short g.obj)
    (u : Finset ι) (X : ι → M.Cut)
    (hx : ∀ i ∈ u, M.Good (X i))
    {Y : Z.Cut} (hy : Z.Good Y)
    (hl : g.fiber.map (u.inf X) ≤ Y)
    (hu : ∀ i ∈ u, Y ≤ g.fiber.map (X i)) :
    Z.price Y - Z.price (g.fiber.map (u.inf X)) ≤
      A.put 0 + ∑ i ∈ u, (A.call 0 + Z.price (g.fiber.map (X i)) - M.price (X i)) := by
  have li := loss_iter f g h.lexact (hy.comap g) u X hx
    (fun i hi => by rw [Obj.Hom.map_comap]; exact inf_le_right.trans (hu i hi))
  rw [inf_eq_right.mpr (Obj.Hom.map_le.mp hl), price_preimage f g h hy] at li
  have cap := price_le_image f g h.lexact li.1
  rw [A.put_eq, zero_mul, add_zero]
  cash only [li.2,cap]

/-- Lift loss viewed from another bundle `B`. -/
lemma loss_input (h : f.obj.Short g.obj)
    (u : Finset ι) (X : ι → M.Cut)
    (hx : ∀ i ∈ u, M.Good (X i))
    {U : Z.Cut} (hU : Z.Good U)
    (hU_eq : g.fiber.map (u.inf X) = U)
    (s : B ⟶ᵦ Z) {T : B.Cut} (ht : B.Good T)
    (hu : ∀ i ∈ u, s.fiber.map T ≤ g.fiber.map (X i)) :
    B.price T - B.price (T ⊓ s.fiber.comap U) ≤
      A.put 0 + ∑ i ∈ u, (A.call 0 + Z.price (g.fiber.map (X i)) - M.price (X i)) := by
  subst U
  refine (price_gap s ht hU).trans
    (loss f g h u X hx (hU.sup (ht.map s)) le_sup_left ?_)
  exact fun i hi => sup_le (g.fiber.map_mono (Finset.inf_le hi)) (hu i hi)

/-- At zero ambient put on the left, quotient degree (here mass minus price)
of an image is bounded above by quotient degree in the middle. -/
lemma cost_image_le (h : f.obj.Short g.obj) (hp : A.put 0 = 0)
    {X : M.Cut} (hx : M.Good X) :
    Z.mass - Z.price (g.fiber.map X) ≤ M.mass - M.price X := by
  have add : M.mass = A.mass + Z.mass := (C.degree_short h).symm
  rw [A.put_eq, zero_mul, add_zero] at hp
  cash only [hp,add,price_le_image f g h.lexact hx]

section binary
variable (l : A ⟶ᵦ M ×ᵦ M) (r : M ×ᵦ M ⟶ᵦ Z)

/-- Degree loss bound for a binary pencil. The individual cut systems
are assumed exact; we need only generic surjectivity `onto`. -/
lemma binary_loss (h : l.obj.Short r.obj)
    (u : Finset ι) (X : ι → M.Cut) (Y : ι → Z.Cut)
    (hx : ∀ i ∈ u, M.Good (X i))
    (onto : ∀ i ∈ u, r.fiber.map ((X i).prod (X i)) = Y i)
    {N : M.Cut} (hne : N = u.inf X) (hn : M.Good N)
    (s : B ⟶ᵦ Z) {T : B.Cut} (ht : B.Good T)
    (hu : ∀ i ∈ u, s.fiber.map T ≤ Y i) :
    B.price T - B.price (T ⊓ s.fiber.comap (r.fiber.map (N.prod N))) ≤
      A.call 0 - A.mass + ∑ i ∈ u, (A.call 0 + Z.price (Y i) - 2 * M.price (X i)) := by
  refine (loss_input l r h u (fun i => (X i).prod (X i))
    (fun i hi => (hx i hi).prod (hx i hi)) ((hn.prod hn).map r)
    (by simp only [hne, Finset.inf_eq_iInf, Obj.Cut.prod_iInf])
    s ht (fun i hi => (hu i hi).trans (onto i hi).ge)).trans_eq ?_
  refine congrArg₂ (· + ·) (by rw [A.put_eq, zero_mul, add_zero]) (Finset.sum_congr rfl ?_)
  intro i hi
  rw [onto i hi, M.price_prod M (hx i hi) (hx i hi), two_mul]

lemma fee_le_callBetween (T : B.Cut) :
    B.mass - B.price T ≤ B.D.callBetween T ⊤ 0 := by
  simpa using B.D.le_callBetween B.good_top (le_top (a := T)) le_rfl 0

lemma callBetween_eq (hp : Z.SlopesGE 0) {U : Z.Cut} (hu : Z.Good U) :
    Z.D.callBetween U ⊤ 0 = Z.mass - Z.price U := by
  refine le_antisymm (Z.D.callBetween_le hu le_top fun Y hy _ _ => ?_)
    (fee_le_callBetween U)
  simpa using hp.le_mass_sub hy

/-- Fee comparison via the pencil sequence and a call comparison. -/
lemma binary_le (h : l.obj.Short r.obj)
    (hp : A.SlopesGE 0) (hz : Z.SlopesGE 0)
    {N : M.Cut} (hn : M.Good N)
    (T : B.Cut)
    (hc : B.D.callBetween T ⊤ 0 ≤ Z.D.callBetween (r.fiber.map (N.prod N)) ⊤ 0) :
    B.mass - B.price T ≤ 2 * (M.mass - M.price N) := by
  rw [callBetween_eq hz ((hn.prod hn).map r)] at hc
  refine (((fee_le_callBetween T).trans hc).trans (cost_image_le l r h hp (hn.prod hn))).trans_eq ?_
  rw [M.mass_prod, M.price_prod M hn hn, add_sub_add_comm, ← two_mul]

end binary

end OAI.NumberTheory.BSD.C13.Amplify

/-! ## Price comparisons along the pencil -/
namespace OAI.NumberTheory.BSD.C13.Amplify
variable {E : Geo} {I : Scope} {A : AC} (F : BLex (widthChart E I) A)
variable {U V W H : Width}

def brow (h : MarkPair E H) (U V : Width) :
    F.eval U ×ᵦ F.eval U ⟶ᵦ F.eval V :=
  F.act U V (-h.t) ∘ᵦ Bundle.fst .. + F.act U V h.s ∘ᵦ Bundle.snd ..

def bcol (h : MarkPair E H) (U V : Width) :
    F.eval U ⟶ᵦ F.eval V ×ᵦ F.eval V :=
  (F.act U V h.s).prod (F.act U V h.t)

lemma span_brow (N : Screen F.gen) (h : MarkPair E H) (e : V = U+H) :
    span F.gen N h V = (brow F h U V).fiber.map ((N U).prod (N U)) :=
  span_apply F.gen N h e

def Clear (X : Screen F.gen) : Prop := ∀ W, (F.eval W).Good (X W)

lemma clear (N : F.RCut) : Clear F N.eval := fun _ => N.rational _

variable {F} {N X : Screen F.gen}

lemma clear_span (h : MarkPair E H) (hn : Clear F N) :
    Clear F (span F.gen N h) := by
  intro V
  rw [span_brow F _ _ (sub_add_cancel V H).symm]
  exact ((hn _).prod (hn _)).map _

lemma clear_room (hn : Clear F N) (hx : Clear F X) (J s) :
    Clear F (room F.gen N X J s) :=
  fun _ => (hn _).inf ((hx _).comap (F.act _ _ s))

section family
variable (F) (n : F.RCut) (h : MarkPair E H)

/-- Image through a row. -/
def lifts : Screen F.gen := span F.gen n.eval h

/-- Inputs liftable after multiplying by section. -/
def liftable (J : Width) (s : MarkVal) : Screen F.gen := room F.gen n.eval (lifts F n h) J s

def rankLoss := defect F.gen n.eval (lifts F n h)

def priceLoss (J : Width) (s : MarkVal) (W : Width) : ℝ :=
  n.degree W - (F.eval W).price (liftable F n h J s W)

lemma clear_lifts : Clear F (lifts F n h) := clear_span h (clear F n)

lemma clear_liftable (J s) : Clear F (liftable F n h J s) :=
  clear_room (clear F n) (clear_lifts F n h) J s

lemma price_lower (J s W) :
    n.degree W - (F.eval W).call 0 ≤ priceLoss F n h J s W :=
  sub_le_sub_left (price_le_call (clear_liftable ..)) _

/-- Integral exactness of the sequence at a triple of widths.
(Used locally; no assumptions such as Good in the definition.) -/
def RowExact (U V W : Width) : Prop :=
  (bcol F h U V).obj.Short (brow F h V W).obj

variable {σ : Type*} [Fintype σ] (cuts : σ → F.RCut)

lemma eval_meet (W) :
    (BLex.RCut.meet cuts).eval W = Finset.univ.inf (fun i => (cuts i).eval W) := by
  simp only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_true]
  exact LexMod.Cut.iInf_obj ..

def cap (H : Width) : Width → ℝ :=
  allowance (fun W => (F.eval W).call 0) (fun W => (F.eval W).mass)
    Finset.univ (fun i => (cuts i).degree) H

lemma price_upper
    (hne : n = BLex.RCut.meet cuts)
    (hex : RowExact F h W (W+H) (W+H+H))
    (onto : ∀ i, lifts F (cuts i) h (W+H+H) = (cuts i).eval (W+H+H))
    {J} (e : U+J = W+H+H)
    (s) : priceLoss F n h J s U ≤ cap F cuts H W := by
  unfold lifts at onto
  simp only [span_brow F _ h (rfl (a := W+H+H))] at onto
  rw [priceLoss, liftable, room_apply _ _ _ _ e.symm, lifts, span_brow F _ h rfl]
  refine binary_loss _ _ hex Finset.univ (fun i => (cuts i).eval (W+H))
    (fun i => (cuts i).eval (W+H+H)) (fun i _ => clear F (cuts i) _) (fun i _ => onto i)
    (by rw [hne, eval_meet]) (clear F n _) (F.act U _ s) (clear F n _) ?_
  intro i _
  apply (act_le n.toCut U _ s).trans
  subst n
  exact BLex.RCut.meet_le cuts i _

lemma maps_lifts {s J}
    (e : V = U+J)
    (hle : rankLoss F n h J s U ≤ 0) :
    (F.gen.act U V s).map (n.eval U) ≤ lifts F n h V :=
  lands hle e

def fee (W : Width) : ℝ := (F.eval W).mass - n.degree W

lemma fee_nonneg (hz : (F.eval W).SlopesGE 0) : 0 ≤ fee F n W := by
  have := hz.le_mass_sub (clear F n W)
  rw [zero_mul] at this
  exact this

lemma fee_le
    {R} (e : V = W+H)
    (hex : RowExact F h R W V)
    (hp : (F.eval R).SlopesGE 0) (hz : (F.eval V).SlopesGE 0)
    (hc : (F.eval U).D.callBetween (n.eval U) ⊤ 0 ≤
      (F.eval V).D.callBetween (lifts F n h V) ⊤ 0) :
    fee F n U ≤ 2 * fee F n W := by
  rw [lifts, span_brow F _ _ e] at hc
  exact binary_le _ _ hex hp hz (clear F n _) _ hc

end family
end OAI.NumberTheory.BSD.C13.Amplify
