module

public import OAI.NumberTheory.BSD.C06.Lex.WidthAct
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Vertical
public import OAI.NumberTheory.BSD.C07.Pair.Rooting.API
import OAI.NumberTheory.BSD.C04.RF.Action
import OAI.NumberTheory.BSD.Cat.VolLe

/-!
# Linear unary families

Let `F` be a left exact section module at a divided axis y, with length
linear in the (positive) rational width. We study families of dual cuts
in `F`, coherent (carried by dual maps for section actions).

By the row lemma, the length of a coherent family is subadditive.
For two families, if the sum of lengths is linear then each is linear.
For a linear-length family, a stronger reflection holds: each entry of
a positive-increment pencil acts dually *onto* the cuts.
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Function OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07

namespace Unary

section
variable {C : Stage} {A B U : C.Obj}
open Obj

private theorem surjective_of_vol [C.Strict] {f : A ⟶ₒ B} {g : B ⟶ₒ U}
    (h : f.LExact g) (hv : B.vol = A.vol + U.vol) :
    Surjective g := by
  have h1 := Hom.len_map_of_injective h.injective ⊤
  rw [Hom.map_top, len_top, h.exact.range] at h1
  have h2 := g.rank ⊤
  rw [Hom.map_top, top_inf_eq, h1, len_top, hv, add_comm] at h2
  exact Hom.range_eq_top.mp (eq_of_len_eq le_top (add_left_cancel h2))

theorem shadow_len {f : A ⟶ₒ U} {g : B ⟶ₒ U}
    (h : Surjective (f.desc g)) (Z : U.DCut) :
    len Z ≤ len (f.dmap Z) + len (g.dmap Z) := by
  have hd : Disjoint f.dker g.dker := by
    rw [disjoint_iff]
    change f.range ⊔ g.range = ⊤
    rw [← top_le_iff]
    intro z _
    obtain ⟨⟨a,b⟩, rfl⟩ := h z
    exact Cut.mem_sup.mpr ⟨f a, Hom.mem_range.mpr ⟨a,rfl⟩, g b, Hom.mem_range.mpr ⟨b,rfl⟩, rfl⟩
  have h2 := g.drank (Z ⊓ f.dker)
  rw [inf_assoc, hd.eq_bot, inf_bot_eq, DCut.len_bot, add_zero] at h2
  exact (f.drank Z).ge.trans (add_le_add le_rfl (h2.ge.trans (len_mono (g.dmap_mono inf_le_left))))

end

private theorem common {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (c : ℚ) (m n : ℕ), 0 < c ∧ 0 < m ∧ 0 < n ∧ a = m*c ∧ b = n*c := by
  let q := a/b
  have hn : 0 < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hm : 0 < q.num := Rat.num_pos.mpr (div_pos ha hb)
  refine ⟨b / q.den, q.num.toNat, q.den, div_pos hb hn, by omega,
    q.den_pos, ?_, (mul_div_cancel₀ _ hn.ne').symm⟩
  have hm' : (q.num.toNat : ℚ) = q.num := by exact_mod_cast (Int.toNat_of_nonneg hm.le)
  rw [hm', ← Rat.mul_den_eq_num,
    mul_assoc, mul_div_cancel₀ _ hn.ne']
  exact (div_mul_cancel₀ _ hb.ne').symm

open RankCircuits.EC (Geo)
variable {E : Geo} {y : Axis}

theorem pow_axis [MarkAPI] {s : MarkVal} {a : ℚ} (hs : s ∈ marks E (y.w a)) (n : ℕ) :
    s^n ∈ marks E (y.w (n*a)) := by
  rw [y.w_mul, Nat.cast_smul_eq_nsmul]
  exact pow_mem_sections hs n

theorem pencil [MarkAPI] (E : Geo) (hy : y.div) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    ∃ s ∈ marks E (y.w a), ∃ t ∈ marks E (y.w b), NoBase s t := by
  obtain ⟨c,m,n,hc,_,_,rfl,rfl⟩ := common ha hb
  obtain ⟨s,hs,t,ht,h⟩ := exists_row_pencil E (y.goodRow hy) hc
  exact ⟨_, pow_axis hs m, _, pow_axis ht n, h.pow m n⟩

variable {C : Stage} {D : Type}
variable (F : LexMod (widthChart E {y}) C) (w : D → Width) (r : D → ℚ)

/-- Linear unary ambient, with positive widths indexed by `D`. -/
structure Line : Prop where
  div : y.div
  pos : ∀ i, 0 < r i
  wt : ∀ i, w i = y.w (r i)
  all (q : ℚ) (hq : 0 < q) : ∃ i, r i = q
  length : ∃ l : ℝ, ∀ i, (F.eval (w i)).vol = l * r i

def Coherent (X : ∀ i, (F.eval (w i)).DCut) : Prop :=
  ∀ (i j : D) {s}, s ∈ marks E (y.w (r j - r i)) →
    (F.act (w i) (w j) s).dmap (X j) ≤ X i

variable {F w r} (h : Line F w r) {i j k : D} {s t : MarkVal}

theorem Line.valid (i : D) (h : Line F w r) : GoodWidthIn {y} (w i) := by
  rw [h.wt]
  exact .w (Finset.mem_singleton_self _) h.div

variable [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.MarkAPI]

include h in
theorem Line.vol_zero : (F.eval 0).vol = 0 := by
  obtain ⟨l,hl⟩ := h.length
  have hle (q : ℚ) (hq : 0 < q) : (F.eval 0).vol ≤ 2*l*q := by
    obtain ⟨i,rfl⟩ := h.all _ hq
    obtain ⟨s,hs,t,ht,hn⟩ := pencil E h.div hq hq
    rw [← h.wt] at hs ht
    have hv := Obj.Hom.vol_le_of_injective
      (F.lExact_pencil 0 (h.valid i) (h.valid i) hs ht hn).injective
    rw [Obj.vol_prod, zero_add, hl] at hv
    rwa [mul_assoc, two_mul]
  refine le_antisymm ?_ (F.eval 0).vol_nonneg
  by_contra! hp
  have hl' : 0 < 2*l := hp.trans_le (by simpa using hle 1 one_pos)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (div_pos hp hl')
  exact not_lt_of_ge (hle q (Rat.cast_pos.mp hq)) ((lt_div_iff₀' hl').mp hq')

variable [C.Strict] {X X' : ∀ i, (F.eval (w i)).DCut}

include h in
/-- The row is onto at the sum of the widths. -/
theorem Line.row (hk : r k = r i + r j)
    (hs : s ∈ marks E (y.w (r j))) (ht : t ∈ marks E (y.w (r i))) (hn : NoBase s t) :
    Surjective ((F.act (w j) (w k) (-t)).desc (F.act (w i) (w k) s)) := by
  rw [← h.wt] at hs ht
  have he := F.lExact_pencil 0 (h.valid j) (h.valid i) hs ht hn
  have hadd : w k = w j + w i := by
    rw [h.wt, h.wt, h.wt, hk, y.w_add, add_comm]
  rw [zero_add, zero_add, ← hadd] at he
  obtain ⟨_, hl⟩ := h.length
  exact surjective_of_vol he (by
    rw [Obj.vol_prod, hl, hl, h.vol_zero, zero_add, hl, hk, Rat.cast_add, mul_add, add_comm])

theorem Coherent.row_bound (hX : Coherent F w r X) (h : Line F w r)
    (hk : r k = r i + r j)
    (hs : s ∈ marks E (y.w (r j))) (ht : t ∈ marks E (y.w (r i))) (hn : NoBase s t) :
    len (X k) ≤ len ((F.act (w i) (w k) s).dmap (X k)) + len (X j) := by
  rw [add_comm]
  refine (shadow_len (h.row hk hs ht hn) _).trans (add_le_add (len_mono (hX j k ?_)) le_rfl)
  rw [hk, add_sub_cancel_right]
  exact Submodule.neg_mem _ ht

theorem Coherent.subadditive (hX : Coherent F w r X) (h : Line F w r)
    (hk : r k = r i + r j) :
    len (X k) ≤ len (X i) + len (X j) := by
  obtain ⟨s,hs,t,ht,hn⟩ := pencil E h.div (h.pos j) (h.pos i)
  refine (hX.row_bound h hk hs ht hn).trans (add_le_add (len_mono (hX i k ?_)) le_rfl)
  simpa [hk] using hs

theorem Coherent.ratio (hX : Coherent F w r X) (hX' : Coherent F w r X') (h : Line F w r)
    (hsum : ∀ i j, (len (X i) + len (X' i)) / r i = (len (X j) + len (X' j)) / r j)
    (i j : D) :
    len (X i) / r i = len (X j) / r j := by
  have hs (k : D) : len (X k) + len (X' k) =
      ((len (X i) + len (X' i)) / r i) * r k := by
    rw [hsum i k, div_mul_cancel₀ _ (Rat.cast_pos.mpr (h.pos k)).ne']
  have hadd {u v k : D} (hk : r k = r u + r v) :
      len (X k) = len (X u) + len (X v) := by
    apply le_antisymm (hX.subadditive h hk)
    apply le_of_add_le_add_right (a := len (X' k))
    refine (add_le_add le_rfl (hX'.subadditive h hk)).trans_eq ?_
    rw [add_add_add_comm, hs u, hs v, hs k, hk, Rat.cast_add, mul_add]
  have he {u v : D} (e : r u = r v) : len (X u) = len (X v) := by
    obtain ⟨k,hk⟩ := h.all _ (add_pos (h.pos v) (h.pos v))
    exact add_right_cancel ((hadd (show r k = r u + r v by rw [hk, e])).symm.trans (hadd hk))
  obtain ⟨c,m,n,hc,hm,hn,hi,hj⟩ := common (h.pos i) (h.pos j)
  obtain ⟨l,rfl⟩ := h.all c hc
  have hmul (s : ℕ) (hp : 0 < s) (v : D) (hv : r v = s * r l) :
      len (X v) = s * len (X l) := by
    induction s, hp using Nat.le_induction generalizing v with
    | base => simpa using he (show r v = r l by simpa using hv)
    | succ s hs ih =>
      obtain ⟨u, hu⟩ := h.all (s * r l) (mul_pos (Nat.cast_pos.mpr hs) hc)
      rw [Nat.cast_succ, add_mul, one_mul, ← ih u hu]
      exact hadd (by rw [hu, hv, Nat.cast_succ, add_mul, one_mul])
  rw [hmul m hm i hi, hmul n hn j hj, hi, hj,
    Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr hm).ne',
    mul_div_mul_left _ _ (Nat.cast_pos.mpr hn).ne']

theorem Coherent.row_eq (hX : Coherent F w r X) (h : Line F w r)
    (hr : ∀ i j, len (X i) / r i = len (X j) / r j)
    (hk : r k = r i + r j)
    (hs : s ∈ marks E (y.w (r j))) (ht : t ∈ marks E (y.w (r i))) (hn : NoBase s t) :
    (F.act (w i) (w k) s).dmap (X k) = X i := by
  have le := hX i k (by simpa [hk] using hs)
  apply eq_of_len_eq le
  apply le_antisymm (len_mono le)
  have eq (v : D) : len (X v) = len (X k) / r k * r v := by
    rw [hr k v, div_mul_cancel₀ _ (Rat.cast_pos.mpr (h.pos v)).ne']
  have e : len (X i) + len (X j) = len (X k) := by
    rw [eq i, eq j, ← mul_add, ← Rat.cast_add, ← hk,
      div_mul_cancel₀ _ (Rat.cast_pos.mpr (h.pos k)).ne']
  exact le_of_add_le_add_right (e.le.trans (hX.row_bound h hk hs ht hn))

/-- One entry of any pencil of positive increment reflects a linear family,
regardless of starting width. -/
theorem Coherent.reflect (hX : Coherent F w r X) (h : Line F w r)
    (hr : ∀ i j, len (X i) / r i = len (X j) / r j)
    {a : ℚ} (ha : 0 < a) (hk : r k = r i + a)
    (hs : s ∈ marks E (y.w a)) (ht : t ∈ marks E (y.w a)) (hn : NoBase s t) :
    (F.act (w i) (w k) s).dmap (X k) = X i := by
  apply le_antisymm (hX i k (by simpa [hk] using hs))
  obtain ⟨j,rfl⟩ := h.all _ ha
  obtain ⟨n,hnat⟩ := exists_nat_gt (r i / r j)
  have hn' := (div_lt_iff₀ ha).mp hnat
  obtain ⟨u,hu⟩ := h.all _ ((h.pos i).trans hn')
  obtain ⟨v,hv⟩ := h.all _ (add_pos (h.pos u) ha)
  obtain ⟨d,hd⟩ := h.all (r u - r i) (sub_pos.mpr (hu.symm ▸ hn'))
  obtain ⟨p,hp,q,hq,hpq⟩ := pencil E h.div (h.pos d) (h.pos i)
  have e₁ := hX.row_eq h hr hv hs (hu.symm ▸ pow_axis ht n) (hn.pow_right n)
  have e₂ := hX.row_eq h hr (show r u = r i + r d by rw [hd, add_sub_cancel])
    hp hq hpq
  have ev : r v - r k = r d := by rw [hv,hk,hd,add_sub_add_right_eq_sub]
  have sq :
      F.act (w u) (w v) s ∘ₒ F.act (w i) (w u) p =
        F.act (w k) (w v) p ∘ₒ F.act (w i) (w k) s := by
    rw [← F.act_mul (h.valid i) (h.valid u) (h.valid v),
      ← F.act_mul (h.valid i) (h.valid k) (h.valid v), mul_comm]
    · rw [h.wt, h.wt, ← y.w_sub, ev]; exact hp
    · rw [h.wt, h.wt, ← y.w_sub, hk, add_sub_cancel_left]; exact hs
    · rw [h.wt, h.wt, ← y.w_sub, hv, add_sub_cancel_left]; exact hs
    · rw [h.wt, h.wt, ← y.w_sub, ← hd]; exact hp
  rw [← e₂, ← e₁, ← Obj.Hom.comp_dmap, sq, Obj.Hom.comp_dmap]
  exact Obj.Hom.dmap_mono _ (hX k v (by rw [ev]; exact hp))

end Unary

/-! Apply the unary argument to vertical packet slots on one axis. -/

namespace Run

open RankCircuits.EC (Geo)

variable [RFClosed] {S : ArithSys} {E G : Geo} {cv : Color} {κ : Type} [Finite κ]
  {pkt : PacketSys S G κ} {M : Marks pkt E cv} {P : S.A.Point}
  {B : Box} {w : ℝ} {i : κ} {a : κ → ℚ} {m : PktMode} {d : ℝ} {y : Axis}
  (ha : ∀ j, 0 < a j) (hv : M.Scored (View.one y i a))

abbrev D (i : κ) (a : κ → ℚ) := {b // RootLive i a b}

abbrev lex (M : Marks pkt E cv) (P : S.A.Point) (B : Box) (w : ℝ) (y : Axis) (i : κ) (a : κ → ℚ) :=
  (M.vertical (View.one y i a)).push (rfPoint _ P (.slot B w))

abbrev wt (y : Axis) (b : D i a) := (View.one y i a).wt b.val

omit [RFClosed] [Finite κ] in
include ha in
lemma fit (b : D i a) : (View.one y i a).Fit b.val :=
  View.fit_one (b.property.pos ha) (fun j h => (b.property.1 j h).symm)

def iso (P : S.A.Point) (B : Box) (w : ℝ) (b : D i a) :
    (lex M P B w y i a).eval (wt y b) ≅ₒ P.obj (pkt.slot (Herm.diag b.val) B w) :=
  (rfPoint _ P (.slot B w)).mapIso (hv.iso (fit ha b))

include ha hv in
lemma line (hy : y.div) (hp : pkt.Base m d) :
    Unary.Line (lex M P B w y i a) (wt y) (fun b : D i a => b.val i) where
  div := hy
  pos b := b.property.2
  wt b := View.wt_one ..
  all q hq := by
    classical
    exact ⟨⟨_, RootLive.update a i hq⟩, Function.update_self i q a⟩
  length := ⟨_, fun b =>
    ((iso ha hv P B w b).vol_eq.trans (P.vol_obj _)).trans (b.property.rank hp ha _ _)⟩

def cut (F : RootFamily pkt P B w) (b : D i a) :
    ((lex M P B w y i a).eval (wt y b)).DCut :=
  (iso ha hv P B w b).hom.dmap (F b.val)

lemma len_cut (F : RootFamily pkt P B w) (b : D i a) :
    len (cut ha hv F b) = len (F b.val) := (iso ..).len_dmap _

lemma act_cut (F : RootFamily pkt P B w) (b c : D i a)
    {s} (hs : s ∈ marks E (y.w (c.val i - b.val i))) :
    ((lex M P B w y i a).act (wt y b) (wt y c) s).dmap (cut ha hv F c) =
      (iso ha hv P B w b).hom.dmap ((P.map
        ((M.arrow y i b.val c.val s).rf.slot B w)).dmap (F c.val)) := by
  rw [cut, ← Obj.Hom.comp_dmap, ← Obj.Hom.comp_dmap]
  apply congrArg (fun f => Obj.Hom.dmap f (F c.val))
  have he := congrArg (rfPoint _ P (.slot B w)).map (hv.act (y := ⟨y, by simp⟩) (fit ha b)
    (fit ha c) (b.property.1.symm.trans c.property.1) hs)
  rw [AddFun.map_comp, AddFun.map_comp] at he
  exact he

variable {F : RootFamily pkt P B w}

lemma coherent (h : M.Coherent P B w i a F) :
    Unary.Coherent (lex M P B w y i a) (wt y) (fun b => b.val i) (cut ha hv F) := by
  intro b c s hs
  rw [act_cut ha hv F b c hs]
  exact Obj.Hom.dmap_mono _ (h b.2 c.2 _)

end Run

open RankCircuits.EC (Geo)

variable [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.MarkAPI]
  [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C07.VerticalAPI]

public theorem rootRatio : RootRatioAPI where
  ratio {S E G cv κ _ pkt M P B w i a F F'} h h' {_ _} hp hm ha hsum {b c} hb hc := by
    let y : Axis := ⟨cv,true,0⟩
    have hv : M.Scored (View.one y i a) :=
      hm.scored hp (View.valid_one rfl rfl fun j _ => ha j)
    have eq := (Run.coherent ha hv h).ratio (Run.coherent ha hv h') (Run.line ha hv rfl hp)
      (fun b c => by simp_rw [Run.len_cut]; exact hsum b.2 c.2)
      ⟨b,hb⟩ ⟨c,hc⟩
    simp_rw [Run.len_cut] at eq
    exact eq

/-- Marker reflection for a rooted family, on the live width range. -/
public theorem Marks.Rooting.reflect
    {S : ArithSys} {E G : Geo} {cv : Color} {κ : Type} [Finite κ]
    {pkt : PacketSys S G κ} {M : Marks pkt E cv} {P : S.A.Point}
    {B : Box} {w : ℝ} {i : κ} {a b c : κ → ℚ} {F : RootFamily pkt P B w}
    {m d} {y : Axis}
    (h : M.Rooting P B w i a F)
    (hp : pkt.Base m d) (hm : M.Valid)
    (ha : ∀ j, 0 < a j) (hy : y.Fits cv)
    (hb : RootLive i a b) (hc : RootLive i a c)
    {k : ℚ} (hk : 0 < k) (he : c i = b i + k)
    {s t} (hs : s ∈ marks E (y.w k)) (ht : t ∈ marks E (y.w k)) (hn : NoBase s t) :
    (P.map ((M.arrow y i b c s).rf.slot B w)).dmap (F c) = F b := by
  have hv : M.Scored (View.one y i a) :=
    hm.scored hp (View.valid_one hy.color hy.div fun j _ => ha j)
  have eq := (Run.coherent ha hv h.coherent).reflect (Run.line ha hv hy.div hp)
    (fun u v => by simp_rw [Run.len_cut]; exact h.ratio u.2 v.2)
    (i := ⟨b,hb⟩) (k := ⟨c,hc⟩) hk he hs ht hn
  rw [Run.act_cut ha hv F _ _ (by simpa [he] using hs)] at eq
  exact (Run.iso ha hv P B w ⟨b,hb⟩).dmapIso.injective eq

end OAI.NumberTheory.BSD.C07
