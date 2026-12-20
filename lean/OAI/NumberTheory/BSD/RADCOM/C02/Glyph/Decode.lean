module
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Stencil
import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Emblem
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Arr

/-! # Transport and decode -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph
open OAI.NumberTheory.HeckeWeil AR G
open Sheet Filter
open scoped Topology

open scoped Classical
variable {X Y Z T : Mold} {n m k : ℕ} {W : Coh} {F : NF}

namespace Stencil
open Glyph
variable (S : Stencil W F) [W.Strict]

lemma deck_rank (x : X.Basic) : (S.deck X).total.rk = Fintype.card (lane X) := by
  rw [Stack.rk_total]
  simp [S.deck_part (.of x),S.X_rank]

/-- Stack comparison from the columns. -/
def linkCols (n) (X) := ((S.B ^ n).colsStack (lane X)).compare (S.rack X)

omit [W.Strict] in
lemma link_on (n X) : S.linkCols n X :ₒ (S.B ^ n).cols (lane X) ⟶ S.obj X :=
  Stack.compare_on ..

omit [W.Strict] in
lemma link_iso (a : Form X n) : (S.linkCols n X).Iso :=
  Stack.iso_compare _ _ (funext fun i => (S.rack_part a i).symm)

omit [W.Strict] in
lemma obj_neutral (x : X.Basic) : W.Neutral (S.obj X) :=
  (S.neutral _ _).of_iso (S.link_on _ _) (S.link_iso (.of x))

lemma link_gen (a : Form X n) :
    W.η.arr (S.linkCols n X) = (S.cols n (lane X)).compare (S.deck X) := by
  rw [linkCols, Map.arr_compareT, Map.map_colsStack]
  · rfl
  exact funext fun i => (S.rack_part a i).symm

lemma link_mono (a : Form X n) : (W.η.arr (S.linkCols n X)).Mono := by
  rw [S.link_gen a]
  exact (Stack.iso_compare _ _ (funext fun i => (S.deck_part a i).symm)).mono

lemma link_le (a : Form X n) (c : Code F (lane X) n) :
    S.cut c ≤ (W.η.arr (S.linkCols n X)).src.full := by
  rw [S.link_gen a]
  exact S.cut_le c

variable {a : Form X n} {b : Form Y n} {A : X.Mat Y}
variable {c : Code F (lane (X+Y)) n}

lemma act (e : Emblem a b A c) {x} (h : S.Holds c x) :
    S.cast A ((S.deck X).pack (fun j => x (Sum.inl j))) =
      (S.deck Y).pack (fun i => x (Sum.inr i)) := by
  refine (S.deck Y).el_ext ((S.cast_on A).apply_mem _) (Stack.pack_mem ..) fun i => ?_
  rw [Stack.pr_pack, S.deck_part b, Ob.id_apply (h.mem _), S.cast_form a b,
    Stack.pr_mat_pack _ _ (S.tile_on a b A)]
  let B : lane (X+Y) → Bar n := Sum.elim (tile a b A i) (fun _ => 0)
  have r := h.row (Sum.inr i) (by rw [e.src]; rfl) B
    (by rintro (j|j); exact e.ore i j; exact Ore.zero)
    (by rintro (j|j) hj; exact e.rep i j; rw [e.src] at hj; cases hj)
  rw [e.src] at r
  change x (Sum.inr i) = ∑ j : lane X ⊕ lane Y, _ at r
  rw [Fintype.sum_sum_type] at r
  simpa [B,mask] using r.symm

/-- Categorical cut transported across integral stack comparison
is exactly the graph of the reading. -/
lemma transferred (e : Emblem a b A c) :
    (W.η.arr (S.linkCols n (X+Y))).map (S.cut c) = (S.cast A).graph := by
  have le : (W.η.arr (S.linkCols n (X+Y))).map (S.cut c) ≤ (S.cast A).graph := by
    rw [S.link_gen (a.add b)]
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Arr.mem_map.mp hy
    rw [Stack.compare_apply, S.deck_add, Stack.plus_pack, (S.cast_on A).zip_mem_graph
      (Stack.pack_mem ..)]
    exact S.act e (S.holds_of_cut hz)
  by_contra n
  have l := strictMono_len (lt_of_le_of_ne le n)
  rw [(S.link_mono (a.add b)).len_map (S.link_le (a.add b) c),
    S.len_cut, e.card, Arr.len_graph, (S.cast_on A).src, S.deck_rank a.basic] at l
  exact lt_irrefl _ l

lemma cast_rank (p : A.Prim F) : Tendsto A.rate S.U (𝓝 (len (S.cast A))) := by
  obtain ⟨_,a,b⟩ := forms p
  obtain ⟨c,e⟩ := emblem a b p
  have t := Arr.gap_graph ((S.cast_on A).par (S.cast_on (0 : X.Mat Y)))
  unfold gap at t
  rw [Arr.len_graph, (S.cast_on A).src, S.deck_rank a.basic,
    ← S.transferred e, ← S.transferred (emblem_blank a b),
    ← (S.link_mono (a.add b)).map_inf, (S.link_mono (a.add b)).len_map
      (inf_le_left.trans (S.link_le (a.add b) c)),
    show S.cast A - S.cast (0 : X.Mat Y) = S.cast A from by
      refine Arr.ext rfl rfl (fun x => ?_)
      rw [Arr.sub_apply ((S.cast_on A).par (S.cast_on _)), S.cast_zero]; simp] at t
  rw [← t]
  exact e.limit S

lemma cast_rat (p : A.Prim F) : W.Rational (S.obj X) (S.obj Y) (S.cast A) := by
  obtain ⟨_,a,b⟩ := forms p
  obtain ⟨c,e⟩ := emblem a b p
  refine ⟨(S.obj_neutral a.basic).bundle, (S.obj_neutral b.basic).bundle, S.cast_on A, ?_⟩
  rw [← S.transferred e]
  exact (S.reg c).map (S.obj_neutral (a.add b).basic).bundle (S.link_on ..)

open Budget

lemma cast_pole (p : A.Prim F) {h : ℝ} (hn : 0 ≤ h) (paid : Pays (h • Bill.atRP none) (entries A)) :
    W.pole (S.obj X) (S.obj Y) (S.cast A) ≤ h * W.r (S.obj X) := by
  obtain ⟨n,a,b⟩ := forms p
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi h))).mul tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with g (hg : h < g)
  obtain ⟨c,e,fee⟩ := emblem_fee a b p paid hg (hn.trans hg.le)
  rw [Coh.pole, (S.obj_neutral a.basic).eq, zero_sub, ← S.transferred e,
    show S.obj X ⊞ S.obj Y = S.obj (X+Y) from rfl,
    (S.reg c).deg_map_of_iso (S.link_on ..) (S.link_iso (a.add b))]
  refine le_trans (S.cost c) (le_of_eq ?_)
  have u : W.r (S.obj X) = Fintype.card (lane X) := S.deck_rank a.basic
  rw [u, Code.price, Code.mass, fee, div_one]
  rw [← e.card, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  exact mul_comm _ _

lemma specialize (q : W.Place) {t : ℝ} (ht : 0 < t) (e : Emblem a b A c) :
    q.spec t (S.obj (X+Y)) (S.cast A).graph =
    (q.redArr t (S.linkCols n (X+Y))).map
      (q.spec t ((S.B ^ n).cols (lane (X+Y))) (S.cut c)) := by
  rw [← S.transferred e]
  exact ((S.reg c).dom q).spec_map_of_mono ht.le (S.obj_neutral (a.add b).basic).bundle
    (S.link_on ..) (q.iso_redArr t (S.link_iso (a.add b))).mono

lemma null_graph :
    (S.cast (0 : Mold.Mat 1 1)).graph = ((1 : W.G.Ob).inl 1).im := by
  rw [S.cast_zero, S.deck_one, Stack.single_total, Ob.im_inl, ← Ob.ker_snd]
  ext
  rw [Arr.mem_graph, Arr.mem_ker]
  simp [eq_comm]

def decoded : W.Prim F where
  obj := S.obj
  obj_one := rfl
  obj_add _ _ := rfl
  obj_mul _ _ := rfl
  neutral := S.obj_neutral
  map := S.cast
  map_on := S.cast_on
  map_id := S.cast_id
  map_add := S.cast_add
  map_comp := S.cast_comp
  map_ten := S.cast_ten
  map_fst := S.cast_fst
  map_snd := S.cast_snd
  map_swap := S.cast_swap
  map_lunit := S.cast_lunit
  map_runit := S.cast_runit
  map_assoc := S.cast_assoc
  ultra := S.U
  ultra_le := S.fine
  rank := S.cast_rank
  rational := S.cast_rat
  pole_le p := S.cast_pole p

lemma scale (p : Nat.Primes) (w : Abs (some p)) (q : W.Place)
    (hs : S.Spec (fun x => w.abs x) q) :
    S.decoded.ScaleReads w q := by
  intro t t' z ht l prim low
  obtain ⟨s,ts,ss⟩ := exists_between l
  have d : Low w (-t') (entries (Mold.num z)) := by
    refine low.subset (Eventually.of_forall ?_)
    intro D x hx
    obtain ⟨i,j,rfl⟩ := mem_entries.mp hx
    exact rfl
  obtain ⟨c,e⟩ := emblem .one .one prim
  rw [← S.null_graph]
  change q.spec t (S.obj (1+1)) (S.cast (Mold.num z)).graph =
    q.spec t (S.obj (1+1)) _
  rw [S.specialize q ht e, S.specialize q ht (emblem_blank .one .one),
    hs _ _ (e.close d ss) ht ts]

end Stencil

public theorem decode : DecodeStencil where
  get S := ⟨S.decoded,S.scale⟩

end OAI.NumberTheory.BSD.RADCOM.Graph
