module

import OAI.NumberTheory.Langlands.Propagation
import OAI.NumberTheory.Langlands.Cloud.SpreeSeq
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Order
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex

public import OAI.NumberTheory.Langlands.DisplayAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.RigArrow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Slide.SmallFilm
import OAI.NumberTheory.Langlands.UFrame.BrewLift
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.Recover

/-!
# Wedge incoming denominator: simultaneous compression at endpoints

A width-displayed f : X → Y admits an also-displayed m : Y → X
such that f ≫ m keeps all of f's image length through every EP at once.
After reversing variance (grade/seed orientation), this lets us take a
generator of any activated pair relation and restrict its domain to the
desired spectator while preserving fullness of the peg projection.
Key is countable-range representation + clearing an infinitesimal
twist on a graph family (same as CellArrow). Bank via moving.

Application to slots also uses replay/order. We don't require equality
of image lengths at arbitrary slots. Instead compare the projected rank to one EP
on the orbit via `rotate_rk` (itself an instance of `slot_order`).
Resulting cogenerator: `Sail`.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter
open scoped Ac

open Cloud Wires Display
open scoped Topology

section

private theorem wired_aux {B : Cloud} {X Y : B.N} {d : ℝ} {Z : Type} [Nonempty Z]
    (f : Z → Mor (B.W.eval d X) (B.W.eval d Y))
    (hf : (Set.range f).Countable) :
    ∃ g : Mor (B.W.eval d Y) (B.W.eval d X), ∀ z,
      (len B.C).rk (f z ≫ₐ g) = (len B.C).rk (f z) := by
  have := B.W.depthBounded
  obtain ⟨s, hs⟩ := hf.exists_surjective (Set.range_nonempty _)
  obtain ⟨g,hg⟩ := B.W.mds_sub Y X (fun _ => d) (fun n => (s n).1.range)
  refine ⟨B.W.coeff g d, fun z => ?_⟩
  obtain ⟨n,hn⟩ := hs ⟨f z, Set.mem_range_self z⟩
  apply (len B.C).eq_of_profile_eq
    ((B.W.killed_eval d X).sub _) ((B.W.killed_eval d Y).sub _)
  intro t ht _
  specialize hg n t
  rw [hn, ← Mor.range_seq] at hg
  refine hg.trans (min_eq_left ?_)
  exact ((len B.C).profile_epic (f z).factor_epic t).trans (B.W.profile_eval_le ..)

variable [Serre.Available.{0}] [Brew]

private theorem wired {I : Type} (U : UFrame I) [U.CI]
    (P : I → Cloud) [∀ i, (P i).Central]
    {d : ℝ} (X Y : (U.brew P).N) {Z : Type} [Nonempty Z]
    (r : ∀ i, Z → Sb ((P i).W.eval d (U.pass P i (bip X Y))))
    (hr : ∀ i, (Set.range (r i)).Countable)
    (f : (I → Z) → Mor ((U.brew P).W.eval d X) ((U.brew P).W.eval d Y))
    (h : ∀ z, U.bsub P d (bip X Y) (fun i => r i (z i)) =
      ((U.brew P).W.eval d).graphSb (f z)) :
    ∃ g : Mor ((U.brew P).W.eval d Y) ((U.brew P).W.eval d X), ∀ z,
      (len (U.brew P).C).rk (f z ≫ₐ g) = (len (U.brew P).C).rk (f z) := by
  obtain ⟨s,hs,q,hq⟩ := U.twist_family P d X Y r f h
  choose g hg using fun i => wired_aux (fun z => q i (r i z))
    ((hr i).image (q i) |>.mono <| by
      rintro _ ⟨z,rfl⟩; exact ⟨_, ⟨z,rfl⟩, rfl⟩)
  refine ⟨U.bedge P d d Y X g, fun z => ?_⟩
  have he := (U.twist_iso P d X hs).epic
  rw [Length.rk, Length.rk, ← he.range_seq, ← Mor.seq_assoc,
    ← he.range_seq (f z), ← hq, ← U.bedge_seq]
  refine tendsto_nhds_unique (U.bedge_rk P d d X X _) ?_
  exact (U.bedge_rk P d d X Y _).congr (fun i => (hg i (z i)).symm)

variable [Blend] {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
  {S : Slots B D V} {a : Band D} {P : Pod B D}
  {Lid : Slide S a} {U : UFrame I} [U.CI]
  {X Y : (Lid.rig U).actor.N} {d : ℝ}

local notation "Low" => U.brew fun _ => B
local notation "R" => Lid.rig U
local notation "A" => Rig.actor (Lid.rig U)

@[expose] def Reach (f : Mor ((A).W.eval d X) ((A).W.eval d Y))
    (g : Mor ((A).W.eval d Y) ((A).W.eval d X)) :=
  ∀ z f' h', ((R).ep z).Rel d f f' →
    ((R).ep z).Rel d (f ≫ₐ g) h' →
    (len (Low).C).rk h' = (len (Low).C).rk f'

variable [B.Central] [ExtensionKit.{0,0}] (h : Lid.Valid P)
include h

theorem reach (sep : Separable a P)
    {f : Mor ((A).W.eval d X) ((A).W.eval d Y)}
    (hf : (R).Displayed d f) :
    ∃ g, (R).Robust d g ∧ Reach f g := by
  obtain ⟨p,count,rep⟩ := h.small_film sep (((A).W.eval d).graphSb f)
  choose e he using hf
  obtain ⟨g,hg⟩ := wired U _ X Y (fun i (z : a.End) => p i z)
    (fun i => (count i).mono <| by
      rintro _ ⟨z,rfl⟩; exact ⟨_, rfl⟩)
    e (fun z => (rep.ep z).symm.trans (he z))
  have hr (z) := (h.holds U).ep_static_arr z g
  refine ⟨_, (h.holds U).static_robust g, fun z _ _ ff hh => ?_⟩
  rw [ff.unique (he z), hh.unique ((he z).seq (hr z))]
  exact hg z

theorem reach_bank (sep : Separable a P)
    {f : Mor ((A).W.eval d X) ((A).W.eval d Y)} {b} (hb : (A).S.Bank b)
    (hf : (R).Displayed d f) (hs : ((A).R.storedAt d).Supports b f) :
    ∃ g : (A).W.Mat Y X, (A).R.stored.Supports b g ∧
      (R).Robust d ((A).W.coeff g d) ∧ Reach f ((A).W.coeff g d) := by
  obtain ⟨t, ht, le, hs⟩ := hs.shrink
  obtain ⟨m, hm, hm', -⟩ := hb.fresh ht
  rw [sup_eq_right.mpr le] at hm'
  obtain ⟨g,rob,reach⟩ := reach h sep hf
  obtain ⟨e,rfl⟩ := (A).W.lift g
  refine ⟨_, ((A).R.stored.supports_move m e).mono hm', ?_⟩
  rw [Running.coeff_move]
  refine ⟨(h.holds U).robust_move rob m, fun z _ _ ff hh => ?_⟩
  obtain ⟨_,ff'⟩ := hf z
  obtain ⟨_,gg'⟩ := rob.displayed z
  have emm := (h.holds U).ep_move z m
  have u := ff'.move emm
  have v := (ff'.seq gg').move emm
  rw [Stored.move_seq] at v
  rw [hs.fix hm] at u v
  rw [ff.unique u, hh.unique v, Running.rk_move, Running.rk_move]
  exact reach z _ _ ff' (ff'.seq gg')

end

section

variable {A B C : Cloud} {d : ℝ} {X Y : A.N}

def mark (f : Mor (A.W.eval d X) (A.W.eval d Y)) : A.Test :=
  ⟨d, _, (A.W.eval d).graphSb f, (A.W.eval d).graphSb 0⟩

variable {f : Mor (A.W.eval d X) (A.W.eval d Y)}

theorem mark_rk {F} {s : A.Spree C F} {g} (h : s.Rel d f g) :
    ((mark f).sp s).gap = (len C.C).rk g := by
  let G := F.seq (C.W.eval d)
  have : G.graphSb g ⊓ G.graphSb 0 = G.graphOver g g.ker := by
    ext v
    rw [Sb.mem_inf, AF.mem_graphSb, AF.mem_graphSb, AF.mem_graphOver, Mor.mem_ker, Mor.zero_apply]
    exact ⟨fun ⟨a,b⟩ => ⟨a.trans b.symm,a⟩, fun ⟨a,b⟩ => ⟨b,a.symm.trans b⟩⟩
  dsimp only [mark, Test.sp, Test.gap]
  rw [h, s.rel_zero, this, AF.len_graphSb, AF.len_graphOver,
    sub_eq_iff_eq_add', Length.ker_add_rk]

theorem mark_reindex [ExtensionKit.{0,0}] {e : A.Emb B} {F} {s : B.Spree C F} {g}
    (h : s.Rel d (e.arr f) g) :
    (((mark f).map e).sp s).gap = (len C.C).rk g :=
  mark_rk ((e.rel_arr f).then_spree h)

end

variable [Serre.Available.{0}] [Brew] [Blend] {I J L : Type} {B : Cloud}
  {D : DiskChart} {V : UFrame L} {S : Slots B D V} {a : Band D} {P : Pod B D}
  {Lid : Slide S a} {U : UFrame I} [U.CI] {W : UFrame J} [W.CI]
  {X Y : (Lid.rig U).actor.N} {d : ℝ}
  [B.Central] [ExtensionKit.{0,0}]
  {f : Mor ((Lid.rig U).actor.W.eval d X) ((Lid.rig U).actor.W.eval d Y)}

theorem Reach.incl {g} (hg : Reach f g) (h : Lid.Valid P)
    (df : (Lid.rig U).Displayed d f) (dg : (Lid.rig U).Displayed d g)
    (r : W.Reindex U) : Reach ((Lid.incl r).arr f) ((Lid.incl r).arr g) := by
  intro z _ _ ff hh
  obtain ⟨y,hy⟩ := h.replay (fun b : Bool => cond b (mark f) (mark (f ≫ₐ g))) r z
  rw [← Emb.arr_seq] at hh
  obtain ⟨_,ff'⟩ := df y
  obtain ⟨_,gg'⟩ := dg y
  calc
    _ = _ := (mark_reindex hh).symm
    _ = _ := hy false
    _ = _ := mark_rk (ff'.seq gg')
    _ = _ := hg y _ _ ff' (ff'.seq gg')
    _ = _ := (mark_rk ff').symm
    _ = _ := (hy true).symm
    _ = _ := mark_reindex ff

theorem rotate_rk (h : Lid.Valid P) {K} (s : Shot S a U K)
    (f : Mor ((Lid.rig U).actor.W.eval d X) ((Lid.rig U).actor.W.eval d Y)) :
    ∃ g : I → D.Spin, ∀ {e b},
      ((Lid.rig U).ep (a.rotate s.z g)).Rel d f e → ((Lid.rig U).slot s).Rel d f b →
        (len (U.brew fun _ => B).C).rk e ≤
          (len (U.brew fun _ => V.brew fun _ => B).C).rk b / s.scale := by
  obtain ⟨g,hg⟩ := h.slot_order (.id U) (fun _ : Unit => mark f) (fun _ => 1)
    (fun _ => s) (fun _ => .inl zero_le_one)
  refine ⟨g, fun {e b} he hb => ?_⟩
  have ie : f = (Lid.incl (.id U)).arr f := by
    obtain ⟨_,rfl⟩ := (Lid.rig U).actor.W.lift f
    rw [Emb.arr_coeff, h.incl_id]
    rfl
  rw [ie] at he hb
  rw [← mark_reindex he, ← mark_reindex hb]
  simpa using hg

local notation "R" => Lid.rig U
local notation "A" => Rig.actor (Lid.rig U)
local notation "F" => Wires.eval (Cloud.W A) d

/-- A compressed cogenerator, tested on a single projection (positive variance: injection).
Positive version: `p` is a co-cut on `Y`; cogenerate it by an endo of `Y` then
postcompose into X, retaining full image length at EP after `j`.
Negative version: `p` is a cut, compressed generator has source X; it lands in
`p` and still generates on the image of `p` by `j` after reading at any EP. -/
def Sail (p : Sb (F Y)) (j : Mor X Y) (f : Mor (F Y) (F X)) : Prop :=
  ∃ u : Mor (F Y) (F Y), ∃ v, f = u ≫ₐ v ∧ p = u.ker ∧ (R).Robust d u ∧ (R).Displayed d v ∧
    Reach ((F).map j ≫ₐ u) v

omit [B.Central] [ExtensionKit] in
private theorem disp_left (j : Mor X Y) {Z} {u : Mor (F Y) (F Z)}
    (hu : (R).Robust d u) : (R).Displayed d ((F).map j ≫ₐ u) := by
  intro z
  obtain ⟨_,hu⟩ := hu.displayed z
  exact ((Spree.rel_map _ _ j).seq hu).print

variable {p : Sb ((Lid.rig U).actor.W.eval d Y)} {j : Mor X Y}
  {q : Mor ((Lid.rig U).actor.W.eval d Y) ((Lid.rig U).actor.W.eval d X)}

theorem sail (h : Lid.Valid P) (sep : Separable a P) {b} (hb : (A).S.Bank b)
    (hp : (A).R.SupportsSb b p) (j : Mor X Y) :
    ∃ f, (A).R.stored.Supports b f ∧ Sail p j ((A).W.coeff f d) := by
  obtain ⟨u,hs,rfl,hu⟩ := (h.holds U).cogenerator_bank hb hp
  obtain ⟨v,st,hv,h⟩ := reach_bank h sep hb (disp_left j hu)
    ((Stored.supports_passive _ _ _).seq ((A).R.supports_coeff hs d))
  exact ⟨_,hs.seq st, _,_,rfl,rfl,hu,hv.displayed,h⟩

omit [B.Central] [ExtensionKit] in
theorem Sail.le_ker (h : Sail p j q) : p ≤ q.ker := by
  obtain ⟨_,_,rfl,rfl,-⟩ := h
  exact Mor.ker_le_seq ..

omit [B.Central] [ExtensionKit] in
theorem Sail.displayed (h : Sail p j q) : (R).Displayed d q := by
  obtain ⟨_,_,rfl,_,hu,hv,-⟩ := h
  intro z
  obtain ⟨_,hu⟩ := hu.displayed z
  obtain ⟨_,hv⟩ := hv z
  exact (hu.seq hv).print

theorem Sail.incl (h : Sail p j q) (valid : Lid.Valid P) (r : W.Reindex U) :
    Sail ((Lid.incl r).sub p) ((Lid.incl r).F.map j) ((Lid.incl r).arr q) := by
  obtain ⟨_,_,rfl,rfl,hu,hv,h⟩ := h
  refine ⟨_,_,Emb.arr_seq .., Emb.sub_ker .., valid.robust_incl r hu,
    valid.displayed_incl r hv, ?_⟩
  rw [← Emb.arr_eval, ← Emb.arr_seq]
  exact h.incl valid (disp_left j hu) hv r

local notation "Low" => U.brew fun _ => B

omit [B.Central] [ExtensionKit] in
theorem Sail.ep (h : Sail p j q) {z : a.Ends I} {q'}
    (hq : ((R).ep z).Rel d q q') :
    (((Low).W.eval d).map j ≫ₐ q').ker =
      (((Low).W.eval d).map j).pull (((R).ep z).sp p) := by
  obtain ⟨u,v,rfl,rfl,ru,dv,h⟩ := h
  obtain ⟨u',hu⟩ := ru.displayed z
  obtain ⟨v',hv⟩ := dv z
  have hju : ((R).ep z).Rel d ((F).map j ≫ₐ u) ((((Low).W.eval d).map j) ≫ₐ u') :=
    (Spree.rel_map _ _ j).seq hu
  have e := h z _ _ hju (hju.seq hv)
  rw [hq.unique (hu.seq hv), ← hu.covers_iff_ker.mp (ru z), ← Mor.ker_seq, ← Mor.seq_assoc]
  symm
  by_contra hn
  have hk := (len_faithful _).sb_strictMono _ (lt_of_le_of_ne (Mor.ker_le_seq ..) hn)
  exact hk.ne (add_right_cancel (by
    rw [Length.ker_add_rk, ← e, Length.ker_add_rk]))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
