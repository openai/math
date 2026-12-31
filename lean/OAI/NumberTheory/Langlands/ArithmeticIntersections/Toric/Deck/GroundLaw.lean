module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Zone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets.SimultaneousAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Api
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Facet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Picnic.Measure
import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree

/-!
# Transfer of crops by the meet theorem

This closes triangles at a station.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open Langlands
open Axis First _root_.NumberField
open scoped Langlands.Ac

open Mixed Meets

private lemma combine {L : Type} [CompleteLattice L] [Ranked L]
    {ι κ : Type} [Fintype κ] {s : Finset ι} {f x : ι → L} {y : κ → ι → L}
    (ind : s.SupIndep f) (le : ∀ c, x c ≤ f c) (le' : ∀ i c, y i c ≤ f c) :
    s.sup x ⊓ (⨅ i, s.sup (y i)) = s.sup (fun c => x c ⊓ ⨅ i, y i c) := by
  classical
  simp only [← Finset.inf_univ_eq_iInf]
  generalize (Finset.univ : Finset κ) = t
  induction t using Finset.induction with
  | empty => simp
  | insert i t _ ih =>
    simp only [Finset.inf_insert]
    rw [inf_left_comm,ih,ind.inf_sup_sup (fun _ _ => le' _ _)
      (fun _ _ => inf_le_of_left_le (le _))]
    exact Finset.sup_congr rfl fun _ _ => inf_left_comm ..

variable {L N : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice N] [Ranked N] [CutOK N]

private lemma transfer_ind {D : ScorePair L N} {ι : Type} {s : Finset ι}
    {x : ι → L} {y : ι → N} (p : ∀ i, D.cut (x i) (y i))
    (ind : s.SupIndep x) : s.SupIndep y := by
  intro t ts i h n
  rw [disjoint_iff]
  symm; apply eq_rank bot_le
  rw [(p i).rk_inf (pair_sup (s:=t) (fun i _ => p i)), (ind ts h n).eq_bot, D.bot.rk]

private lemma gather {D : ScorePair L N} {ι : Type} [Fintype ι]
    {S : Set (Score L)} {x y} {u : ι → L} {v : ι → N}
    (p : Hit D S x y) (q : ∀ i, Hit D S (u i) (v i)) :
    HitInf D S (x ⊓ ⨅ i, u i) (y ⊓ ⨅ i, v i) := by
  classical
  simp only [← Finset.inf_univ_eq_iInf]
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction with
  | empty => simpa using HitInf.hit p
  | insert i _ _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_left_comm, inf_left_comm y]
    exact (HitInf.hit (q _)).inf ih

omit [CutOK L] in
private lemma charge (d : Degree L) {ι : Type} {s : Finset ι} {x : ι → L}
    (ind : s.SupIndep x) {b : ℝ} (pay : ∀ i, ↑b ≤ d (x i)) :
    ↑(s.card * b) ≤ d (s.sup x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [d.bot]
  | insert i s n ih =>
    have h := d.supermod (x i) (s.sup x)

    rw [(ind (Finset.subset_insert ..) (Finset.mem_insert_self ..) n).eq_bot,d.bot,
      add_zero] at h
    rw [Finset.card_insert_of_notMem n,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm, EReal.coe_add, Finset.sup_insert]
    exact (add_le_add (pay _) (ih (ind.subset (Finset.subset_insert ..)))).trans h

private lemma hit_cut {D : ScorePair L N} {S x y} (h : Hit D S x y) : D.cut x y := by
  obtain ⟨_,_,_,r,rfl,rfl⟩ := h
  exact r.gt 0

namespace Station.Scene

open ArithmeticGeometry.Langlands

variable {g : ℕ} {τ : PlaceTower} {B : Base} [B.R.Full]
variable {M : Press g τ} {k : ℕ} {W V Z : Width g} {a b d : Vec g}
variable {F : GField} [Issued M] [BoxBranchAPI] [Pave.Theory]
section
variable (p : Picnic W F) {S : Station B M k W p.a}
variable {D : ScorePair (Cut M W p.a F) S.X.Cut}

private def roofSet (p : Picnic W F) (M : Press g τ) (c : F.G) : Set (Score (Cut M W p.a F)) :=
  {x | Facet M W p.a c p.I p.mark p.cap x}

private lemma atColor (meets : Meets.Theorem) (s : Scene S D)
    {c : F.G} {y} (h : HitInf D (roofSet p M c) (p.patch M c p.J.age) y) :
    rk y = D.ratio * (p.A.mult * p.J.mass * p.density) ∧
      ↑(D.ratio * (-p.bid)) ≤ S.X.d y := by
  have result := meets
    (Facet.flat (c:=c) p.A.vpos p.wide p.over p.cap_pos p.fit s.cones) h
  refine ⟨by rw [result.rank,p.rank], ?_⟩
  have bd : ↑(-p.bid) ≤ M.d _ (p.patch M c p.J.age) := by
    rw [(basin_paid p.A.vpos p.over p.fit p.patch_basin).eq]
    exact EReal.coe_le_coe_iff.mpr (neg_le_neg p.price)
  have cost := result.cost ((M.ar k).degree _) S.X.degree s.resonate.costs
    (Facet.boundary p.A.vpos p.over p.classic p.cap_pos.le p.room)
  rw [EReal.coe_mul]
  exact (mul_le_mul_of_nonneg_left bd (EReal.coe_nonneg.mpr D.pos.le)).trans cost

omit [Issued M] [BoxBranchAPI] [Pave.Theory] in
private lemma hits (s : Scene S D) (c : F.G) (v) (nn : 0 ≤ v) {u} (le : u ≤ p.cap) :
    ∃ y, Hit D (roofSet p M c) (pit M W p.a c p.I p.mark v u) y := by
  obtain ⟨_,rel⟩ := s.cones c p.I p.mark p.over v nn u
  exact ⟨_,_,Facet.whole le nn,_,rel,cone_gt_zero nn,rfl⟩

private lemma picnic (meets : Meets.Theorem) (s : Scene S D) :
    let X := Tri.crop S.toHub S.tri p.J p.s p.point p.k p.d
    rk X = p.A.mult * p.J.mass * p.density ∧ ↑(-p.bid) ≤ S.X.d X := by
  intro X
  let r (u : ℝ) (c : F.G) := rect M W p.a c p.I u
  have exists_rect {u} (le : u ≤ p.cap) (c) :
      ∃ y, Hit D (roofSet p M c) (r u c) y := by
    rw [show r _ _ = _ from (pit_rect p.over p.A.vpos (p.fit.mono le)).symm]
    exact hits p s c _ le_rfl le
  choose f cap using exists_rect le_rfl
  choose x base using exists_rect p.cap_age
  have er (i : p.s) (c) : ∃ y, Hit D (roofSet p M c) (p.roof M c i) y :=
    hits p s _ _ (p.pitch_nn i) (p.cap_i i)
  choose y roof using er
  have ind : Finset.univ.SupIndep f := transfer_ind (fun c => hit_cut (cap c))
    (ceiling_bundle.mono p.capacity).indep
  have xf c : x c ≤ f c := ((hit_cut (base c)).le (hit_cut (cap c))).mp
    (rect_mono le_rfl p.cap_age)
  have yf i c : y i c ≤ f c := ((hit_cut (roof i c)).le (hit_cut (cap c))).mp
    ((low_rect (drop_cone (p.pitch_nn i))).trans (rect_mono le_rfl (p.cap_i i)))
  let g c := x c ⊓ ⨅ i, y i c
  have ig : Finset.univ.SupIndep g := ind.mono fun _ _ => inf_le_of_left_le (xf _)
  have xb : Tri.box S.toHub p.J = Finset.univ.sup x := by
    have h := s.horizontal (p.fit.mono p.cap_age)
    rw [Tri.strip,dite_eq_left p.J.pos] at h
    exact (h.eq (pair_sup fun _ _ => hit_cut (base _))).mp rfl
  have yh (i : p.s) :
      S.tri p.I i (p.point i) p.k (p.d i) = Finset.univ.sup (y i) := by
    apply ((s.triangle (i:=p.index i) (p.over_point i) p.pos.le).eq
      (pair_sup fun _ _ => hit_cut (roof i _))).mp
    rw [hill,Finset.sup_univ_eq_iSup]
    exact iSup_congr fun _ => (p.roof_eq i).symm
  have eq : X = Finset.univ.sup g := by
    unfold X Tri.crop
    rw [xb, Finset.inf_eq_iInf, iInf_subtype']
    rw [iInf_congr yh]
    exact combine ind xf yf
  have color c :
      rk (g c) = D.ratio * (p.A.mult * p.J.mass * p.density) ∧
        ↑(D.ratio * (-p.bid)) ≤ S.X.d (g c) :=
    atColor p meets s (c:=c) (gather (base c) (fun i => roof i c))
  have ratio : ((Finset.univ : Finset F.G).card : ℝ) * D.ratio = 1 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,F.card_G,s.ratio]
    have := d_pos F
    field_simp
  rw [eq]
  constructor
  · rw [ig.rk_sup rk_bot, Finset.sum_congr rfl (fun _ _ => (color _).1),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ratio, one_mul]
  · have z := charge S.X.degree ig (fun i => (color i).2)
    rwa [← mul_assoc,ratio,one_mul] at z

end

variable [ScoutTheory] [B.R.Grouping] [Win.RoomAPI]

public lemma laws (meets : Meets.Theorem) (good : Palettes.Good B.pal Set.univ)
    {A : Shape} (fin : A.Finite g) (e : F ≤ τ.K k)
    {S : Station B M k W (A.vec g)} (hs : S.Valid) :
    Tri.Laws B (Set.Iio g) F A W.w S.toHub S.tri := by
  obtain ⟨D,s⟩ := hs.scene e
  refine ⟨fun lt fit => s.bound (i:=⟨_,lt⟩) fit, fun lt fit _ => s.band (i:=⟨_,lt⟩) fit,
    fun lt fit => s.region (i:=⟨_,lt⟩) fit, ?_,
    fun v _ _ _ _ _ _ _ _ _ _ lt fit => s.matched good e v (i:=⟨_,lt⟩) fit, ?_⟩
  · intro I t p k d pos fit broad
    exact picnic ⟨A,I,t,p,k,d,fin,pos,fit,broad⟩ meets s
  · intro v I i k l u t d lt fit _ hr le sep sum p m r sub n
    exact (s.independence good e v (i:=⟨i,lt⟩) hr le fit sep sum sub m n).eq_bot

end Station.Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
