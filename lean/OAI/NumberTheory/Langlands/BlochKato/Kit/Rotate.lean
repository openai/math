module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Tandem
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.Mark.Holds
public import OAI.NumberTheory.Langlands.Mark.Exists
public import OAI.NumberTheory.Langlands.BlochKato.Cart.Loft
public import OAI.NumberTheory.Langlands.BlochKato.Spin

/-!
# Transport of tandem data by permutations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Mark Lab EN
open ArithmeticIntersections.Packet
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
variable {A Y : Lab finiteKit}

namespace Kit

variable {K : Kit F}
variable {ι : Type}

namespace Rotate

open Analysis.Langlands

theorem tray {f : ι → Age G} (a : Pitched B f) : Tray (fun j => B.rel (f j)) := by
  refine ⟨fun j => .rel (a.nonneg j) (a.short j), fun j k d => ?_⟩
  change B.rel (f j) ⊓ B.rel (f k) = 0
  rw [← map_inf, a.sep d, map_zero]

variable [Fam.SweepAPI] [Cart.WindowAPI] [Fam.UnfoldAPI]

theorem loft (v : K.Basic) (i p) :
    K.toCart.Loft _ (K.small i p) := by
  have := v.sound
  have hd := B.far_nonneg i p
  have hm := B.deg_far_pos i p
  exact {
    cart := v.toValid
    beam := (v.window hd hm).toBeam
    unfold := Fam.UnfoldAPI.axis v.sweep hd hm
    pool := (v.small i p).valid
    bar := (v.small i p).sun
  }

variable [Scope.RoomAPI]

theorem float_sym [SiteAPI] (v : K.Basic) (g : Sym) (p : Place A) (z : K.remote.Refs A) :
    g • K.float p z = K.float (g • p) z := by
  obtain ⟨c,h⟩ := p.exists_sends (g • p)
  funext s
  have := (loft v s.1 s.2).compatible
  change g • K.far _ _ p _ = _
  rw [((v.far _ _).on p _).2.smul_perm h,(v.far _ _).sends h]
  rfl


variable [SiteAPI] [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI]
  [Scope.ActionAPI] [Fintype B.Bad]

theorem symmetry (v : K.Valid) (g : Sym)
    [Fintype ι] {f : ι → Age G} (a : Pitched B f) (p : Place A) (x z) :
    K.reckoning (g • p) f (g • x) z = K.reckoning p f x z := by
  rw [reckoning, ← float_sym v.toBasic]
  refine v.meter.price_sym ?_ x (v.rich_float _ _) g
  exact tray a

end Rotate

namespace Rotate

open Combinatorics.Langlands

def frame (g : Sym) (R : CellFrame K.Ext ι) : CellFrame K.Ext ι where
  toFun u := g • R u
  map_sup' := by intros; rw [map_sup,RankAction.sup]
  map_inf' := by intros; rw [map_inf,RankAction.inf]
  map_top' := by rw [map_top, RankAction.top]
  map_bot' := by rw [map_bot, RankAction.bot]

theorem frame_point [Finite ι] (g : Sym) (R : CellFrame K.Ext ι) (f) :
    (frame (K:=K) g R).point f = g • R.point f := by
  ext t
  simp
  rfl

theorem paved (g : Sym) {p : Place A} {x : ι → Score2 K.Ext} (a : K.Paved p x) :
    K.Paved (g • p) (g • x) where
  center j := by simp; exact a.center j
  supp j := (a.supp j).smul g
  frame j := by
    obtain ⟨_,n,R,f,e⟩ := a.frame j
    exact ⟨_,n,frame (K:=K) g R,f, by rw [frame_point,e]; rfl⟩

theorem prod (g : Sym) (p : Place A) (q : Place Y)
    (d : Disjoint p.wires q.wires)
    (d' : Disjoint (g • p).wires (g • q).wires) :
    g • p.prod q d = (g • p).prod (g • q) d' := by
  apply Place.ext
  · simp [Set.smul_set_union]
  · rfl

theorem apart (g : Sym) {p : Place A} {q : Place Y}
    (d : Disjoint p.wires q.wires) :
    Disjoint (g • p).wires (g • q).wires := by simpa

theorem add (g : Sym) (x y : ι → Score2 K.Ext) :
    g • (x+y) = g • x + g • y :=
  funext fun _ => Score2.smul_add ..

variable [Fam.SweepAPI] [Cart.WindowAPI] [Fam.UnfoldAPI] [SiteAPI] [Scope.ActionAPI]
  [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  [Fintype B.Bad]

theorem ceiling (v : K.Valid) (g : Sym)
    {p : Place A} {q : Place Y} {d : Disjoint p.wires q.wires}
    {y : ι → Score2 K.Ext} {c V z w} (h : K.Ceiling p q d y c V z w) :
    K.Ceiling (g • p) (g • q) (apart g d) (g • y) c V z w := by
  intro κ _ f a x u i r m
  have i' := paved g⁻¹ i
  rw [inv_smul_smul] at i'
  rw [← prod g p q d, ← symmetry v g⁻¹ a _ (x+u), inv_smul_smul,
    add (K:=K), ← symmetry v g⁻¹ a (g • p), inv_smul_smul]
  refine h a i' (fun j => ?_)
  rcases m j with ⟨e,b⟩|⟨j',t,n,e,b⟩
  · exact Or.inl ⟨by simp [e], b⟩
  · refine Or.inr ⟨j',t,n,?_,b⟩
    change g⁻¹ • u j = _
    rw [e, Score2.smul_eq, RankMono.mapScore2_scale, ← Score2.smul_eq]
    simp

end Rotate
end Kit
end OAI.NumberTheory.Langlands.BlochKato
