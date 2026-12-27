module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

/-!
# Illumination of a marked seam

Here we draw the consequences of the rules for dual tests:
the CRT property for defining absolute steps, a denser propagation
property used when projecting from behind a gap, and the binary
splitting claim at paid fee.

`Palette` is the condition enabling transfer and rectangle vanishing.
It holds on any regular slot (integral or any coefficient change).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits Filter QSlot
open scoped Cut

variable {C : Context} {W : WX C}
variable {D E : Type*} [Category* D] [Abelian D] [Category* E] [Abelian E]
variable {X : W.T ⥤ D}

structure Palette (W : WX C) (X : W.T ⥤ D) : Prop where
  crt : MarkCRT X
  apart (x : W.I) (a b : Marker W.b.u) (ap : apart a.pole b.pole) :
    Bond X (a.atCut x) (b.atCut x) 0
  side (e : Crossing W) (a b : Marker W.b.u)
    (s : ∀ i, (e.p i).Side (a i) (b i)) :
    Bond X e.cut (a.atCut e.x) (b.atCut e.y)

namespace Palette
variable (h : Palette W X)

include h

lemma transfer (e : Crossing W) (k : Killed X e.cut)
    (m : Marked X e.x) : Marked X e.y :=
  let ⟨a,ka⟩ := m
  let ⟨b,s⟩ := a.transfer e.p.controlled e.short
  ⟨b, Block.toKilled (fun _ => h.side e a b s (.killed k) (.killed ka))⟩

lemma clash (e : Crossing W) (a b : Marker W.b.u) (U V : W.α → Zone)
    (miss : ∀ i, ∀ x ∈ U i, ∀ y ∈ V i, ¬ e.when i x y)
    {d B} {k : X.obj d ⟶ B} (u : Block X ((a.cut U).atCut e.x) k)
    (v : Block X ((b.cut V).atCut e.y) k) (ke : Block X e.cut k) :
    k = 0 := by
  obtain ⟨c,s⟩ := a.transfer e.p.controlled e.short
  exact (h.apart _ _ _ (b.cut_apart c V) v
    (h.side e _ _ (fun i => (U i).miss (V i) (s i) (miss i)) ke u)).of_zero

end Palette

/-- A pair whose times can be read. -/
structure Gleam (W : WX C) (X : W.T ⥤ D) (x y : W.I) : Prop where
  pal : Palette W X
  xmark : Marked X x
  ymark : Marked X y

lemma Palette.gleam (h : Palette W X) (e : Crossing W)
    (k : Killed X e.cut) (m : Marked X e.x) : Gleam W X e.x e.y :=
  ⟨h,m,h.transfer e k m⟩

/-- Painting on two axes. -/
abbrev magnify (X : W.T ⥤ D) (x y : W.I) (U V : W.α → Zone) :=
  paint X y V ≫ paint X x U

lemma Gleam.block (e : Crossing W) (h : Gleam W X e.x e.y) (U V : W.α → Zone)
    (miss : ∀ i, ∀ x ∈ U i, ∀ y ∈ V i, ¬ e.when i x y)
    (z : Cut W.T) (k : Killed X (e.cut + z)) (d : W.T) :
    Block X z ((magnify X e.x e.y U V).app d) := by
  obtain ⟨a,ha⟩ := h.xmark
  obtain ⟨b,hb⟩ := h.ymark
  let s := h.pal.crt
  exact h.pal.clash e a b U V miss
    (((Block.hom _ (s.shade ha U).left).pre _).pre_inc z)
    (((Block.hom _ (s.shade hb V).left).post _).pre_inc z)
    ((Block.killed k).drop le_rfl)

lemma Gleam.miss (e : Crossing W) (h : Gleam W X e.x e.y)
    (k : Killed X e.cut) (U V : W.α → Zone)
    (miss : ∀ i, ∀ x ∈ U i, ∀ y ∈ V i, ¬ e.when i x y) :
    magnify X e.x e.y U V = 0 :=
  NatTrans.ext (funext fun d => (h.block e U V miss 0 (by rwa [add_zero]) d).of_zero)


lemma Bond.killed {p q r : Cut W.T} (h : Bond X p q r) :
    Killed (QSlot X [p,q]) r := by
  have hh := h.of_epi (π X [p,q])
  exact Block.toKilled (fun _ => hh (.killed (QSlot.killed _ (by simp)))
    (.killed (QSlot.killed _ (by simp))))

lemma Bond.map {p q r : Cut W.T} (h : Bond X p q r) (F : D ⥤ E)
    [PreservesFiniteColimits F] : Bond (X ⋙ F) p q r :=
  Bond.of_killed ((h.killed.map F).of_iso (asIso (comparison ..)).symm)

lemma Palette.map (h : Palette W X) (F : D ⥤ E)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Palette W (X ⋙ F) where
  crt := h.crt.map F
  apart x a b ap := (h.apart x a b ap).map F
  side e a b s := (h.side e a b s).map F

lemma Palette.push {X : Sh W.I W.T D} (h : Palette W X) (F : D ⥤ E)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Palette W ((Sh.push F).obj X) :=
  let K := (Functor.whiskeringRight (Chart W.I) D E).obj F
  haveI : PreservesFiniteLimits K := by constructor; intro J _ _; infer_instance
  haveI : PreservesFiniteColimits K := by constructor; intro J _ _; infer_instance
  h.map K

lemma Bond.of_cocart {p q : Cut W.T} (h : CoCartSq X p q) : Bond X p q 0 := by
  intro d
  obtain ⟨b,rfl⟩ : ∃ b, d = b + p.val + q.val :=
    ⟨d - q.val - p.val,by rw [sub_add_cancel,sub_add_cancel]⟩
  intro B k hk lk
  have hz : k = 0 := (h b).hom_ext
    ((lk.zero _ le_rfl).trans (comp_zero).symm)
    ((hk.zero _ (by rw [add_right_comm])).trans (comp_zero).symm)
  rw [Block,hz,comp_zero]


section
variable (g : Glass C.R) {w : W.α → Wrd W.I} (hw : W.Valid w)
include hw

open LegTwist in
private lemma rule {p q f : Cut (Twist W.I W.P W.S)}
    (h : FrameRule p q f) :
    Regular (W.XG g w) [plainCut p,plainCut q] ∧
    Killed (QSlot (W.XG g w) [plainCut p,plainCut q]) (plainCut f) := by
  let s := (W.frameG g hw).sliced
  let t := (W.isPMatG g hw).toIsSheaf
  have r := t.regular (s.clean_guard h)
  exact ⟨r, t.killed_qslot r (s.guarded h).guard⟩

private lemma side (e : Crossing W) (a b : Marker W.b.u)
    (s : ∀ i, (e.p i).Side (a i) (b i)) :
    Bond (W.XG g w) e.cut (a.atCut e.x) (b.atCut e.y) :=
  Bond.of_killed (rule g hw (.side e.ne (s := ⟨e.p,e.nonneg⟩)
    (p := ⟨a.pole,a.pole_nonneg⟩) (q := ⟨b.pole,b.pole_nonneg⟩) e.short
    (fun i => (Seam.side_pole ..).mpr ⟨a.nonneg i,b.nonneg i,s i⟩))).2

end

lemma palette {x : W.Tray} {g} (hx : x.BlankG g) :
    Palette W (x.slotG g) := by
  have z i (a b : Marker W.b.u) (ap : apart a.pole b.pole) :
      CartSq (x.slotG g) (a.atCut i) (b.atCut i) ∧
      CoCartSq (x.slotG g) (a.atCut i) (b.atCut i) :=
    hx.regular.crt hx.ambient.toIsSheaf ((W.frameG g hx.valid).sliced.cr i ap)
  exact
  { crt := fun i a b ap => (z i a b ap).1
    apart := fun i a b ap => .of_cocart (z i a b ap).2
    side := fun e a b s => (side g hx.valid e a b s).of_epi (x.πG g)
  }

namespace Crossing
variable (e : Crossing W) {w : W.α → Wrd W.I} (hw : W.Valid w)
include hw

lemma gleam (a : Marker W.b.u) :
    Gleam W (e.trayAt w a).slot e.x e.y :=
  (palette (e.blank_at hw a)).gleam e
    (killed _ (List.mem_cons_of_mem _ List.mem_cons_self)) ⟨a,killed _ List.mem_cons_self⟩
omit hw

abbrev seamCut (p : Cut W.S) : Cut W.T := LegTwist.edgeCut e.x e.y p

abbrev line : Cut W.S := ⟨e.p,e.nonneg⟩

lemma short_of_le {p} (h : p ≤ e.line) : Seam.Short W.b.u p.val := by
  obtain ⟨L,u,f⟩ := e.short
  refine ⟨L,u, fun i t n => f i t (ne_of_gt ((lt_of_le_of_ne (p.2 i t) (Ne.symm n)).trans_le (h i t)))⟩

/-- Subcrossing. -/
def sub {p} (h : p ≤ e.line) : Crossing W where
  x := e.x
  y := e.y
  ne := e.ne
  p := p.val
  nonneg := p.2
  short := e.short_of_le h


lemma seamCut_add (p q) : e.seamCut (p+q) = e.seamCut p + e.seamCut q :=
  Subtype.ext (map_add (LegTwist.pair e.x e.y) p.val q.val)

lemma seamCut_mono : Monotone e.seamCut :=
  fun _ _ h => (LegTwist.pair e.x e.y).monotone' h

lemma pay_mono : Monotone e.pay :=
  fun _ _ h => (LegTwist.unary e.y).monotone' h

/-- The gap and two parts. -/
structure Clutch (g l r : Cut W.S) (f : Cut W.P) : Prop where
  sum : l + r + g = e.line
  apart : apart l.val r.val
  guards : ∃ q : Cut W.P, q ≤ f ∧ ∀ i,
    Guards (.ofSeam (l.val i)) (.ofSeam (r.val i)) (q.val i)

variable {e} {g l r : Cut W.S} {f : Cut W.P}

namespace Clutch
variable (h : e.Clutch g l r f)
include h

lemma flip : e.Clutch g r l f where
  sum := by rw [add_comm r,h.sum]
  apart := Apart.symm h.apart
  guards :=
    let ⟨q,le,s⟩ := h.guards
    ⟨q,le, fun i => (s i).symm⟩

lemma left : l ≤ e.line := by rw [← h.sum]; exact le_self_add.trans le_self_add

lemma right : r ≤ e.line := h.flip.left

lemma gap : g ≤ e.line := by rw [← h.sum]; exact le_add_self

lemma sum_cut : e.seamCut l + e.seamCut r + e.seamCut g = e.cut := by
  rw [← seamCut_add, ← seamCut_add, h.sum]
  rfl

include hw in
lemma fork : Fork (e.tray w).slot (e.seamCut g) (e.seamCut l) (e.seamCut r) (e.pay f) := by
  obtain ⟨q,le,s⟩ := h.flip.guards
  have fact := rule (.clear _) hw
    (FrameRule.costEdges e.ne (s := r) (t := l) (p := q)
      (e.short_of_le h.right) (e.short_of_le h.left) h.flip.apart
      (fun i => (Seam.costEdges_pole ..).mpr (s i)))
  exact .of_reg (W.reg_edge _ hw _ _ _) fact.1.head
    (fact.2.mono (e.pay_mono le)) h.sum_cut.symm

end Clutch

end Crossing

open Classical in
/-- Sum of magnifiers for selected cells. -/
def flame (X : W.T ⥤ D) (x y : W.I) (a : Tile) (s : Set a.Cell) : X ⟶ X :=
  ∑ c ∈ Finset.univ.filter (· ∈ s), magnify X x y (fun _ => a.zone c.1) (fun _ => a.zone c.2)

namespace Gleam
variable {x y : W.I}

private def gauge (h : MarkCRT X) (m : Marked X x) : Dial X where
  p U := paint X x (fun _ => U)
  top := h.paint_top m
  compl _ := h.paint_compl m _
  inter U V := by rw [Zone.inter_comm]; exact h.paint_inter m _ _

private def pane (h : Gleam W X x y) : Pane X where
  x := gauge h.pal.crt h.xmark
  y := gauge h.pal.crt h.ymark
  commute _ _ := h.pal.crt.central h.ymark _ _

lemma compl (h : Gleam W X x y) (a : Tile) (s : Set a.Cell) :
    flame X x y a sᶜ = 𝟙 X - flame X x y a s :=
  h.pane.cells_compl a s

end Gleam

/-- Every rectangle in s misses the sub-crossing's times. -/
def Blind (a : Tile) (s : Set a.Cell) (q : Cut W.S) : Prop :=
  ∀ i x y, a.cell x y ∈ s → x-y ∉ (q.val i).times

lemma Gleam.blind (e : Crossing W) (h : Gleam W X e.x e.y) (k : Killed X e.cut)
    {q : Cut W.S} {z : Cut W.T} (le : q ≤ e.line) (eq : e.cut ≤ e.seamCut q + z)
    {a : Tile} {s : Set a.Cell} (b : Blind a s q) (d : W.T) :
    Block X z ((flame X e.x e.y a s).app d) := by
  classical
  rw [Block,flame,NatTrans.app_sum,Preadditive.comp_sum]
  refine Finset.sum_eq_zero (fun c hc => ?_)
  exact Gleam.block (e.sub le) h (fun _ => a.zone c.1) (fun _ => a.zone c.2) (fun i x hx y hy => b i x y
    ((show a.cell x y = c from Prod.ext hx hy).symm ▸ (Finset.mem_filter.mp hc).2))
    z (k.mono eq) d

section

variable {U Y : Sh W.I W.T D}

/-- A lamp to read the seam. -/
structure Lamp (e : Crossing W) (m : U ⟶ Y) : Prop where
  gleam : Gleam W Y e.x e.y
  killed : Killed Y e.cut
  split : ∀ ⦃g l r f⦄, e.Clutch g l r f →
    Fork U (e.seamCut g) (e.seamCut l) (e.seamCut r) (e.pay f)

lemma Crossing.lamp (e : Crossing W) {w} (hw : W.Valid w) (a : Marker W.b.u) :
    Lamp e (e.markG w (.clear _) a) :=
  ⟨e.gleam hw a,killed _ (List.mem_cons_of_mem _ List.mem_cons_self),
   fun _ _ _ _ c => c.fork hw⟩

variable {e : Crossing W} {g l r q : Cut W.S} {f : Cut W.P}
    {a : Tile} {s : Set a.Cell}
    {m : U ⟶ Y} {R : D} {d b : W.T} {x : R ⟶ (Γ U).obj d}

/-- Tile recognizes a clutch: seeing only the l part. -/
structure Shows (e : Crossing W) (a : Tile) (s : Set a.Cell)
    (g l r : Cut W.S) (f : Cut W.P) : Prop where
  clutch : e.Clutch g l r f
  on : Blind a sᶜ l
  off : Blind a s r

lemma Shows.flip (h : Shows e a s g l r f) : Shows e a sᶜ g r l f :=
  ⟨h.clutch.flip,by rw [compl_compl]; exact h.off,h.on⟩

/-- A test on a sub-edge which misses the visible part is contained in
the opposite part plus gap. -/
lemma Shows.contain (h : Shows e a s g l r f) (le : q ≤ e.line)
    (miss : apart q.val l.val) :
    e.seamCut q ≤ e.seamCut r + e.seamCut g := by
  rw [← Crossing.seamCut_add]
  refine e.seamCut_mono ?_
  rw [← h.clutch.sum,add_assoc] at le
  intro i t
  rcases miss i t with z|z
  · exact z.le.trans ((r+g).2 i t)
  · have z' := le i t
    change _ ≤ l.val i t + (r+g).val i t at z'
    rwa [z,zero_add] at z'

namespace Lamp

/-- A flame missing the tail is off behind the gap. -/
lemma blind (h : Lamp e m) (hx : Behind U (e.seamCut g) x)
    (sum : q + g = e.line) (off : Blind a s q) (inc : d ⟶ b) :
    x ≫ (Γ U).map inc ≫ (Γmap m).app b ≫ (Γmap (flame Y e.x e.y a s)).app b = 0 := by
  rw [← Category.assoc ((Γ U).map inc),(Γmap m).naturality,
    Category.assoc _ ((Γ Y).map inc),NatTrans.naturality,← Category.assoc,
    ← Category.assoc]
  have k := h.gleam.blind e h.killed (by rw [← sum]; exact le_self_add)
    (z := e.seamCut g) (by rw [← Crossing.seamCut_add,sum]; exact le_rfl)
    off d
  rw [(hx.post m).hom _ k,zero_comp]

/-- Reading the fork. Names `y` and `z` for the two pieces are in
*fork* order; the one visible in the tile selection s is z (behind
r + g), not y. The formula works after any further pole increase β. -/
lemma value (h : Lamp e m) (key : Shows e a s g l r f)
    (α : d ⟶ b) {c} (β : b ⟶ c)
    {y z : R ⟶ (Γ U).obj b}
    (hy : Behind _ (e.seamCut l + e.seamCut g) y)
    (hz : Behind _ (e.seamCut r + e.seamCut g) z)
    (eq : x ≫ (Γ U).map α = y + z) :
    x ≫ (Γ U).map (α ≫ β) ≫ (Γmap m).app c ≫ (Γmap (flame Y e.x e.y a s)).app c =
      z ≫ (Γ U).map β ≫ (Γmap m).app c := by
  rw [← Crossing.seamCut_add] at hy hz
  have p := h.blind hy (by rw [← add_assoc,key.clutch.flip.sum]) key.off β
  have q := h.blind hz (by rw [← add_assoc,key.clutch.sum]) key.on β
  have sub (f g : Y ⟶ Y) : Γmap (f-g) = Γmap f - Γmap g := by
    rw [eq_sub_iff_add_eq,← Γmap_add,sub_add_cancel]
  rw [h.gleam.compl, sub,Γmap_id,NatTrans.app_sub,NatTrans.id_app,
    Preadditive.comp_sub, Category.comp_id, Preadditive.comp_sub, Preadditive.comp_sub,
    sub_eq_zero] at q
  rw [Functor.map_comp,Category.assoc,← Category.assoc,eq,Preadditive.add_comp,
    p,zero_add,← q]

/-- Behind the gap, the visible part of the reading lifts after paying;
moreover the lift is behind any test on the opposite part. -/
lemma lifts (h : Lamp e m) (key : Shows e a s g l r f)
    (hx : Behind U (e.seamCut g) x)
    (inc : d ⟶ b) (pay : d + e.pay f ≤ b) :
    ∃ y : R ⟶ (Γ U).obj b, Behind U (e.seamCut r + e.seamCut g) y ∧
      x ≫ (Γ U).map inc ≫ (Γmap m).app b ≫ (Γmap (flame Y e.x e.y a s)).app b =
        y ≫ (Γmap m).app b := by
  obtain ⟨_,_,hy,hz,E⟩ := h.split key.clutch x hx inc pay
  exact ⟨_,hz,by simpa using h.value key inc (𝟙 _) hy hz E⟩

end Lamp
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
