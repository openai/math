module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep.Fork

/-!
# Dyadic refinement of a bead

Until width comparable to the budget mesh. Instead of just the
dyadic intervals, we allow arbitrary subintervals at any depth
with the corresponding width bound. Apply the VP fork lemma
to an auxiliary bead, assuming positive gap, exploiting that a leg
piece is the sum of its two halves (with prefix twist correction).
The narrow-interval argument on the tips then proves invertibility
after tensoring the whole bead.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Sep
open Real Log SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {α β : Type}

/-- Two successive pieces of an interval: the prefix, then the piece of interest. -/
structure Piece (b : Budget α) where
  pre : Band b
  now : Band b

namespace Piece
variable {b : Budget α}
structure Split (P : Piece b) (p : Bool → Piece b) : Prop where
  fst : P.pre.cut = (p false).pre.cut
  snd : (p true).pre.cut = P.pre.cut + (p false).now.cut
  both : P.now.cut = (p false).now.cut + (p true).now.cut

abbrev pull (P : Piece b) (r : β → α) : Piece (b.comp r) :=
  ⟨P.pre.reindex r .rfl, P.now.reindex r .rfl⟩

end Piece

structure Dyadic (b : Budget α) where
  light : b.Light
  spec : Bead.Spec

namespace Dyadic
variable {b : Budget α} (d : Dyadic b)

def fuel (b : Budget α) (i : α) := ⌈(b.u i + 8 + log 4) / log 2⌉₊

lemma poly (hl : b.Light) : Poly b.v (fun i => fuel b i) := by
  refine (((((hl.u_poly.add (.const _ 8)).add (.const _ (log 4))).div_const (log 2)).add (.const _ 1))).of_le'
    fun i => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have := b.u_pos i
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma fuel_ok (i : α) : 1 ≤ mesh b i / 4 * 2 ^ fuel b i := by
  have h : b.u i + 8 + log 4 ≤ ↑(fuel b i) * log 2 :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h' := exp_le_exp.mpr h
  rw [exp_add, exp_nat_mul, exp_log (by norm_num), exp_log (by norm_num)] at h'
  rw [mesh, exp_neg]
  field_simp
  linarith

structure Node where
  idx : α
  x : ℝ
  y : ℝ
  lo : d.spec.lo ≤ x
  le : x ≤ y
  hi : y ≤ d.spec.hi
  n : ℕ
  depth : n ≤ fuel b idx
  width : y - x ≤ mesh b idx / 4 * 2 ^ n

abbrev idx (v : d.Node) := v.idx

def parent (v : d.Node) : Prop := 0 < v.n

abbrev Forks := Subtype d.parent
abbrev Tips := {v // ¬d.parent v}

abbrev root (i : α) : d.Node :=
  ⟨i, d.spec.lo, d.spec.hi, le_rfl, d.spec.lt.le, le_rfl, _, le_rfl,
    (show d.spec.hi - d.spec.lo ≤ 1 from by linarith [d.spec.short, log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]).trans
      (fuel_ok _)⟩

abbrev child (e : Bool) (v : d.Forks) : d.Node where
  idx := v.1.idx
  n := v.1.n - 1
  x := cond e ((v.1.x + v.1.y) / 2) v.1.x
  y := cond e v.1.y ((v.1.x + v.1.y) / 2)
  lo := by cases e <;> simp <;> linarith [v.1.lo, v.1.le]
  le := by cases e <;> simp <;> linarith [v.1.le]
  hi := by cases e <;> simp <;> linarith [v.1.le, v.1.hi]
  depth := (Nat.sub_le ..).trans v.1.depth
  width := by
    have h := v.1.width
    rw [← show v.1.n - 1 + 1 = v.1.n from Nat.sub_add_cancel v.2, pow_succ] at h
    cases e <;> simp <;> linarith

abbrev bud := b.comp d.idx

lemma light' : d.bud.Light := d.light.comp _

abbrev whole : Band d.bud :=
  ⟨fun _ => d.spec.lo, fun _ => d.spec.hi, fun _ => d.spec.lt.le,
    .const .., .const .., d.light'⟩

lemma lin_x : Lin d.bud.u Node.x :=
  d.whole.lin_between Node.lo (fun v => v.le.trans v.hi)

abbrev piece : Piece d.bud :=
  ⟨⟨fun _ => d.spec.lo, Node.x, Node.lo, .const .., d.lin_x, d.light'⟩,
   ⟨Node.x, Node.y, Node.le, d.lin_x, d.whole.lin_between (fun v => v.lo.trans v.le) Node.hi, d.light'⟩⟩

abbrev start : Piece b := d.piece.pull d.root

lemma pre_zero : d.start.pre.cut = 0 :=
  Subtype.ext (ClosedLeg.ext (funext fun _ => Leg.band_self _))

lemma split :
    (d.piece.pull (fun v : d.Forks => v.1)).Split (fun e => d.piece.pull (d.child e)) where
  fst := rfl
  snd := Subtype.ext (ClosedLeg.ext (funext fun _ => (Leg.band_add_band ..).symm))
  both := Subtype.ext (ClosedLeg.ext (funext fun _ => (Leg.band_add_band ..).symm))

lemma narrow : WX.Narrow (d.piece.pull (fun v : d.Tips => v.1)).now := by
  refine ⟨_, _, fun v => v.1.lo, fun v => v.1.hi, fun v => ?_⟩
  have h : v.1.n = 0 := Nat.eq_zero_of_not_pos v.2
  have t := v.1.width
  rw [h, pow_zero, mul_one] at t
  exact t

variable {R : Type*} [Ring R] {L : Plot R} {S : α → Subring R}

abbrev tree : Tree d.bud (S ∘ d.idx) where
  parent := d.parent
  child := d.child
  rel _ _ := le_rfl
  scale _ _ := rfl
  sub _ _ := le_rfl
  depth := Node.n
  lower _ v := Nat.sub_lt v.2 Nat.zero_lt_one
  poly := by
    refine ((poly d.light).comp d.idx).of_le' fun v => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr v.depth

open _root_.CategoryTheory CategoryTheory

lemma iso {X Y : VP L d.bud (fun v => S v.idx)} (f : X ⟶ Y)
    (tip : IsIso ((VP.reindex (fun v : d.Tips => v.1)).map f))
    (fork : Nonempty (Fork ((VP.reindex (fun v : d.Forks => v.1)).map f)
      (fun e => (VP.reindex (d.child e)).map f))) :
    IsIso ((VP.reindex d.root).map f) := by
  have : IsIso f := d.tree.iso f tip fork.some
  infer_instance

end Dyadic
end BSD.P4.Sep

/-! ## Splitting bands -/

namespace BSD.P4.WX
open _root_.CategoryTheory CategoryTheory P2 SharedCat QSlot Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep LegTwist

/-- Enough of splitting for rank estimates after trimming and binary sums. -/
def GapKernel {D : Type*} [Category* D] [Preadditive D]
    (k : D) {x y : D} (p : x ⟶ y) : Prop :=
  ∃ s : y ⟶ x, ∃ i : x ⟶ k, ∃ j : k ⟶ x,
    s ≫ p = 𝟙 _ ∧ i ≫ j + p ≫ s = 𝟙 _

lemma GapKernel.map {D D' : Type*} [Category* D] [Category* D']
    [Preadditive D] [Preadditive D'] (F : D ⥤ D') [F.Additive]
    {k x y} {p : x ⟶ y} (h : GapKernel k p) : GapKernel (F.obj k) (F.map p) := by
  obtain ⟨s,i,j,l,r⟩ := h
  exact ⟨F.map s, F.map i, F.map j, by rw [← F.map_comp,l,F.map_id],
    by rw [← F.map_comp,← F.map_comp,← F.map_add,r,F.map_id]⟩

lemma gapKernel_send {D : Type*} [Category* D] [Preadditive D]
    {K X Y : Obj D} {j : K ⟶ X} {p : X ⟶ Y} (h : IsSES j p)
    {k x y} (a : RepBy K k) (r : RepBy X x) (t : RepBy Y y) :
    GapKernel k (r.send t p) := by
  have := h.epi
  let s := t.back r (section_ (r.send t p))
  have hs : s ≫ p = 𝟙 _ := by
    unfold s
    rw [← t.send_inj t, t.send_comp r, t.send_back, t.send_id]
    simp
  have hz : (𝟙 _ - p ≫ s) ≫ p = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hs, Category.id_comp, Category.comp_id, sub_self]
  refine ⟨t.send r s, r.send a (h.lift _ hz), a.send r j,
    by rw [← t.send_comp, hs, t.send_id], ?_⟩
  rw [← r.send_comp, ← r.send_comp, h.lift_f, r.send_sub, r.send_id, sub_add_cancel]

variable {C : Context} {W : WX C} {g : Glass C.R}

abbrev shade (W : WX C) (g : Glass C.R) (w : W.α → Wrd W.I) (i : W.I)
    (L : Band W.b) (d : W.T) :=
  (Γ (W.legSlot g w i L.cut)).obj d

variable {w : W.α → Wrd W.I} {i : W.I}

private lemma ses_bands_aux (L M P : Cut W.T) (e : L = P + M)
    (hr : Reg (W.XG g w) M) :
    ∃ π : Γ (QSlot (W.XG g w) [L]) ⟶ Γ (QSlot (W.XG g w) [M]),
      ∀ d, Concentrated (QSlot (W.XG g w) [P]) (d-M.val) →
      ∃ j : (Γ (QSlot (W.XG g w) [P])).obj (d-M.val) ⟶ _, IsSES j (π.app d) := by
  subst L
  exact ⟨_, fun d hc => ⟨_, (hr.ses_tail_shrink P).ses_Γ hc⟩⟩

lemma ses_bands (hw : W.Valid w) (hl : W.Loose g) (i : W.I)
    {A J K : Band W.b} (e : A.cut = J.cut + K.cut) :
    ∃ π : Γ (W.legSlot g w i A.cut) ⟶ Γ (W.legSlot g w i J.cut),
      ∀ d, Concentrated (W.legSlot g w i K.cut) (d-(legCut i J.cut).val) →
      ∃ j : W.shade g w i K (d-(legCut i J.cut).val) ⟶ _, IsSES j (π.app d) :=
  ses_bands_aux _ _ _
    (by rw [e, add_comm J.cut]; exact Subtype.ext (map_add (oneLeg i) _ _))
    (hl.reg_leg hw i _)

section
variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Preadditive A] [Preadditive B] [Preadditive D]
  (F : BiAdd A B D) {x y : A} (f : x ⟶ y) {v v' : B}

private lemma exch (p : v ⟶ v') :
    (F.right v).map f ≫ (F.left y).map p = (F.left x).map p ≫ (F.right v').map f := by
  change F.map _ _ ≫ F.map _ _ = F.map _ _ ≫ F.map _ _
  simp [← F.map_comp]

lemma fork_tensor {t : Bool → B} {p : v ⟶ t false} (h : GapKernel (t true) p) :
    Nonempty (Sep.Fork ((F.right v).map f) (fun e => (F.right (t e)).map f)) := by
  obtain ⟨s,i,j,_,r⟩ := h
  let a : ∀ e, v ⟶ t e := by rintro (_|_); exact p; exact i
  let c : ∀ e, t e ⟶ v := by rintro (_|_); exact s; exact j
  have e : ∑ z, (a z ≫ c z) = 𝟙 _ := by rw [Fintype.sum_bool]; exact r
  have d (G : B ⥤ D) [G.Additive] : ∑ z, (G.map (a z) ≫ G.map (c z)) = 𝟙 _ := by
    simp only [← G.map_comp, ← G.map_sum, e, G.map_id]
  exact ⟨⟨_, _, _, _, fun z => exch F f (a z), fun z => (exch F f (c z)).symm, d _, d _⟩⟩

set_option backward.isDefEq.respectTransparency false in
lemma iso_tensor (i : v ⟶ v') (p : v' ⟶ v) (ip : i ≫ p = 𝟙 _)
    (h : IsIso ((F.right v').map f)) : IsIso ((F.right v).map f) := by
  refine ⟨(F.left y).map i ≫ inv ((F.right v').map f) ≫ (F.left x).map p, ?_, ?_⟩
  · rw [← Category.assoc, exch, Category.assoc, IsIso.hom_inv_id_assoc,
      ← Functor.map_comp, ip, CategoryTheory.Functor.map_id]
    rfl
  · rw [Category.assoc, Category.assoc, ← exch, IsIso.inv_hom_id_assoc,
      ← Functor.map_comp, ip, CategoryTheory.Functor.map_id]
    rfl

end

end BSD.P4.WX

/-! ## Propagate from narrow intervals -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat QSlot Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep LegTwist

variable {C : Context} {W : WX C} {β : Type}

abbrev spreadOut (W : WX C) (r : β → W.α) : WX C :=
  W.pull r (W.b.comp r)

abbrev spreadOutStep (W : WX C) (r : β → W.α) : W.Step (W.spreadOut r) :=
  W.pullStep r _ .rfl

namespace Along
variable (a : W.Along)

abbrev spread (r : β → W.α) : (W.spreadOut r).Along where
  loc i := a.loc (r i)
  pad i := a.pad (r i)
  ok _ := a.ok _
  disjoint _ := a.disjoint _

abbrev cost (P : Piece W.b) : a.right.wx.T :=
  base a.right.wx.ref - (legCut () P.pre.cut).val

abbrev Reads (P : Piece W.b) (v : a.right.wx.vpG (.rat _)) :=
  RepBy (a.right.wx.shade (.rat _) 1 () P.now (a.cost P)) v

lemma clear_read (P : Piece W.b) : ((a.tray P.now.cut).box (a.cost P)).SoundG (.rat _) :=
  a.tray_sound _ a.right.wx.loose_rat _

lemma readable (P) : ∃ v, Nonempty (a.Reads P v) :=
  RepBy.exists_repBy (a.clear_read P).repr

variable {a} {P : Piece W.b} {v : a.right.wx.vpG (.rat _)}

@[no_expose]
def Reads.spread (u : a.Reads P v) (r : β → W.α) :
    (a.spread r).Reads (P.pull r) ((VP.reindex r).obj v) := by
  let s : a.right.wx.Step (a.spread r).right.wx := a.right.wx.spreadOutStep r
  have hm : s.MatchTray (a.tray P.now.cut) ((a.spread r).tray (P.pull r).now.cut) :=
    ⟨rfl, .of_eq (congrArg (fun z => [z]) (s.tm_band ..))⟩
  let t := s.slotTxnG (a.clear_read P).blank ((a.spread r).clear_read _).blank hm
  have e : s.tm (a.cost P) = (a.spread r).cost (P.pull r) := by
    rw [cost, cost, s.tm.sub, s.tm_base]
    exact congrArg (_ - ·) (congrArg Subtype.val (s.tm_band () P.pre))
  exact (u.change (s.pullG _)).pre (t.appTo e).symm

variable {x y : W.vpG (.rat _)} (f : x ⟶ y)

abbrev coat (a : W.Along) (f : x ⟶ y) (v : a.right.wx.vpG (.rat _)) :=
  ((a.tensor (.rat _)).right v).map f

lemma split_coat {p : Bool → Piece W.b} {t : Bool → a.right.wx.vpG (.rat _)}
    (h : P.Split p) (u : a.Reads P v) (r : ∀ e, a.Reads (p e) (t e)) :
    Nonempty (Sep.Fork (a.coat f v) (fun e => a.coat f (t e))) := by
  have ef : a.cost (p false) = a.cost P := by rw [cost, cost, h.fst]
  have es : a.cost (p true) = a.cost P - (legCut () (p false).now.cut).val := by
    rw [cost, cost, h.snd, sub_sub]
    exact congrArg (_ - ·) (map_add (oneLeg ()) _ _)
  have hs := (a.clear_read (p true)).conc
  have hf := r false
  have ht := r true
  unfold Reads at hf ht
  rw [ef] at hf
  rw [es] at ht
  obtain ⟨π,hπ⟩ := ses_bands (.one _ a.right.allows) a.right.wx.loose_rat () h.both
  obtain ⟨j,hj⟩ := hπ (a.cost P) (es ▸ hs)
  exact fork_tensor _ _ (t := t) (gapKernel_send hj ht u hf)

variable {f} {w : W.α → Wrd W.I} {A B : Band W.b} {i : W.I} {d : W.T}
variable (hw : W.Valid w) (hg : A.Gap B (mesh W.b))
variable (k : W.BandTicket (.rat _) w i A B d f)

include hw hg k

lemma coat_narrow (r : β → W.α) {P : Piece (W.b.comp r)} (hz : Narrow P.now) {v}
    (u : (a.spread r).Reads P v) :
    IsIso ((a.spread r).coat ((VP.reindex r).map f) v) := by
  let s := W.spreadOutStep r
  have hg' : (s.band A).Gap (s.band B) (mesh (W.b.comp r)) := fun j => hg (r j)
  exact (a.spread r).gap_leaf (s.valid hw) hg'
    (BandTicket.step hw s W.loose_rat (W.spreadOut r).loose_rat k) hz (e := (a.spread r).cost P) u

variable (a)

lemma coat_start (D : Dyadic W.b) :
    ∃ v, Nonempty (a.Reads D.start v) ∧ IsIso (a.coat f v) := by
  obtain ⟨v,⟨u⟩⟩ := (a.spread D.idx).readable D.piece
  refine ⟨(VP.reindex D.root).obj v, ⟨u.spread D.root⟩, ?_⟩
  exact D.iso (S := fun j => (Glass.rat C.R).live (a.both.support j))
    ((a.spread D.idx).coat ((VP.reindex D.idx).map f) v)
    (coat_narrow (a := a) hw hg k (fun j : D.Tips => j.1.idx) D.narrow (u.spread Subtype.val))
    (split_coat (a := a.spread (fun j : D.Forks => j.1.idx))
      ((VP.reindex (fun j : D.Forks => j.1.idx)).map f) D.split
      (u.spread Subtype.val) (fun e => u.spread (D.child e)))

/-- Positive-gap test after tensoring a bead. -/
lemma gap_bead (l : W.b.Light) (s : Bead.Spec) :
    IsIso ((a.beadTensor l s (.rat _)).map f) := by
  let D : Dyadic W.b := ⟨l,s⟩
  have hp : D.start.now.cut = W.beadFibre l s :=
    Subtype.ext (ClosedLeg.ext (funext fun _ => (one_nsmul s.leg).symm))
  have he : a.cost D.start = base a.right.wx.ref := by
    unfold cost
    rw [D.pre_zero]
    exact sub_eq_self.mpr (map_zero (oneLeg ()))
  obtain ⟨v,⟨u⟩,h⟩ := a.coat_start hw hg k D
  unfold Reads shade at u
  rw [he,hp] at u
  let e := (a.right.wx.beadBoxRep l () s 1 1 a.right.wx.loose_rat).cmp u
  exact iso_tensor _ _ e.hom e.inv e.hom_inv_id h

end Along
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
