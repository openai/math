module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Station
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Pipeline
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Tie

/-!
# From quotient diagram to hall stage

This isolates preparation of each individual Station's triangles
and non-jet Hub laws from assembly of compatible Stages.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
open Axis First Mixed Deck
open scoped Ac

variable {g : ℕ} {a b d : Shape}

def Shape.vec (a : Shape) (g) : Vec g := fun i => a i

lemma Shape.vpos (a : Shape) : Pos (a.vec g) := fun i => a.cast_pos i

lemma Shape.Finite.area_eq (h : a.Finite g) : area (a.vec g) = a.mult := by
  have e : a.mult = ∏ i ∈ Finset.range g, (a i : ℝ) := by
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro i mem
    simp only [Finset.mem_coe,Finset.mem_range]
    by_contra! large
    exact mem (by simp [h i large])
  rw [e,← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => max_eq_left (a.vpos i).le

def Slice.crop (f : Slice a b) (g) : Crop (a.vec g) (b.vec g) where
  l i := f.lo i
  nn i := by change (0:ℝ) ≤ f.lo i; exact_mod_cast f.nonneg _
  le i := by change (f.lo i:ℝ) + b i ≤ a i; exact_mod_cast f.le _
  pos := b.vpos


lemma Slice.crop_loss (f : Slice a b) (i : Fin g) (p : Site) :
    (f.crop g).loss (flag i p.apple) i = f.dropAt i p := by
  unfold Crop.loss tollAt
  have e (p q : Site) : p.apple = q.apple ↔ p = q := Site.apple_injective.eq_iff
  cases p <;>
    simp [flag, Apple.origin,Apple.infinity,e,dropAt,crop,hi,Shape.vec]

namespace Deck

open ArithmeticGeometry.Langlands

variable {τ : PlaceTower} {F : GField} {B : Base} [B.R.Full]
variable {M : Press g τ} {k : ℕ} {W V Z : Width g}

def mound (M : Press g τ) (W : Width g) (x : Vec g) (c : F.G)
    (I : Band) (i : Fin g) (p : Site) (u t : ℝ) :=
  pit M W x c I (flag i p.apple) (Pi.single i u) (u*t)

def hill (M : Press g τ) (W : Width g) (x : Vec g) (F : GField)
    (I : Band) (i : Fin g) (p : Site) (u t : ℝ) :=
  ⨆ c : F.G, mound M W x c I i p u t

namespace Station

variable {x : Vec g}

def image (S : Station B M k W x) (D : Cut M W x (τ.K k)) :=
  ⨆ y, ⨆ _ : S.D.cut D y, y

lemma image_of {S : Station B M k W x} {D y} (h : S.D.cut D y) :
    S.image D = y :=
  le_antisymm (iSup_le fun _ => iSup_le fun g => (g.le h).mp le_rfl)
    (le_iSup₂ (f := fun y (_ : S.D.cut D y) => y) y h)

def tri (S : Station B M k W x) : Tri S.X.Cut :=
  fun I i p u t => if h : i < g then
    S.image (hill M W x (τ.K k) I ⟨i,h⟩ p u t) else ⊥

lemma Valid.triangle {S : Station B M k W x} (h : S.Valid)
    {p} (hp : Site.Over p (τ.K k)) {u} (hu : 0 ≤ u)
    (I) (i : Fin g) (t : ℝ) :
    S.D.cut (hill M W x (τ.K k) I i p u t) (S.tri I i p u t) := by
  have ex : ∃ y, S.D.cut (hill M W x (τ.K k) I i p u t) y := by
    rw [hill,← Finset.sup_univ_eq_iSup]
    exact mate_sup fun _ _ =>
      h.cones.pit_cut (flag_over (Apple.over_site.mpr hp)) (Pi.single_nonneg.mpr hu)
  obtain ⟨y,g⟩ := ex
  rw [tri,dite_eq_left i.isLt]
  change S.D.cut _ (S.image (hill _ _ _ _ _ i _ _ _))
  rwa [image_of g]

variable {S : Station B M k W (a.vec g)} {T : Station B M k V (b.vec g)}
    {U : Station B M k Z (d.vec g)}
variable {s : Slice a b} {j : Ix} {f : Mor S.X.obj T.X.obj}

variable [Issued M] [BoxBranchAPI]

lemma Path.projects_tri (p : S.Path T (s.crop g) j f)
    (hs : S.Valid) (ht : T.Valid)
    (mem : F ≤ τ.K k) :
    Tri.Projects (Set.Iio g) F s W.w V.w S.X T.X f S.tri T.tri := by
  intro I i q u h lt fits _
  let l : Fin g := ⟨i,lt⟩
  have over : q.Over (τ.K k) := fits.over.mono mem
  apply ((p.push (hs.triangle over fits.pos.le I l h)).eq
    (ht.triangle over fits.pos.le I l _)).mp
  rw [hill,hill,push_join]
  refine iSup_congr fun c => ?_
  rw [mound,mound,(s.crop g).sent_pit (flag_over (Apple.over_site.mpr over))
    (Pi.single_nonneg.mpr fits.pos.le) p.hop, single_dotProduct, s.crop_loss,
    ← mul_sub]

omit [BoxBranchAPI] in
lemma Path.link_crop (p : S.Path T (s.crop g) j f) (h : S.Valid) (eq : b = a) :
    S.toNode.Link T.toNode j f := by
  subst b
  exact p.link h

lemma Path.split {t : Slice a d} {i} {u : Mor S.X.obj U.X.obj}
    (p : S.Path T (s.crop g) 0 f) (q : S.Path U (t.crop g) 0 u)
    (hs : S.Valid) (ht : T.Valid) (hu : U.Valid)
    (ha : a.Finite g) (hb : b.Finite g) (hd : d.Finite g)
    (split : Slice.Split i s t) :
    (bip.lift f u).IsIso := by
  have lt : i < g := by
    by_contra! hi
    have := split.sum
    rw [ha i hi,hb i hi,hd i hi] at this
    norm_num at this
  let face : Face g := (⟨i,lt⟩,true)
  apply split_iso hs.neutral ht.neutral hu.neutral p.epic q.epic
  · apply p.separate q
    apply (s.crop g).separate (t.crop g) p.hop q.hop face
    · change (a i:ℝ) - (s.lo i + (b i:ℝ)) = d i
      exact_mod_cast split.left_hi
    · change (a i:ℝ) - (t.lo i + (d i:ℝ)) = 0
      exact_mod_cast split.right
  · rw [hs.rank,ht.rank,hu.rank,ha.area_eq,hb.area_eq,hd.area_eq,
      ← split.mult, ← p.hop.sub_degree, ← q.hop.sub_degree]
    simp [add_mul]

end Station

structure Grounded (B : Base) [B.R.Full] (M : Press g τ) (k : ℕ) : Prop where
  works {x W} {S : Station B M k W x} : S.Valid →
    S.toHub.Works B.pal (Set.Iic (τ.K k)) (area x) W.w
  triangles {a : Shape} (fin : a.Finite g) {F} (mem : F ≤ τ.K k)
    {W} {S : Station B M k W (a.vec g)} (hs : S.Valid) :
    Tri.Laws B (Set.Iio g) F a W.w S.toHub S.tri

variable {H : Hall} {p q : Loc}

private def room (H : Hall) (p : Loc) : Width H.g :=
  open Classical in
  (frame H.g).width (if H.Fits p then p.w else H.w)

private lemma room_eq (h : H.Fits p) : (room H p).w = p.w := by
  classical
  rw [room, ite_eq_left h, OrdFrame.width_w h.hop.tgt]

private def cut (hp : H.Fits p) : Slice H.cube p.shape :=
  ⟨p.lo,hp.nonneg,hp.le⟩

private lemma Via.trans {z : Loc} {s t i j}
    (f : p.Via q s i) (g : q.Via z t j) :
    p.Via z (s.trans t) (i+j) :=
  ⟨by rw [g.lo,f.lo,add_assoc]; rfl, by rw [g.idx,f.idx,add_assoc], f.hop.trans g.hop⟩

lemma Grounded.stage [BoxBranchAPI] [ResonanceTheory] [Arith.HaveCanSpec] [BidAPI]
    {M : Press H.g τ} [Issued M]
    (h : Grounded B M k) (offer : M.Offer B) :
    ∃ s : Stage B, s.Valid H (Set.Iic (τ.K k)) := by
  classical
  let top : Width H.g := (frame H.g).width H.w
  have eq : top.w = H.w := OrdFrame.width_w H.wpos.le
  have pos : 0 < top.w := by rw [eq]; exact H.wpos
  obtain ⟨S,hs,dense⟩ := Station.start (k := k) offer H.cube.vpos pos
  have child (p : Loc) :
      ∃ (T : Station B M k (room H p) (p.shape.vec H.g))
        (f : Mor S.X.obj T.X.obj),
        T.Valid ∧ ∀ hp : H.Fits p, S.Path T ((cut hp).crop _) p.idx f := by
    by_cases hp : H.Fits p
    · obtain ⟨T,f,v,u⟩ := Station.descend (i := p.idx) (V := room H p) hs pos dense
        ((cut hp).crop _) (by rw [eq,room_eq hp]; exact hp.hop)
      exact ⟨T,f,v,fun _ => u⟩
    · have w : 0 < (room H p).w := by rw [room, ite_eq_right hp]; exact pos
      obtain ⟨T,v,_⟩ := Station.start (k := k) offer p.shape.vpos w
      exact ⟨T,0,v,fun e => (hp e).elim⟩
  choose T f valid leg using child
  let arr (p q : Loc) := Station.factor (f p) (f q)
  have step {p q : Loc} (hp : H.Fits p) (hq : H.Fits q)
      {s i} (v : p.Via q s i) :
      f p ≫ₐ arr p q = f q ∧ (T p).Path (T q) (s.crop H.g) i (arr p q) := by
    apply (leg p hp).factors (L := (cut hq).crop _) (s.crop H.g)
    · funext j
      change (q.lo j:ℝ) = p.lo j + (s.lo j:ℝ)
      rw [v.lo, Pi.add_apply, Rat.cast_add]
    · rw [room_eq hp,room_eq hq]; exact v.hop
    · rw [← v.idx]; exact leg q hq
  refine ⟨⟨fun p => (T p).toHub, fun p => (T p).tri, arr⟩,
    fun {p} hp => ?_, fun {p} hp => ?_, fun hp hq hr v u => ?_,
    fun hp hq v eq => (step hp hq v).2.link_crop (valid _) eq,
    fun hp hq v _ x => (step hp hq v).2.projects _ x,
    fun hp hq hr v u split => (step hp hq v).2.split (step hp hr u).2
      (valid _) (valid _) (valid _) hp.finite hq.finite hr.finite split,
    fun hp mem => ?_, fun hp hq v mem => ?_⟩
  · rw [← hp.finite.area_eq,← room_eq hp]
    exact h.works (valid _)
  · apply (leg p hp).epic.cancel.mp
    have self : p.Via p (.id _) 0 := ⟨(add_zero _).symm,(add_zero _).symm, Hop.zero hp.hop.tgt⟩
    simpa using (step hp hp self).1
  · apply (leg _ hp).epic.cancel.mp
    change _ ≫ₐ arr _ _ ≫ₐ arr _ _ = _ ≫ₐ arr _ _
    rw [← Mor.seq_assoc,(step hp hq v).1,(step hq hr u).1,(step hp hr (Via.trans v u)).1]
  · rw [← room_eq hp]
    exact h.triangles hp.finite mem (valid _)
  · rw [← room_eq hp,← room_eq hq]
    exact (step hp hq v).2.projects_tri (valid _) (valid _) mem

end Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
