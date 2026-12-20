module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Across
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Coupon
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Patch
import OAI.NumberTheory.BSD.RADCOM.Pencil.BoxDom
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Basic

/-!
# Carrying coupons along voter isomorphisms

In particular, the piece-cut Gram computations and hence patch
computations agree; the isomorphism tensored with id on a spectator
likewise transports the spectator coupon.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot.Coupon
open Sheet Arr Pen

variable {T : Tower} {G : Sheet} [G.Tensor] {c c' : Coupon T G} {F F' : Pen T G}

theorem Exhibits.backward [G.Linear KB] {Q : Pen T G}
    (e : c'.Exhibits F' Q)
    (hs : c.Z.supp ∪ F.supp = c'.Z.supp ∪ F'.supp)
    (hd : c.D ⊆ c'.D)
    {a} (ha : (c.pair F).IsoOn (c'.pair F') a c.D)
    (he : ∀ d ∈ c.D, (a d).comap (c'.cut d) = c.cut d) :
    c.Exhibits F Q := by
  obtain ⟨b, hb⟩ := e.presents
  refine ⟨e.fine, e.supp.trans hs.symm, hd.trans e.subset, _,
    (hb.toHomOn.mono hd).comp ha.toHomOn, ?_, ?_⟩
  · intro d h
    exact (hb.epi (hd h)).comp (ha.isIso h).epi
      ((ha.tgt h).trans (hb.src (hd h)).symm)
  · intro d h
    rw [ker_comp, hb.ker (hd h), he _ h]
    exact (ha.tgt h).trans (hb.src (hd h)).symm

def wire (c : Coupon T G) (r : Recipe) (f : HMat ℕ → G.Arr) : HMat ℕ → G.Arr :=
  uncurryBox c.Z.dom (widths r.x) fun u d => (c.Z.obj u).id * f d

def carry (c : Coupon T G) (r : Recipe) (f : HMat ℕ → G.Arr) : Coupon T G :=
  { c with cut := fun d => (c.wire r f d).map (c.cut d) }

variable [G.Linear KB] {r : Recipe} {f : HMat ℕ → G.Arr}

theorem Stage.wire_add (h : c.Stage F) (hD : F.dom = widths r.x)
    {u d} (hu : u ∈ c.Z.dom) (hd : d ∈ F.dom) (f) :
    c.wire r f (u+d) = (c.Z.obj u).id * f d := by
  rw [wire, ← hD]
  exact uncurryBox_add h.left.toWidths h.right.toWidths h.disjoint _ hu hd

variable [T.Laws] [Pen.Laws] [G.Ab] [G.Biexact] [G.Compatible KB]

theorem Stage.iso_pair (h : c.Stage F) (h' : c.Stage F')
    (hs : F.supp = F'.supp) (hd : F.dom = F'.dom)
    {a b} (ha : F.Iso F' a)
    (hb : ∀ u ∈ c.Z.dom, ∀ d ∈ F.dom, b (u+d) = (c.Z.obj u).id * a d) :
    (c.pair F).IsoOn (c.pair F') b c.D where
  toHomOn := h.hom_pair h' hs hd ha.toHomOn hb
  isIso hm := by
    obtain ⟨_,hu,_,he,rfl⟩ := h.subset hm
    rw [hb _ hu _ he]
    exact (Ob.iso_id _).mul (ha.isIso ⟨he, hd ▸ he⟩)

variable {N M : Sheet} [N.Linear KB] [M.Linear KB]
  {η : N.Map G} {ζ : M.Map G}
  {v : Voter T N r} {w : Voter T M r}

structure Route (c : Coupon T G) (v : Voter T N r) (w : Voter T M r)
    (η : N.Map G) (ζ : M.Map G) (f : HMat ℕ → G.Arr) : Prop where
  src : v.Valid
  tgt : w.Valid
  coupon : c.Valid η v
  across : v.Across w η ζ f
  iso : ∀ d ∈ widths r.x, (f d).Iso

namespace Route
variable [η.Total] [η.ExactOn] [η.Linear KB] [ζ.Total] [ζ.ExactOn] [ζ.Linear KB]
  (p : Route c v w η ζ f)
include p
set_option linter.unusedSectionVars false

theorem dom : w.pen.dom = v.pen.dom := p.tgt.dom.trans p.src.dom.symm
theorem supp : w.pen.supp = v.pen.supp := p.tgt.supp.trans p.src.supp.symm

theorem left : c.Stage (v.pen.push η) := (p.coupon.loose p.src).stage
theorem right : c.Stage (w.pen.push ζ) :=
  p.left.change (p.tgt.toFine.pushT _) p.supp p.dom

theorem pairIso :
    (c.pair (v.pen.push η)).IsoOn (c.pair (w.pen.push ζ)) (c.wire r f) c.D :=
  p.left.iso_pair p.right p.supp.symm p.dom.symm
    (IsoOn.iso ⟨p.across.toHomOn, p.iso _⟩
      (Set.inter_subset_left.trans p.src.dom.subset))
    (fun _ hu _ hd => p.left.wire_add p.src.dom hu hd _)

theorem comap {d} (hd : d ∈ c.D) :
    (c.wire r f d).comap ((c.carry r f).cut d) = c.cut d :=
  (p.pairIso.isIso hd).mono.comap_map
    ((p.pairIso.src hd).symm ▸ p.coupon.flat.flatCut.le hd)

theorem commute (j i) {d} (hm : d ∈ c.D) :
    c.pieceMap ζ w j i d ⊚ c.wire r f d =
    c.wire r f d ⊚ c.pieceMap η v j i d := by
  obtain ⟨u,hu,d,hd,rfl⟩ := p.coupon.subset hm
  have h := p.src.dom.subset hd
  have h0 : f d :ₒ η.ob (v.pen.obj d) ⟶ ζ.ob (w.pen.obj d) := p.across.on h
  have h1 := η.arr_on (p.src.proj_on j i h)
  have h2 := ζ.arr_on (p.tgt.proj_on j i h)
  rw [p.coupon.pieceMap_add p.src j i hu hd, p.left.wire_add p.src.dom hu hd,
    pieceMap, uncurryBox_add p.coupon.fine.toWidths p.tgt.toWidths
      p.right.disjoint _ hu (p.dom.symm ▸ hd)]
  rw [← id_mul_comp _ (h0.tgt.trans h2.src.symm), ← id_mul_comp _ (h1.tgt.trans h0.src.symm),
    p.across.commute j i h]

theorem valid : (c.carry r f).Valid ζ w where
  fine := p.coupon.fine
  card := p.coupon.card
  axes := p.coupon.axes
  grid := p.right.grid
  nonempty := p.coupon.nonempty
  subset := p.right.subset
  flat := p.coupon.flat.flatCut.map_iso subset_rfl p.pairIso
  stable j i d hd := by
    change (c.pieceMap ζ w _ _ _).map ((c.wire r f d).map _) ≤ _
    rw [← map_comp, p.commute _ _ hd, map_comp]
    exact (c.wire r f d).map_mono (p.coupon.stable j i hd)

theorem piece_comap (j i) {d} (hd : d ∈ c.D) :
    (c.wire r f d).comap (((c.carry r f).piece ζ w j i).cut d) =
      (c.piece η v j i).cut d := by
  have e₁ := (p.pairIso.tgt hd).trans (((p.valid.part p.tgt j hd).on i).src.symm)
  have e₂ := (((p.coupon.part p.src j hd).on i).tgt).trans (p.pairIso.src hd).symm
  change (c.wire r f d).comap ((c.pieceMap ζ w j i d).comap ((c.carry r f).cut d)) = _
  change _ = (c.pieceMap ζ w j i d).src at e₁
  rw [← comap_comp e₁, p.commute _ _ hd, comap_comp e₂, p.comap hd]
  rfl

variable [G.Length] {Y : Tests T G}

theorem patch_eq (hy : Y.Valid) (d z) :
    (c.carry r f).patch ζ Y w d z = c.patch η Y v d z := by
  funext j
  unfold patch
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have g := p.valid.loose_piece p.tgt j i
  have e := g.stage.exhibits_image g.flat
  have h := p.left.piece η v j i
  have e' : (c.piece η v j i).Exhibits (v.pen.push η) _ :=
    e.backward (congrArg (c.Z.supp ∪ ·) p.supp.symm)
      subset_rfl p.pairIso (fun _ => p.piece_comap j i)
  rw [e.gram g.stage hy, e'.gram h hy]

theorem spect_accepts [G.Rectangle] (hy : Y.Valid)
    (hF : F.Fine) (hs : F.supp = v.pen.supp) (hd : F.dom = v.pen.dom)
    (hF' : F'.Fine) (hs' : F'.supp = w.pen.supp) (hd' : F'.dom = w.pen.dom)
    {U : G.Ob} (hi : F.IsoOn F' (fun d => f d * U.id) (widths r.x))
    (ha : ((c.carry r f).spect U).Accepts Y r.x F' ((c.carry r f).finalPrice ζ Y w)) :
    (c.spect U).Accepts Y r.x F (c.finalPrice η Y v) := by
  have h := p.left.change hF hs hd
  have h' := p.right.change hF' hs' hd'
  have ss : F.supp = F'.supp := by rw [hs, hs', p.supp]
  have dd : F.dom = F'.dom := by rw [hd, hd', p.dom]
  have iso : (c.pair F).IsoOn (c.pair F')
      (fun d => c.wire r f d * U.id) c.D :=
    h.iso_pair h' ss dd
      (hi.iso (Set.inter_subset_left.trans (hd.trans p.src.dom).subset))
      (fun _ hu _ hx => by rw [h.wire_add (hd.trans p.src.dom) hu hx, mul_assoc])
  have h₀ := h.spect U
  have h₁ := ((p.valid.loose p.tgt).stage.change hF' hs' hd').spect U
  have e := h₁.exhibits_image ha.flat
  have e' : (c.spect U).Exhibits F _ :=
    e.backward (congrArg (c.Z.supp ∪ ·) ss) subset_rfl iso (fun d h => by
      have le : (c.carry r f).cut d ≤ (c.wire r f d).tgt.full :=
        ((p.pairIso.tgt h).symm ▸ p.valid.flat.flatCut.le h)
      exact ((p.pairIso.isIso h).epi.comap_mul_id le U).trans
        (congrArg (· * U.full) (p.comap h)))
  refine e'.accepts h₀ hy ?_
  intro d hd z hz t ht
  rw [← e.gram h₁ hy]
  exact ha.price d hd z hz t (by rw [p.patch_eq hy]; exact ht)

end Route
end OAI.NumberTheory.BSD.RADCOM.Rot.Coupon
