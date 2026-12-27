module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Kron
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftCore

/-!
# Chamber archimedean edge coefficients

Hard-exact category with edge bimodule for a covered zone. On row
pulls and split zones we have the compatible edge operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
open P6 Motion P2 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {v : J → ℝ}
variable (h : C.Covers G s) (u : I → ℝ)

/-- Parameters for the edge bimodule. -/
abbrev base (_h : C.Covers G s) (u : I → ℝ) : Base C.R.W.arch I where
  u := u
  S := C.RS s

lemma arch_eq : (h.wx u).arch = (h.base u).arch (Cab k) := rfl

abbrev edge (h : C.Covers G s) (u : I → ℝ) : Bimod (C.exactCat s (mag u k)) :=
  G.edge (h.base u)

variable {u}

lemma change (r : J → I) (hr : Lin v (u ∘ r)) :
    (h.base u).Change r (h.base v) :=
  ⟨hr.poly,le_rfl,by simp⟩

lemma rowLin (k : ℝ) (r : J → I) (hr : Lin v (u ∘ r)) :
    Lin (mag v k) (mag u k ∘ row r) := hr.comp Prod.fst

abbrev pull (r : J → I) (hr : Lin v (u ∘ r)) :
    Bimod.Map (h.edge u) (h.edge v) (C.exactPull s (rowLin k r hr)) :=
  G.pull (h.change r hr)

lemma external (hz : C.Covers G z) (d : SplitZone s t z) (u : I → ℝ) :
    ((hz.left d).base u).External ((hz.right d).base u) (hz.base u) :=
  ⟨Base.changeSupport _ (C.RS_mono d.sub_left),
   Base.changeSupport _ (C.RS_mono d.sub_right),
   fun _ hx _ hy => (hz.left d).zone.RS_comm (hz.right d).zone d.disjoint hx hy⟩

abbrev tensor (hz : C.Covers G z) (d : SplitZone s t z) (u : I → ℝ) :
    Bimod.Map₂ ((hz.left d).edge u) ((hz.right d).edge u) (hz.edge u)
      (hz.zone.exactTensor d (mag u k)).obj
      (hz.zone.exactTensor d (mag u k)).map :=
  G.tensor (hz.external d u)

variable (hz : C.Covers G z) (d : SplitZone s t z)
variable {x : I × Cab k → Wrd ↥s} {y : I × Cab k → Wrd ↥t}
variable {w : I × Cab k → Wrd ↥z}

/-- Placement-independent coordinate pairing. -/
def FixedPair (p : WX.Limb.Weft (hz.limbL d u) (hz.limbR d u) x y w) : Prop :=
  ∀ i d e, HEq (p.pair (i,d)) (p.pair (i,e))

lemma fixedPair_pure (hx : Still x) (hy : Still y)
    (vx : ((hz.left d).wx u).Valid x) (vy : ((hz.right d).wx u).Valid y) :
    hz.FixedPair d (.pure (hz.apart d u) vx vy) := by
  intro i a b
  change HEq (Equiv.refl ((x (i,a)).ι × (y (i,a)).ι))
    (Equiv.refl ((x (i,b)).ι × (y (i,b)).ι))
  rw [hx.shape i a b,hy.shape i a b]

lemma fixedPair_two (hx : Still x)
    (p : WX.Limb.Two (hz.limbL d u) (hz.limbR d u) x y w)
    (vx : ((hz.left d).wx u).Valid x) :
    hz.FixedPair d (p.weft vx) := by
  obtain ⟨_,rfl,rfl⟩ := p
  intro i a b
  change HEq (Equiv.prodPUnit.{0} (x (i,a)).ι) (Equiv.prodPUnit.{0} (x (i,b)).ι)
  rw [hx.shape i a b]

lemma still_join (hx : Still x) (hy : Still y) :
    Still ((hz.limbL d u).joinWord (hz.limbR d u) x y) :=
  (hx.reaxis _).mul (hy.reaxis _)

lemma still_two (hx : Still x)
    (p : WX.Limb.Two (hz.limbL d u) (hz.limbR d u) x y w) :
    Still y ∧ Still w := by
  rw [p.scalar,← p.word]
  exact ⟨.one,hx.reaxis _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
