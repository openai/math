module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Roots
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Window
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Rescale
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Actual cohomology maps between wheels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false


variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma real_square {A B X Y : Spc} {a : A ⟶ X} {b : B ⟶ Y}
    {f : Y ⟶ X} {g : B ⟶ A} (h : g ≫ a = b ≫ f) (i x) :
    RAdic.pull etale ℓ b i (RAdic.pull etale ℓ f i x) =
      RAdic.pull etale ℓ g i (RAdic.pull etale ℓ a i x) := by
  have e := congrArg (RAdic.pull etale ℓ) h.symm
  rw [RAdic.pull_comp,RAdic.pull_comp] at e
  exact congrArg (fun t => t i x) e

variable [Concrete]

section

variable {R S : Type} [CommRing R] [CommRing S]

lemma real_pic {X : Over (spec R)} {Y : Over (spec S)}
    {φ : R →+* S} (z : Mu.Wheel (spec R) ℓ) (a : Change φ X Y)
    (h : Proper X.hom) (l : Pic X.left) :
    RAdic.pull etale ℓ a.top 2 ((z.pull X.hom).c l) =
      ((z.pull (sp φ)).pull Y.hom).c (Pic.pull a.top l) := by
  have := h.finiteType.representable.scheme
  have := (h.base a.sq).finiteType.representable.scheme
  rw [Mu.Wheel.c_pull,← Mu.Wheel.pull_comp, a.sq.w, Mu.Wheel.pull_comp]

end


variable {K L : Type} [Field K] [Field L]
variable {X X' : Over (spec K)} {Y Y' : Over (spec L)}

variable (v : Mu.Wheel (spec K) ℓ) (w : Mu.Wheel (spec L) ℓ)
  {φ : K →+* L}

def toc (a : Change φ X Y) : ((theory v).H X).Hom ((theory w).H Y) :=
  RAdic.pull etale ℓ a.top

lemma toc_sq (a : Change φ X Y) (b : Change φ X' Y')
    {f : X' ⟶ X} {g : Y' ⟶ Y}
    (e : g.left ≫ a.top = b.top ≫ f.left) :
    (GAlg.Semi.of (toc v w a)).Square (.of (toc v w b))
      ((theory v).pull f) ((theory w).pull g) :=
  real_square e

variable (φ) in
def Shift (c : ℚ_[ℓ]) : Prop :=
  ∀ ⦃X Y⦄ (a : Change φ X Y), SP X → ∀ l,
    toc v w a 2 ((theory v).c X l) = c • (theory w).c Y (Pic.pull a.top l)

variable (φ) in
lemma shift_one : Shift v (v.pull (sp φ)) φ 1 :=
  fun _ _ a h l => (real_pic v a h.proper l).trans (one_smul ..).symm

variable {v w} {c : ℚ_[ℓ]}

lemma shift_inv {r : ℤ_[ℓ]} (h : w.Change (v.pull (sp φ)) r)
    (hr : (r : ℚ_[ℓ]) ≠ 0) :
    Shift v w φ (r : ℚ_[ℓ])⁻¹ := by
  intro X Y a hx l
  refine (real_pic v a hx.proper l).trans ?_
  exact (inv_smul_smul₀ hr _).symm.trans (congrArg _ ((h.pull Y.hom).c _).symm)

variable [ProjectiveFacts K]
  (hv : (theory v).Numerical) (hw : (theory w).Numerical)
include hv hw

lemma Shift.integral (h : Shift v w φ c) (win : PreservesWindows φ)
    (a : Change φ X Y) {d} (hx : SPD X d) (p : Window X d) :
    ScaleIntegral (theory v) (theory w) (.of (toc v w a)) d (c^d) := by
  obtain ⟨q,line,b⟩ := p.change a
  obtain ⟨e,he⟩ := b win
  refine ScaleIntegral.of_front hv hw hx (hx.change a.sq)
    (p := p.front) (p' := q.front) e ?_
    (.of (toc v w (Change.apex φ))) (fun x => toc_sq _ _ _ _ (he x))
  exact (h a hx.toSP p.line).trans (congrArg (fun l => c • (theory w).c _ l) line)

variable [ProjectiveFacts L]

lemma toc_tensor (a : Change φ X Y) (b : Change φ X' Y')
    {d d'} (hx : SPD X d) (hx' : SPD X' d') :
    TensorTransport (theory v) (theory w)
      (.of (toc v w a)) (.of (toc v w b)) (.of (toc v w (a.box b))) :=
  ⟨hv.pairing hx hx',hw.pairing (hx.change a.sq) (hx'.change b.sq),
    toc_sq _ _ _ _ rfl,toc_sq _ _ _ _ rfl⟩

lemma Shift.ch (h : Shift v w φ c) (hc : c ≠ 0) (a : Change φ X Y)
    (hx : SP X) (hy : SP Y)
    {V : QC X.left} {r} (hs : V.HasRank r)
    {W : QC Y.left} (ht : W.HasRank r)
    (e : (QC.pull a.top).obj V ≅ W) (m : ℕ) :
    toc v w a _ ((theory v).ch X V r m) =
      c^m • (theory w).ch Y W r m := by
  obtain ⟨_,s,l⟩ := ProjectiveFacts.pb_square (X := X) (Y := Y) e
  let b : Change φ (PB X V) (PB Y W) := ⟨_,s.paste_vert a.sq⟩
  refine ch_transport (hv.bundles.hasPower hx hs)
    (hw.bundles.hasPower hy ht) (toc_sq v w a b s.w.symm) hc ?_ m
  exact (h b (hx.pb hs) _).trans (congrArg (fun u => c • (theory w).c _ u) l)

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open ArithmeticGeometry.Langlands

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

variable {F : Type} [Field F]

def Piece.generic (x : Piece F) : Change (algebraMap F (AlgClosure F)) x.X x.geo :=
  Change.std _ _

def Piece.spin (x : Piece F) (g : AbsGal F) : Change g.toAlgHom.toRingHom x.geo x.geo where
  top := x.var.galMap g
  sq := by
    refine IsPullback.of_right ?_ (by rfl) x.generic.sq
    rw [← sp_comp,
      show g.toAlgHom.toRingHom.comp (algebraMap F _) = algebraMap F _ from RingHom.ext g.commutes]
    exact x.generic.sq

lemma spin_box (x y : Piece F) (g : AbsGal F) :
    ((x.spin g).box (y.spin g)).top ≫ boxBase x y = boxBase x y :=
  x.generic.box_comp y.generic (x.spin g) (y.spin g) x.generic y.generic rfl rfl

lemma preservesWindows_spin (g : AbsGal F) :
    PreservesWindows g.toAlgHom.toRingHom := by
  have h : g.toAlgHom.toRingHom.comp g.symm.toAlgHom.toRingHom = RingHom.id _ := RingHom.ext g.apply_symm_apply
  have h' : g.symm.toAlgHom.toRingHom.comp g.toAlgHom.toRingHom = RingHom.id _ := RingHom.ext g.symm_apply_apply
  have : IsIso (sp g.toAlgHom.toRingHom) :=
    ⟨sp g.symm.toAlgHom.toRingHom, by rw [← sp_comp,h,sp_id], by rw [← sp_comp,h',sp_id]⟩
  exact PreservesWindows.iso g.toAlgHom.toRingHom

lemma spin_batch {x y : Piece F} (w : Wire x y) (g : AbsGal F) :
    (QC.pull ((x.spin g).box (y.spin g)).top).obj w.batch = w.batch :=
  congrArg (fun f => (QC.pull f).obj w.V) (spin_box x y g)

attribute [local instance] etaleCohomology

variable [Concrete] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]
variable (r : Roots (AlgClosure F) ℓ)

lemma Roots.shift (g : AbsGal F) :
    Shift r.wheel r.wheel g.toAlgHom.toRingHom (cycloQ F ℓ g)⁻¹ :=
  shift_inv (r.gal_change g) (cycloQ_ne_zero ℓ g)

variable [FiniteDimensionality] [ProjectiveFacts F] [ProjectiveFacts (AlgClosure F)]

theorem Roots.galLaws (front : HasFronts (AlgClosure F))
    (h : (theory r.wheel).Numerical) :
    r.setting.GalLaws where
  integral x g := (r.shift g).integral h h (preservesWindows_spin g) (x.spin g)
    x.geo_spd (front _ _ x.geo_spd).some.window
  line x := by
    obtain ⟨l,hl⟩ := x.spd.emb
    refine ⟨_,hl.change x.generic,fun g => ?_⟩
    exact (r.shift g (x.spin g) x.geo_spd.toSP _).trans (by
      rw [← Pic.pull_comp]
      rfl)
  box {x y} w g :=
    let k := (x.geo_spd.box y.geo_spd).toSP
    ⟨_, toc_tensor h h (x.spin g) (y.spin g) x.geo_spd y.geo_spd,
      (r.shift g).ch h h (inv_ne_zero (cycloQ_ne_zero ℓ g)) _ k k
        w.batch_rank w.batch_rank (eqToIso (spin_batch w g)) w.a⟩

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
