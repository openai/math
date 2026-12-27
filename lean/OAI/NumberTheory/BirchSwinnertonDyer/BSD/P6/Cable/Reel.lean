module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.FrameModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.RawPack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.ModelTail

/-!
# Reels for station windows

Choose sturdy labels on both signs of the Laurent model, with
moderate width. Also instantiate the plates at cuts above the head.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Log P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I V : Type} {R : Type*} [Ring R] {W : C}

open P4 Wide Laurent

namespace Coil

/-! ## A core plus any restriction on the Laurent blocks -/

section
variable (D : Station V) (X : Oval V R)

abbrev stock := X.wide.LA D.S

variable (p : (stock D X).ι → Prop) (A : Raw R)

abbrev seq : DSeq (Raw R) :=
  ⟨opt ((stock D X).restr p).toShape, Option.rec A (fun i => (stock D X).obj i.1)⟩

lemma ord (k : ℤ) : (k:ℝ) ≤ ((k+1:ℤ):ℝ) := by exact_mod_cast (lt_add_one k).le
lemma narrow (k : ℤ) : ((k+1:ℤ):ℝ) ≤ (k:ℝ) + 1 := by simp

@[instance_reducible]
def badge : ∀ i, Badge ((seq D X p A).obj i) :=
  Option.rec (.refl A) (fun i => X.bandBadge D i.1.1 (ord i.1.2) (narrow _))

abbrev TypePalette := A.shape ⊕ (Σ v : D.S, Bool × (X.baseBand D v).shape)

abbrev sign (k : ℤ) : Bool := decide (0 < k)

lemma ext_int {k l} (h : layer k = layer l) (hs : sign k = sign l) : k = l := by
  simp only [sign, decide_eq_decide] at hs
  unfold layer at h
  split_ifs at h <;> omega

def color : ∀ i, (badge D X p A i).target.shape → TypePalette D X A :=
  Option.rec Sum.inl (fun i c => Sum.inr ⟨i.1.1, sign i.1.2, c⟩)

open Classical in
@[instance_reducible]
def rope : Rope (seq D X p A) where
  badge := badge D X p A
  palette := .of (TypePalette D X A)
  color r := color D X p A r.1 r.2
  ext := by
    rintro ⟨_|⟨⟨v,k⟩,hv⟩,c⟩ ⟨_|⟨⟨w,l⟩,hw⟩,d⟩ h e
    · cases Sum.inl.inj e; rfl
    · cases e
    · cases e
    · have a := Sum.inr.inj e
      obtain rfl : v = w := congrArg Sigma.fst a
      have b := sigma_mk_injective a
      obtain ⟨hs,hc⟩ := Prod.mk.inj b
      obtain rfl : k = l := ext_int h hs
      cases hc
      rfl

end

variable {D : Station V} {X : I → Oval V R} {p : ∀ i, (stock D (X i)).ι → Prop}
  {A : I → Raw R} {u : I → ℝ} {T : TameSys (Raw R)} [T.Law]

lemma tame_core (hs : RTame T u (fun i => seq D (X i) (p i) (A i))) :
    T.GoodObj u A :=
  hs.get (fun _ => none) (show Moderate u (fun _ => ((0:ℤ):ℝ)) from .const ..)

lemma tame (hx : Wide.Frame.Tame T D.h u
      (X := fun i => (X i).wide) (fun i => (X i).frame))
    (hs : RTame T u (fun i => seq D (X i) (p i) (A i))) :
    Label.Tame T u (fun i => (rope D (X i) (p i) (A i)).label) := by
  let B i := seq D (X i) (p i) (A i)
  let N i := Subtype (p i)
  let M := Σ i, (B i).ι
  let δ (e : M) := (B e.1).d e.2
  let v (e : M) := |u e.1| + ell (δ e)
  have h1 : Poly v (fun e => u e.1) :=
    (Poly.refl v).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  have h2 : Moderate v (fun e => δ e) :=
    (Poly.refl v).of_le' fun _ => (abs_of_nonneg (ell_nonneg _)).le.trans
      (le_add_of_nonneg_left (abs_nonneg _))
  suffices h : Badge.Tame T v (fun e => badge D (X e.1) (p e.1) (A e.1) e.2) from
    fun _ _ r hr k hk => (h.reindex (fun j => ⟨r j,k j⟩)).mono (hr.abs.add hk.ell)
  let r (i : I) : M := ⟨i,none⟩
  let s (j : Sigma N) : M := ⟨j.1,some j.2⟩
  refine Badge.Tame.cover r s ?_ ?_ ?_
  · rintro ⟨i,_|k⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨⟨i,k⟩,rfl⟩
  · exact Badge.Tame.refl ((tame_core hs).mono (h1.comp r))
  · have hk := h2.comp s
    exact Oval.tame_bandBadge ((hx.reindex Sigma.fst).mono (h1.comp s))
      (v := fun j => j.2.1.1.1)
      ((SmallSet.const D.h _ D.S).mem (v := fun j : Sigma N => j.2.1.1.1) (fun j => j.2.1.1.2))
      hk (hk.int_add (.const ..)) (fun _ => ord _) (fun _ => narrow _)

private lemma card {L : Plot R} (h : (Raw.tameSys L).GoodObj u A) :
    Moderate u (fun i => Fintype.card (A i).shape) := by
  have g : ScaledModerate u (fun _ => 0) (fun i => Fintype.card (A i).shape) :=
    (Raw.goodObj_iff.mp h).row
  simpa [ScaledModerate, Moderate] using g

lemma width {L : Plot R} (hx : Wide.Frame.Tame (Raw.tameSys L) D.h u
      (X := fun i => (X i).wide) (fun i => (X i).frame))
    (hs : RTame (Raw.tameSys L) u (fun i => seq D (X i) (p i) (A i))) :
    Moderate u (fun i => (rope D (X i) (p i) (A i)).width) := by
  classical
  change Moderate u (fun i => Nat.card (TypePalette D (X i) (A i)))
  simp only [TypePalette, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  exact (card (tame_core hs)).add
    (.fiberSum ((Moderate.const ..).mul
      (card (Oval.tame_baseBand (hx.reindex Sigma.fst) (fun j : Σ _ : I, D.S => j.2)))) (.const ..))

end Coil

namespace Station

lemma diag_eq (D : Station V) (x : ℝ) :
    D.diag x = fill D.S 0 x := by
  ext v
  by_cases h : v ∈ D.S
  · rw [D.diag_mem _ h, fill_mem _ _ _ h]
  · rw [D.diag_out _ h, fill_notMem _ _ _ h]; rfl

end Station

variable [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)]

namespace Oval

section
variable (D : Station V) (X : Oval V R)

/-- Station model. -/
abbrev film := X.frame.model (Raw.pack R) D.S 0 D.nonempty

lemma H_le : (X.film D).H ≤ X.head := by
  change radius X.wide D.S 0 ≤ _
  unfold radius
  rw [fill_zero_zero, deg_zero, abs_zero, add_zero]
  refine max_le (by exact_mod_cast X.pos_head) (Int.ceil_le.mpr ?_)
  rw [Int.cast_natCast]
  exact max_le X.ceil_le (neg_le.mpr X.le_floor)

lemma H_le_of {d : ℕ} (hd : X.head ≤ d) : (X.film D).H ≤ d :=
  (X.H_le D).trans (by exact_mod_cast hd)

abbrev sideΓ := (Coil.stock D X).lt (-(X.film D).H)
abbrev sideY := (Coil.stock D X).ge (X.film D).H

def ropeΓ : Rope (X.film D).Γ := Coil.rope D X (X.sideΓ D) ((X.film D).Γ.obj none)

def ropeY : Rope (X.film D).Y := Coil.rope D X (X.sideY D) ((X.film D).Y.obj none)

lemma cutΓ (d : ℕ) (k) :
    layer ((X.film D).Γ.d k) ≤ d ↔ (X.film D).Γ.ge (-d) k :=
  layer_neg_cut d ((X.film D).Γ_nonpos k)

lemma cutY {d : ℕ} (hd : X.head ≤ d) (k) :
    layer ((X.film D).Y.d k) ≤ d ↔ (X.film D).Y.lt d k :=
  layer_pos_cut (X.pos_head.trans_le hd) ((X.film D).Y_nonneg k)

end

section
variable {T : TameSys (Raw R)} [T.Law] [T.Packs (Raw.pack R)]
  {D : Station V} {u : I → ℝ} {X : I → Oval V R}
  (hx : Wide.Frame.Tame T D.h u (X := fun i => (X i).wide) (fun i => (X i).frame))

include hx

lemma tame_film : Model.Tame T D.h u (fun i => (X i).film D) :=
  hx.model (Raw.pack R) (.const ..) (.zero ..) (fun _ => D.nonempty)

lemma tame_Γ : Label.Tame T u (fun i => ((X i).ropeΓ D).label) :=
  Coil.tame (p := fun i => (X i).sideΓ D) (A := fun i => ((X i).film D).Γ.obj none)
    hx (tame_film hx).Γ

lemma tame_Y : Label.Tame T u (fun i => ((X i).ropeY D).label) :=
  Coil.tame (p := fun i => (X i).sideY D) (A := fun i => ((X i).film D).Y.obj none)
    hx (tame_film hx).Y

end
end Oval

namespace Signal.Good

variable {s : Signal V R W} {b : PBase W I} {X : I → Oval V R} (hx : s.Good b X)
include hx

lemma film : Model.Tame (Raw.tameSys s.L) s.D.h b.u (fun i => (X i).film s.D) :=
  Oval.tame_film hx.tame

omit [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)] in
lemma point (i : I) : Wide.Frame.Tame (Raw.supportSys (s.supp b i)) s.D.h (fun _ : Unit => 0)
    (X := fun _ => (X i).wide) (fun _ => (X i).frame) :=
  hx.support i _ le_rfl

lemma film_point (i : I) :
    Model.Tame (Raw.supportSys (s.supp b i)) s.D.h (fun _ : Unit => 0)
      (fun _ => (X i).film s.D) :=
  Oval.tame_film (hx.point i)

lemma sturdyΓ : s.Sturdy b (fun i => (X i).ropeΓ s.D) where
  printed := ⟨Oval.tame_Γ hx.tame, fun i => Oval.tame_Γ (hx.point i)⟩
  width := Coil.width (p := fun i => (X i).sideΓ s.D)
    (A := fun i => ((X i).film s.D).Γ.obj none) hx.tame hx.film.Γ
  id := ⟨.id hx.film.Γ, fun i => .id (hx.film_point i).Γ⟩

lemma sturdyY : s.Sturdy b (fun i => (X i).ropeY s.D) where
  printed := ⟨Oval.tame_Y hx.tame, fun i => Oval.tame_Y (hx.point i)⟩
  width := Coil.width (p := fun i => (X i).sideY s.D)
    (A := fun i => ((X i).film s.D).Y.obj none) hx.tame hx.film.Y
  id := ⟨.id hx.film.Y, fun i => .id (hx.film_point i).Y⟩

variable [CostLinear ℝ C]

@[instance_reducible]
def plateΓ (d : PLevel b.u) : s.Plate (hx.sturdyΓ.port.cut d)
    (fun i => ((X i).film s.D).Γ.tail (-d i)) :=
  hx.sturdyΓ.plate d _ (fun i => (X i).cutΓ s.D (d i))

@[instance_reducible]
def plateY {d : PLevel b.u} (hd : hx.head ≤ d) : s.Plate (hx.sturdyY.port.cut d)
    (fun i => ((X i).film s.D).Y.head (d i)) :=
  hx.sturdyY.plate d _ (fun i => (X i).cutY s.D (hd i))

end Signal.Good

/-! ## Negative side -/

open Mechanism DSeq

namespace Station

lemma high_eq (D : Station V) (d : ℕ) :
    D.high d = fill D.S 0 ((d:ℤ):ℝ) := by
  rw [high, diag_eq, Int.cast_natCast]

lemma covers_high (D : Station V) (d : ℕ) : Covers D.S 0 (D.high d) := by
  rw [high_eq]; exact covers_fill ..

end Station

namespace Oval

variable (D : Station V) (X : Oval V R) {d e : ℕ}

def up (hd : X.head ≤ d) :
    core (X.wide.E (D.high d)) ⟶ (X.film D).Γ.tail (-d) :=
  (X.film D).embed (X.high D hd) (D.covers_high d) ≫ (X.film D).Γ.proj _

lemma up_incl (hd : X.head ≤ d) :
    X.up D hd ≫ (X.film D).Γ.incl _ = (X.film D).embed (X.high D hd) (D.covers_high d) := by
  suffices ∀ a, a = fill D.S 0 ((d:ℤ):ℝ) →
      ∀ h : X.wide.High a, ∀ g : Covers D.S 0 a,
      ((X.film D).embed h g ≫ (X.film D).Γ.proj ((X.film D).Γ.ge (-d))) ≫
        (X.film D).Γ.incl _ = (X.film D).embed h g from
    this _ (D.high_eq d) ..
  rintro _ rfl h g
  exact (X.film D).tailIso_incl (X.H_le_of D hd)

lemma up_shift (hd : X.head ≤ d) (he : d ≤ e) :
    X.up D hd ≫ (X.film D).Γ.incl _ ≫ (X.film D).Γ.proj _ =
      coreMap (X.wide.inc (X.high D hd) (D.high_mono he)) ≫ X.up D (hd.trans he) := by
  rw [← Category.assoc, up_incl, up, ← Category.assoc, Model.inc_embed]

end Oval

namespace Signal

variable {s : Signal V R W} {b : PBase W I} {X : I → Oval V R}
variable (hx : s.Good b X) {d : PLevel b.u} (hd : hx.head ≤ d)

lemma Good.clear_up : s.Clear b (fun i => (X i).up s.D (hd i)) where
  tame := (hx.film.embed (s.D.small_high d.moderate)
    (fun i => (X i).high s.D (hd i)) (fun i => s.D.covers_high (d i))).comp (.proj hx.film.Γ _)
  support i := ((hx.film_point i).embed (.const ..)
    (fun _ => (X i).high s.D (hd i)) (fun _ => s.D.covers_high (d i))).comp
      (.proj (hx.film_point i).Γ _)

def Reversible (s : Signal V R W) (b : PBase W I) {A B : I → DSeq (Raw R)}
    (f : ∀ i, A i ⟶ B i) : Prop :=
  ∃ g, s.Clear b g ∧ (∀ i, f i ≫ g i = 𝟙 _) ∧ (∀ i, g i ≫ f i = 𝟙 _)

lemma Good.reversible_up : s.Reversible b (fun i => (X i).up s.D (hd i)) := by
  suffices ∀ a : I → Pole V, a = (fun i => fill s.D.S 0 ((d i:ℤ):ℝ)) →
      ∀ h : ∀ i, (X i).wide.High (a i), ∀ g : ∀ i, Covers s.D.S 0 (a i),
      s.Reversible b (fun i => ((X i).film s.D).embed (h i) (g i) ≫
        ((X i).film s.D).Γ.proj (((X i).film s.D).Γ.ge (-(d i:ℤ)))) from
    this _ (funext (fun i => s.D.high_eq (d i))) (fun i => (X i).high s.D (hd i))
      (fun i => s.D.covers_high (d i))
  rintro _ rfl h g
  have hh := fun i => (X i).H_le_of s.D (hd i)
  let e := fun i => ((X i).film s.D).tailIso (hh i)
  refine ⟨fun i => ((X i).film s.D).fullInv (hh i), ?_, fun i => (e i).hom_inv_id,
    fun i => (e i).inv_hom_id⟩
  exact ⟨hx.film.fullInv (by simpa only [Int.cast_natCast] using d.moderate) hh,
    fun i => (hx.film_point i).fullInv (.const ..) (fun _ => hh i)⟩

variable [CostLinear ℝ C]

abbrev Good.highPlate := (hx.put_E (hx.upper hd)).plate

@[instance_reducible]
def minus (s : Signal V R W) : Minus s where
  piece x := s.reel (x.ropeΓ s.D)
  cert hx := hx.sturdyΓ.cert
  up x d h := s.post (.single _) ((x.ropeΓ s.D).cutLabel d _ (x.cutΓ s.D d)) (x.up s.D h)
  up_carries hx _ hd := (hx.highPlate hd).carries (hx.plateΓ _) (hx.clear_up hd)

lemma Good.shows_up :
    (hx.highPlate hd).Shows (hx.plateΓ d) (s.minus.castUp hx hd)
      (fun i => (X i).up s.D (hd i)) := fun _ => rfl

lemma Good.shows_shiftΓ (d e : PLevel b.u) :
    (hx.plateΓ d).Shows (hx.plateΓ e) ((s.minus.ports hx).cutπ d e)
      (fun i => ((X i).film s.D).Γ.incl _ ≫ ((X i).film s.D).Γ.proj _) :=
  hx.sturdyΓ.plate_cutπ d e _ (fun i => (X i).cutΓ s.D (d i)) _
    (fun i => (X i).cutΓ s.D (e i))

omit [CostLinear ℝ C] in
lemma Good.shows_incΓ {e : PLevel b.u} (he : d ≤ e) :
    (hx.highPlate hd).Shows (hx.highPlate (hd.trans he))
      (hx.inc (hx.upper hd) (hx.upper (hd.trans he)) (fun i => s.D.high_mono (he i)))
      (fun i => coreMap ((X i).wide.inc ((X i).high s.D (hd i)) (s.D.high_mono (he i)))) :=
  Put.shows _ _ (fun _ => rfl)

lemma minus_valid (s : Signal V R W) (b : PBase W I) : s.minus.RulesHere b where
  iso hx _ hd := by
    obtain ⟨_,c,t,u⟩ := hx.reversible_up hd
    exact (hx.shows_up hd).iso c t u
  shift {X} hx {d e} hd he :=
    ((hx.shows_up hd).comp (hx.shows_shiftΓ d e)).eq
      ((hx.shows_incΓ hd he).comp (hx.shows_up (hd.trans he)))
      (fun i => (X i).up_shift s.D (hd i) (he i))

end Signal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
