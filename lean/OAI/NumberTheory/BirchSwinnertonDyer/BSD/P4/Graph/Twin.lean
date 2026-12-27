module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Loops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Telegram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Dyad

/-!
# Winding core lanes at infinity

A parity stack on singleton-depth complexified spaces, viewed as
real, is just two copies of the real parity product. Under folding,
both copies transform in the same way.

This lets us compare with the arithmetic fold at infinity. We also
compute the volume in the presence of unipotent pivots except in lane
zero.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Graph

open P3 Paired Vol Dyad Fold Depth

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

/-- A singleton-depth space. -/
abbrev dot (x : Ban 𝕜 P) := (DSeq.single 0 x).prop

namespace Dot

variable {x y z : Ban 𝕜 P}

def val (f : dot x ⟶ dot y) : x ⟶ y := f.mat () ()

lemma comp (f : dot x ⟶ dot y) (g : dot y ⟶ dot z) :
    val (f ≫ g) = val f ≫ val g := by
  change (f.mat.comp g.mat) () () = _
  rw [Mat.comp_apply, tsum_fintype,Fintype.sum_unique]
  rfl

lemma id (x : Ban 𝕜 P) : val (𝟙 (dot x)) = 𝟙 _ := Mat.id_self _

lemma ext {f g : dot x ⟶ dot y} (e : val f = val g) : f = g :=
  MatSystem.hom_ext (Mat.ext (fun _ _ => e))

abbrev top (x : Ban 𝕜 P) := (dot x).seq.tower

def openIso (x : Ban 𝕜 P) : top x ≅ x where
  hom := (dot x).seq.tπ ()
  inv := (dot x).seq.tι ()
  inv_hom_id := DSeq.tι_tπ ..
  hom_inv_id := (dot x).seq.tower_ext (by rintro ⟨⟩; simp)


lemma level (x : Ban 𝕜 P) (s : Speed) :
    (dot x).seq.level s () = 0 :=
  show s.atDepth (0 : ℤ) = 0 by simp

lemma open_hom (x : Ban 𝕜 P) (s : Speed) :
    (dot x).seq.rProj ((dot x).seq.level s) () = (openIso x).hom := by
  rw [DSeq.rProj, level, Real.exp_zero, one_smul]
  rfl

def up (f : x ⟶ y) : top x ⟶ top y :=
  (openIso x).hom ≫ f ≫ (openIso y).inv

lemma emits (f : dot x ⟶ dot y) (s t : Speed) :
    Emits f.mat ((dot x).seq.level s) ((dot y).seq.level t) (up (val f)) := by
  apply Emits.of_pick (fun _ => ())
  · rintro _ ⟨⟩ e; exact (e rfl).elim
  · rintro ⟨⟩
    rw [open_hom,open_hom,up,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl

abbrev row (X : ℤ → Ban 𝕜 P) := fun n => dot (X n)
abbrev topRow (X : ℤ → Ban 𝕜 P) := fun n => top (X n)

lemma rolls {X Y : ℤ → Ban 𝕜 P} {k : Offset} {s t : Speed}
    {f g} (h : Folds (row X) (row Y) s t k f g) :
    Rolls (X := topRow X) (Y := topRow Y) k (fun n => up (val (f n))) g :=
  h.rolls.congr (fun n => (emits (f n) s t).emit_eq) (fun _ => rfl)

end Dot


namespace Twin

variable {x y : Ban ℝ P}

def fork (x : Ban ℝ P) : SumFrame x x x.complex.real where
  inl := x.ofRe
  inr := x.ofIm
  fst := x.re
  snd := x.im
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := x.complex_total

abbrev heart (x : Ban ℝ P) := (Dot.top x.complex).real

def port (x : Ban ℝ P) : heart x ≅ x.complex.real :=
  (Ban.forgetReal _ _).mapIso (Dot.openIso _)

def ring (x : Ban ℝ P) : SumFrame x x (heart x) :=
  (fork x).changePt (port x).symm

lemma port_cost (x : Ban ℝ P) : ocost (port x).hom 0 = 0 := by
  rw [show (port x).hom = (Dot.openIso x.complex).hom.real from rfl,Ban.ocost_real]
  exact DSeq.ocost_tπ ..

lemma port_back (x : Ban ℝ P) : ocost (port x).inv 0 = 0 := by
  rw [show (port x).inv = (Dot.openIso x.complex).inv.real from rfl,Ban.ocost_real]
  exact DSeq.ocost_tι ..

lemma comp {z : Ban ℝ P} {f : x ⟶ y} {g : y ⟶ z}
    (h : ocost f 0 = 0) (k : ocost g 0 = 0) : ocost (f ≫ g) 0 = 0 := by
  simpa [h,k] using ocost_comp f g 0 0

def through (f : x ⟶ y) : heart x ⟶ heart y :=
  (Dot.up f.complex).real

lemma expand (f : x ⟶ y) :
    through f = (port x).hom ≫ f.complex.real ≫ (port y).inv := by
  rw [through, Dot.up,Ban.comp_real,Ban.comp_real]; rfl

lemma inl (f : x ⟶ y) : (ring x).inl ≫ through f = f ≫ (ring y).inl := by
  change (x.ofRe ≫ (port x).inv) ≫ _ = f ≫ y.ofRe ≫ (port y).inv
  simp [expand]

lemma snd (f : x ⟶ y) : (ring x).snd ≫ f = through f ≫ (ring y).snd := by
  change ((port x).hom ≫ x.im) ≫ _ = through f ≫ (port y).hom ≫ y.im
  simp [expand]


variable (X : ℤ → Ban ℝ P)

abbrev hearts := fun n => heart (X n)
abbrev both := Dot.row (fun n => (X n).complex)

/-- Folded frame and the two legs needed for triangularity. -/
structure Joint where
  split (i) : SumFrame (parity X i) (parity X i) (parity (hearts X) i)
  left : Rolls (X := X) (Y := hearts X) .id (fun n => (ring (X n)).inl)
    (fun i => (split i).inl)
  right : Rolls (X := hearts X) (Y := X) .id (fun n => (ring (X n)).snd)
    (fun i => (split i).snd)

lemma joint : Nonempty (Joint X) := by
  have l : CanRoll (X := X) (Y := hearts X) .id (fun n => (ring (X n)).inl) :=
    canRoll_of_ocost_zero (fun n => comp Ban.ocost_ofRe (port_back _))
  have r : CanRoll (X := X) (Y := hearts X) .id (fun n => (ring (X n)).inr) :=
    canRoll_of_ocost_zero (fun n => comp Ban.ocost_ofIm (port_back _))
  have a : CanRoll (X := hearts X) (Y := X) .id (fun n => (ring (X n)).fst) :=
    canRoll_of_ocost_zero (fun n => comp (port_cost _) Ban.ocost_re)
  have b : CanRoll (X := hearts X) (Y := X) .id (fun n => (ring (X n)).snd) :=
    canRoll_of_ocost_zero (fun n => comp (port_cost _) Ban.ocost_im)
  exact ⟨(fun i => {
    inl_fst := (l.comp a).transfer (.id _) (joint_pπ _) (fun n => (ring (X n)).inl_fst) i
    inl_snd := (l.comp b).transfer (.zero ..) (joint_pπ _) (fun n => (ring (X n)).inl_snd) i
    inr_fst := (r.comp a).transfer (.zero ..) (joint_pπ _) (fun n => (ring (X n)).inr_fst) i
    inr_snd := (r.comp b).transfer (.id _) (joint_pπ _) (fun n => (ring (X n)).inr_snd) i
    total := ((a.comp l).add (b.comp r)).transfer (.id _) (joint_pπ _)
      (fun n => (ring (X n)).total) i
    inl := _
    inr := _
    fst := _
    snd := _
  }),l,b⟩


lemma finite (i) (h : (parity X i).Finite) : (stacked (both X) i).Finite :=
  (Ban.finite_iff_of_iso
    ((((joint X).some.split i).bin).iso (fork _).bin)).mpr h.complex


/-- Real restriction on folded blocks. -/
abbrev realShadow {C : ℤ → Ban ℂ P} (z : Blocks (parity C)) :
    Blocks (parity fun n => (C n).real) :=
  z.map (Ban.forgetReal ..)

omit [P.Saturated] in
lemma real_rolls {C : ℤ → Ban ℂ P} {z : Blocks (parity C)} {t} {g}
    (h : Rolls (X := C) (Y := C) (.tag t) g (z.get t)) :
    Rolls (X := fun n => (C n).real) (Y := fun n => (C n).real)
      (.tag t) (fun n => (g n).real) ((realShadow z).get t) :=
  (h.map (Ban.forgetReal ..)).congr
    (fun _ => rfl) (fun i => (Blocks.map_get z t i (Ban.forgetReal ..)).symm)

variable {X} {f : Blocks X} {g : Blocks (both X)} {b : Blocks (parity X)} {s : Speed}

def Entry (f : Blocks X) (g : Blocks (both X)) : Prop :=
  ∀ t n, Dot.val (g.get t n) = (f.get t n).complex

abbrev shadow (z : Blocks (stacked (both X))) : Blocks (parity (hearts X)) :=
  realShadow z

lemma shadow_lift {z} (e : Entry f g) (w : Wraps s g z) (t) :
    Rolls (X := hearts X) (Y := hearts X) (.tag t)
      (fun n => through (f.get t n)) ((shadow z).get t) :=
  (real_rolls (Dot.rolls (w t))).congr
    (fun n => by rw [through,e]) (fun _ => rfl)

lemma left {z} (j : Joint X) (e : Entry f g) (w : Wraps s g z) (p : Steps (pπ X) f b) :
    Inter b (shadow z) (fun i => (j.split i).inl) :=
  .of_get fun t =>
    (j.left.comp (shadow_lift e w t)).transfer ((p.get t).comp j.left)
      (joint_pπ _) (fun n => inl (f.get t n))

lemma right {z} (j : Joint X) (e : Entry f g) (w : Wraps s g z) (p : Steps (pπ X) f b) :
    Inter (shadow z) b (fun i => (j.split i).snd) :=
  .of_get fun t =>
    (j.right.comp (p.get t)).transfer ((shadow_lift e w t).comp j.right)
      (joint_pπ _) (fun n => snd (f.get t n))

lemma measure {c : ℝ} (e : Entry f g) (p : Steps (pπ X) f b)
    (hx : ∀ i, (parity X i).Finite)
    {hb : IsDiff b} (v : Volume (pairOf b hb) c) :
    Measure s g (2 * c) := by
  intro z hz w _
  obtain ⟨j⟩ := joint X
  let A := (pairOf z hz).map (Ban.forgetReal ..)
  suffices Volume A (2 * c) from ⟨this.1,(τ_real _).symm.trans this.2⟩
  have h : FastPair A := .finite (fun i => finite X i (hx i))
  exact (volume_iff_sub (X := pairOf b hb) j.split (left j e w p)
    (right j e w p) h v).mpr (by rw [two_mul, add_sub_cancel_right]; exact v)

end Twin


/-! ## Twinned arithmetic volume -/

abbrev rind (X : Pair (Lat P) ℤ) := X.map (Lat.archFunctor P)
abbrev pith (X : Pair (Lat P) ℤ) := Twin.both (rind X).R

variable {X : Pair (Lat P) ℤ}

namespace Slim

variable (h : Slim X)

include h

lemma arity (i) : (parity (rind X).R i).Finite :=
  (h.rolls i).finite

lemma stack_finite (i) : (stacked (pith X) i).Finite :=
  Twin.finite _ i (h.arity i)

end Slim

namespace Telex

variable (t : Telex (Lat.archFunctor P))

abbrev tune := t.map (Ban.forget ℝ P)

lemma pπ_steps : Steps (pπ (rind t.x).R) t.loud t.coda := t.steps

variable (hx : t.tune.Returned)
include hx

lemma volume : Volume t.reply t.tune.shift :=
  ⟨hx, τ_eq_haar _ t.slim.arity hx⟩

theorem measure {s : Speed} {g : Blocks (pith t.x)} (e : Twin.Entry t.loud g) :
    Measure s g (2 * t.tune.shift) :=
  Twin.measure e t.pπ_steps t.slim.arity (t.volume hx)

end Telex
end BSD.P4.Graph

/-! ## Distinguished dot -/

namespace BSD.P4.Graph

open P3 Paired Vol Dyad Fold Depth

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

section

variable {C : Type*} [Category* C] [Preadditive C] {A B : C}

lemma disturb {u : A ⟶ A} {v : B ⟶ B} {f : A ⟶ B} (h : u ≫ f = f ≫ v)
    {n : ℕ} (e : (show End B from v - 𝟙 _)^n = 0) :
    ((show End A from u - 𝟙 _)^n).asHom ≫ f = 0 := by
  have p (m : ℕ) :
      ((show End A from u - 𝟙 _)^m).asHom ≫ f = f ≫ ((show End B from v - 𝟙 _)^m).asHom := by
    induction m with
    | zero => rw [pow_zero,pow_zero]; exact (Category.id_comp _).trans (Category.comp_id _).symm
    | succ m ih =>
      rw [pow_succ,pow_succ]
      change ((u - 𝟙 _) ≫ _) ≫ _ = _ ≫ (v - 𝟙 _) ≫ _
      rw [Category.assoc,ih]
      simp [reassoc_of% h]
  rw [p,e]
  exact Limits.comp_zero

end

namespace Dot

variable (X : ℤ → Ban 𝕜 P)

def glance : Shuttle X (stacked (row X)) :=
  fun n i h => pπ (topRow X) n i h ≫ (openIso (X n)).hom

lemma joint : Joint (glance X) := by
  intro _ i _ _ e
  apply joint_pπ (topRow X)
  intro n h
  rw [← cancel_mono (openIso (X n)).hom,Category.assoc,Category.assoc]
  exact e n h

abbrev view0 := glance X 0 0 (by decide)

def pin : X 0 ⟶ stacked (row X) 0 :=
  (openIso (X 0)).inv ≫ pι (topRow X) 0 0 (by decide)

lemma pin_view0 : pin X ≫ view0 X = 𝟙 _ := by simp [pin,view0,glance]

lemma pin_view {n : ℤ} (h : n ≠ 0) (e) : pin X ≫ glance X n 0 e = 0 := by
  simp [pin,glance,h.symm]


variable {X} {x : Blocks (row X)} {y : Blocks (stacked (row X))} {s : Speed}

def gem (x : Blocks (row X)) (n) : X n ⟶ X n := val (x.p n)

lemma glance_p (h : Wraps s x y) (n i e) :
    y.p i ≫ glance X n i e = glance X n i e ≫ gem x n := by
  have hp := (rolls h.p).comm n i e =≫ (openIso (X n)).hom
  simpa [up,gem,glance] using hp

/-- Nilpotence away from one distinguished lane. -/
structure Highlight (x : Blocks (row X)) (c : ℝ) : Prop where
  finite : (X 0).Finite
  iso : IsIso (gem x 0)
  L : L (gem x 0) = c
  uniform : ∃ m : ℕ, 0 < m ∧ ∀ n, n ≠ 0 → (show End _ from gem x n - 𝟙 _)^m = 0

variable {c : ℝ}

lemma Highlight.odd (k : Highlight x c) (h : Wraps s x y) :
    IsNilpotent (show End _ from y.p 1 - 𝟙 _) := by
  obtain ⟨m,_,e⟩ := k.uniform
  refine ⟨m,joint X 1 (fun n w => ?_)⟩
  have n0 : n ≠ 0 := by rintro rfl; simp at w
  exact (disturb (glance_p h n 1 w) (e n n0)).trans (Limits.zero_comp).symm

lemma Highlight.even (k : Highlight x c) (h : Wraps s x y) [IsIso (gem x 0)] :
    IsNilpotent (show End _ from y.p 0 ≫ spot (pin X) (view0 X) (inv (gem x 0)) - 𝟙 _) := by
  obtain ⟨m,hm,e⟩ := k.uniform
  let t := spot (pin X) (view0 X) (inv (gem x 0))
  have ht : t ≫ view0 X = view0 X ≫ inv (gem x 0) := by
    simp [t,spot,pin_view0]
  refine ⟨m,joint X 0 (fun n w => ?_)⟩
  refine Eq.trans ?_ (Limits.zero_comp).symm
  by_cases hn : n = 0
  · subst n
    have eq : (y.p 0 ≫ t) ≫ view0 X = view0 X ≫ 𝟙 _ := by
      rw [Category.assoc,ht,← Category.assoc,glance_p h,Category.assoc,IsIso.hom_inv_id]
    exact disturb eq ((congrArg (fun z : End _ => z^m) (sub_self _)).trans (zero_pow hm.ne'))
  · have ht : t ≫ glance X n 0 w = glance X n 0 w := by
      simp [t,spot,pin_view _ hn]
    have eq : (y.p 0 ≫ t) ≫ glance X n 0 w = glance X n 0 w ≫ gem x n := by
      rw [Category.assoc,ht,glance_p h]
    exact disturb eq (e n hn)


theorem Highlight.measure (k : Highlight x c) (s : Speed) : Measure s x (-c) := by
  intro y hy h f
  rw [← k.L]
  have := k.iso
  exact spot_volume (pairOf y hy) _ _ (pin_view0 X) _ (.finite_source k.finite) f
    (k.even h) (k.odd h)

end Dot
end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
