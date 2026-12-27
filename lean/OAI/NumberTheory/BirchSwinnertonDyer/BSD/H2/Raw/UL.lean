module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Theory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.UL
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.ULCAT

/-!
# Raw ultralimits

* `Raw.ulAt l X o` pointed metric ultralimit at an alternate sequence of origins.
* `Raw.ul l X` at zero.
* `Seat` representation by bounded families.
* Geometry and factorization pass to these limits; conical structure passes when based at zero.
* Thermal laws pass.

These are on a single rig throughout. Limits for varying rigs can use pullback
before the limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw

open _root_.Filter Filter Topology CategoryTheory MonoidalCategory CAT

variable {G : Rig} {A B C : G} {I : Type}

/-- Allow recentering on moving origins. -/
structure Origin (X : Raw G) where
  pt (A : G) : X.pt A
  act {A B : G} (e : A ≅ B) : e ◃ pt A = pt B
  ten (A B : G) : pt A ⊗ₛ pt B = pt (A ⊗ B)
  blk {A B C : G} (s : SumFrame A B C) : s⟬pt A,pt B⟭ = pt C

namespace Origin

variable {X : Raw G}

instance : CoeFun X.Origin (fun _ => (A : G) → X.pt A) := ⟨pt⟩

instance : Zero X.Origin := ⟨⟨fun _ => 0,X.act_zero,X.ten_zero_zero,X.blk_zero⟩⟩

@[simp] theorem zero_apply (A : G) : (0 : X.Origin) A = 0 := rfl

attribute [simp] act ten blk

variable (o : X.Origin) (s : SumFrame A B C)

@[simp] theorem proj : prj s (o C) = o A := by rw [← o.blk s, proj_blk]

@[simp] theorem restr : rst s (o C) = o B := by rw [← o.blk s, restr_blk]

end Origin

variable (l : Ultrafilter I) (X : I → Raw G) (o : ∀ i, (X i).Origin)

instance (A : G) : MassConv l (fun i => (X i).pt A) :=
  ⟨1,by simp⟩

namespace Staging

variable {l X o}

abbrev P (l : Ultrafilter I) {X : I → Raw G} (o : ∀ i, (X i).Origin) (A : G) :=
  UL l (fun i => o i A)

def Ac (e : A ≅ B) : P l o A → P l o B :=
  UL.map _ (fun _ x => e ◃ x)

def Pr (s : SumFrame A B C) : P l o C → P l o A :=
  UL.map _ (fun _ => prj s)

def Rs (s : SumFrame A B C) : P l o C → P l o B :=
  UL.map _ (fun _ => rst s)

variable {a : P l o A} {b : P l o B} {c : P l o C}
  {x : ∀ i, (X i).pt A} {y : ∀ i, (X i).pt B} {z : ∀ i, (X i).pt C}

theorem ac (e : A ≅ B) (h : a.Rep x) :
    (Ac e a).Rep fun i => e ◃ x i :=
  h.map (K := 1) (.of_forall fun _ _ _ => by simp) (by simp; exact UL.bd_self)

theorem pr (s : SumFrame A B C) (h : c.Rep z) :
    (Pr s c).Rep fun i => prj s (z i) :=
  h.map (.of_forall fun i => ((X i).lipschitz_proj s).dist_le_mul) (by simp; exact UL.bd_self)

theorem rs (s : SumFrame A B C) (h : c.Rep z) :
    (Rs s c).Rep fun i => rst s (z i) :=
  h.map (.of_forall fun i => ((X i).lipschitz_restr s).dist_le_mul) (by simp; exact UL.bd_self)

def Bi (f : ∀ i, (X i).pt A → (X i).pt B → (X i).pt C)
    (a : P l o A) (b : P l o B) : P l o C :=
  UL.mk _ _ (fun i => f i (a.repr i) (b.repr i))

theorem bi (f : ∀ i, (X i).pt A → (X i).pt B → (X i).pt C)
    (hf : ∀ i, f i (o i A) (o i B) = o i C)
    (hd : ∀ i x y x' y', dist (f i x y) (f i x' y') ≤ dist x x' + dist y y')
    (hx : a.Rep x) (hy : b.Rep y) :
    (Bi f a b).Rep fun i => f i (x i) (y i) := by
  have bd : UL.Bd l (fun i => o i C) (fun i => f i (a.repr i) (b.repr i)) :=
    UL.bd_of_le (a.rep.bd.tendsto.add b.rep.bd.tendsto) (.of_forall fun i => by rw [← hf]; apply hd)
  have h := (hx.dist_lim a.rep).add (hy.dist_lim b.rep)
  rw [dist_self,dist_self,add_zero] at h
  exact bd.rep.of_le h (.of_forall fun _ => hd ..)

def Te : P l o A → P l o B → P l o (A ⊗ B) :=
  Bi (fun i => (X i).ten)

theorem te (hx : a.Rep x) (hy : b.Rep y) :
    (Te a b).Rep fun i => x i ⊗ₛ y i :=
  bi _ (fun i => (o i).ten A B) (fun _ _ _ _ _ => Device.dist_ten_le ..) hx hy

def Bl (s : SumFrame A B C) : P l o A → P l o B → P l o C :=
  Bi (fun i => (X i).blk s)

theorem bl (s : SumFrame A B C) (hx : a.Rep x) (hy : b.Rep y) :
    (Bl s a b).Rep fun i => s⟬x i,y i⟭ :=
  bi _ (fun i => (o i).blk s) (fun _ _ _ _ _ => (dist_blk_le ..).trans
    (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg))) hx hy

end Staging

open Staging UL

/-- Pointed raw ultralimit. -/
@[instance_reducible] def ulAt : Raw G where
  pt := P l o
  act := Ac
  ten := Te
  blk := Bl
  proj := Pr
  restr := Rs
  mass_eq A := tendsto_nhds_unique (mass_lim _) (by simp)
  act_refl a := (ac _ a.rep).eq_of_ae a.rep (.of_forall fun _ => Device.act_refl ..)
  act_trans e f a := (ac _ a.rep).eq_of_ae (ac _ (ac _ a.rep)) (.of_forall fun _ => Device.act_trans ..)
  dist_act e a b := tendsto_nhds_unique_of_eventuallyEq
    ((ac e a.rep).dist_lim (ac e b.rep)) (a.rep.dist_lim b.rep) (.of_forall fun _ => Device.dist_act ..)

  dist_ten_left a b c := tendsto_nhds_unique_of_eventuallyEq
    ((te a.rep b.rep).dist_lim (te a.rep c.rep)) (b.rep.dist_lim c.rep)
    (.of_forall fun _ => Device.dist_ten_left ..)
  dist_ten_right a b c := tendsto_nhds_unique_of_eventuallyEq
    ((te a.rep c.rep).dist_lim (te b.rep c.rep)) (a.rep.dist_lim b.rep)
    (.of_forall fun _ => Device.dist_ten_right ..)
  act_tensor _ _ a b := (ac _ (te a.rep b.rep)).eq_of_ae (te (ac _ a.rep) (ac _ b.rep))
    (.of_forall fun _ => Device.act_tensor ..)
  act_assoc a b c := (ac _ (te (te a.rep b.rep) c.rep)).eq_of_ae (te a.rep (te b.rep c.rep))
    (.of_forall fun _ => Device.act_assoc ..)
  act_braid a b := (ac _ (te a.rep b.rep)).eq_of_ae (te b.rep a.rep) (.of_forall fun _ => Device.act_braid ..)
  act_zero _ := (ac _ rep_zero).eq_of_ae rep_zero (.of_forall fun _ => Origin.act ..)
  act_sup _ a b := (ac _ (a.rep.sup b.rep)).eq_of_ae ((ac _ a.rep).sup (ac _ b.rep))
    (.of_forall fun _ => act_sup ..)
  act_shift _ _ a := (ac _ (a.rep.shift _)).eq_of_ae ((ac _ a.rep).shift _) (.of_forall fun _ => act_shift ..)
  ten_zero_zero _ _ := (te rep_zero rep_zero).eq_of_ae rep_zero (.of_forall fun _ => Origin.ten ..)
  sup_ten a b c := (te (a.rep.sup b.rep) c.rep).eq_of_ae ((te a.rep c.rep).sup (te b.rep c.rep))
    (.of_forall fun _ => sup_ten ..)
  inf_ten a b c := (te (a.rep.inf b.rep) c.rep).eq_of_ae ((te a.rep c.rep).inf (te b.rep c.rep))
    (.of_forall fun _ => inf_ten ..)
  shift_ten _ a b := (te (a.rep.shift _) b.rep).eq_of_ae ((te a.rep b.rep).shift _)
    (.of_forall fun _ => shift_ten ..)
  blk_zero _ := (bl _ rep_zero rep_zero).eq_of_ae rep_zero (.of_forall fun _ => Origin.blk ..)
  blk_sup _ a b c d := (bl _ (a.rep.sup b.rep) (c.rep.sup d.rep)).eq_of_ae
    ((bl _ a.rep c.rep).sup (bl _ b.rep d.rep)) (.of_forall fun _ => blk_sup ..)
  blk_inf _ a b c d := (bl _ (a.rep.inf b.rep) (c.rep.inf d.rep)).eq_of_ae
    ((bl _ a.rep c.rep).inf (bl _ b.rep d.rep)) (.of_forall fun _ => blk_inf ..)
  blk_shift _ _ a b := (bl _ (a.rep.shift _) (b.rep.shift _)).eq_of_ae
    ((bl _ a.rep b.rep).shift _) (.of_forall fun _ => blk_shift ..)
  dist_blk_sq s a b c d := tendsto_nhds_unique_of_eventuallyEq
    (((bl s a.rep b.rep).dist_lim (bl s c.rep d.rep)).pow 2)
    ((((a.rep.dist_lim c.rep).pow 2).const_mul _).add (((b.rep.dist_lim d.rep).pow 2).const_mul _))
    (.of_forall fun _ => dist_blk_sq ..)
  blk_swap _ a b := (bl _ a.rep b.rep).eq_of_ae (bl _ b.rep a.rep) (.of_forall fun _ => blk_swap ..)
  blk_assoc _ _ _ a b c := (bl _ a.rep (bl _ b.rep c.rep)).eq_of_ae
    (bl _ (bl _ a.rep b.rep) c.rep) (.of_forall fun _ => blk_assoc ..)
  act_mapIso_blk _ _ _ _ a b := (ac _ (bl _ a.rep b.rep)).eq_of_ae (bl _ (ac _ a.rep) (ac _ b.rep))
    (.of_forall fun _ => act_mapIso_blk ..)
  blk_ten _ a b c := (te (bl _ a.rep b.rep) c.rep).eq_of_ae
    (bl _ (te a.rep c.rep) (te b.rep c.rep)) (.of_forall fun _ => blk_ten ..)
  shear_id {_ _} s {a b} h := by
    obtain ⟨y, hy, le⟩ := a.rep.exists_ge h
    exact (ac _ (bl _ a.rep hy)).eq_of_ae (bl _ a.rep hy)
      (.of_forall fun i => (X i).shear_id s (le i))
  le_upper _ z := z.rep.le (bl _ (pr _ z.rep) (pr _ z.rep)) (.of_forall fun _ => le_upper ..)
  upper_le _ z a := (bl _ (pr _ z.rep) (pr _ z.rep)).le (z.rep.sup (bl _ a.rep (pr _ z.rep)))
    (.of_forall fun _ => upper_le ..)
  lower_le _ z := (bl _ (rs _ z.rep) (rs _ z.rep)).le z.rep (.of_forall fun _ => lower_le ..)
  le_lower _ z b := (z.rep.inf (bl _ (rs _ z.rep) b.rep)).le (bl _ (rs _ z.rep) (rs _ z.rep))
    (.of_forall fun _ => le_lower ..)

instance [∀ i, (X i).Geo] : (ulAt l X o).Geo where
  complete A := inferInstanceAs (CompleteSpace (P l o A))
  cat A := inferInstanceAs (CAT0 (P l o A))

abbrev ul := ulAt l X 0

/-- A bounded sequence representing a point. Definitionally `UL.Rep`. -/
def Seat {l : Ultrafilter I} {X : I → Raw G} {o : ∀ i, (X i).Origin}
    (a : (ulAt l X o).pt A) (x : ∀ i, (X i).pt A) : Prop :=
  UL.Rep a x

def mkAt (x : ∀ i, (X i).pt A) : (ulAt l X o).pt A :=
  UL.mk l (fun i => o i A) x

abbrev mkUL (x : ∀ i, (X i).pt A) : (ul l X).pt A := mkAt l X 0 x

variable {l X o}
  {x x' : ∀ i, (X i).pt A} {y y' : ∀ i, (X i).pt B} {z : ∀ i, (X i).pt C}
  {a a' : (ulAt l X o).pt A} {b b' : (ulAt l X o).pt B}
  {c : (ulAt l X o).pt C}

def row (a : (ulAt l X o).pt A) : ∀ i, (X i).pt A := UL.repr a

theorem seat (a : (ulAt l X o).pt A) : Seat a (row a) := UL.rep a

theorem seat_mkAt (hx : Bd l (fun i => o i A) x) :
    Seat (mkAt l X o x) x := hx.rep

theorem seat_mk (hx : Bd l 0 x) : Seat (mkUL l X x) x := hx.rep

theorem seat_zeroAt : Seat (0 : (ulAt l X o).pt A) (fun i => o i A) := rep_zero

theorem seat_zero : Seat (0 : (ul l X).pt A) (fun _ => 0) := seat_zeroAt

namespace Seat

variable (h : Seat a x)
include h

theorem rep : UL.Rep a x := h

theorem bd : Bd l (fun i => o i A) x := h.rep.bd

theorem mk_eq : mkAt l X o x = a := h.rep.mk

theorem unique (k : Seat a' x) : a = a' := h.rep.unique k

theorem congr (h' : ∀ᶠ i in (l : Filter I), x i = x' i) : Seat a x' := h.rep.congr h'

theorem eq_of_ae (k : Seat a' x') (e : ∀ᶠ i in (l : Filter I), x i = x' i) : a = a' := (h.congr e).unique k

theorem le (k : Seat a' x') (e : ∀ᶠ i in (l : Filter I), x i ≤ x' i) : a ≤ a' :=
  h.rep.le k e

theorem act (e : A ≅ B) : Seat (e ◃ a) (fun i => e ◃ x i) := ac _ h

theorem ten (k : Seat b y) : Seat (a ⊗ₛ b) (fun i => x i ⊗ₛ y i) := te h k

theorem blk (k : Seat b y) (s : SumFrame A B C) :
    Seat s⟬a,b⟭ (fun i => s⟬x i,y i⟭) := bl s h k

theorem sup (k : Seat a' x') : Seat (a ⊔ a') (fun i => x i ⊔ x' i) := h.rep.sup k

theorem inf (k : Seat a' x') : Seat (a ⊓ a') (fun i => x i ⊓ x' i) := h.rep.inf k

theorem shift_lim {r : I → ℝ} {t} (e : Tendsto r l (𝓝 t)) :
    Seat (shift t a) (fun i => shift (r i) (x i)) := h.rep.shift_lim e

theorem shift (t) : Seat (shift t a) (fun i => shift t (x i)) := h.rep.shift t

theorem crop (k : Seat a' x') (t) : Seat (crop a t a') (fun i => crop (x i) t (x' i)) :=
  h.rep.crop k t

theorem dist_lim (k : Seat a' x') :
    Tendsto (fun i => dist (x i) (x' i)) l (𝓝 (dist a a')) := h.rep.dist_lim k

theorem vol_limAt :
    Tendsto (fun i => vol (x i) - vol (o i A)) l (𝓝 (vol a)) := h.rep.vol_lim

theorem vol_sub_lim (k : Seat a' x') :
    Tendsto (fun i => vol (x i) - vol (x' i)) l (𝓝 (vol a - vol a')) :=
  h.rep.vol_sub_lim k

theorem gap_lim (k : Seat a' x') :
    Tendsto (fun i => gap (x i) (x' i)) l (𝓝 (gap a a')) := h.rep.gap_lim k

theorem cross_lim (h' : Seat a' x') (k : Seat b y) (k' : Seat b' y') :
    Tendsto (fun i => cross (x i) (x' i) (y i) (y' i)) l (𝓝 (cross a a' b b')) :=
  (((((h.ten k).dist_lim (h'.ten k')).pow 2).sub ((h.dist_lim h').pow 2)).sub
    ((k.dist_lim k').pow 2)).div_const 2

theorem mix_lim [∀ i, (X i).Geo] (k : Seat a' x') {r : I → ℝ} {t}
    (e : Tendsto r l (𝓝 t)) : Seat (mix t a a') (fun i => mix (r i) (x i) (x' i)) :=
  h.rep.mix_lim k e

theorem mix [∀ i, (X i).Geo] (k : Seat a' x') (t) :
    Seat (mix t a a') (fun i => mix t (x i) (x' i)) := h.mix_lim k tendsto_const_nhds

omit h

theorem proj (k : Seat c z) (s : SumFrame A B C) :
    Seat (prj s c) (fun i => prj s (z i)) := pr s k

theorem restr (k : Seat c z) (s : SumFrame A B C) :
    Seat (rst s c) (fun i => rst s (z i)) := rs s k

variable {p p' : (ul l X).pt A}

theorem vol_lim (k : Seat p x) : Tendsto (fun i => vol (x i)) l (𝓝 (vol p)) :=
  k.rep.vol_lim_based

theorem pair_lim (k : Seat p x) (k' : Seat p' x') :
    Tendsto (fun i => pair (x i) (x' i)) l (𝓝 (pair p p')) :=
  ((((seat_zero.dist_lim k).pow 2).add ((seat_zero.dist_lim k').pow 2)).sub
    ((k.dist_lim k').pow 2)).div_const 2

end Seat

instance [∀ i, (X i).Factor] : (ulAt l X o).Factor where
  eq a a' b b' := tendsto_nhds_unique_of_eventuallyEq
    ((seat a).cross_lim (seat a') (seat b) (seat b'))
    (((seat a').vol_sub_lim (seat a)).mul ((seat b').vol_sub_lim (seat b)))
    (.of_forall fun _ => Factor.eq ..)

theorem obeys_ulAt {L : Law} (h : ∀ᶠ i in (l : Filter I), (X i).Obeys L) :
    (ulAt l X o).Obeys L := by
  let T : SpanLaws (ulAt l X o) X := {
    F := fun _ => 𝟭 G
    r := fun _ => 1
    pos := fun _ => zero_lt_one
    good := fun i => (X i).Obeys L
    rel := Seat
    sup := Seat.sup
    inf := Seat.inf
    move := by
      intro _ t _ _ k
      simp only [one_mul]
      exact k.shift t
    act := fun e _ _ k => k.act e
    blk := fun s _ _ _ _ k k' => k.blk k' s
    proj := fun s _ _ k => k.proj s
    gap := fun k k' g => le_of_tendsto (k.vol_sub_lim k')
      (h.mono fun i hi => (g i hi).trans_eq (one_mul _))
  }
  exact T.obeys _ (fun _ => id) (fun x => ⟨_,seat x⟩)

theorem obeys_ul {L : Law} (h : ∀ᶠ i in (l : Filter I), (X i).Obeys L) :
    (ul l X).Obeys L := obeys_ulAt h

section Conical

variable [∀ i, (X i).Geo] [∀ i, (X i).Conical] {p : (ul l X).pt A}

private def stretch (t : ℝ) : (ul l X).pt A → (ul l X).pt A :=
  UL.map 0 (fun _ => scale t)

private theorem Seat.stretch_aux (k : Seat p x) (t) :
    Seat (stretch t p) (fun i => scale t (x i)) :=
  k.rep.map (K := max t 0) (.of_forall fun _ x y => by
    simpa using (dist_scale_scale (le_max_right t 0) x y).le)
    (by simp; exact bd_self)

private theorem stretch_ok : Dilations (stretch (l := l) (X := X) (A := A)) where
  zero p := ((seat p).stretch_aux 0).eq_of_ae seat_zero (.of_forall fun _ => scale_zero ..)
  one p := ((seat p).stretch_aux 1).eq_of_ae (seat p) (.of_forall fun _ => scale_one ..)
  ray p s t hs ht := tendsto_nhds_unique_of_eventuallyEq
    (((seat p).stretch_aux s).dist_lim ((seat p).stretch_aux t))
    ((seat_zero.dist_lim (seat p)).const_mul _)
    (.of_forall fun _ => ray_scale _ hs ht)
  dist_eq {t} ht p q := tendsto_nhds_unique_of_eventuallyEq
    (((seat p).stretch_aux t).dist_lim ((seat q).stretch_aux t))
    (((seat p).dist_lim (seat q)).const_mul _)
    (.of_forall fun _ => dist_scale_scale ht ..)

instance : (ul l X).Conical where
  cone _ := ⟨_,stretch_ok⟩

theorem Seat.scale (k : Seat p x) (t) :
    Seat (scale t p) (fun i => scale t (x i)) := by
  have h := k.stretch_aux (max t 0)
  rw [stretch_ok.eq_scale (le_max_right t 0)] at h
  simpa only [scale_max] using h

theorem Seat.scale_lim (k : Seat p x) {r : I → ℝ} {t} (e : Tendsto r l (𝓝 t)) :
    Seat (CAT.scale t p) (fun i => CAT.scale (r i) (x i)) := by
  have h := (((e.max (tendsto_const_nhds (x := 0))).sub_const (max t 0)).abs.mul
    (seat_zero.dist_lim k))
  rw [sub_self, abs_zero, zero_mul] at h
  refine (k.scale t).rep.of_le h (.of_forall fun i => ?_)
  simpa only [scale_max] using
    (ray_scale (x i) (le_max_right (r i) 0) (le_max_right t 0)).le

end Conical
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw
